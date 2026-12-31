/-
# The fixed benchmark from linked bits to linked bits

The same execution pays for the original graph reader, encoding its wire,
and decoding the emitted bits back into wire tokens. The graph equality on
the reconstructed wire uses the specification. There is no second traversal
from that wire to a store, no packed bytes and no expanded tree allocation.
-/
import TreeCalculus.ReflHeapPushOutputBits
import TreeCalculus.ReflHeap15WireDecode

namespace TreeCalculus
namespace Tree

def rhpIOBudget (bs : List Bool) : Nat :=
  rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5

/-- Terminal execution with chronological no-reclamation storage. -/
def rhpIOChecked (bs : List Bool) (c : rhpIOCfg) (t a : Nat) : Prop :=
  rhpIOExec (.run (rhpBinaryStart bs)) t a c ∧
  rhpIORunFor t (.run (rhpBinaryStart bs)) = (a, c) ∧ rhpIONext c = none ∧
  t ≤ 3 * rhpIOBudget bs + 5 ∧ a ≤ 22 * rhpIOBudget bs + 40 ∧
  ∃ es : r15HeapTrace, es.length = t ∧
    r15HeapTrace_sum r15HeapEvent.steps es = t ∧
    r15HeapTrace_sum r15HeapEvent.allocated es = a ∧
    r15HeapTrace_valid (rhpBinaryInitial bs) es ∧
    r15HeapTrace_peak (rhpBinaryInitial bs) es = rhpBinaryInitial bs + a ∧
    r15HeapTrace_peak (rhpBinaryInitial bs) es ≤ 23 * rhpIOBudget bs + 40

theorem rhpIOChecked_of_exec {bs : List Bool} {c : rhpIOCfg} {t a : Nat}
    (hp : rhpIOExec (.run (rhpBinaryStart bs)) t a c) (hc : rhpIONext c = none)
    (ht : t ≤ 3 * rhpIOBudget bs + 5) (ha : a ≤ 22 * rhpIOBudget bs + 40) :
    rhpIOChecked bs c t a := by
  obtain ⟨es, hn, hs, hsum, hflow⟩ := rhpIOExec_chronological hp
  obtain ⟨hv, _, hpeak⟩ := hflow (rhpBinaryInitial bs)
  have hi : rhpBinaryInitial bs ≤ rhpIOBudget bs := rhpBinaryInitial_quintic bs
  exact ⟨hp, rhpIOExec_runFor hp, hc, ht, ha, es, hn, hs, hsum, hv, hpeak, by omega⟩

theorem rhpIO_wire_budget (j : Nat) (s : Tree) :
    15 * (r15HeapFixedCapacity j s + 1) ^ 2 ≤ rhpIOBudget (rhpBinaryFamilyInput j s) := by
  apply Nat.le_trans _ (Nat.le_trans (rhpBinaryFamilyWork_by_bits j s)
    (rhpBinaryWorkBound_quintic _))
  dsimp only [rhpBinaryFamilyWorkBound, rhpFixedInstalledWorkBound, rhpFixedReadbackWorkBound]
  omega

/-- The prefix endpoint, semantic result, returned bits and decoded wire
all refer to one evaluation of the supplied argument. -/
theorem rhpIO_fixed_quintic (j : Nat) (s : Tree) :
    ∃ n r out T N t a,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      out = r15HeapWireGraph T.store r ∧ r15HeapReadWireGraph out = some (T.store, r) ∧
      (rhpOutputBits out).length ≤ 15 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpBinaryExec (rhpBinaryStart (rhpBinaryFamilyInput j s)) t a
        (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r))) ∧
      rhpIOChecked (rhpBinaryFamilyInput j s) (.done (rhpOutputBits out) out)
        (t + (6 * out.length + 5)) (a + (16 * out.length + 40)) := by
  obtain ⟨n, r, out, T, N, t, a, es, hpipe, he, hm, hv, hw, hl, hp, _, ht, ha, _⟩ :=
    rhpBinary_fixed_quintic j s
  have hpath := rhpIOExec_trans (rhpIOExec_run hp) (rhpIOExec_output _ _ _ _ _)
  have hlen : (rhpOutputBits out).length ≤ 15 * (r15HeapFixedCapacity j s + 1) ^ 2 := by
    rw [rhpOutputBits_length]
    omega
  have hb := Nat.le_trans hlen (rhpIO_wire_budget j s)
  rw [rhpOutputBits_length] at hb
  change t ≤ rhpIOBudget (rhpBinaryFamilyInput j s) at ht
  change a ≤ 16 * rhpIOBudget (rhpBinaryFamilyInput j s) at ha
  exact ⟨n, r, out, T, N, t, a, hpipe, he, hm, hv, hw,
    by rw [hw]; exact r15HeapWireGraph_roundtrip _ _, hlen, hp,
    rhpIOChecked_of_exec hpath rfl (by omega) (by omega)⟩

theorem rhpIO_rejected_halt {q : rhpBinaryCfg} (h : rhpBinaryRejected q) :
    rhpIONext (.run q) = none := by
  cases q with
  | failed => rfl
  | decode => cases h
  | execute q => cases q <;> first | rfl | cases h

/-- Every input reaches a charged terminal state. A rejected input keeps
its exact prefix counts and never enters the output phases. -/
theorem rhpIO_total (bs : List Bool) :
    ∃ c t a, rhpIOChecked bs c t a ∧
      ((∃ q, c = .run q ∧ rhpBinaryRejected q ∧ ¬ rhpBinaryFamilyMember bs) ∨
       (∃ j s r T out, bs = rhpBinaryFamilyInput j s ∧
          r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
          c = .done (rhpOutputBits out) out ∧ r15HeapReadWireGraph out = some (T.store, r) ∧
          r15HeapExpand T.store r = some (rps14Doubled s (j + 1)))) := by
  obtain ⟨q, t, a, es, hp, _, ho, ht, ha, _⟩ := rhpBinaryRaw_peak_quintic bs
  rcases rhpBinaryOutcome_reject_or_member ho with hr | ⟨j, s, rfl⟩
  · change t ≤ rhpIOBudget bs at ht
    change a ≤ 16 * rhpIOBudget bs at ha
    exact ⟨.run q, t, a, rhpIOChecked_of_exec (rhpIOExec_run hp) (rhpIO_rejected_halt hr)
      (by omega) (by omega), Or.inl ⟨q, rfl, hr, (rhpBinary_reject_iff bs).mp ⟨q, t, a, hp, hr⟩⟩⟩
  · obtain ⟨n, r, out, T, N, u, b, hpipe, _, _, hv, _, hread, _, _, hc⟩ :=
      rhpIO_fixed_quintic j s
    exact ⟨_, _, _, hc, Or.inr ⟨j, s, r, T, out, rfl, hpipe, rfl, hread, hv⟩⟩

end Tree
end TreeCalculus
