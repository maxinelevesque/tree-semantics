/-
# Paid linked-bit delivery to a fresh store

This extension keeps the wire roundtrip as a cross-check, then hands only
the emitted bits to the store reader. Its endpoints are the same ordered
descriptors and unary roots as the fixed pipeline. It checks the encoding,
not arbitrary graph authenticity. The counts use a bounded three-bit probe
and no reclamation.
-/
import TreeCalculus.ReflHeapPushBitStore
import TreeCalculus.ReflHeapPushOutputResident

namespace TreeCalculus
namespace Tree

def rhpStoreResult (H : r15HeapStore) (r : Nat) : rhpStoreIOCfg :=
  .parse (.done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf r))

/-- The bit reader needs no wire scratch. Its initial handoff charges
eight words and one transition in addition to the parser's own costs. -/
theorem rhpStoreIO_decode (H : r15HeapStore) (r : Nat) (ignored : List r15HeapWire) :
    ∃ t a, rhpStoreIOExec (.io (.done (rhpOutputBits (r15HeapWireGraph H r)) ignored))
        t a (rhpStoreResult H r) ∧
      t ≤ 3 * (r15HeapWireGraph H r).length + 9 ∧
      a ≤ 24 * (r15HeapWireGraph H r).length + 72 := by
  obtain ⟨s, b, hp, ht⟩ := rhpParse_graph_runs H r
  have ha := rhpParseExec_allocation hp
  unfold rhpParseBudget at ht
  exact ⟨s + 1, 8 + b, .cons (d := .parse (.start (rhpOutputBits (r15HeapWireGraph H r))))
    rfl (rhpStoreIOExec_parse hp), by omega, by omega⟩

def rhpStoreChecked (bs : List Bool) (c : rhpStoreIOCfg) (t a : Nat) : Prop :=
  rhpStoreIOExec (.io (.run (rhpBinaryStart bs))) t a c ∧
  rhpStoreIORunFor t (.io (.run (rhpBinaryStart bs))) = (a, c) ∧
  rhpStoreIONext c = none ∧
  t ≤ 4 * rhpIOBudget bs + 14 ∧ a ≤ 30 * rhpIOBudget bs + 112 ∧
  ∃ es : r15HeapTrace, es.length = t ∧
    r15HeapTrace_sum r15HeapEvent.steps es = t ∧
    r15HeapTrace_sum r15HeapEvent.allocated es = a ∧
    r15HeapTrace_valid (rhpBinaryInitial bs) es ∧
    r15HeapTrace_peak (rhpBinaryInitial bs) es = rhpBinaryInitial bs + a ∧
    r15HeapTrace_peak (rhpBinaryInitial bs) es ≤ 31 * rhpIOBudget bs + 112

theorem rhpStoreChecked_of_exec {bs : List Bool} {c : rhpStoreIOCfg} {t a : Nat}
    (h : rhpStoreIOExec (.io (.run (rhpBinaryStart bs))) t a c)
    (hc : rhpStoreIONext c = none)
    (ht : t ≤ 4 * rhpIOBudget bs + 14) (ha : a ≤ 30 * rhpIOBudget bs + 112) :
    rhpStoreChecked bs c t a := by
  obtain ⟨es, hn, hs, hsum, hflow⟩ := rhpStoreIOExec_chronological h
  obtain ⟨hv, _, hpeak⟩ := hflow (rhpBinaryInitial bs)
  have hi : rhpBinaryInitial bs ≤ rhpIOBudget bs := rhpBinaryInitial_quintic bs
  exact ⟨h, rhpStoreIOExec_runFor h, hc, ht, ha, es, hn, hs, hsum, hv, hpeak, by omega⟩

theorem rhpStoreIO_fixed (j : Nat) (s : Tree) :
    ∃ n r out T N t a u b,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ out = r15HeapWireGraph T.store r ∧
      r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      rhpIOChecked (rhpBinaryFamilyInput j s) (.done (rhpOutputBits out) out) t a ∧
      rhpStoreIOExec (.io (.done (rhpOutputBits out) out)) u b (rhpStoreResult T.store r) ∧
      u ≤ 3 * out.length + 9 ∧ b ≤ 24 * out.length + 72 ∧
      rhpStoreChecked (rhpBinaryFamilyInput j s) (rhpStoreResult T.store r) (t + u) (a + b) := by
  obtain ⟨n, r, out, T, N, t, a, hpipe, he, hm, hv, hw, _, hl, _, hc⟩ :=
    rhpIO_fixed_quintic j s
  have hb := Nat.le_trans hl (rhpIO_wire_budget j s)
  rw [rhpOutputBits_length] at hb
  subst out
  obtain ⟨u, b, hp, hu, ha⟩ := rhpStoreIO_decode T.store r (r15HeapWireGraph T.store r)
  refine ⟨n, r, _, T, N, _, _, u, b, hpipe, he, hm, rfl, hv, hc, hp, hu, ha, ?_⟩
  obtain ⟨h, _, _, ht, halloc, _⟩ := hc
  exact rhpStoreChecked_of_exec (rhpStoreIOExec_trans (rhpStoreIOExec_io h) hp)
    rfl (by omega) (by omega)

/-- A rejected input still halts at the failed prefix. A valid input
reconstructs the store solely from the successful output bits. -/
theorem rhpStoreIO_total (bs : List Bool) :
    ∃ c t a, rhpStoreChecked bs c t a ∧
      ((∃ q, c = .io (.run q) ∧ rhpBinaryRejected q ∧ ¬ rhpBinaryFamilyMember bs) ∨
       (∃ j s r T out, bs = rhpBinaryFamilyInput j s ∧
          r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
          c = rhpStoreResult T.store r ∧
          r15HeapExpand T.store r = some (rps14Doubled s (j + 1)))) := by
  by_cases hmem : rhpBinaryFamilyMember bs
  · obtain ⟨j, s, rfl⟩ := hmem
    obtain ⟨n, r, out, T, N, t, a, u, b, hp, _, _, _, hv, _, _, _, _, hc⟩ :=
      rhpStoreIO_fixed j s
    exact ⟨_, _, _, hc, Or.inr ⟨j, s, r, T, out, rfl, hp, rfl, hv⟩⟩
  obtain ⟨c, t, a, hc, ho⟩ := rhpIO_total bs
  rcases ho with ⟨q, rfl, hr, _⟩ | ⟨j, s, _, _, _, hbs, _⟩
  · obtain ⟨h, _, hh, ht, ha, _⟩ := hc
    have halt : rhpStoreIONext (.io (.run q)) = none := by simp only [rhpStoreIONext, hh]
    exact ⟨_, _, _, rhpStoreChecked_of_exec (rhpStoreIOExec_io h) halt (by omega) (by omega),
      Or.inl ⟨q, rfl, hr, hmem⟩⟩
  · exact False.elim (hmem ⟨j, s, hbs⟩)

end Tree
end TreeCalculus
