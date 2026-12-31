/-
# Actual resident source layout and exact successful construction costs

The source parser's labels are connected to the concrete data in EVERY
reachable configuration: unread two-word token links, one/two/three-word
Tree nodes, and eight-word continuation records retaining left roots.
Each elementary transition grows that resident layout by at most its actual
allocation label. Terminal determinism bounds every real prefix by the
SAME complete path's chronological allocation/peak, including malformed
inputs. This is stronger than only summing declared allocation labels.

For valid prefix trees the actual construction path has exactly 2*size
transitions and 10*size-9 allocated words, including retired continuations.
The footprint counts an unshared input/tree layout conservatively; machine
records retain pointers. No physical host arena or packed-byte model is
claimed.

Not proved here: a full evaluator configuration footprint refinement,
reclamation, packed-byte I/O, compilation or physical host-runtime behavior.
-/
import TreeCalculus.ReflHeapPushSourceTotal

namespace TreeCalculus
namespace Tree

def rhpSourceTreeResident : Tree → Nat
  | .leaf => 1
  | .stem t => 2 + rhpSourceTreeResident t
  | .fork t u => 3 + rhpSourceTreeResident t + rhpSourceTreeResident u

def rhpSourceFrameResident : rhpSourceFrame → Nat
  | .stem => 8
  | .left => 8
  | .right t => 8 + rhpSourceTreeResident t

def rhpSourceStackResident : rhpSourceStack → Nat
  | [] => 0
  | f :: k => rhpSourceFrameResident f + rhpSourceStackResident k

/-- Reachable data only: retired persistent records remain charged in the
chronological allocation trace, rather than being falsely reclaimed here. -/
def rhpSourceResident : rhpSourceCfg → Nat
  | .read xs k => 2 * xs.length + rhpSourceStackResident k
  | .returning t xs k => rhpSourceTreeResident t + 2 * xs.length + rhpSourceStackResident k
  | .done t => rhpSourceTreeResident t
  | .failed xs => 2 * xs.length

theorem rhpSourceTreeResident_bound (t : Tree) :
    rhpSourceTreeResident t ≤ 3 * t.size := by
  induction t with
  | leaf => simp only [rhpSourceTreeResident, Tree.size]; omega
  | stem t ih => simp only [rhpSourceTreeResident, Tree.size]; omega
  | fork t u iht ihu => simp only [rhpSourceTreeResident, Tree.size]; omega

/-- A case analysis of the real parser instructions, not a resource field
assumed of an abstract evaluator. Held left trees are counted explicitly. -/
theorem rhpSourceStep_resident {c d : rhpSourceCfg} {a : Nat}
    (h : rhpSourceStep c a d) : rhpSourceResident d ≤ rhpSourceResident c + a := by
  unfold rhpSourceStep at h
  cases c with
  | read xs k =>
    cases xs with
    | nil =>
      cases h
      simp only [rhpSourceResident, List.length_nil, Nat.mul_zero]
      omega
    | cons token xs =>
      cases token <;> cases h <;>
        simp only [rhpSourceResident, rhpSourceStackResident, rhpSourceFrameResident,
          rhpSourceTreeResident, List.length_cons] <;> omega
  | returning t xs k =>
    cases k with
    | nil =>
      cases xs <;> cases h <;>
        simp only [rhpSourceResident, rhpSourceStackResident,
          List.length_nil, List.length_cons] <;> omega
    | cons frame k =>
      cases frame <;> cases h <;>
        simp only [rhpSourceResident, rhpSourceStackResident, rhpSourceFrameResident,
          rhpSourceTreeResident] <;> omega
  | done t => simp only [rhpSourceNext, Option.map_none, reduceCtorEq] at h
  | failed xs => simp only [rhpSourceNext, Option.map_none, reduceCtorEq] at h

theorem rhpSourceExec_resident {c d : rhpSourceCfg} {steps allocated : Nat}
    (h : rhpSourceExec c steps allocated d) :
    rhpSourceResident d ≤ rhpSourceResident c + allocated := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpSourceStep_resident hs; omega

theorem rhpSourceStep_deterministic {c d e : rhpSourceCfg} {a b : Nat}
    (h : rhpSourceStep c a d) (g : rhpSourceStep c b e) : a = b ∧ d = e := by
  exact Prod.mk.inj (Option.some.inj (h.symm.trans g))

theorem rhpSourceTerminal_next_none {d : rhpSourceCfg} (h : rhpSourceTerminal d) :
    rhpSourceNext d = none := by
  cases d <;> first | rfl | cases h

/-- Every actual prefix of a terminating run has at most that run's work
and allocation. The prefix is not required to be terminal or well formed. -/
theorem rhpSourceExec_prefix_bound {c d : rhpSourceCfg} {t a : Nat}
    (h : rhpSourceExec c t a d) (hd : rhpSourceNext d = none) :
    ∀ {e : rhpSourceCfg} {s b : Nat}, rhpSourceExec c s b e → s ≤ t ∧ b ≤ a := by
  revert hd
  induction h with
  | refl c =>
    intro hd e s b hp
    cases hp with
    | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons hs ht =>
      unfold rhpSourceStep at hs
      rw [hd] at hs
      cases hs
  | cons hs ht ih =>
    intro hd e s b hp
    cases hp with
    | refl => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons hs' ht' =>
      obtain ⟨rfl, rfl⟩ := rhpSourceStep_deterministic hs hs'
      obtain ⟨hn, ha⟩ := ih hd ht'
      exact ⟨by omega, by omega⟩

/-- All raw token lists, including failures, have ONE complete actual path
whose chronological peak bounds every actual intermediate resident layout. -/
theorem rhpSource_raw_resident (xs : List rhpSourceToken) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpSourceExec (.read xs []) steps allocated d ∧ rhpSourceTerminal d ∧
      rhpSourceRunFor steps (.read xs []) = (allocated, d) ∧
      steps ≤ 5 * xs.length + 1 ∧ allocated ≤ 8 * (5 * xs.length + 1) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpSourceInitial xs) es ∧
      r15HeapTrace_peak (rhpSourceInitial xs) es = rhpSourceInitial xs + allocated ∧
      r15HeapTrace_peak (rhpSourceInitial xs) es ≤ 42 * xs.length + 72 ∧
      (∀ {q : rhpSourceCfg} {t a : Nat}, rhpSourceExec (.read xs []) t a q →
        t ≤ steps ∧ a ≤ allocated ∧
        rhpSourceResident q ≤ r15HeapTrace_peak (rhpSourceInitial xs) es) := by
  obtain ⟨d, steps, allocated, es, hp, hterm, hrun, ht, ha, hn, hsum, hv, hpeak⟩ :=
    rhpSource_raw_resources xs
  have hstop := rhpSourceTerminal_next_none hterm
  refine ⟨d, steps, allocated, es, hp, hterm, hrun, ht, ha, hn, hsum, hv, hpeak, ?_, ?_⟩
  · rw [hpeak]
    dsimp only [rhpSourceInitial]
    omega
  · intro q t a hprefix
    obtain ⟨hsteps, halloc⟩ := rhpSourceExec_prefix_bound hp hstop hprefix
    have hr : rhpSourceResident q ≤ 2 * xs.length + a := by
      simpa only [rhpSourceResident, rhpSourceStackResident, Nat.add_zero] using
        rhpSourceExec_resident hprefix
    refine ⟨hsteps, halloc, ?_⟩
    rw [hpeak]
    dsimp only [rhpSourceInitial]
    omega

/-- Exact counts are proved from constructor-specific instruction paths;
they are not supplied in a resource interface. Arbitrary tails/outer frames
expose the real recursive parser composition and held-left-root behavior. -/
theorem rhpSource_tree_exact (t : Tree) (tail : List rhpSourceToken) (k : rhpSourceStack) :
    ∃ steps allocated,
      rhpSourceExec (.read (rhpSourceWire t ++ tail) k) steps allocated (.returning t tail k) ∧
      steps + 1 = 2 * t.size ∧ allocated + 9 = 10 * t.size := by
  induction t generalizing tail k with
  | leaf =>
    exact ⟨1, 1, rhpSourceExec_one (by rfl), rfl, rfl⟩
  | stem t ih =>
    obtain ⟨n, a, hp, hn, ha⟩ := ih tail (.stem :: k)
    have h0 : rhpSourceStep (.read (rhpSourceWire (.stem t) ++ tail) k) 8
        (.read (rhpSourceWire t ++ tail) (.stem :: k)) := rfl
    have h1 : rhpSourceStep (.returning t tail (.stem :: k)) 2 (.returning (.stem t) tail k) := rfl
    have hpath := rhpSourceExec_trans
      (rhpSourceExec_trans (rhpSourceExec_one h0) hp) (rhpSourceExec_one h1)
    refine ⟨1 + n + 1, 8 + a + 2, hpath, ?_, ?_⟩
    · simp only [Tree.size]; omega
    · simp only [Tree.size]; omega
  | fork t u iht ihu =>
    obtain ⟨nt, allocT, hpt, hnt, hat⟩ := iht (rhpSourceWire u ++ tail) (.left :: k)
    obtain ⟨nu, au, hpu, hnu, hau⟩ := ihu tail (.right t :: k)
    have h0 : rhpSourceStep (.read (rhpSourceWire (.fork t u) ++ tail) k) 8
        (.read (rhpSourceWire t ++ (rhpSourceWire u ++ tail)) (.left :: k)) := by
      simp only [rhpSourceStep, rhpSourceWire, List.cons_append, List.append_assoc,
        rhpSourceNext, Option.map_some] <;> rfl
    have h1 : rhpSourceStep (.returning t (rhpSourceWire u ++ tail) (.left :: k)) 8
        (.read (rhpSourceWire u ++ tail) (.right t :: k)) := rfl
    have h2 : rhpSourceStep (.returning u tail (.right t :: k)) 3
        (.returning (.fork t u) tail k) := rfl
    have hp := rhpSourceExec_trans
      (rhpSourceExec_trans (rhpSourceExec_trans (rhpSourceExec_trans
        (rhpSourceExec_one h0) hpt) (rhpSourceExec_one h1)) hpu) (rhpSourceExec_one h2)
    refine ⟨1 + nt + 1 + nu + 1, 8 + allocT + 8 + au + 3, hp, ?_, ?_⟩
    · simp only [Tree.size]; omega
    · simp only [Tree.size]; omega

theorem rhpSource_complete_exact (t : Tree) :
    rhpSourceExec (.read (rhpSourceWire t) []) (2 * t.size) (10 * t.size - 9) (.done t) := by
  obtain ⟨n, a, hp, hn, ha⟩ := rhpSource_tree_exact t [] []
  have hs : rhpSourceStep (.returning t [] []) 0 (.done t) := rfl
  have hpath := rhpSourceExec_trans hp (rhpSourceExec_one hs)
  have he : a = 10 * t.size - 9 := by omega
  simpa only [List.append_nil, Nat.add_zero, hn, he] using hpath

/-- The initial serialized tokens, retired records and final Tree all belong
to the same path. The exact no-reclamation peak is linear in input size. -/
theorem rhpSource_valid_resident_exact (t : Tree) :
    ∃ es : r15HeapTrace,
      rhpSourceExec (.read (rhpSourceWire t) []) (2 * t.size) (10 * t.size - 9) (.done t) ∧
      rhpSourceRunFor (2 * t.size) (.read (rhpSourceWire t) []) =
        (10 * t.size - 9, .done t) ∧
      es.length = 2 * t.size ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = 10 * t.size - 9 ∧
      r15HeapTrace_valid (rhpSourceInitial (rhpSourceWire t)) es ∧
      r15HeapTrace_peak (rhpSourceInitial (rhpSourceWire t)) es = 12 * t.size + 55 ∧
      (∀ {q : rhpSourceCfg} {s a : Nat}, rhpSourceExec (.read (rhpSourceWire t) []) s a q →
        s ≤ 2 * t.size ∧ a ≤ 10 * t.size - 9 ∧ rhpSourceResident q ≤ 12 * t.size + 55) := by
  have hp := rhpSource_complete_exact t
  have hsize : 1 ≤ t.size := by cases t <;> simp only [Tree.size] <;> omega
  obtain ⟨es, hn, hsteps, halloc, hfields, hflow⟩ := rhpSourceExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpSourceInitial (rhpSourceWire t))
  have hpeak' : r15HeapTrace_peak (rhpSourceInitial (rhpSourceWire t)) es = 12 * t.size + 55 := by
    rw [hpeak]
    simp only [rhpSourceInitial, rhpSourceWire_length]
    omega
  refine ⟨es, hp, rhpSourceExec_runFor hp, hn, halloc, hv, hpeak', ?_⟩
  intro q s a hprefix
  obtain ⟨hs, ha⟩ := rhpSourceExec_prefix_bound hp (by rfl) hprefix
  have hr : rhpSourceResident q ≤ 2 * t.size + a := by
    simpa only [rhpSourceResident, rhpSourceStackResident, rhpSourceWire_length,
      Nat.add_zero] using rhpSourceExec_resident hprefix
  exact ⟨hs, ha, by omega⟩

/-- A malformed fork has already allocated its leaf and two continuations.
The held left root is present immediately before the actual failed read. -/
theorem rhpSource_truncated_fork_resident :
    ∃ q, rhpSourceExec (.read [.fork, .leaf] []) 3 17 q ∧
      rhpSourceResident q = 9 ∧ rhpSourceStep q 0 (.failed []) := by
  have h₁ : rhpSourceStep (.read [.fork, .leaf] []) 8 (.read [.leaf] [.left]) := rfl
  have h₂ : rhpSourceStep (.read [.leaf] [.left]) 1 (.returning .leaf [] [.left]) := rfl
  have h₃ : rhpSourceStep (.returning .leaf [] [.left]) 8 (.read [] [.right .leaf]) := rfl
  exact ⟨.read [] [.right .leaf], .cons h₁ (.cons h₂ (rhpSourceExec_one h₃)), rfl, rfl⟩

end Tree
end TreeCalculus
