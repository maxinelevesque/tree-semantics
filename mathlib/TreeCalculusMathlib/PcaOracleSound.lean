/-
# Soundness of guarded oracle fuel stages

**`pco14Evaln_sound`** proves that every returned bounded-stage value is
a value of the independent partial semantics. **`pco14Rfind_zero`** and
**`pco14Rfind_step`** justify the actual least-search transitions, retaining
the defined nonzero prefix required by partial minimization.

Not proved here. Soundness alone does not establish completeness or
relative universality. In particular, no existence of a universal oracle
index or PCA combinators is assumed by the stage evaluator.
-/
import TreeCalculusMathlib.PcaOracleBounded

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

theorem pco14Code_of_head {e : Nat} {i : pco14Instr} (h : pco14Head e = i) :
    e = pco14Recode i :=
  (pco14Recode_head e).symm.trans (congrArg pco14Recode h)

theorem pco14Rfind_zero (O : Nat → Bool) (f a m : Nat)
    (hz : 0 ∈ pco14Eval O f (Nat.pair a m)) :
    m ∈ pco14Eval O (pco14Rfind f) (Nat.pair a m) := by
  rw [pco14Eval_rfind, Nat.unpair_pair]
  simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind, decide_eq_false_iff_not]
  exact ⟨0, ⟨by simpa using hz, fun {i} hi => (Nat.not_lt_zero i hi).elim⟩, by simp⟩

/-- A search step retains the required defined, nonzero first answer. -/
theorem pco14Rfind_step (O : Nat → Bool) (f a m v r : Nat)
    (hv : v ∈ pco14Eval O f (Nat.pair a m)) (hv0 : v ≠ 0)
    (hr : r ∈ pco14Eval O (pco14Rfind f) (Nat.pair a (m + 1))) :
    r ∈ pco14Eval O (pco14Rfind f) (Nat.pair a m) := by
  rw [pco14Eval_rfind, Nat.unpair_pair] at hr ⊢
  simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind, decide_eq_false_iff_not] at hr ⊢
  rcases hr with ⟨y, ⟨hy, hprefix⟩, rfl⟩
  refine ⟨y + 1, ⟨?_, ?_⟩, by omega⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy
  · intro i hi
    cases i with
    | zero => exact ⟨v, by simpa using hv, by simpa using hv0⟩
    | succ i =>
      rcases hprefix (Nat.lt_of_succ_lt_succ hi) with ⟨z, hz, hz0⟩
      exact ⟨z, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz, hz0⟩

theorem pco14Step_sound (O : Nat → Bool) (previous : Nat → Nat → Option Nat)
    (hp : ∀ e n r, previous e n = some r → r ∈ pco14Eval O e n)
    (e n r : Nat) (h : pco14Step O previous e n = some r) :
    r ∈ pco14Eval O e n := by
  cases hi : pco14Head e <;>
    have hc := pco14Code_of_head hi <;>
    simp only [pco14Recode] at hc <;>
    subst e
  case zero => simpa [pco14Step, eq_comm] using h
  case succ => simpa [pco14Step, eq_comm] using h
  case left => simpa [pco14Step, eq_comm] using h
  case right => simpa [pco14Step, eq_comm] using h
  case oracle =>
    have hr : (if O n then 1 else 0) = r := by
      simpa only [pco14Step, pco14Head_oracle, Option.some.injEq] using h
    rw [pco14Eval_oracle]
    exact Part.mem_some_iff.mpr hr.symm
  case pair f g =>
    cases hx : previous f n with
    | none => simp [pco14Step, hx] at h
    | some x =>
      cases hy : previous g n with
      | none => simp [pco14Step, hx, hy] at h
      | some y =>
        have hr : Nat.pair x y = r := by simpa [pco14Step, hx, hy] using h
        subst r
        rw [pco14Eval_pair]
        simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff,
          Part.mem_map_iff]
        exact ⟨x, hp _ _ _ hx, y, hp _ _ _ hy, rfl⟩
  case comp f g =>
    cases hx : previous g n with
    | none => simp [pco14Step, hx] at h
    | some x =>
      have hy : previous f x = some r := by simpa [pco14Step, hx] using h
      exact (pco14Eval_comp_mem O f g n r).mpr
        ⟨x, hp _ _ _ hx, hp _ _ _ hy⟩
  case prec f g =>
    cases hn : n.unpair.2 with
    | zero =>
      have hf : previous f n.unpair.1 = some r := by
        simpa only [pco14Step, pco14Head_prec, hn] using h
      rw [pco14Eval_prec, Nat.unpaired, hn]
      exact hp _ _ _ hf
    | succ k =>
      cases hx : previous (pco14Prec f g) (Nat.pair n.unpair.1 k) with
      | none => simp [pco14Step, hn, hx] at h
      | some x =>
        have hy : previous g (Nat.pair n.unpair.1 (Nat.pair k x)) = some r := by
          simpa [pco14Step, hn, hx] using h
        have heq : n = Nat.pair n.unpair.1 (k + 1) := by
          simpa only [hn] using (Nat.pair_unpair n).symm
        rw [heq, pco14Eval_prec_succ]
        change r ∈ Part.bind (pco14Eval O (pco14Prec f g) (Nat.pair n.unpair.1 k))
          (fun i : Nat => pco14Eval O g (Nat.pair n.unpair.1 (Nat.pair k i)))
        exact Part.mem_bind
          (g := fun i : Nat => pco14Eval O g (Nat.pair n.unpair.1 (Nat.pair k i)))
          (hp _ _ _ hx) (hp _ _ _ hy)
  case rfind f =>
    cases hv : previous f n with
    | none => simp [pco14Step, hv] at h
    | some v =>
      have hv' : v ∈ pco14Eval O f (Nat.pair n.unpair.1 n.unpair.2) := by
        simpa only [Nat.pair_unpair] using hp _ _ _ hv
      by_cases hv0 : v = 0
      · subst v
        have hr : n.unpair.2 = r := by simpa [pco14Step, hv] using h
        subst r
        simpa only [pco14Eval_rfind, Nat.unpair_pair] using
          pco14Rfind_zero O f n.unpair.1 n.unpair.2 hv'
      · have ht : previous (pco14Rfind f) (Nat.pair n.unpair.1 (n.unpair.2 + 1)) = some r := by
          simpa [pco14Step, hv, hv0] using h
        simpa only [pco14Eval_rfind, Nat.unpair_pair] using
          pco14Rfind_step O f n.unpair.1 n.unpair.2 v r hv' hv0 (hp _ _ _ ht)

/-- **Every actual bounded answer belongs to the independent partial semantics.** -/
theorem pco14Evaln_sound (O : Nat → Bool) {k e n r : Nat}
    (h : pco14Evaln O k e n = some r) : r ∈ pco14Eval O e n := by
  induction k generalizing e n r with
  | zero => cases h
  | succ k ih =>
    simp only [pco14Evaln] at h
    split_ifs at h with hb
    exact pco14Step_sound O (pco14Evaln O k) (fun _ _ _ h => ih h) e n r h

end Bridge
end TreeCalculus
