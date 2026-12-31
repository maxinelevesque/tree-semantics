import TreeCalculusMathlib.PRecSemantics

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

open List.Vector Part

/-- Exact realization of a partial function at a fixed arity. -/
def Realizes {n} (c : PRec) (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ v r, c.Ev v.toList r ↔ r ∈ f v

/-- For a total function, completeness and determinism suffice for exactness. -/
theorem realizes_total {n} {c : PRec} {f : List.Vector ℕ n → ℕ}
    (h : ∀ v, c.Ev v.toList (f v)) : Realizes c (fun v => Part.some (f v)) := by
  intro v r
  simp only [mem_some_iff]
  exact ⟨fun hr => PRec.Ev.det hr (h v), fun hr => hr ▸ h v⟩

/-- Compile Mathlib's vector primitive-recursion basis into core codes. -/
theorem prec_of_primrec_vector {n} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ c : PRec, ∀ v, c.Ev v.toList (f v) := by
  induction hf with
  | zero => exact ⟨.zero, fun v => .zero _⟩
  | succ =>
    refine ⟨.succ, fun v => ?_⟩
    rw [← cons_head_tail v]
    exact .succ _ _
  | get i =>
    refine ⟨.proj i.val, fun v => .proj ?_⟩
    simp
    rfl
  | @comp m n f g _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    classical
    let cs i := Classical.choose (ihg i)
    have hcs i := Classical.choose_spec (ihg i)
    refine ⟨.comp n c cs, fun v => ?_⟩
    apply PRec.Ev.comp (fun i => g i v) (fun i => hcs i v)
    have he : listOf n (fun i => g i v) = (ofFn fun i => g i v).toList := by
      exact (congrArg (listOf n) (funext (get_ofFn (fun i => g i v)))).symm.trans
        (listOf_get (ofFn fun i => g i v))
    rw [he]
    exact hc _
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨cf, hf⟩ := ihf
    obtain ⟨cg, hg⟩ := ihg
    refine ⟨.prec cf cg, fun v => ?_⟩
    rw [← cons_head_tail v]
    simp only [toList_cons, head_cons, tail_cons]
    generalize v.head = k
    induction k with
    | zero => exact .precZero (hf _)
    | succ k ih => exact .precSucc ih (hg (k ::ᵥ _ ::ᵥ v.tail))

/-- Compile the vector partial-recursion basis, with equality of graphs. -/
theorem prec_of_partrec_vector {n} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    ∃ c : PRec, Realizes c f := by
  induction hf with
  | prim hp =>
    obtain ⟨c, hc⟩ := prec_of_primrec_vector hp
    exact ⟨c, realizes_total hc⟩
  | @comp m n f g _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    classical
    let cs i := Classical.choose (ihg i)
    have hcs i := Classical.choose_spec (ihg i)
    refine ⟨.comp n c cs, fun v r => ?_⟩
    change (PRec.comp n c cs).Ev v.toList r ↔ r ∈ (mOfFn fun i => g i v).bind f
    rw [mem_bind_iff]
    simp only [mem_mOfFn]
    constructor
    · intro h
      cases h with
      | comp ys hgs hcf =>
        refine ⟨ofFn ys, ?_, ?_⟩
        · intro i; simpa only [get_ofFn] using (hcs i v _).mp (hgs i)
        · apply (hc _ _).mp
          have he : listOf n ys = (ofFn ys).toList := by
            exact (congrArg (listOf n) (funext (get_ofFn ys))).symm.trans (listOf_get (ofFn ys))
          exact he ▸ hcf
    · rintro ⟨w, hw, hfw⟩
      apply PRec.Ev.comp w.get (fun i => (hcs i v _).mpr (hw i))
      rw [listOf_get]
      exact (hc _ _).mpr hfw
  | @rfind n f _ ih =>
    obtain ⟨c, hc⟩ := ih
    have htotal (v) : c.Ev v.toList (f v) := (hc v _).mpr (Part.mem_some _)
    refine ⟨.mu c, fun v k => ?_⟩
    rw [Nat.mem_rfind]
    simp only [mem_some_iff]
    simp only [eq_comm (a := true), eq_comm (a := false), decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro h
      cases h with
      | mu vs h0 hlt =>
        constructor
        · have he : 0 = f (k ::ᵥ v) := by simpa using (hc (k ::ᵥ v) _).mp h0
          exact he.symm
        · intro j hj
          have he := PRec.Ev.det (hlt j hj) (htotal (j ::ᵥ v))
          omega
    · rintro ⟨h0, hlt⟩
      exact .mu (fun j => f (j ::ᵥ v) - 1)
        (by simpa only [toList_cons, h0] using htotal (k ::ᵥ v))
        (fun j hj => by
          have hp : 0 < f (j ::ᵥ v) := Nat.pos_of_ne_zero (hlt hj)
          simpa [Nat.sub_add_cancel hp] using htotal (j ::ᵥ v))

end TreeCalculus.Bridge
