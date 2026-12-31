/-
# Reference counts for the finite textual fragment

`refSum` counts references over a finite list of roots. **`linear_iff_count`**
identifies the frozen root-and-position `LinearCovered` predicate with one
occurrence of each live output in any duplicate-free covering root list.
The count retains multiplicity, including repeated references within a term.

Not proved here. This module does not translate textual nets to port graphs
or assert preservation or a simulation; it supplies occurrence accounting.
-/
import TreeCalculus.IxPolarFragment

namespace TreeCalculus.Ix.Polar

/-- A finite sum with an explicit enumeration, used without finite-set imports. -/
def refSum {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  (xs.map f).sum

theorem refSum_cons {A : Type} (a : A) (xs : List A) (f : A → Nat) :
    refSum (a :: xs) f = f a + refSum xs f := by simp [refSum]

theorem refSum_zero {A : Type} (xs : List A) : refSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [refSum_cons, ih]

theorem refSum_congr {A : Type} {xs : List A} {f g : A → Nat}
    (h : ∀ x ∈ xs, f x = g x) : refSum xs f = refSum xs g := by
  unfold refSum
  rw [List.map_congr_left h]

theorem refSum_add {A : Type} (xs : List A) (f g : A → Nat) :
    refSum xs (fun x => f x + g x) = refSum xs f + refSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [refSum_cons, ih]; omega

theorem refSum_mul {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    refSum xs (fun x => f x * k) = refSum xs f * k := by
  induction xs with
  | nil => simp [refSum]
  | cons x xs ih => simp only [refSum_cons, ih, Nat.add_mul]

theorem refSum_single {A : Type} [DecidableEq A] {xs : List A}
    (hd : xs.Nodup) {a : A} (ha : a ∈ xs) (k : Nat) :
    refSum xs (fun x => if x = a then k else 0) = k := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [refSum_cons, ite_eq_left rfl]
      have hz : refSum xs (fun x => if x = a then k else 0) = 0 := by
        calc
          _ = refSum xs (fun _ => 0) := refSum_congr (fun y hy => by
            have hya : y ≠ a := fun e => hx (e ▸ hy)
            simp [hya])
          _ = 0 := refSum_zero _
      omega
    · have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
      simp only [refSum_cons, ite_eq_right hxa, Nat.zero_add]
      exact ih ht ha

theorem refSum_le {A : Type} {xs : List A} {a : A} (ha : a ∈ xs) (f : A → Nat) :
    f a ≤ refSum xs f := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [refSum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha; omega

theorem count_zero_iff_no_index {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (xs : List A) (q : A) :
    xs.count q = 0 ↔ ∀ k : Nat, xs[k]? ≠ some q := by
  rw [List.count_eq_zero]
  constructor
  · intro h k hk; exact h (List.mem_of_getElem? hk)
  · intro h hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
    exact h k hk

/-- A count of one means one index, with equality of indices as uniqueness. -/
theorem count_one_iff_unique_index {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (xs : List A) (q : A) :
    xs.count q = 1 ↔ ∃ k : Nat, xs[k]? = some q ∧ ∀ j : Nat, xs[j]? = some q → j = k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a = q
    · subst a
      simp only [List.count_cons_self]
      constructor
      · intro h
        have hz : xs.count q = 0 := by omega
        refine ⟨0, rfl, ?_⟩
        intro j hj
        cases j with
        | zero => rfl
        | succ j => exact False.elim ((count_zero_iff_no_index xs q).1 hz j hj)
      · rintro ⟨k, hk, hu⟩
        have ek : 0 = k := hu 0 rfl
        subst k
        have hz : xs.count q = 0 := (count_zero_iff_no_index xs q).2 (fun j hj => by
          have bad := hu (j + 1) hj
          omega)
        omega
    · rw [List.count_cons_of_ne ha, ih]
      constructor
      · rintro ⟨k, hk, hu⟩
        refine ⟨k + 1, hk, ?_⟩
        intro j hj
        cases j with
        | zero => exact False.elim (ha (Option.some.inj hj))
        | succ j => exact congrArg Nat.succ (hu j hj)
      · rintro ⟨k, hk, hu⟩
        cases k with
        | zero => exact False.elim (ha (Option.some.inj hk))
        | succ k =>
          refine ⟨k, hk, fun j hj => ?_⟩
          exact Nat.succ.inj (hu (j + 1) hj)

/-- Root lists need cover only nonempty reference lists; empty roots may occur. -/
def RootCover (N : INet.Net) (rs : List TextRoot) : Prop :=
  rs.Nodup ∧ ∀ r, rootReferences N r ≠ [] → r ∈ rs

/-- The multiplicity of a reference over an explicit finite root enumeration. -/
def referenceCount (N : INet.Net) (rs : List TextRoot) (q : INet.Name × Bool) : Nat :=
  refSum rs (fun r => (rootReferences N r).count q)

private theorem family_one {A B : Type} [DecidableEq A] [DecidableEq B] [BEq B] [LawfulBEq B]
    (f : A → List B) (rs : List A) (q : B) (hd : rs.Nodup)
    (hc : ∀ r (k : Nat), (f r)[k]? = some q → r ∈ rs) :
    refSum rs (fun r => (f r).count q) = 1 ↔
      ∃ s : A × Nat, (f s.1)[s.2]? = some q ∧
        ∀ t : A × Nat, (f t.1)[t.2]? = some q → t = s := by
  constructor
  · intro h
    have hm : ∃ r ∈ rs, 0 < (f r).count q := by
      by_cases hn : ∃ r ∈ rs, 0 < (f r).count q
      · exact hn
      have hz : refSum rs (fun r => (f r).count q) = 0 := by
        calc
          _ = refSum rs (fun _ => 0) := refSum_congr (fun r hr => by
            have : ¬ 0 < (f r).count q := fun hp => hn ⟨r, hr, hp⟩
            omega)
          _ = 0 := refSum_zero _
      omega
    obtain ⟨r, hr, hp⟩ := hm
    have hle := refSum_le hr (fun r => (f r).count q)
    have hone : (f r).count q = 1 := by omega
    obtain ⟨k, hk, hu⟩ := (count_one_iff_unique_index (f r) q).1 hone
    refine ⟨(r, k), hk, ?_⟩
    rintro ⟨s, j⟩ hs
    have hsr : s = r := by
      by_cases hne : s = r
      · exact hne
      have hspos : 0 < (f s).count q := List.count_pos_iff.mpr (List.mem_of_getElem? hs)
      have lower : refSum rs (fun x => if x = r then 1 else 0) +
          (f s).count q ≤ refSum rs (fun x => (f x).count q) := by
        have point : ∀ x ∈ rs, (if x = r then 1 else 0) +
            (if x = s then (f s).count q else 0) ≤ (f x).count q := by
          intro x _
          by_cases hxr : x = r <;> by_cases hxs : x = s <;> simp_all
        have sumle : ∀ (xs : List A),
            refSum xs (fun x => (if x = r then 1 else 0) +
              (if x = s then (f s).count q else 0)) ≤
              refSum xs (fun x => (f x).count q) := by
          intro xs
          induction xs with
          | nil => simp [refSum]
          | cons x xs ih =>
            by_cases hxr : x = r <;> by_cases hxs : x = s <;>
              simp_all [refSum_cons] <;> omega
        have hl := sumle rs
        rw [refSum_add, refSum_single hd (hc s j hs)] at hl
        exact hl
      rw [refSum_single hd hr] at lower
      omega
    subst s
    exact Prod.ext rfl (hu j hs)
  · rintro ⟨⟨r, k⟩, hk, hu⟩
    have hone : (f r).count q = 1 := (count_one_iff_unique_index (f r) q).2
      ⟨k, hk, fun j hj => congrArg Prod.snd (hu (r, j) hj)⟩
    calc
      _ = refSum rs (fun s => if s = r then 1 else 0) := refSum_congr (fun s _ => by
        by_cases hsr : s = r
        · simpa [hsr] using hone
        · have hz := (count_zero_iff_no_index (f s) q).2 (fun j hj =>
            hsr (congrArg Prod.fst (hu (s, j) hj)))
          simp [hsr, hz])
      _ = 1 := refSum_single hd (hc r k hk) 1

/-- Exact agreement with the frozen, occurrence-sensitive fragment invariant. -/
theorem linear_iff_count {N : INet.Net} {rs : List TextRoot} (hr : RootCover N rs) :
    LinearCovered N ↔ ∀ n b, (N.dup n).isSome → referenceCount N rs (n, b) = 1 := by
  have hc : ∀ (q : INet.Name × Bool) (r : TextRoot) (k : Nat),
      (rootReferences N r)[k]? = some q → r ∈ rs := by
    intro q r k hk
    exact hr.2 r (fun he => by simp [he] at hk)
  constructor
  · intro h n b hn
    exact (family_one (rootReferences N) rs (n, b) hr.1 (hc (n, b))).2 (h n b hn)
  · intro h n b hn
    exact (family_one (rootReferences N) rs (n, b) hr.1 (hc (n, b))).1 (h n b hn)

end TreeCalculus.Ix.Polar
