/-
# Native exhausted-prefix stability for a fixed query

The checker, axiom source, empty context, and target are literal fixed inputs.
A rejection is retained only after checking at a grade at least the candidate's
stored size. `gspBefore` is derived from actual row exhaustion below; it is not
an authenticated field accepted from an external caller.

Not proved here: validation of arbitrary supplied caches, theory transport,
suspended checking, a runtime comparison, or physical allocation bounds.
-/
import TreeCalculus.GatSearch15ControllerSemantics

namespace TreeCalculus
namespace Gat

theorem gspAccept_rules (Ax s t : Tree) (k : Nat) :
    gpwAccept Ax k s t = true ↔ ∃ c, GpwChkR Ax .leaf t s c ∧ c ≤ k := by
  have he := gsc14Acc_eq Ax (gpwN k) s t
  rw [gpwVal_N] at he
  rw [← he, gpwAccB_iff, gpwVal_N]

/-- This uses the original checker's native empty-context grade=size theorem. -/
theorem gspAccept_iff (Ax s t : Tree) (k : Nat) :
    gpwAccept Ax k s t = true ↔
      gpwChk Ax .leaf t = some (s,t.size) ∧ t.size ≤ k := by
  rw [gspAccept_rules]
  constructor
  · rintro ⟨c,hr,hc⟩
    have hs := gpwR_size hr rfl
    exact ⟨by simpa only [hs] using gpwChk_of_R hr,by omega⟩
  · rintro ⟨hc,hk⟩
    exact ⟨t.size,gpwChk_iff.1 hc,hk⟩

theorem gspAccept_stable (Ax s t : Tree) (k m : Nat)
    (hk : t.size ≤ k) (hm : t.size ≤ m) :
    gpwAccept Ax k s t = gpwAccept Ax m s t := by
  apply Bool.eq_iff_iff.mpr
  rw [gspAccept_iff,gspAccept_iff]
  simp only [hk,hm,and_true]

theorem gspReject_stable (Ax s t : Tree) (k m : Nat)
    (hk : t.size ≤ k) (hm : t.size ≤ m)
    (hf : gpwAccept Ax k s t = false) : gpwAccept Ax m s t = false := by
  rw [← gspAccept_stable Ax s t k m hk hm]
  exact hf

/-- A concrete reason an arbitrary low-grade rejection is not reusable. -/
theorem gspLowGrade_counterexample :
    gpwAccept .leaf 4 r15SearchKTarget (gpwPK .leaf .leaf) = false ∧
    gpwAccept .leaf 5 r15SearchKTarget (gpwPK .leaf .leaf) = true := by
  have hc := gpwChk_of_R (GpwChkR.k (Ax := Tree.leaf) Tree.leaf Tree.leaf Tree.leaf)
  simp [gpwAccept,hc,r15SearchKTarget,Tree.size]

/-- All strictly earlier sizes have been checked sufficiently for this query. -/
def gspBefore (Ax s : Tree) (n : Nat) : Prop :=
  ∀ t, t.size < n → gpwChk Ax .leaf t ≠ some (s,t.size)

theorem gspBefore_zero (Ax s : Tree) : gspBefore Ax s 0 := by
  intro t ht
  omega

theorem gspBefore_reject (Ax s : Tree) (n k : Nat) (h : gspBefore Ax s n)
    (t : Tree) (ht : t.size < n) : gpwAccept Ax k s t = false := by
  cases hb : gpwAccept Ax k s t with
  | false => rfl
  | true => exact False.elim (h t ht ((gspAccept_iff Ax s t k).1 hb).1)

def gspWitness (Ax s : Tree) (n : Nat) : Option Tree :=
  r15SearchFirst (gpwAccept Ax n s) (gsc14Sized n)

theorem gspBefore_step (Ax s : Tree) (n : Nat) (h : gspBefore Ax s n)
    (hw : gspWitness Ax s n = none) : gspBefore Ax s (n+1) := by
  intro t ht hc
  by_cases ho : t.size < n
  · exact h t ho hc
  · have he : t.size = n := by omega
    have hf := (r15SearchFirst_none _ _).1 hw t ((gsc14Sized_mem n t).2 he)
    have ha := (gspAccept_iff Ax s t n).2 ⟨hc,by omega⟩
    rw [ha] at hf
    cases hf

theorem gspFirst_append (p : Tree → Bool) (xs ys : List Tree) :
    r15SearchFirst p (xs ++ ys) =
      match r15SearchFirst p xs with
      | none => r15SearchFirst p ys
      | some t => some t := by
  induction xs with
  | nil => rfl
  | cons t ts ih => cases hp : p t <;> simp [r15SearchFirst,hp,ih]

/-- Removing a genuinely exhausted prefix preserves the literal first witness. -/
theorem gspWitness_full (Ax s : Tree) (n : Nat) (h : gspBefore Ax s n) :
    gspWitness Ax s n = r15SearchControllerWitness Ax s n := by
  cases n with
  | zero => simp [gspWitness,r15SearchControllerWitness,r15SearchCandidates,
      r15SearchRows,gsc14Sized,r15SearchFirst]
  | succ n =>
    have hf : r15SearchFirst (gpwAccept Ax (n+1) s)
        (r15SearchCandidates (r15SearchRows n)) = none := by
      apply (r15SearchFirst_none _ _).2
      intro t ht
      exact gspBefore_reject Ax s (n+1) (n+1) h t
        (by have := (r15SearchCandidates_mem n t).1 ht; omega)
    simp only [r15SearchControllerWitness,r15SearchCandidates_rows_succ,gspFirst_append,hf]
    rfl

def gspSpec (Ax s : Tree) (n : Nat) : Nat → Nat × Option Tree
  | 0 => (n,gspWitness Ax s n)
  | d+1 => match gspWitness Ax s n with
    | none => gspSpec Ax s (n+1) d
    | some t => (n,some t)

theorem gspSpec_full (Ax s : Tree) (d n : Nat) (h : gspBefore Ax s n) :
    gspSpec Ax s n d = r15SearchControllerSpec Ax s n d := by
  induction d generalizing n with
  | zero => simp only [gspSpec,r15SearchControllerSpec,gspWitness_full Ax s n h]
  | succ d ih =>
    have he := gspWitness_full Ax s n h
    cases hw : gspWitness Ax s n with
    | none =>
      have hf : r15SearchControllerWitness Ax s n = none := he.symm.trans hw
      simp only [gspSpec,r15SearchControllerSpec,hw,hf]
      exact ih (n+1) (gspBefore_step Ax s n h hw)
    | some t =>
      have hf : r15SearchControllerWitness Ax s n = some t := he.symm.trans hw
      simp only [gspSpec,r15SearchControllerSpec,hw,hf]

theorem gspSpec_first (Ax s : Tree) (d n m : Nat) (t : Tree)
    (h : gspBefore Ax s n) :
    gspSpec Ax s n d = (m,some t) ↔
      n ≤ m ∧ m ≤ n+d ∧ r15SearchControllerWitness Ax s m = some t ∧
        ∀ j, n ≤ j → j < m → r15SearchControllerWitness Ax s j = none := by
  rw [gspSpec_full Ax s d n h]
  exact r15SearchController_first Ax s d n m t

theorem gspSpec_exhaustion (Ax s : Tree) (d n : Nat) (h : gspBefore Ax s n) :
    (gspSpec Ax s n d).2 = none ↔ ¬gpwPrv Ax (n+d) s := by
  rw [gspSpec_full Ax s d n h]
  exact r15SearchController_exhaustion Ax s d n

/-- Every returned checkpoint carries the exhausted earlier prefix actually reached. -/
theorem gspSpec_before (Ax s : Tree) (d n : Nat) (h : gspBefore Ax s n) :
    gspBefore Ax s (gspSpec Ax s n d).1 := by
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    cases hw : gspWitness Ax s n with
    | none =>
      simp only [gspSpec,hw]
      exact ih (n+1) (gspBefore_step Ax s n h hw)
    | some t => simpa only [gspSpec,hw] using h

theorem gspSpec_sound (Ax s : Tree) (d n m : Nat) (t : Tree)
    (h : gspSpec Ax s n d = (m,some t)) :
    t.size = m ∧ GpwChkR Ax .leaf t s m := by
  induction d generalizing n with
  | zero =>
    have hn : n=m := congrArg Prod.fst h
    have hw : gspWitness Ax s n = some t := congrArg Prod.snd h
    obtain ⟨pre,post,he,_,ha⟩ := (r15SearchFirst_some _ _ _).1 hw
    have ht : t ∈ gsc14Sized n := by rw [he]; simp
    have hs := (gsc14Sized_mem n t).1 ht
    have hc := ((gspAccept_iff Ax s t n).1 ha).1
    exact ⟨by omega,by simpa only [hs,hn] using gpwChk_iff.1 hc⟩
  | succ d ih =>
    cases hw : gspWitness Ax s n with
    | none => exact ih (n+1) (by simpa only [gspSpec,hw] using h)
    | some u =>
      have he : (n,some u)=(m,some t) := by simpa only [gspSpec,hw] using h
      have hz : gspSpec Ax s n 0=(m,some t) := by simpa only [gspSpec,hw] using he
      have hn : n=m := congrArg Prod.fst hz
      have ht : u=t := Option.some.inj (congrArg Prod.snd he)
      subst u
      obtain ⟨pre,post,hlist,_,ha⟩ := (r15SearchFirst_some _ _ _).1 hw
      have hm : t ∈ gsc14Sized n := by rw [hlist]; simp
      have hs := (gsc14Sized_mem n t).1 hm
      have hc := gpwChk_iff.1 ((gspAccept_iff Ax s t n).1 ha).1
      exact ⟨by omega,by simpa only [hs,hn] using hc⟩

end Gat
end TreeCalculus
