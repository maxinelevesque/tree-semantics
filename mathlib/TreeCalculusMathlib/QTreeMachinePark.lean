/-
# Finite parked permutations from the actual partial inverse

**qtm14DomainImage** explicitly identifies the domain and image of a partial
injection. **qtm14Complement_card**, **qtm14FiniteComplement** derive and
construct the required complement pairing from finiteness.
**qtm14ParkEquiv** packages the advancing parked next/previous functions
as a permutation; **qtm14ParkedFintype** gives its finite state space.

Not proved here. The generic finite construction must be instantiated with
the actual endpoint-guarded machine. Controlled quantum rotations and the
synchronized denotation theorem are separate obligations.
-/
import TreeCalculus.QTreeMachinePark
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace TreeCalculus
namespace Gat

def qtm14DomainToImage {X : Type} (f : qtcPartial X)
    (x : {x : X // f.forward x ≠ none}) : {y : X // f.backward y ≠ none} :=
  match h : f.forward x.val with
  | none => False.elim (x.property h)
  | some y => ⟨y, by simp [f.forward_back h]⟩

def qtm14ImageToDomain {X : Type} (f : qtcPartial X)
    (y : {y : X // f.backward y ≠ none}) : {x : X // f.forward x ≠ none} :=
  match h : f.backward y.val with
  | none => False.elim (y.property h)
  | some x => ⟨x, by simp [f.backward_forward h]⟩

theorem qtm14DomainToImage_val {X : Type} (f : qtcPartial X)
    (x : {x : X // f.forward x ≠ none}) {y : X} (h : f.forward x.val = some y) :
    (qtm14DomainToImage f x).val = y := by
  unfold qtm14DomainToImage
  split
  · rename_i hn; exact False.elim (x.property hn)
  · rename_i z hz; exact Option.some.inj (hz.symm.trans h)

theorem qtm14ImageToDomain_val {X : Type} (f : qtcPartial X)
    (y : {y : X // f.backward y ≠ none}) {x : X} (h : f.backward y.val = some x) :
    (qtm14ImageToDomain f y).val = x := by
  unfold qtm14ImageToDomain
  split
  · rename_i hn; exact False.elim (y.property hn)
  · rename_i z hz; exact Option.some.inj (hz.symm.trans h)

def qtm14DomainImage {X : Type} (f : qtcPartial X) :
    {x : X // f.forward x ≠ none} ≃ {y : X // f.backward y ≠ none} where
  toFun := qtm14DomainToImage f
  invFun := qtm14ImageToDomain f
  left_inv := by
    intro x
    cases hs : f.forward x.val with
    | none => exact False.elim (x.property hs)
    | some y =>
      apply Subtype.ext
      have hb : f.backward (qtm14DomainToImage f x).val = some x.val := by
        rw [qtm14DomainToImage_val f x hs]
        exact f.forward_back hs
      exact qtm14ImageToDomain_val f (qtm14DomainToImage f x) hb
  right_inv := by
    intro y
    cases hs : f.backward y.val with
    | none => exact False.elim (y.property hs)
    | some x =>
      apply Subtype.ext
      have hf : f.forward (qtm14ImageToDomain f y).val = some y.val := by
        rw [qtm14ImageToDomain_val f y hs]
        exact f.backward_forward hs
      exact qtm14DomainToImage_val f (qtm14ImageToDomain f y) hf

theorem qtm14Complement_card {X : Type} [Fintype X] (f : qtcPartial X) :
    Fintype.card (qtm14Terminal f) = Fintype.card (qtm14Initial f) := by
  classical
  have h := Fintype.card_congr (qtm14DomainImage f)
  have hc := Fintype.card_compl_eq_card_compl
    (fun x : X => f.forward x ≠ none) (fun y : X => f.backward y ≠ none) h
  simpa using hc

noncomputable def qtm14FiniteComplement {X : Type} [Fintype X]
    (f : qtcPartial X) : qtm14ComplementPair f := by
  classical
  let e : qtm14Terminal f ≃ qtm14Initial f := Fintype.equivOfCardEq (qtm14Complement_card f)
  exact { toInitial := e, toTerminal := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }

def qtm14ParkedSum {X : Type} (f : qtcPartial X) (M : Nat) :
    qtm14Parked f M ≃ X ⊕ (qtm14Terminal f × Fin M) where
  toFun := fun s => match s with
    | .run x => .inl x
    | .park x j => .inr (x, j)
  invFun := fun s => match s with
    | .inl x => .run x
    | .inr (x, j) => .park x j
  left_inv := by intro s; cases s <;> rfl
  right_inv := by intro s; cases s with | inl x => rfl | inr x => cases x; rfl

@[instance_reducible] noncomputable def qtm14ParkedFintype {X : Type} [Fintype X]
    (f : qtcPartial X) (M : Nat) : Fintype (qtm14Parked f M) := by
  classical
  exact Fintype.ofEquiv (X ⊕ (qtm14Terminal f × Fin M)) (qtm14ParkedSum f M).symm

noncomputable def qtm14ParkEquiv {X : Type} [Fintype X]
    (f : qtcPartial X) (M : Nat) (hM : 0 < M) : qtm14Parked f M ≃ qtm14Parked f M where
  toFun := qtm14ParkNext f (qtm14FiniteComplement f) M hM
  invFun := qtm14ParkPrev f (qtm14FiniteComplement f) M hM
  left_inv := qtm14Park_leftInverse f (qtm14FiniteComplement f) M hM
  right_inv := qtm14Park_rightInverse f (qtm14FiniteComplement f) M hM

end Gat
end TreeCalculus
