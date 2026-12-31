/-
# Classical partial routing and second-slot operator action

**`qto14Partial_comp`** composes actual partial basis bijections with an
explicit inverse. **`qto14Second`** lifts a finite-row/column tree operator
inside the second component of a fork. **`qto14Second_dagger`** commutes
with dagger. **`qto14RotPartial`** supplies the actual tree rearrangement
`(u,(v,w)) ↦ (w,(u,v))`, annihilating malformed input shapes.

Not proved here. Raw rot is not asserted unconditionally bi-definite;
its inner program can rotate the guarded input subspace away from a basis
subspace. Classical RtcRun agreement is a separate constructor theorem.
-/
import TreeCalculusMathlib.QTreeOperatorsAlgebra

namespace TreeCalculus
namespace Gat

open Tree

def qto14Partial_reverse {α β : Type} (f : qto14Partial α β) : qto14Partial β α where
  forward := f.backward
  backward := f.forward
  inverse := fun y x => (f.inverse x y).symm

def qto14Partial_comp {α β γ : Type} (g : qto14Partial β γ) (f : qto14Partial α β) :
    qto14Partial α γ where
  forward := fun x => (f.forward x).bind g.forward
  backward := fun y => (g.backward y).bind f.backward
  inverse := by
    intro x y
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨z, hf, hg⟩
      exact ⟨z, (g.inverse z y).mp hg, (f.inverse x z).mp hf⟩
    · rintro ⟨z, hg, hf⟩
      exact ⟨z, (f.inverse x z).mpr hf, (g.inverse z y).mpr hg⟩

def qto14Partial_equiv {α β : Type} (e : α ≃ β) : qto14Partial α β where
  forward := fun x => some (e x)
  backward := fun y => some (e.symm y)
  inverse := by
    intro x y
    simp only [Option.some.injEq]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [← h]; simp

def qto14StemPartial : qto14Partial Tree Tree where
  forward := fun x => some (.stem x)
  backward := fun y => match y with | .stem x => some x | _ => none
  inverse := by intro x y; cases y <;> simp [eq_comm]

def qto14PushPartial (u : Tree) : qto14Partial Tree Tree where
  forward := fun x => some (.fork u x)
  backward := fun y => match y with | .fork v x => if v = u then some x else none | _ => none
  inverse := by
    intro x y
    cases y with
    | leaf => simp
    | stem t => simp
    | fork v z =>
      by_cases hv : v = u
      · subst v; simp [eq_comm]
      · simp [hv, Ne.symm hv]

/-- A universal identity partial basis bijection. -/
def qto14IdentityPartial (α : Type) : qto14Partial α α := qto14Partial_equiv (Equiv.refl α)

noncomputable def qto14Identity (α : Type) : qto14Kernel α α :=
  qto14PartialKernel (qto14IdentityPartial α)

@[simp] theorem qto14Identity_action (α : Type) : qto14Action (qto14Identity α) = 1 := by
  apply Finsupp.lhom_ext
  intro x z
  simp [qto14Identity, qto14IdentityPartial, qto14Partial_equiv,
    qto14PartialKernel, qto14PartialColumn]

/-- Finite rows survive lifting under a fixed first fork component. -/
theorem qto14MapFork_entry (r : Tree) (v : qto14Vec Tree) (y : Tree) :
    (v.mapDomain (Tree.fork r)) y =
      match y with | .fork s z => if r = s then v z else 0 | _ => 0 := by
  classical
  cases y with
  | leaf =>
    exact Finsupp.mapDomain_notin_range v _ (by rintro ⟨x, hx⟩; cases hx)
  | stem t =>
    exact Finsupp.mapDomain_notin_range v _ (by rintro ⟨x, hx⟩; cases hx)
  | fork s z =>
    by_cases hrs : r = s
    · subst s
      simp only [if_pos rfl]
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
      | single w c => simp [Finsupp.single_apply, Tree.fork.injEq]
    · simp only [if_neg hrs]
      exact Finsupp.mapDomain_notin_range v _ (by rintro ⟨x, hx⟩; exact hrs (Tree.fork.inj hx).1)

noncomputable def qto14Second (K : qto14Op) : qto14Op where
  column := fun x => match x with | .fork r z => (K.column z).mapDomain (Tree.fork r) | _ => 0
  row := fun y => match y with | .fork r z => (K.row z).mapDomain (Tree.fork r) | _ => 0
  hermitian := by
    intro x y
    cases x with
    | leaf => cases y <;> simp [qto14MapFork_entry]
    | stem _ => cases y <;> simp [qto14MapFork_entry]
    | fork r z =>
      cases y with
      | leaf => simp [qto14MapFork_entry]
      | stem _ => simp [qto14MapFork_entry]
      | fork s w =>
        by_cases hrs : r = s <;>
          simp [qto14MapFork_entry, K.hermitian, hrs, eq_comm]

@[simp] theorem qto14Second_dagger (K : qto14Op) :
    qto14Dagger (qto14Second K) = qto14Second (qto14Dagger K) := by
  apply qto14Kernel_ext
  intro x
  cases x <;> rfl

/-- The fixed rest component is retained in every output amplitude. -/
theorem qto14Second_basis (K : qto14Op) (r x : Tree) :
    qto14Action (qto14Second K) (Finsupp.single (.fork r x) 1) =
      (K.column x).mapDomain (Tree.fork r) := by simp [qto14Second]

def qto14Triple (t : Tree × Tree × Tree) : Tree := .fork t.1 (.fork t.2.1 t.2.2)

def qto14Untriple : Tree → Option (Tree × Tree × Tree)
  | .fork u (.fork v w) => some (u, v, w)
  | _ => none

@[simp] theorem qto14Untriple_triple (t : Tree × Tree × Tree) :
    qto14Untriple (qto14Triple t) = some t := by rcases t with ⟨u, v, w⟩; rfl

theorem qto14Untriple_sound {x : Tree} {t : Tree × Tree × Tree}
    (h : qto14Untriple x = some t) : x = qto14Triple t := by
  cases x with
  | leaf => cases h
  | stem x => cases h
  | fork u z =>
    cases z with
    | leaf => cases h
    | stem z => cases h
    | fork v w => cases h; rfl

def qto14TriplePartial : qto14Partial (Tree × Tree × Tree) Tree where
  forward := fun t => some (qto14Triple t)
  backward := qto14Untriple
  inverse := by
    intro t x
    constructor
    · intro h; cases h; exact qto14Untriple_triple t
    · intro h; exact congrArg some (qto14Untriple_sound h).symm

def qto14Cycle : (Tree × Tree × Tree) ≃ (Tree × Tree × Tree) where
  toFun := fun ⟨u, v, w⟩ => (w, u, v)
  invFun := fun ⟨w, u, v⟩ => (u, v, w)
  left_inv := by rintro ⟨u, v, w⟩; rfl
  right_inv := by rintro ⟨u, v, w⟩; rfl

/-- Actual shape-checked reversible reassociation before the inner rot program. -/
def qto14RotPartial : qto14Partial Tree Tree :=
  qto14Partial_comp qto14TriplePartial
    (qto14Partial_comp (qto14Partial_equiv qto14Cycle) (qto14Partial_reverse qto14TriplePartial))

@[simp] theorem qto14RotPartial_forward (u v w : Tree) :
    qto14RotPartial.forward (.fork u (.fork v w)) = some (.fork w (.fork u v)) := rfl

@[simp] theorem qto14RotPartial_backward (u v w : Tree) :
    qto14RotPartial.backward (.fork w (.fork u v)) = some (.fork u (.fork v w)) := rfl

end Gat
end TreeCalculus
