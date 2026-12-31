/-
# Checked finite-run congruence for own computed boxes

`gbe14OwnBcC` checks one finite run and emits either direction between a
literal own-search evaluation and its computed-sentence wrapper.
**`gbe14OwnBc_sound`** proves the emitted implication under unchanged old
truth, using the run and determinism. It assumes no checker soundness or
own-box adequacy.

Not proved here. This module is the rule kernel; its installation in the
own checker and first-order execution proof are separate obligations.
-/
import TreeCalculus.GatBoundConExecComputed

namespace TreeCalculus
namespace Gat

/-- Direction `leaf` introduces the computed wrapper; `stem leaf` eliminates it. -/
def gbe14OwnBcC (S t : Tree) : Tree → Option (Tree × Nat)
  | .fork dir (.fork kN (.fork n (.fork f x))) =>
    match Tree.ap (gpwFuel n) f x with
    | some φ =>
      match dir with
      | .leaf => some (gpwImp (gpwEv S (.fork kN φ) Tree.tt)
          (gbe14OwnComputedQ S kN f x),t.size)
      | .stem .leaf => some (gpwImp (gbe14OwnComputedQ S kN f x)
          (gpwEv S (.fork kN φ) Tree.tt),t.size)
      | _ => none
    | none => none
  | _ => none

theorem gbe14OwnBc_cost {S t pl φ : Tree} {c : Nat}
    (h : gbe14OwnBcC S t pl = some (φ,c)) : c = t.size := by
  unfold gbe14OwnBcC at h
  split at h <;> first
  | contradiction
  | (split at h <;> first
     | contradiction
     | (split at h <;> simp_all))

/-- A checked run identifies the computed own box with the quoted one. -/
theorem gbe14OwnBc_equiv (S kN f x φ : Tree) (hfx : Tree.Eval f x φ) :
    gpwTrue gpbAx (gbe14OwnComputedQ S kN f x) ↔
      gpwTrue gpbAx (gpwEv S (.fork kN φ) Tree.tt) := by
  change (∃ n, Tree.ap n (gbe14OwnComputedT S kN) (.fork f x) = some Tree.tt) ↔
    (∃ n, Tree.ap n S (.fork kN φ) = some Tree.tt)
  rw [← Tree.eval_iff_ap,← Tree.eval_iff_ap,gbe14OwnComputed_eval]
  constructor
  · rintro ⟨ψ,hψ,hS⟩
    have he := Tree.Eval.det hψ hfx
    subst he
    exact hS
  · intro hS
    exact ⟨φ,hfx,hS⟩

/-- **Every checked finite-run congruence output is true**, independently of own soundness. -/
theorem gbe14OwnBc_sound (S t pl φ : Tree)
    (h : gbe14OwnBcC S t pl = some (φ,t.size)) : gpwTrue gpbAx φ := by
  unfold gbe14OwnBcC at h
  split at h
  · rename_i dir kN n f x
    split at h
    · rename_i ψ he
      have hfx := Tree.ap_sound _ _ _ _ he
      split at h
      · cases h
        exact (gbe14OwnBc_equiv S kN f x ψ hfx).2
      · cases h
        exact (gbe14OwnBc_equiv S kN f x ψ hfx).1
      · contradiction
    · contradiction
  · contradiction

end Gat
end TreeCalculus
