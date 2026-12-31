/-
Return both stages of the controller. The network is evaluated once.
A pair of leaves denotes initial refusal. A checked record followed by
a leaf denotes update denial. A checked update still carries its separate
table answer, which can itself be a leaf for several reasons.
-/
import TreeCalculus.GatAffinePushControllerCheck

namespace TreeCalculus.Gat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def r15APReport :=
  gfbComp (r15APCTZip r15APCTRight (gfbComp r15APCTBack r15APCTRoute)) r15APCTFront

private theorem splitCompose {f g I O : Tree} {j : Nat} (h : Tree.EvalC (gfbComp g f) I O j) :
    ∃ Y c d, Tree.EvalC f I Y c ∧ Tree.EvalC g Y O d ∧ j = c + d + 2 := by
  unfold gfbComp at h
  cases h with
  | s hx hy hap =>
    cases hx
    exact ⟨_, _, _, hy, hap, by omega⟩

/-- The new result exposes the original checked network and the exact
original answer. It adds eleven EvalC rules for projection and pairing. -/
theorem r15APReport_every (I : Tree) (F k : Nat) (t : Tree) :
    let input := Tree.fork (r15APCTCmd F k t) I
    ∃ old z c j,
      Tree.EvalC r15APIVGuardSolveCheck I old c ∧
      Tree.EvalC r15APController input z j ∧
      Tree.EvalC r15APReport input (.fork old z) (j + 11) ∧
      j ≤ r15APCTBound I.size k t ∧ r15APCTTrace I F k t old z ∧
      (old = .leaf → z = .leaf) ∧
      (∀ Y u, Tree.EvalC r15APReport input Y u → Y = .fork old z ∧ u = j + 11) := by
  intro input
  obtain ⟨z, j, hc, bound, _, old, c, h, tr⟩ := r15APCT_every I F k t
  obtain ⟨_, _, _, f, back, hj⟩ := splitCompose hc
  obtain ⟨_, _, _, front, route, hf⟩ := splitCompose f
  obtain ⟨rfl, _⟩ := front.det (r15APCTFront_run (r15APCTCmd F k t) h)
  have report : Tree.EvalC r15APReport input (.fork old z) (j + 11) :=
    (r15NetCompose_cost front (r15APCTZip_run (r15APCTRight_run _ _)
      (r15NetCompose_cost route back))).cast (by omega)
  refine ⟨_, _, _, _, h, hc, report, bound, tr, ?_, fun _ _ h' => h'.det report⟩
  intro ho
  rw [ho] at h
  obtain ⟨_, hr, _⟩ := r15APCT_initial_refusal (r15APCTCmd F k t) h
  exact (hc.det hr).1

end TreeCalculus.Gat
