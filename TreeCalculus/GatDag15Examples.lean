/-
# Positive and adversarial arbitrary-reference examples

The diamond stores its checked seed once. Both middle nodes cite slot zero;
the branch then cites slots one and two. Another example has one runtime branch
program returning two distinct accepted actions under a nonconstant goal.

Not proved here. These are source proofs, pending a parent-granted remote build
slot. No assertion is made about running the Lean checker inside the installed
tree program. The generated branch runs after static certificate validation.
-/
import TreeCalculus.GatDag15Tiling

namespace TreeCalculus
namespace Gat

/-- Accept leaf/stem actions, reject fork actions. -/
def r15DagGoal : Tree :=
  .fork (.fork Tree.tt (.fork .leaf Tree.tt)) (.fork .leaf (.fork .leaf Tree.ff))

theorem r15DagGoal_leaf : Tree.EvalC r15DagGoal .leaf Tree.tt 1 :=
  Tree.EvalC.tleaf _ _ _

theorem r15DagGoal_stem (a : Tree) : Tree.EvalC r15DagGoal (.stem a) Tree.tt 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k _ _)

theorem r15DagGoal_fork (a b : Tree) : Tree.EvalC r15DagGoal (.fork a b) Tree.ff 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k _ _) (Tree.EvalC.k _ _)

theorem r15DagGoal_rejects (a b : Tree) : ¬ Tree.Eval r15DagGoal (.fork a b) Tree.tt := by
  intro h
  have he := Tree.Eval.det h (r15DagGoal_fork a b).eval
  cases he

theorem r15DagGoal_nonconstant :
    Tree.Eval r15DagGoal .leaf Tree.tt ∧
    Tree.Eval r15DagGoal (.stem .leaf) Tree.tt ∧
    ¬ Tree.Eval r15DagGoal (.fork .leaf .leaf) Tree.tt :=
  ⟨r15DagGoal_leaf.eval, (r15DagGoal_stem _).eval, r15DagGoal_rejects _ _⟩

/-- Literal finite old-system run certificate, including its evaluation fuel. -/
def r15DagSeedProof (G B x : Tree) (fuel : Nat) : Tree :=
  gpwPRun (Tree.num fuel) (gfbComp G B) x

theorem r15DagSeedProof_checked (P : GtiSch) {G B x r : Tree} {m n : Nat}
    (hb : Tree.EvalC B x r m) (hg : Tree.EvalC G r Tree.tt n) :
    gtlSeedCheck P G B x (r15DagSeedProof G B x (m + n + 2)) = true := by
  have he : Tree.EvalC (gfbComp G B) x Tree.tt (m + n + 2) :=
    (Tree.EvalC.s (Tree.EvalC.k G x) hb hg).cast (by omega)
  have ha : Tree.ap (gpwFuel (Tree.num (m + n + 2)))
      (gfbComp G B) x = some Tree.tt := by
    rw [gpwFuel_num]
    exact he.ap
  have hc := GpwChkR.run (Ax := P.Ax) (ctx := Tree.leaf) ha
  have hh := gpwChk_of_R hc
  simp [gtlSeedCheck, r15DagSeedProof, hh, gtiSafe]

def r15DagLeafProof : Tree :=
  r15DagSeedProof r15DagGoal (.fork .leaf .leaf) .leaf 4

def r15DagStemProof : Tree :=
  r15DagSeedProof r15DagGoal (.fork .leaf (.stem .leaf)) .leaf 5

theorem r15DagLeafProof_checked (P : GtiSch) :
    gtlSeedCheck P r15DagGoal (.fork .leaf .leaf) .leaf r15DagLeafProof = true :=
  r15DagSeedProof_checked P (Tree.EvalC.k .leaf .leaf) r15DagGoal_leaf

theorem r15DagStemProof_checked (P : GtiSch) :
    gtlSeedCheck P r15DagGoal (.fork .leaf (.stem .leaf)) .leaf r15DagStemProof = true :=
  r15DagSeedProof_checked P (Tree.EvalC.k (.stem .leaf) .leaf) (r15DagGoal_stem _)

def r15DagDiamond (B x p : Tree) (b : Bool) : List r15DagCallNode :=
  [.seed B x p, .forward 0, .forward 0, .branch 1 2 b]

def r15DagDiamondEndpoint (B x : Tree) (b : Bool) : r15DagCall :=
  r15DagBranchCall (gtlNext (B, x)) (gtlNext (B, x)) b

/-- Both uses of slot zero concern one genuinely checked stored predecessor. -/
theorem r15DagDiamond_checked {P : GtiSch} {G B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (b : Bool) :
    r15DagCallCheck P G (r15DagDiamond B x p b) 3 (r15DagDiamondEndpoint B x b) = true := by
  simp [r15DagCallCheck, r15DagCallRun, r15DagCallStep, r15DagDiamond,
    r15DagDiamondEndpoint, r15DagLookup, hp]

theorem r15DagDiamond_serialized {P : GtiSch} {G B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (b : Bool) :
    r15DagCallTreeCheck P (r15DagCallCertificate G (r15DagDiamond B x p b) 3
      (r15DagDiamondEndpoint B x b)) = true := by
  rw [r15DagCallTreeCheck_code]
  exact r15DagDiamond_checked hp b

/-- Four stored nodes; one seed proof and two unary reference encodings per branch. -/
theorem r15DagDiamond_size (B x p : Tree) (b : Bool) :
    (r15DagCallCodeList (r15DagDiamond B x p b)).size =
      B.size + x.size + p.size + (gtBool b).size + 28 := by
  simp only [r15DagDiamond, r15DagCallCodeList, r15DagCallNodeCode,
    r15DagIndex, Tree.size]
  omega

theorem r15DagDiamond_adopted {P : GtiSch} {G d B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (b : Bool) :
    r15DagDeploy P G d (r15DagDiamond B x p b) 3 (r15DagDiamondEndpoint B x b) =
      r15DagBranch (gtlNext (B, x)) (gtlNext (B, x)) := by
  unfold r15DagDeploy
  exact ite_eq_left (r15DagDiamond_checked hp b)

theorem r15DagDiamond_runs {B x r : Tree} {n : Nat} (hb : Tree.EvalC B x r n) :
    Tree.EvalC (r15DagDiamondEndpoint B x true).1 (r15DagDiamondEndpoint B x true).2 r
      (n + 24) ∧
    Tree.EvalC (r15DagDiamondEndpoint B x false).1 (r15DagDiamondEndpoint B x false).2 r
      (n + 23) := by
  exact ⟨(r15DagBranch_tt (right := gtlNext (B, x)) (r15DagCall_runC hb)).cast (by omega),
    (r15DagBranch_ff (left := gtlNext (B, x)) (r15DagCall_runC hb)).cast (by omega)⟩

/-- Concrete inhabited diamond and safe installed nonconstant-goal program. -/
theorem r15DagDiamond_positive (P : GtiSch) (b : Bool) :
    r15DagCallCheck P r15DagGoal
      (r15DagDiamond (.fork .leaf .leaf) .leaf r15DagLeafProof b) 3
      (r15DagDiamondEndpoint (.fork .leaf .leaf) .leaf b) = true ∧
    r15DagCallSafe r15DagGoal (r15DagDiamondEndpoint (.fork .leaf .leaf) .leaf b) := by
  have hp := r15DagDiamond_checked (r15DagLeafProof_checked P) b
  exact ⟨hp, r15DagCall_check_sound hp⟩

def r15DagTwoActions : List r15DagCallNode :=
  [.seed (.fork .leaf .leaf) .leaf r15DagLeafProof,
   .seed (.fork .leaf (.stem .leaf)) .leaf r15DagStemProof]

def r15DagTwoActionProgram : Tree :=
  r15DagBranch ((.fork .leaf .leaf), .leaf) ((.fork .leaf (.stem .leaf)), .leaf)

/-- One runtime tree makes two different safe choices, depending on its input. -/
theorem r15DagTwoActions_run :
    Tree.EvalC r15DagTwoActionProgram Tree.tt .leaf 15 ∧
    Tree.EvalC r15DagTwoActionProgram Tree.ff (.stem .leaf) 14 :=
  ⟨r15DagBranch_tt (Tree.EvalC.k .leaf .leaf),
   r15DagBranch_ff (Tree.EvalC.k (.stem .leaf) .leaf)⟩

theorem r15DagTwoActions_checked (P : GtiSch) (b : Bool) :
    r15DagCallCheck P r15DagGoal (r15DagTwoActions ++ [.branch 0 1 b]) 2
      (r15DagTwoActionProgram, gtBool b) = true := by
  simp [r15DagCallCheck, r15DagCallRun, r15DagCallStep, r15DagTwoActions,
    r15DagTwoActionProgram, r15DagBranchCall, r15DagLookup,
    r15DagLeafProof_checked P, r15DagStemProof_checked P]

/-- Actual adoption of the same branching program, at either exact certified input. -/
theorem r15DagTwoActions_adopted (P : GtiSch) (b : Bool) :
    r15DagDeploy P r15DagGoal .leaf (r15DagTwoActions ++ [.branch 0 1 b]) 2
      (r15DagTwoActionProgram, gtBool b) = r15DagTwoActionProgram := by
  simp [r15DagDeploy, r15DagTwoActions_checked P b]

theorem r15Dag_bad_forward (P : GtiSch) (G : Tree) :
    r15DagCallStep P G [] (.forward 0) = none := rfl

theorem r15Dag_bad_index (P : GtiSch) (G : Tree) (q : r15DagCall) :
    r15DagCallStep P G [q] (.branch 0 7 true) = none := rfl

theorem r15Dag_bad_encoding :
    r15DagReadIndex (.fork .leaf .leaf) = none ∧
    r15DagReadBool (.stem (.stem .leaf)) = none := ⟨rfl, rfl⟩

theorem r15Dag_bad_endpoint (P : GtiSch) :
    r15DagCallCheck P r15DagGoal (r15DagTwoActions ++ [.branch 0 1 true]) 2
      (r15DagTwoActionProgram, Tree.ff) = false := by
  apply r15DagCall_reject_substitution (r15DagTwoActions_checked P true)
  intro h
  have he := congrArg Prod.snd h
  cases he

/-- A rejected guard cannot be bypassed by a purported old seed certificate. -/
theorem r15Dag_unsafe_seed_rejected (P : GtiSch) (a b p : Tree) :
    gtlSeedCheck P r15DagGoal (.fork .leaf (.fork a b)) .leaf p = false := by
  cases he : gtlSeedCheck P r15DagGoal (.fork .leaf (.fork a b)) .leaf p with
  | false => rfl
  | true =>
    obtain ⟨r, hr, hg⟩ := (gtiSafe_true (P := P)).1 (gtlSeed_sound he)
    have er := Tree.Eval.det hr (Tree.Eval.k (.fork a b) .leaf)
    subst r
    exact False.elim (r15DagGoal_rejects a b hg)

/-- A logical diamond also checks actual MP twice against one predecessor. -/
theorem r15DagLogicalDiamond {Ax A : Tree} {p q : grc14Dag}
    (hp : grc14DagR Ax p A) (hq : grc14DagR Ax q (gpwImp A (gpwImp A A))) :
    r15DagCheck Ax [.base (grc14DagCode p), .base (grc14DagCode q), .mp 1 0, .mp 2 0]
      3 A = true := by
  simp [r15DagCheck, r15DagRun, r15DagStep, r15DagLookup,
    grc14DagTreeCheck_complete hp, grc14DagTreeCheck_complete hq, grc14ImpView, gpwImp]

/-- No abstract consistency premise is needed to inhabit the logical diamond. -/
theorem r15DagLogicalDiamond_inhabited :
    ∃ ns, r15DagCheck gpwAx0 ns 3 (gpwEv (.fork .leaf .leaf) .leaf .leaf) = true := by
  let A := gpwEv (.fork .leaf .leaf) .leaf .leaf
  have he : Tree.ap (gpwFuel (Tree.num 1)) (.fork .leaf .leaf) .leaf = some .leaf := by
    rw [gpwFuel_num]
    exact (Tree.EvalC.k .leaf .leaf).ap
  have hp := GpwChkR.run (Ax := gpwAx0) (ctx := Tree.leaf) he
  obtain ⟨q, c, hq, _⟩ := gpwPrv_K gpwAx0 A A
  exact ⟨_, r15DagLogicalDiamond (grc14DagR.old hp) (grc14DagR.old hq)⟩

end Gat
end TreeCalculus
