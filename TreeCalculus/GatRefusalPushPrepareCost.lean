/-
# Paid native preparation of the complete frozen assembler input

These are costs of actual FO derivations, including
all numeral normalization, binary multiplication, size computations, literal
diagonal/suffix construction, delta arithmetic, and packet serialization.
Input is the four-field seed; no prepared f, b, lam, j, or output is assumed.

Not proved here: physical copying/heap allocation, host input/output bytes,
size-only polynomial costs, original-S1 licensing, or runtime <= proof grade.
-/
import TreeCalculus.GatRefusalPushPrepareProgram

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem grpPreparationOld_cost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe grpPreparationProgram env e r k :=
  grpPreparationBase_cost (r15RefRecursiveOld_cost h)

theorem grpPreparationCanon_cost (t : Tree) :
    Tree.gcRunLe grpPreparationProgram [t] r15RefCanonF (r15RefCanon t) (r15RefCanonCost t) :=
  grpPreparationBase_cost (r15RefCanon_cost t)

def grpBitBoundCost : Tree → Nat
  | .leaf => 1000
  | .stem u => grpBitBoundCost u+100*(Tree.gcSz (grpBitBound u)+1)+
      100*(Tree.gcSz (gpwInc (grpBitBound u))+1)+1000
  | .fork _ u => grpBitBoundCost u+100*(Tree.gcSz (grpBitBound u)+1)+
      100*(Tree.gcSz (gpwInc (grpBitBound u))+1)+1000

theorem grpBitBound_cost : ∀ t,
    Tree.gcRunLe grpPreparationProgram [t] grpBitBoundF (grpBitBound t) (grpBitBoundCost t)
  | .leaf => by unfold grpBitBoundF grpBitBound grpBitBoundCost; r15Ref_run
  | .stem u => by
    have ih := grpBitBound_cost u
    have i1 := grpPreparationOld_cost (gsuInc_cost (grpBitBound u))
    have i2 := grpPreparationOld_cost (gsuInc_cost (gpwInc (grpBitBound u)))
    simp only [grpBitBound, grpBitBoundCost]
    unfold grpBitBoundF
    r15Ref_run
  | .fork a u => by
    have ih := grpBitBound_cost u
    have i1 := grpPreparationOld_cost (gsuInc_cost (grpBitBound u))
    have i2 := grpPreparationOld_cost (gsuInc_cost (gpwInc (grpBitBound u)))
    simp only [grpBitBound, grpBitBoundCost]
    unfold grpBitBoundF
    r15Ref_run

def grpBinaryMulCost (x : Tree) : Tree → Nat
  | .leaf => 1000
  | .stem n => grpBinaryMulCost x n+gsuAddCost x (.fork .leaf (grpBinaryMul x n))+1000
  | .fork _ n => grpBinaryMulCost x n+1000

theorem grpBinaryMul_cost (x : Tree) : ∀ n,
    Tree.gcRunLe grpPreparationProgram [.fork x n] grpBinaryMulF
      (grpBinaryMul x n) (grpBinaryMulCost x n)
  | .leaf => by unfold grpBinaryMulF grpBinaryMul grpBinaryMulCost; r15Ref_run
  | .stem n => by
    have ih := grpBinaryMul_cost x n
    have ia := grpPreparationOld_cost (gsuAdd_cost x (.fork .leaf (grpBinaryMul x n)))
    simp only [grpBinaryMul, grpBinaryMulCost]
    unfold grpBinaryMulF
    r15Ref_run
  | .fork a n => by
    have ih := grpBinaryMul_cost x n
    simp only [grpBinaryMul, grpBinaryMulCost]
    unfold grpBinaryMulF
    r15Ref_run

/-- Every arithmetic call is charged on the exact intermediate numeral it reads. -/
def grpGradeNumeralCost (mN kN psi : Tree) : Nat :=
  let mC := r15RefCanon mN
  let kC := r15RefCanon kN
  let sN := gpwSizeB psi
  let bN := grpBitBound kC
  let s700 := grpBinaryMul sN (gpwN 700)
  let b800 := grpBinaryMul bN (gpwN 800)
  let u := gpwAdd mC s700
  let v := gpwAdd u b800
  r15RefCanonCost mN+r15RefCanonCost kN+gsuSizeBCost psi+grpBitBoundCost kC+
    grpBinaryMulCost sN (gpwN 700)+grpBinaryMulCost bN (gpwN 800)+
    gsuAddCost mC s700+gsuAddCost u b800+gsuAddCost v (gpwN 20000)+
    r15RefCanonCost (grpGradeRaw mN kN psi)+10000

theorem grpGradeNumeral_cost (mN kN psi : Tree) :
    Tree.gcRunLe grpPreparationProgram [.fork mN (.fork kN psi)] grpGradeNumeralF
      (grpGradeNumeral mN kN psi) (grpGradeNumeralCost mN kN psi) := by
  have im := grpPreparationCanon_cost mN
  have ik := grpPreparationCanon_cost kN
  have isz := grpPreparationOld_cost (gsuSizeB_cost psi)
  have ib := grpBitBound_cost (r15RefCanon kN)
  have i700 := grpBinaryMul_cost (gpwSizeB psi) (gpwN 700)
  have i800 := grpBinaryMul_cost (grpBitBound (r15RefCanon kN)) (gpwN 800)
  have i1 := grpPreparationOld_cost
    (gsuAdd_cost (r15RefCanon mN) (grpBinaryMul (gpwSizeB psi) (gpwN 700)))
  have i2 := grpPreparationOld_cost
    (gsuAdd_cost (gpwAdd (r15RefCanon mN) (grpBinaryMul (gpwSizeB psi) (gpwN 700)))
      (grpBinaryMul (grpBitBound (r15RefCanon kN)) (gpwN 800)))
  have i3 := grpPreparationOld_cost
    (gsuAdd_cost (gpwAdd
      (gpwAdd (r15RefCanon mN) (grpBinaryMul (gpwSizeB psi) (gpwN 700)))
      (grpBinaryMul (grpBitBound (r15RefCanon kN)) (gpwN 800))) (gpwN 20000))
  have ic := grpPreparationCanon_cost (grpGradeRaw mN kN psi)
  dsimp only [grpGradeNumeralCost]
  unfold grpGradeNumeralF grpGradeNumeral grpGradeRaw at *
  r15Ref_run

/-- All literal closure nodes are constructed by this body, not supplied. -/
theorem grpDiagonalTree_cost (aN psi : Tree) :
    Tree.gcRunLe grpPreparationProgram [.fork aN psi] grpDiagonalTreeF
      (grpDiagonalTree aN psi) 1000 := by
  unfold grpDiagonalTreeF grpDiagonalTree grpClosureFork
  r15Ref_run

/-- Suffix proof serialization is explicit. Variable reads return input trees
in the declared model; this is not a bound on physical copying or allocation. -/
theorem grpOldSuffix_cost (X Y Z p : Tree) :
    Tree.gcRunLe grpPreparationProgram [.fork X (.fork Y (.fork Z p))] grpOldSuffixF
      (grpOldSuffix X Y Z p) 10000 := by
  unfold grpOldSuffixF grpOldSuffix grpOldSyl gpwPMP gpwPK gpwPS gpwImp
  r15Ref_run

def grpPrepareFinishCost (aN f : Tree) : Nat :=
  let u := gpwAdd aN (gpwSizeB f)
  let v := gpwAdd u (gpwSizeB aN)
  gsuSizeBCost f+gsuSizeBCost aN+gsuAddCost aN (gpwSizeB f)+
    gsuAddCost u (gpwSizeB aN)+gsuAddCost v gpwSeven+
    r15RefCanonCost (grpJRaw aN f)+10000

theorem grpPrepareFinish_cost (aN kN lam psi h f b : Tree) :
    Tree.gcRunLe grpPreparationProgram
      [.fork aN (.fork kN (.fork lam (.fork psi (.fork h (.fork f b)))))]
      grpPrepareFinishF (grpPrepareFinish aN kN lam psi h f b) (grpPrepareFinishCost aN f) := by
  have izf := grpPreparationOld_cost (gsuSizeB_cost f)
  have iza := grpPreparationOld_cost (gsuSizeB_cost aN)
  have i1 := grpPreparationOld_cost (gsuAdd_cost aN (gpwSizeB f))
  have i2 := grpPreparationOld_cost (gsuAdd_cost (gpwAdd aN (gpwSizeB f)) (gpwSizeB aN))
  have i3 := grpPreparationOld_cost
    (gsuAdd_cost (gpwAdd (gpwAdd aN (gpwSizeB f)) (gpwSizeB aN)) gpwSeven)
  have ic := grpPreparationCanon_cost (grpJRaw aN f)
  dsimp only [grpPrepareFinishCost]
  unfold grpPrepareFinishF grpPrepareFinish grpProduceInput grpJNumeral grpJRaw gpwSeven at *
  r15Ref_run

def grpPrepareWitnessesCost (aN psi D : Tree) : Nat :=
  10000+10000+grpPrepareFinishCost aN (grpForwardFrom aN psi D)+10000

theorem grpPrepareWitnesses_cost (aN kN psi h D : Tree) :
    Tree.gcRunLe grpPreparationProgram [.fork aN (.fork kN (.fork psi (.fork h D)))]
      grpPrepareWitnessesF (grpPrepareWitnesses aN kN psi h D) (grpPrepareWitnessesCost aN psi D) := by
  have iF := grpOldSuffix_cost (gpwQ aN (grpDiagonalLam aN psi D)) (gpwBox aN D D) psi
    (gpwPBc aN (Tree.num 1) (.fork .leaf (grpDiagonalLam aN psi D)) .leaf (Tree.num 37) D D)
  have iB := grpOldSuffix_cost (gpwBox aN D D) (gpwQ aN (grpDiagonalLam aN psi D)) psi
    (gpwPBc aN (Tree.num 37) D D (Tree.num 1) (.fork .leaf (grpDiagonalLam aN psi D)) .leaf)
  have ifin := grpPrepareFinish_cost aN kN (grpDiagonalLam aN psi D) psi h
    (grpForwardFrom aN psi D) (grpBackwardFrom aN psi D)
  unfold grpPrepareWitnessesF grpPrepareWitnesses grpPrepareWitnessesCost
    grpForwardFrom grpBackwardFrom grpDiagonalLam gpwPBc gpwQ gpwBox gpwImp Tree.num at *
  r15Ref_run

def grpPrepareDiagonalCost (aN psi : Tree) : Nat :=
  1000+grpPrepareWitnessesCost aN psi (grpDiagonalTree aN psi)+10000

theorem grpPrepareDiagonal_cost (aN kN psi h : Tree) :
    Tree.gcRunLe grpPreparationProgram [.fork aN (.fork kN (.fork psi h))]
      grpPrepareDiagonalF (grpPrepareDiagonal aN kN psi h) (grpPrepareDiagonalCost aN psi) := by
  have id := grpDiagonalTree_cost aN psi
  have iw := grpPrepareWitnesses_cost aN kN psi h (grpDiagonalTree aN psi)
  unfold grpPrepareDiagonalF grpPrepareDiagonal grpPrepareDiagonalCost
  r15Ref_run

def grpPreparationWork (mN kN psi : Tree) : Nat :=
  grpGradeNumeralCost mN kN psi+r15RefCanonCost kN+
    grpPrepareDiagonalCost (grpGradeNumeral mN kN psi) psi+10000

def grpPreparationCost : Tree → Nat
  | .fork mN (.fork kN (.fork psi _)) => grpPreparationWork mN kN psi
  | _ => 1000

theorem grpPrepare_seed_cost (mN kN psi h : Tree) :
    Tree.gcRunLe grpPreparationProgram [grpPreparationSeed mN kN psi h] grpPrepareF
      (grpPrepare (grpPreparationSeed mN kN psi h))
      (grpPreparationCost (grpPreparationSeed mN kN psi h)) := by
  have ig := grpGradeNumeral_cost mN kN psi
  have ik := grpPreparationCanon_cost kN
  have id := grpPrepareDiagonal_cost (grpGradeNumeral mN kN psi) (r15RefCanon kN) psi h
  dsimp only [grpPreparationSeed, grpPrepare, grpPreparationCost, grpPreparationWork]
  unfold grpPrepareF
  r15Ref_run

/-- Total raw preparation: malformed outer framing also has an actual run. -/
theorem grpPrepare_cost (t : Tree) :
    Tree.gcRunLe grpPreparationProgram [t] grpPrepareF (grpPrepare t) (grpPreparationCost t) := by
  rcases t with _ | _ | ⟨mN, _ | _ | ⟨kN, _ | _ | ⟨psi, h⟩⟩⟩
  all_goals first
    | exact grpPrepare_seed_cost mN kN psi h
    | (dsimp only [grpPrepare, grpPreparationCost]; unfold grpPrepareF; r15Ref_run)

def grpPreparationRuntime (t : Tree) : Nat := 717*grpPreparationCost t+18

/-- Construction/serialization costs in EvalC, separately from stored grade. -/
theorem grpPrepare_eval (t : Tree) : ∃ n,
    Tree.EvalC grpPreparer t (grpPrepare t) n ∧ n ≤ grpPreparationRuntime t := by
  obtain ⟨j, w, hc, hj⟩ := (grpPrepare_cost t).toRunC
  have hw := (Tree.gcRunC_le (P := grpPreparationProgram) (V := 50) (W := 717)
    (by omega) (by omega) (by decide +kernel) grpPreparationProgram_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := grpPreparationProgram) (f := 37)
    (body := grpPrepareF) rfl hc
  refine ⟨_, he, ?_⟩
  have hm := Nat.mul_le_mul_left 717 hj
  unfold grpPreparationRuntime
  omega

theorem grpPrepare_runtime {t r : Tree} {n : Nat}
    (h : Tree.EvalC grpPreparer t r n) :
    r = grpPrepare t ∧ n ≤ grpPreparationRuntime t := by
  obtain ⟨j, hj, hb⟩ := grpPrepare_eval t
  obtain ⟨he, hn⟩ := Tree.EvalC.det h hj
  exact ⟨he, by omega⟩

/-- No theorem premise supplies the desired prepared packet or a cost endpoint. -/
theorem grpPrepare_sameInput (mN kN psi h : Tree) : ∃ n,
    Tree.EvalC grpPreparer (grpPreparationSeed mN kN psi h)
      (grpLobInput (gpwVal mN) (gpwVal kN) psi h) n ∧
      n ≤ grpPreparationRuntime (grpPreparationSeed mN kN psi h) := by
  simpa only [grpPrepare_eq] using grpPrepare_eval (grpPreparationSeed mN kN psi h)

end Gat
end TreeCalculus
