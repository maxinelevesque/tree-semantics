/-
# The internal soundness premise contains the whole useful original fragment

Every computational monoid derivation datum has its original `gskCodeD`
certificate accepted by both the actual whole checker and the syntax-only
restricted recognizer. Fuel is chosen syntactically from the original
certificate height, grammar depth and maximum expression height.

* **`gsa14FragDatumAccept`**: every datum in the useful recursive equation
  grammar satisfies the actual closed soundness premise, with no equality
  of flattened words assumed.
* **`gsa14FragDatumSound`**: apply the actual internal soundness proof to
  that concrete accepted original numeric problem at every suffix.
* **`gsa14FragTwoVarAccept`**, **`gsa14FragTwoVarSound_typed`**: concrete
  acceptance and actual internal soundness for `(x * unit) * y = x * y`,
  using original associativity, congruence, unit and transitivity rules.

Not proved here. Unrestricted checker soundness or arbitrary-presentation
soundness. This theorem applies the separately proved internal term; it
is not a semantic-model proof of that term.
-/
import TreeCalculus.GatSelfAcceptFragAccepted
import TreeCalculus.GatSelfAcceptFragCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14FragDatumFuel {a b : gsa14MonT} (h : gsa14MonD a b) : Nat :=
  max (gskHt (gsa14MonDeriv h)) (gsa14MonDDepth h) + 1

def gsa14FragDatumBudget {a b : gsa14MonT} (h : gsa14MonD a b) : Nat := gsa14MonDWidth h + 1

def gsa14FragDatumProblem {a b : gsa14MonT} (h : gsa14MonD a b) : Nat :=
  gskProb (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) (gsa14MonDeriv h)

def gsa14FragDatumGuard {a b : gsa14MonT} (h : gsa14MonD a b) : Tm :=
  let g := Examples.TT.emp
  gskAnd (gskAlgT g)
    (gskApB g (gskChkI g (giNum g (gsa14FragDatumFuel h)) (giNum g (gskCodePres Examples.Mon.pres)))
      (giNum g (gsa14FragDatumProblem h)))
    (gsa14FragValidI g (giNum g (gsa14FragDatumFuel h)) (giNum g (gsa14FragDatumBudget h))
      (giNum g (gsa14FragDatumProblem h)))

theorem gsa14FragDatumAccept {a b : gsa14MonT} (h : gsa14MonD a b) :
    GinE (gsa14FragDatumGuard h) (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hg := ginT_emp
  have hN := ginT_num hg (gsa14FragDatumFuel h)
  have hM := ginT_num hg (gsa14FragDatumBudget h)
  have hP := ginT_num hg (gskCodePres Examples.Mon.pres)
  have hX := ginT_num hg (gsa14FragDatumProblem h)
  have hWhole : gskHt (gsa14MonDeriv h) < gsa14FragDatumFuel h :=
    Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hDepth : gsa14MonDDepth h < gsa14FragDatumFuel h :=
    Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have hWidth : gsa14MonDWidth h < gsa14FragDatumBudget h := Nat.lt_succ_self _
  have hC := gskT_apB hg (gskT_chk hg hN hP) hX
  have eC := (gsa14TmId hg (ginT_bool hg) hC).symm.trans
    (gsa14ChkCompute hg hg (gsa14IdSub_typed hg) hN hP hX
      (gsa14TmId hg (ginT_nat hg) hN) (gsa14TmId hg (ginT_nat hg) hP) (gsa14TmId hg (ginT_nat hg) hX))
  dsimp only [gsa14FragDatumProblem] at eC
  rw [gskChk_code Examples.Mon.pres (gsa14MonDeriv h)
    (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M)
    (gsa14FragDatumFuel h) hWhole, gsa14MonData_check h] at eC
  have eV := gsa14FragCodeAccept h (gsa14FragDatumFuel h) (gsa14FragDatumBudget h) hDepth hWidth
  exact (gslCongIf hg eV (.refl (ginT_false hg)) eC hC).trans
    (gseS_ifTrueB hg (ginT_true hg) (ginT_false hg))

/-- The actual internal proof is applicable to every original grammar datum. -/
def gsa14FragDatumSound {a b : gsa14MonT} (h : gsa14MonD a b) (z : Nat) :
    gsa14NatEq Examples.TT.emp
      (gsa14WordDecI Examples.TT.emp (giNum Examples.TT.emp (gsa14FragDatumBudget h))
        (gsa14FragEqLeft (gskAlgT Examples.TT.emp) (giNum Examples.TT.emp (gsa14FragDatumProblem h)))
        (giNum Examples.TT.emp z))
      (gsa14WordDecI Examples.TT.emp (giNum Examples.TT.emp (gsa14FragDatumBudget h))
        (gsa14FragEqRight (gskAlgT Examples.TT.emp) (giNum Examples.TT.emp (gsa14FragDatumProblem h)))
        (giNum Examples.TT.emp z)) := by
  have hg := ginT_emp
  have hN := ginT_num hg (gsa14FragDatumFuel h)
  have hM := ginT_num hg (gsa14FragDatumBudget h)
  have hX := ginT_num hg (gsa14FragDatumProblem h)
  have hZ := ginT_num hg z
  let w := gsa14FragAcceptedCore hg hN hM hX hZ
  have hTruth := ginConv hg (ginT_refl hg (ginT_bool hg) (ginT_true hg))
    (gsa14Truth_cong hg (gsa14FragDatumAccept h).symm)
  exact gsa14NatImpApply hg w hTruth

/-- A concrete recursive two-variable associativity/congruence/unit datum. -/
def gsa14FragTwoVarDatum : gsa14MonD (.mul (.mul .x .unit) .y) (.mul .x .y) :=
  .trans (.mul .x (.mul .unit .y)) (.assoc .x .unit .y) (.mul (.refl .x) (.unitL .y))

theorem gsa14FragTwoVarAccept :
    GinE (gsa14FragDatumGuard gsa14FragTwoVarDatum) (ginTt Examples.TT.emp)
      (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14FragDatumAccept gsa14FragTwoVarDatum

def gsa14FragTwoVarSound := gsa14FragDatumSound gsa14FragTwoVarDatum 1

theorem gsa14FragTwoVarSound_typed :
    GinT gsa14FragTwoVarSound.term
      (TmS Examples.TT.emp (gseIdN Examples.TT.emp
        (gsa14WordDecI Examples.TT.emp (giNum Examples.TT.emp (gsa14FragDatumBudget gsa14FragTwoVarDatum))
          (gsa14FragEqLeft (gskAlgT Examples.TT.emp)
            (giNum Examples.TT.emp (gsa14FragDatumProblem gsa14FragTwoVarDatum))) (giNum Examples.TT.emp 1))
        (gsa14WordDecI Examples.TT.emp (giNum Examples.TT.emp (gsa14FragDatumBudget gsa14FragTwoVarDatum))
          (gsa14FragEqRight (gskAlgT Examples.TT.emp)
            (giNum Examples.TT.emp (gsa14FragDatumProblem gsa14FragTwoVarDatum))) (giNum Examples.TT.emp 1)))) :=
  gsa14FragTwoVarSound.typed

end Gat
end TreeCalculus
