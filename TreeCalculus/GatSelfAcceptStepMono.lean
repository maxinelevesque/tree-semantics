/-
# Actual implication proof terms for all positive checker branches

Each witness contains an actual object term and its derivable type. The
construction uses the internal conjunction and shared-guard implication
functions, preserving the code guards exactly.

* **`gsa14StepMonoWitness`** constructs an internal implication function
  between the two whole step results from actual implication witnesses for
  the recursive leaves.

Not proved here. The complete uniform fuel-induction term or internal
monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptBoolAnd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Typing of the fixed code guards and their natural-number components. -/
macro "gsa14_code_type" h:ident : tactic => `(tactic| (solve | repeat' (first
  | assumption
  | exact ginT_false $h
  | exact ginT_true $h
  | apply ginT_eq $h
  | apply ginT_isZero $h
  | apply ginT_odd $h
  | apply ginT_succ $h
  | exact ginT_zero $h
  | apply gskT_ifB $h
  | apply gskT_L $h
  | apply gskT_R $h
  | apply gskT_pair $h
  | apply ginT_hd $h
  | apply ginT_tl $h
  | apply ginT_drop $h
  | apply ginT_nth $h
  | apply ginT_pred $h
  | apply gskT_half $h
  | apply gskT_subS $h
  | apply gskT_subT $h
  | apply gskT_subLc $h
  | apply gskT_app $h
  | exact ginT_num $h _)))

set_option maxHeartbeats 1000000 in
/-- The returned witness carries the actual internally typed step proof term. -/
def gsa14StepMonoWitness {g p x : Tm} {r r' : Tm → Tm}
    (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g)))
    (hR : ∀ a : Tm, GinT a (TmS g (giNatTy g)) → gsa14MonoWitness g (r a) (r' a)) :
    gsa14MonoWitness g (gskStepA (gskAlgT g) p r x) (gskStepA (gskAlgT g) p r' x) := by
  simp only [gskStepA, gskDispatch, gskB0, gskB1, gskB2, gskB3, gskB4, gskB5, gskB6,
    gskB7, gskB8, gskB9, gskB10, gskB11, gskB12, gskB13, gskB14, gskB15,
    gskB16, gskB17, gskB18, gskB19, gskB20, gskAnd, gskNand,
    gskF2, gskT2, gskF3, gskT3, gskF4, gskT4, gskJTele, gskJSort, gskJTm,
    gskJTmEq, gskJSortEq, gskJArgs, gskJArgsEq, gskAlgT]
  repeat' (first
    | exact gsa14MonoSame hg (by gsa14_code_type hg)
    | exact hR _ (by gsa14_code_type hg)
    | apply gsa14MonoAndW hg
    | apply gsa14MonoIfW hg
    | gsa14_code_type hg)

end Gat
end TreeCalculus
