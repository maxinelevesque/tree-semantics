/-
# The empty-telescope checker branch inside the theory

The rule-zero branch of the checker tests a telescope judgement tag and
whether its remaining telescope is empty. For zero-coded fields this branch
computes to true as a judgement of `giPres` in any well-formed context.

* **`gsk2_emptyBranch`**: `Γ ⊢ B₀ 0 0 = true : Bool`.
* **`gsk2_emptyCode`** and **`gsk2_emptyCheck`**: metatheoretic facts
  identifying the zero-coded problem and its accepted derivation.

Not proved here. Connecting this branch equation through the full dispatch and
checker recursion to a closed coded derivation; the branch equation alone is
not an acceptance result for `gskChkF`.
-/
import TreeCalculus.GatSelfKernelTyped
import TreeCalculus.GatSelfEqPair
import TreeCalculus.GatSelfSubNeq

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The empty telescope and its leaf derivation together have code zero. -/
theorem gsk2_emptyCode : gskProb (.tele [] []) .teleNil = 0 := rfl

/-- The external checker accepts this particular empty-telescope derivation. -/
theorem gsk2_emptyCheck (P : Pres) : check P (.tele [] []) .teleNil = true := rfl

/-- The empty-telescope branch accepts zero tag and zero fields internally. -/
theorem gsk2_emptyBranch {g : Tm} (hg : GinT g Con) :
    GinE (gskB0 (gskAlgT g) (giZero g) (giZero g)) (ginTt g) (TmS g (ginBo g)) := by
  have h0 := ginT_zero hg
  have hu := ginT_unpair hg h0
  have hr : GinE (gskRI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
    (gseCongSnd hg hu (gseUnpairZ hg)).trans (gseS_sndPrST hg h0 h0)
  have hz := ginT_isZero hg (ginT_sndN hg hu)
  have he : GinE (ginEqI g (giZero g) (giZero g)) (ginTt g) (TmS g (ginBo g)) :=
    (gslEqZL hg h0).trans (gslS_isZeroZero hg)
  have hi := gslCongIf hg (.refl hz) (.refl (ginT_false hg)) he (ginT_eq hg h0 h0)
  exact hi.trans ((gseS_ifTrueB hg hz (ginT_false hg)).trans
    ((gslCongIsZero hg (ginT_sndN hg hu) hr).trans (gslS_isZeroZero hg)))

end Gat
end TreeCalculus
