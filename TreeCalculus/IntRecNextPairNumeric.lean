import TreeCalculus.IntRecNextPair
import TreeCalculus.IntRecNextNumeric

namespace TreeCalculus
open Tree

/-- Keep the numeric driver's state-only interface. The pair receiver
computes status and the adapter projects the state once, before the loop. -/
def irnPairState : Tree := .fork (.stem (.fork .leaf sndT)) irnPairReceiver

theorem irnPairReceive0 :
    EvalC irnPairReceiver (.fork (irpBenefitOld .leaf 0) (irnSMsg [2] 0))
      (.fork (.stem .leaf) (irpBenefitNew .leaf 0)) 120725 := by
  let X := Tree.fork
    (irs14TmCode (.pair (irpCloseSource [2] (irpNatSource irpUsedFamily))
      (irpCloseSource [2] (irpNatSource (irpActiveFold 0)))))
    (irpProductCode (irpCloseCode [2] (irpNatCompile irpUsedFamily))
      (irpCloseCode [2] (irpNatCompile (irpActiveFold 0))))
  obtain ⟨A, _, old, pair⟩ := irnGood_components .leaf X [2] 0 (by decide) (by decide)
  have cost : A + 1655 + 18 = 120698 := (old.det irnReceiverC0).2
  exact pair.cast (by omega)

theorem irnPairState0 :
    EvalC irnPairState (.fork (irpBenefitOld .leaf 0) (irnSMsg [2] 0))
      (irpBenefitNew .leaf 0) 120733 :=
  (EvalC.s (EvalC.k sndT _) irnPairReceive0 (gcSnd _ _)).cast (by omega)

/-- Same runtime count and query observations. Pair adds 27 rules and
projecting the state adds 8 more. The old numeric receiver already ran
admission once. The 35 extra rules fit inside the first strict saving. -/
theorem irnPairCrossover (k : Nat) :
    EvalC (irnOut irpProductQuery) (.fork (num k) (irpBenefitOld .leaf 0))
      (.fork (irpBenefitOld .leaf 0) (irnObs (.fork (num 5) (num 2)) (num k)))
      (157 + 688 * k) ∧
    EvalC (irnDriver irpProductReceiver irpProductQuery)
      (.fork (num k) (.fork (irpBenefitOld .leaf 0) (irnSMsg [2] 0)))
      (.fork (irpBenefitNew .leaf 0) (irnObs (.fork (num 5) (num 2)) (num k)))
      (120885 + 628 * k) ∧
    EvalC (irnDriver irnPairState irpProductQuery)
      (.fork (num k) (.fork (irpBenefitOld .leaf 0) (irnSMsg [2] 0)))
      (.fork (irpBenefitNew .leaf 0) (irnObs (.fork (num 5) (num 2)) (num k)))
      (120920 + 628 * k) ∧
    (120920 + 628 * k < 157 + 688 * k ↔ 2013 ≤ k) := by
  obtain ⟨cold, original, _⟩ := irnBench0 k
  have h := irnDriverC irnPairState0 (irnNewQueryC .leaf 0) (num k)
  rw [irnLoopCost_num] at h
  exact ⟨cold, original, h.cast (by omega), by omega⟩

end TreeCalculus
