/-
# Closed numerals for the paid runtime-k benchmark

Source draft (Item06 lane 3, 16 November 2026). NOT YET COMPILED. Imports only
`IntRecNextLoop` and accepted modules, so it is a sibling of
`IntRecNextRuntime`, not a further layer.

`IntRecNextRuntime.irnBench_exact` leaves the live component count `X` and the
receiver count `P` existential. Here:

* `irnUsedClosedC`: the live free-variable component, closed by `[2]`, costs
  exactly 184, from the accepted beta/variable/successor count lemmas. Hence
  the preinstalled query costs 420 and the prepared query 360, for every guard
  and every `n` (`irnOldQueryC`, `irnNewQueryC`).
* `irnBench_sharp`: for every guard and `n`, baseline `157 + 688*k`, paid
  `P + 187 + 628*k`, with only `P` existential.
* `irnReceiverRun0`: the accepted weighted FO interpreter `gcFOW`, evaluated
  by the kernel on the actual receiver input (guard `leaf`, `n = 0`): 2059 FO
  steps, weight 120680. Hence `irnReceiverC0`: the actual receiver costs
  exactly 120698 tree rules (`gcFOW_sound`, `gcSim`, `gcEntry`).
* `irnBench0`: baseline `157 + 688*k`, paid `120885 + 628*k`; the paid run is
  cheaper IFF `k ≥ 2013`.

Not proved here. The numeral `P` is for `n = 0` only (a host port of the same
FO program gives `120698 + 328*n`; that formula is NOT a theorem). The kernel
evaluation is a closed computation, not a symbolic cost bound. Rule counts only;
no physical time or allocation.
-/
import TreeCalculus.IntRecNextLoop

namespace TreeCalculus
open Tree Expr

/-! ## The live component, exactly -/

theorem irnUsedClosedC :
    EvalC (irpCloseCode [2] (irpNatCompile irpUsedFamily)) .leaf (num 5) 184 := by
  have h1 : EvalC (irpNatCompile (.succ (.var 0)))
      (.fork .leaf (.fork (irpK (num 2)) .leaf)) (num 3) 47 :=
    (irpSuccC (irpVarZeroC (EvalC.k (num 2) .leaf))).cast (by omega)
  have h2 : EvalC (irpNatCompile (.succ (.var 0)))
      (.fork (.fork .leaf (.fork (irpK (num 2)) .leaf))
        (.fork (irpNatCompile (.succ (.var 0))) (.fork .leaf (.fork (irpK (num 2)) .leaf))))
      (num 4) 93 :=
    (irpSuccC (irpVarZeroC h1)).cast (by omega)
  have h3 : EvalC (irpNatCompile (.succ (.var 0)))
      (.fork (.fork (.fork .leaf (.fork (irpK (num 2)) .leaf))
          (.fork (irpNatCompile (.succ (.var 0))) (.fork .leaf (.fork (irpK (num 2)) .leaf))))
        (.fork (irpNatCompile (.succ (.var 0)))
          (.fork (.fork .leaf (.fork (irpK (num 2)) .leaf))
            (.fork (irpNatCompile (.succ (.var 0))) (.fork .leaf (.fork (irpK (num 2)) .leaf))))))
      (num 5) 139 :=
    (irpSuccC (irpVarZeroC h2)).cast (by omega)
  have h4 : EvalC (irpNatCompile (.letE (.succ (.var 0)) (.succ (.var 0))))
      (.fork (.fork .leaf (.fork (irpK (num 2)) .leaf))
        (.fork (irpNatCompile (.succ (.var 0))) (.fork .leaf (.fork (irpK (num 2)) .leaf))))
      (num 5) 154 :=
    (irpBetaC h3).cast (by omega)
  have h5 : EvalC (irpNatCompile irpUsedFamily)
      (.fork .leaf (.fork (irpK (num 2)) .leaf)) (num 5) 169 :=
    (irpBetaC h4).cast (by omega)
  exact (irpBetaC h5).cast (by omega)

/-- The preinstalled original product query, exactly, for every guard and n. -/
theorem irnOldQueryC (guard : Tree) (n : Nat) :
    EvalC irpProductQuery (irpBenefitOld guard n) (.fork (num 5) (num (n + 2))) 420 :=
  (irpProductQueryC irnUsedClosedC (irpCloseOneC (irpActiveFold_originalC n) 2 .leaf)).cast
    (by omega)

/-- The query of the state returned by the receiver, exactly. -/
theorem irnNewQueryC (guard : Tree) (n : Nat) :
    EvalC irpProductQuery (irpBenefitNew guard n) (.fork (num 5) (num (n + 2))) 360 :=
  (irpProductQueryC irnUsedClosedC (irpCloseOneC (irpActiveFold_optimizedC n) 2 .leaf)).cast
    (by omega)

/-- Every count except the receiver's is a closed numeral, for every `n`. -/
theorem irnBench_sharp (guard : Tree) (n : Nat) :
    ∃ P,
      EvalC irpProductReceiver
        (.fork (irpBenefitOld guard n) (.fork (irpEnvBytes [2]) (irpBenefitRaw n)))
        (irpBenefitNew guard n) P ∧
      ∀ k : Nat,
        EvalC (irnOut irpProductQuery) (.fork (num k) (irpBenefitOld guard n))
          (.fork (irpBenefitOld guard n) (irnObs (.fork (num 5) (num (n + 2))) (num k)))
          (157 + 688 * k) ∧
        EvalC (irnDriver irpProductReceiver irpProductQuery)
          (.fork (num k) (.fork (irpBenefitOld guard n) (.fork (irpEnvBytes [2]) (irpBenefitRaw n))))
          (.fork (irpBenefitNew guard n) (irnObs (.fork (num 5) (num (n + 2))) (num k)))
          (P + 187 + 628 * k) ∧
        (P + 187 + 628 * k < 157 + 688 * k ↔ P + 30 < 60 * k) := by
  obtain ⟨P, hP⟩ := (irpProductReceive_valid guard
    (.fork
      (irs14TmCode (.pair (irpCloseSource [2] (irpNatSource irpUsedFamily))
        (irpCloseSource [2] (irpNatSource (irpActiveFold n)))))
      (irpProductCode (irpCloseCode [2] (irpNatCompile irpUsedFamily))
        (irpCloseCode [2] (irpNatCompile (irpActiveFold n)))))
    [2] irpUsedFamily (irpActiveFold n) (by decide)
    (by simp [irpActiveFold, irpNatNeed])).cost
  refine ⟨P, hP, fun k => ⟨?_, ?_, ?_⟩⟩
  · have h := irnOutC (irnOldQueryC guard n) (num k)
    rw [irnLoopCost_num] at h
    exact h.cast (by omega)
  · have h := irnDriverC hP (irnNewQueryC guard n) (num k)
    rw [irnLoopCost_num] at h
    exact h.cast (by omega)
  · constructor <;> intro h <;> omega

/-! ## The receiver count at n = 0, by kernel evaluation of the accepted
weighted interpreter -/

theorem irnReceiverRun0 :
    gcFOW irpProductProgram 200
      [.fork (irpBenefitOld .leaf 0) (.fork (irpEnvBytes [2]) (irpBenefitRaw 0))]
      irpProductReceiveBody = some (irpBenefitNew .leaf 0, 2059, 120680) := by
  decide +kernel

theorem irnReceiverC0 :
    EvalC irpProductReceiver
      (.fork (irpBenefitOld .leaf 0) (.fork (irpEnvBytes [2]) (irpBenefitRaw 0)))
      (irpBenefitNew .leaf 0) 120698 := by
  have h := gcFOW_sound _ _ _ _ _ _ _ irnReceiverRun0
  rw [irpProductReceiver,
    fxEntry_eq (show irpProductProgram[12]? = some irpProductReceiveBody from rfl)]
  exact gcEntry (gcSim h)

/-- **Closed break-even.** Same initial state, same observations; the paid
run (reception + installation + k queries of the returned state, all control
and output) is cheaper than the preinstalled baseline exactly when k ≥ 2013. -/
theorem irnBench0 (k : Nat) :
    EvalC (irnOut irpProductQuery) (.fork (num k) (irpBenefitOld .leaf 0))
      (.fork (irpBenefitOld .leaf 0) (irnObs (.fork (num 5) (num 2)) (num k)))
      (157 + 688 * k) ∧
    EvalC (irnDriver irpProductReceiver irpProductQuery)
      (.fork (num k) (.fork (irpBenefitOld .leaf 0) (.fork (irpEnvBytes [2]) (irpBenefitRaw 0))))
      (.fork (irpBenefitNew .leaf 0) (irnObs (.fork (num 5) (num 2)) (num k)))
      (120885 + 628 * k) ∧
    (120885 + 628 * k < 157 + 688 * k ↔ 2013 ≤ k) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := irnOutC (irnOldQueryC .leaf 0) (num k)
    rw [irnLoopCost_num] at h
    exact h.cast (by omega)
  · have h := irnDriverC irnReceiverC0 (irnNewQueryC .leaf 0) (num k)
    rw [irnLoopCost_num] at h
    exact h.cast (by omega)
  · constructor <;> intro h <;> omega

end TreeCalculus
