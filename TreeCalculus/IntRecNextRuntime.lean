/-
# Paid runtime-k composition on the accepted open product benchmark

Source draft (Item06 lane 3, 16 November 2026). NOT YET COMPILED.

`irnBenchDriver` is ONE fixed tree. On `fork (num k) (fork s0 rcv)` it runs
the accepted product receiver `irpProductReceiver` on `fork s0 rcv` exactly
once, then queries the state THAT RECEIVER RETURNED `k` times through the
fixed loop of `IntRecNextLoop`, and returns `fork state' observations`. The
count `k` is input data; nothing is generated per `k` by the host.

Same data as the accepted benchmark (`irpOpenBenefit_counts`): source pair
`(irpUsedFamily, irpActiveFold n)`, environment `[2]`, initial state
`irpBenefitOld guard n` (the preinstalled original package), returned state
`irpBenefitNew guard n`. The baseline is that same preinstalled state queried
by the same fixed loop (`irnBenchOut`); the baseline is not charged a
preparation, the transformed run is.

* `irnBench_exact`: exact counts `157 + k*(X+504)` (baseline) and
  `P + 187 + k*(X+444)` (paid), with `P` the actual receiver count and `X`
  the actual count of the live free-variable component; the paid run is
  cheaper IFF `P + 30 < 60*k`.
* `irnBench_inhabited`: the profitable region is inhabited (`k = P + 31`).
* `irnRecv_run`, `irnRecv_counted`: the receiver's result for EVERY raw
  state and received tree; `irnRecv_reject`: a rejection returns the old state
  byte-for-byte; `irnBench_reject_run`: the same source with a corrupted
  environment is rejected inside the driver and the old observations are
  reproduced at exactly `R + 48` more rules than the baseline.
* `irnBenchDriver_raw`: all raw count/state/received trees, given that the
  query returns on the state the receiver actually returned.
* `irnBench_env_live`: environments `[2]` and `[8]` give observation heads
  5 and 11 through the same driver (the free-variable path is live).

Not proved here. `P` and `X` are exact but existential: no closed numeral is
computed for them in Lean. The receiver count `R` of a rejection is likewise
existential. Termination of the query on an arbitrary returned state is a
hypothesis of the raw theorem, not a conclusion. No physical time, allocation
or transport claim; rule counts only.
-/
import TreeCalculus.IntRecNextLoop

namespace TreeCalculus
open Tree Expr

def irnBenchDriver : Tree := irnDriver irpProductReceiver irpProductQuery
def irnBenchOut : Tree := irnOut irpProductQuery

def irnBenchReceived (n : Nat) : Tree := .fork (irpEnvBytes [2]) (irpBenefitRaw n)
def irnBenchObs (n : Nat) : Tree := .fork (num 5) (num (n + 2))

/-- The package component of the accepted preinstalled original state. -/
def irnOldPackage (n : Nat) : Tree :=
  .fork
    (irs14TmCode (.pair (irpCloseSource [2] (irpNatSource irpUsedFamily))
      (irpCloseSource [2] (irpNatSource (irpActiveFold n)))))
    (irpProductCode (irpCloseCode [2] (irpNatCompile irpUsedFamily))
      (irpCloseCode [2] (irpNatCompile (irpActiveFold n))))

theorem irnOldPackage_state (guard : Tree) (n : Nat) :
    irpBenefitOld guard n = .fork guard (irnOldPackage n) := rfl

/-! ## The canonical benchmark -/

/-- **Paid runtime-k composition, exact.** Both runs use one fixed tree each,
the same initial state, and return the same observation list for every `k`.
The paid run includes reception, installation, all `k` queries of the
RETURNED state, loop dispatch and output construction in one `EvalC`. -/
theorem irnBench_exact (guard : Tree) (n : Nat) :
    ∃ P X,
      EvalC irpProductReceiver (.fork (irpBenefitOld guard n) (irnBenchReceived n))
        (irpBenefitNew guard n) P ∧
      EvalC irpProductQuery (irpBenefitOld guard n) (irnBenchObs n) (X + 236) ∧
      EvalC irpProductQuery (irpBenefitNew guard n) (irnBenchObs n) (X + 176) ∧
      ∀ k : Nat,
        EvalC irnBenchOut (.fork (num k) (irpBenefitOld guard n))
          (.fork (irpBenefitOld guard n) (irnObs (irnBenchObs n) (num k)))
          (157 + k * (X + 504)) ∧
        EvalC irnBenchDriver (.fork (num k) (.fork (irpBenefitOld guard n) (irnBenchReceived n)))
          (.fork (irpBenefitNew guard n) (irnObs (irnBenchObs n) (num k)))
          (P + 187 + k * (X + 444)) ∧
        (P + 187 + k * (X + 444) < 157 + k * (X + 504) ↔ P + 30 < 60 * k) := by
  obtain ⟨P, X, hP, hOld, hNew⟩ := irpOpenBenefit_counts guard (irnOldPackage n) n
  refine ⟨P, X, hP, hOld, hNew, fun k => ⟨?_, ?_, ?_⟩⟩
  · have h := irnOutC hOld (num k)
    rw [irnLoopCost_num, show X + 236 + 268 = X + 504 by omega] at h
    exact h.cast (by omega)
  · have h := irnDriverC hP hNew (num k)
    rw [irnLoopCost_num, show X + 176 + 268 = X + 444 by omega] at h
    exact h.cast (by omega)
  · have h1 := Nat.mul_add k X 504
    have h2 := Nat.mul_add k X 444
    constructor <;> intro h <;> omega

/-- The profitable region is inhabited, at an explicit `k` depending only on
the actual receiver count; below `(P+30)/60` the paid run is not cheaper. -/
theorem irnBench_inhabited (guard : Tree) (n : Nat) :
    ∃ P X k,
      EvalC irpProductReceiver (.fork (irpBenefitOld guard n) (irnBenchReceived n))
        (irpBenefitNew guard n) P ∧
      EvalC irnBenchOut (.fork (num k) (irpBenefitOld guard n))
        (.fork (irpBenefitOld guard n) (irnObs (irnBenchObs n) (num k)))
        (157 + k * (X + 504)) ∧
      EvalC irnBenchDriver (.fork (num k) (.fork (irpBenefitOld guard n) (irnBenchReceived n)))
        (.fork (irpBenefitNew guard n) (irnObs (irnBenchObs n) (num k)))
        (P + 187 + k * (X + 444)) ∧
      P + 187 + k * (X + 444) < 157 + k * (X + 504) := by
  obtain ⟨P, X, hP, -, -, hk⟩ := irnBench_exact guard n
  obtain ⟨hO, hD, hiff⟩ := hk (P + 31)
  exact ⟨P, X, P + 31, hP, hO, hD, hiff.mpr (by omega)⟩

/-! ## The actual receiver on every raw input -/

/-- What the product admission body returns on an arbitrary received tree. -/
def irnAdmitRaw : Tree → Tree
  | .fork env raw => irpProductResult env raw
  | _ => .leaf

def irnGuard : Tree → Tree
  | .fork p _ => p
  | _ => .leaf

/-- The receiver's result on an arbitrary old state and received tree. -/
def irnRecvResult (s0 rcv : Tree) : Tree :=
  match irnAdmitRaw rcv with
  | .fork ast exe => .fork (irnGuard s0) (.fork ast exe)
  | _ => s0

theorem irnAdmitRaw_run (rcv : Tree) :
    Run irpProductProgram [rcv] irpProductAdmitBody (irnAdmitRaw rcv) := by
  cases rcv with
  | leaf => exact .caseLeaf (.var rfl) .leaf
  | stem t => exact .caseStem (.var rfl) .leaf
  | fork env raw => exact irpProductAdmit_run env raw

theorem irnRecv_run (s0 rcv : Tree) :
    Run irpProductProgram [.fork s0 rcv] irpProductReceiveBody (irnRecvResult s0 rcv) := by
  apply Run.caseFork (.var rfl)
  cases h : irnAdmitRaw rcv with
  | leaf =>
      have hA := irnAdmitRaw_run rcv
      rw [h] at hA
      simp only [irnRecvResult, h]
      exact .caseLeaf (.call (.var rfl) rfl hA) (.var rfl)
  | stem a =>
      have hA := irnAdmitRaw_run rcv
      rw [h] at hA
      simp only [irnRecvResult, h]
      exact .caseStem (.call (.var rfl) rfl hA) (.var rfl)
  | fork ast exe =>
      have hA := irnAdmitRaw_run rcv
      rw [h] at hA
      simp only [irnRecvResult, h]
      apply Run.caseFork (.call (.var rfl) rfl hA)
      cases s0 with
      | leaf => exact .fork (.caseLeaf (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))
      | stem t => exact .fork (.caseStem (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))
      | fork p old => exact .fork (.caseFork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl))

/-- Exact receiver count on every raw input: the compiled FO weight plus 18. -/
theorem irnRecv_counted (s0 rcv : Tree) :
    ∃ R, EvalC irpProductReceiver (.fork s0 rcv) (irnRecvResult s0 rcv) (R + 18) := by
  obtain ⟨_, R, hR⟩ := gcRunC_of_run (irnRecv_run s0 rcv)
  refine ⟨R, ?_⟩
  rw [irpProductReceiver,
    fxEntry_eq (show irpProductProgram[12]? = some irpProductReceiveBody from rfl)]
  exact gcEntry (gcSim hR)

/-- The raw characterization agrees with the accepted canonical receiver. -/
theorem irnRecvResult_valid (p old : Tree) (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) :
    irnRecvResult (.fork p old)
        (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b)))) =
      .fork p (irpProductPacket ns a b) := by
  obtain ⟨R, hR⟩ := irnRecv_counted (.fork p old)
    (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b))))
  exact hR.eval.det (irpProductReceive_valid p old ns a b ha hb)

/-- Any rejection retains the old state byte-for-byte. -/
theorem irnRecv_reject (s0 rcv : Tree) (h : ∀ ast exe, irnAdmitRaw rcv ≠ .fork ast exe) :
    irnRecvResult s0 rcv = s0 := by
  cases ha : irnAdmitRaw rcv with
  | leaf => simp only [irnRecvResult, ha]
  | stem t => simp only [irnRecvResult, ha]
  | fork ast exe => exact absurd ha (h ast exe)

/-- The benchmark source with a corrupted (non-list) environment. -/
def irnBenchBadReceived (n : Nat) : Tree := .fork (.stem .leaf) (irpBenefitRaw n)

theorem irnBench_badEnv_rejected (n : Nat) : irnAdmitRaw (irnBenchBadReceived n) = .leaf := by
  first
    | (simp [irnBenchBadReceived, irnAdmitRaw, irpBenefitRaw, irs14TmCode, irpProductResult,
        irpAdmissionResult, irpEnvRead]; done)
    | rfl

/-- **Rejection control inside the paid driver.** Same source, corrupted
environment: the driver pays the actual (rejecting) receiver count, retains the
preinstalled state, and reproduces the baseline observations exactly. -/
theorem irnBench_reject_run (guard : Tree) (n : Nat) :
    ∃ R X,
      EvalC irpProductReceiver (.fork (irpBenefitOld guard n) (irnBenchBadReceived n))
        (irpBenefitOld guard n) (R + 18) ∧
      ∀ k : Nat,
        EvalC irnBenchDriver
          (.fork (num k) (.fork (irpBenefitOld guard n) (irnBenchBadReceived n)))
          (.fork (irpBenefitOld guard n) (irnObs (irnBenchObs n) (num k)))
          (R + 205 + k * (X + 504)) ∧
        EvalC irnBenchOut (.fork (num k) (irpBenefitOld guard n))
          (.fork (irpBenefitOld guard n) (irnObs (irnBenchObs n) (num k)))
          (157 + k * (X + 504)) := by
  obtain ⟨_, X, -, hOld, -⟩ := irpOpenBenefit_counts guard (irnOldPackage n) n
  have hrej : irnRecvResult (irpBenefitOld guard n) (irnBenchBadReceived n) =
      irpBenefitOld guard n :=
    irnRecv_reject _ _ (fun ast exe h => by rw [irnBench_badEnv_rejected] at h; cases h)
  obtain ⟨R, hR⟩ := irnRecv_counted (irpBenefitOld guard n) (irnBenchBadReceived n)
  rw [hrej] at hR
  refine ⟨R, X, hR, fun k => ⟨?_, ?_⟩⟩
  · have h := irnDriverC hR hOld (num k)
    rw [irnLoopCost_num, show X + 236 + 268 = X + 504 by omega] at h
    exact h.cast (by omega)
  · have h := irnOutC hOld (num k)
    rw [irnLoopCost_num, show X + 236 + 268 = X + 504 by omega] at h
    exact h.cast (by omega)

/-- **All raw inputs.** For every raw count, old state and received tree,
provided the query returns on the state the receiver actually returned. -/
theorem irnBenchDriver_raw (k s0 rcv : Tree) {r : Tree} {E : Nat}
    (hq : EvalC irpProductQuery (irnRecvResult s0 rcv) r E) :
    ∃ R, EvalC irpProductReceiver (.fork s0 rcv) (irnRecvResult s0 rcv) (R + 18) ∧
      EvalC irnBenchDriver (.fork k (.fork s0 rcv)) (.fork (irnRecvResult s0 rcv) (irnObs r k))
        (R + 18 + irnLoopCost E k + 53) := by
  obtain ⟨R, hR⟩ := irnRecv_counted s0 rcv
  exact ⟨R, hR, irnDriverC hR hq k⟩

/-! ## Live environment path through the same driver -/

theorem irnBenchDriver_valid (p old : Tree) (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) :
    ∃ P E,
      EvalC irpProductReceiver
        (.fork (.fork p old)
          (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b)))))
        (.fork p (irpProductPacket ns a b)) P ∧
      ∀ k : Nat,
        EvalC irnBenchDriver
          (.fork (num k) (.fork (.fork p old)
            (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b))))))
          (.fork (.fork p (irpProductPacket ns a b))
            (irnObs (.fork (num (irpNatValue (irpCloseValues ns (fun _ => 0)) a))
              (num (irpNatValue (irpCloseValues ns (fun _ => 0)) b))) (num k)))
          (P + 187 + k * (E + 268)) := by
  have hv := irpProductReceive_valid p old ns a b ha hb
  obtain ⟨P, hP⟩ := hv.cost
  obtain ⟨E, hE⟩ := (irpProductReturned_query p old ns a b ha hb hv).2.cost
  refine ⟨P, E, hP, fun k => ?_⟩
  have h := irnDriverC hP hE (num k)
  rw [irnLoopCost_num] at h
  exact h.cast (by omega)

theorem irnBench_env_live (p old : Tree) (n : Nat) :
    ∃ P₂ E₂ P₈ E₈, ∀ k : Nat,
      EvalC irnBenchDriver
        (.fork (num k) (.fork (.fork p old) (.fork (irpEnvBytes [2]) (irpBenefitRaw n))))
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
          (irnObs (.fork (num 5)
            (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n)))) (num k)))
        (P₂ + 187 + k * (E₂ + 268)) ∧
      EvalC irnBenchDriver
        (.fork (num k) (.fork (.fork p old) (.fork (irpEnvBytes [8]) (irpBenefitRaw n))))
        (.fork (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))
          (irnObs (.fork (num 11)
            (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n)))) (num k)))
        (P₈ + 187 + k * (E₈ + 268)) := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  obtain ⟨P₂, E₂, -, h₂⟩ := irnBenchDriver_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  obtain ⟨P₈, E₈, -, h₈⟩ := irnBenchDriver_valid p old [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  refine ⟨P₂, E₂, P₈, E₈, fun k => ⟨?_, ?_⟩⟩
  · have h := h₂ k
    rw [irpUsedFamily_values.1] at h
    exact h
  · have h := h₈ k
    rw [irpUsedFamily_values.2] at h
    exact h

theorem irnObs_ne {r r' : Tree} (h : r ≠ r') (j : Nat) :
    irnObs r (num (j + 1)) ≠ irnObs r' (num (j + 1)) := by
  intro he
  have e1 : irnObs r (num (j + 1)) = .fork r (irnObs r (num j)) := rfl
  have e2 : irnObs r' (num (j + 1)) = .fork r' (irnObs r' (num j)) := rfl
  rw [e1, e2] at he
  injection he with h1 _
  exact h h1

/-- The two environments are distinguished by every nonempty observation. -/
theorem irnBench_env_distinct (V₂ V₈ j : Nat) :
    irnObs (.fork (num 5) (num V₂)) (num (j + 1)) ≠
      irnObs (.fork (num 11) (num V₈)) (num (j + 1)) :=
  irnObs_ne (fun h => by injection h with h1 _; exact absurd h1 (by decide)) j

end TreeCalculus
