/-
# A status-reporting stream agent with a self-delimiting tagged output

Source draft (Item06 lane 3, response to Stream review S3, 17 November 2026).
NOT COMPILED. Imports only the reviewed, targeted-compiled `IntRecNextRuntime`
(and through it `IntRecNextLoop`); it does not import Agent, Stream,
StreamExact or Numeric. It changes no earlier byte.

`irnSAgent adm prep q` is ONE fixed tree. Input `fork msgs s`; messages as
before (`leaf` end, `stem rest` query, `fork rcv rest` update). On an update it

1. runs the admission tree `adm` on `rcv` (an actual `EvalC` run),
2. triages the ACTUAL admission result with the fixed tree `irnStatusT`
   (executed tree branching: a fork result means accepted, anything else means
   rejected),
3. runs `prep` on `fork s rcv` and continues from the state `prep` RETURNED.

The status is therefore decided by the executed admission branch, not by
comparing old and new states and not by a host classification. With the
product instance, validation runs twice (once in `adm`, once inside the
receiver); both runs are charged.

Output grammar (`irnEncode`): a list of events `fork ev rest` ending with the
explicit end marker `stem finalState`. A query event is `fork leaf r`; an
update event is `stem leaf` (rejected) or `stem (stem leaf)` (accepted).
`irnDecode_encode`: the output decodes back to exactly the event list and final
state, hence `irnEncode_inj`.

* `irnSAgentC` / `irnSAgent_exact`: every trajectory (actual `adm`, `prep`, `q`
  runs on the states reached) runs in exactly its count: 148 at the end,
  `E + 292` per query, `A + P + irnStatusCost a + 703` per update, with
  `irnStatusCost a ∈ {1, 2, 3}` by the shape of the admission result; output and
  count are unique and decode exactly.
* `irnStatus_receiver`: for the product receiver, rejected status ⇒ the
  receiver returns the old state byte-for-byte; accepted ⇒ it installs the
  admitted package under the old guard.
* `irnStatus_bench`: one run with installs under `[2]`, a rejected corrupted
  environment (state retained, re-queried), a SUCCESSFUL same-state reinstall
  under `[2]` (reported accepted although the state is unchanged), and an
  install under `[8]` (same source, different environment). Every admission,
  receiver and query run is exported with its exact count, the total is their
  sum plus 4138, and output, count and decoding are unique.

Not proved here: totality over raw streams, state-dependent transformation,
stream speedup or baseline, physical costs, authentication or replay. Query
termination is a hypothesis of each trajectory step, discharged only for the
benchmark states.
-/
import TreeCalculus.IntRecNextRuntime

namespace TreeCalculus
open Tree Expr

/-! ## Status from the actual admission result -/

def irnAccepted : Tree → Bool
  | .fork _ _ => true
  | _ => false

def irnStatusTree : Bool → Tree
  | true => .stem .leaf
  | false => .leaf

def irnStatusCost : Tree → Nat
  | .leaf => 1
  | .stem _ => 2
  | .fork _ _ => 3

/-- Executed triage of an admission result: leaf/stem ↦ `leaf`, fork ↦ `stem leaf`. -/
def irnStatusT : Tree :=
  .fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf (.stem .leaf)))

theorem irnStatusC (a : Tree) :
    EvalC irnStatusT a (irnStatusTree (irnAccepted a)) (irnStatusCost a) := by
  cases a with
  | leaf => exact EvalC.tleaf _ _ _
  | stem u => exact EvalC.tstem (EvalC.k _ _)
  | fork u v => exact EvalC.tfork (EvalC.k _ _) (EvalC.k _ _)

/-! ## Tagged output grammar -/

inductive irnEvent where
  | query (r : Tree)
  | update (accepted : Bool)

def irnEncode : List irnEvent → Tree → Tree
  | [], s => .stem s
  | .query r :: es, s => .fork (.fork .leaf r) (irnEncode es s)
  | .update b :: es, s => .fork (.stem (irnStatusTree b)) (irnEncode es s)

def irnDecode : Tree → Option (List irnEvent × Tree)
  | .stem s => some ([], s)
  | .fork (.fork .leaf r) rest => (irnDecode rest).map (fun d => (.query r :: d.1, d.2))
  | .fork (.stem (.stem .leaf)) rest => (irnDecode rest).map (fun d => (.update true :: d.1, d.2))
  | .fork (.stem .leaf) rest => (irnDecode rest).map (fun d => (.update false :: d.1, d.2))
  | _ => none

theorem irnDecode_encode (es : List irnEvent) (s : Tree) :
    irnDecode (irnEncode es s) = some (es, s) := by
  induction es with
  | nil => simp [irnEncode, irnDecode]
  | cons e es ih =>
      cases e with
      | query r => simp [irnEncode, irnDecode, ih]
      | update b => cases b <;> simp [irnEncode, irnDecode, irnStatusTree, ih]

theorem irnEncode_inj {es es' : List irnEvent} {s s' : Tree}
    (h : irnEncode es s = irnEncode es' s') : es = es' ∧ s = s' := by
  have hd := congrArg irnDecode h
  rw [irnDecode_encode, irnDecode_encode] at hd
  injection hd with hp
  injection hp with h1 h2
  exact ⟨h1, h2⟩

/-! ## The fixed status-reporting agent -/

/-- End arm, applied to `fork self s`: return the end marker `stem s`. -/
def irnSEndBody : Expr (Option Empty) := .app (.const .leaf) (.app (.const sndT) (.var none))
def irnSEnd : Tree := lam ρ0 irnSEndBody

/-- Query arm (`rest` is `some none`, `p = fork self s` is `none`). -/
def irnSStepBody (q : Tree) : Expr (Option (Option Empty)) :=
  r15CodeForkE (r15CodeForkE (.const .leaf) (.app (.const q) (.app (.const sndT) (.var none))))
    (.app (.app (.const fstT) (.var none))
      (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none))))
def irnSStep (q : Tree) : Tree := lam ρ0 (Expr.abs (irnSStepBody q))

/-- Update arm (`rcv` is `some (some none)`, `rest` is `some none`, `p` is
`none`): status of the actual admission result, then `prep`, then recur. -/
def irnSUpdBody (adm prep : Tree) : Expr (Option (Option (Option Empty))) :=
  r15CodeForkE
    (.app (.const .leaf) (.app (.const irnStatusT) (.app (.const adm) (.var (some (some none))))))
    (.app (.app (.const fstT) (.var none))
      (r15CodeForkE (.var (some none))
        (.app (.const prep)
          (r15CodeForkE (.app (.const sndT) (.var none)) (.var (some (some none)))))))
def irnSUpd (adm prep : Tree) : Tree := lam ρ0 (Expr.abs (Expr.abs (irnSUpdBody adm prep)))

def irnSTri (adm prep q : Tree) : Tree := .fork (.fork irnSEnd (irnSStep q)) (irnSUpd adm prep)

def irnSBody (adm prep q : Tree) : Expr (Option (Option Empty)) :=
  .app (.app (.const (irnSTri adm prep q)) (.app (.const fstT) (.var none)))
    (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none)))

def irnSAgent (adm prep q : Tree) : Tree := fxFix (lam ρ0 (Expr.abs (irnSBody adm prep q)))

theorem irnSEndBody_overhead : overhead irnSEndBody = 8 := by
  first | rfl | (simp [irnSEndBody, overhead]; done)
theorem irnSBody_overhead (adm prep q : Tree) : overhead (irnSBody adm prep q) = 19 := by
  first | rfl | (simp [irnSBody, r15CodeForkE, overhead]; done)
theorem irnSBody_absCost (adm prep q : Tree) : gcAbsCost (irnSBody adm prep q) = 19 := by
  first | rfl | (simp [irnSBody, r15CodeForkE, gcAbsCost]; done)
theorem irnSBody_absOverhead (adm prep q : Tree) :
    overhead (Expr.abs (irnSBody adm prep q)) = 42 := by
  first | rfl | (simp [irnSBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnSStepBody_overhead (q : Tree) : overhead (irnSStepBody q) = 32 := by
  first | rfl | (simp [irnSStepBody, r15CodeForkE, overhead]; done)
theorem irnSStepBody_absCost (q : Tree) : gcAbsCost (irnSStepBody q) = 34 := by
  first | rfl | (simp [irnSStepBody, r15CodeForkE, gcAbsCost]; done)
theorem irnSStepBody_absOverhead (q : Tree) : overhead (Expr.abs (irnSStepBody q)) = 72 := by
  first | rfl | (simp [irnSStepBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnSUpdBody_overhead (adm prep : Tree) : overhead (irnSUpdBody adm prep) = 33 := by
  first | rfl | (simp [irnSUpdBody, r15CodeForkE, overhead]; done)
theorem irnSUpdBody_absCost (adm prep : Tree) : gcAbsCost (irnSUpdBody adm prep) = 42 := by
  first | rfl | (simp [irnSUpdBody, r15CodeForkE, gcAbsCost]; done)
theorem irnSUpdBody_absOverhead (adm prep : Tree) :
    overhead (Expr.abs (irnSUpdBody adm prep)) = 88 := by
  first | rfl | (simp [irnSUpdBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnSUpdBody_absAbsCost (adm prep : Tree) :
    gcAbsCost (Expr.abs (irnSUpdBody adm prep)) = 128 := by
  first | rfl | (simp [irnSUpdBody, r15CodeForkE, gcAbsCost, Expr.abs]; done)
theorem irnSUpdBody_absAbsOverhead (adm prep : Tree) :
    overhead (Expr.abs (Expr.abs (irnSUpdBody adm prep))) = 263 := by
  first | rfl | (simp [irnSUpdBody, r15CodeForkE, overhead, Expr.abs]; done)

/-- Trajectory: only actual runs of `adm`, `prep` and `q` on the states
reached; the update event is the triage of the actual admission result. -/
inductive irnSRun (adm prep q : Tree) : Tree → Tree → List irnEvent → Tree → Nat → Prop where
  | done (s : Tree) : irnSRun adm prep q .leaf s [] s 148
  | query {rest s r sf : Tree} {es : List irnEvent} {E c : Nat} :
      EvalC q s r E → irnSRun adm prep q rest s es sf c →
      irnSRun adm prep q (.stem rest) s (.query r :: es) sf (c + E + 292)
  | update {rcv rest s a s' sf : Tree} {es : List irnEvent} {A P c : Nat} :
      EvalC adm rcv a A → EvalC prep (.fork s rcv) s' P → irnSRun adm prep q rest s' es sf c →
      irnSRun adm prep q (.fork rcv rest) s (.update (irnAccepted a) :: es) sf
        (c + A + P + irnStatusCost a + 703)

theorem irnSRun.cast {adm prep q m s sf : Tree} {es : List irnEvent} {c c' : Nat}
    (h : irnSRun adm prep q m s es sf c) (e : c = c') : irnSRun adm prep q m s es sf c' := e ▸ h

theorem irnSAgentC {adm prep q msgs s sf : Tree} {es : List irnEvent} {c : Nat}
    (h : irnSRun adm prep q msgs s es sf c) :
    EvalC (irnSAgent adm prep q) (.fork msgs s) (irnEncode es sf) c := by
  have c0 := irnSEndBody_overhead
  have c1 := irnSBody_overhead adm prep q
  have c2 := irnSBody_absCost adm prep q
  have c3 := irnSBody_absOverhead adm prep q
  have c4 := irnSStepBody_overhead q
  have c5 := irnSStepBody_absCost q
  have c6 := irnSStepBody_absOverhead q
  have u1 := irnSUpdBody_overhead adm prep
  have u2 := irnSUpdBody_absCost adm prep
  have u3 := irnSUpdBody_absOverhead adm prep
  have u4 := irnSUpdBody_absAbsCost adm prep
  have u5 := irnSUpdBody_absAbsOverhead adm prep
  induction h with
  | done s =>
      have hW : EvC (ext ρ0 (.fork (irnSAgent adm prep q) s)) irnSEndBody (.stem s) _ :=
        EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) (EvalC.leaf _)
      have hb : EvC (ext (ext ρ0 (irnSAgent adm prep q)) (.fork .leaf s)) (irnSBody adm prep q)
          (.stem s) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tleaf _ _ _))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hW)
      exact (irnFixC (B := irnSBody adm prep q) hb).cast (by omega)
  | @query rest s r sf es E c hq _ ih =>
      have hs : EvC (ext (ext ρ0 rest) (.fork (irnSAgent adm prep q) s)) (irnSStepBody q)
          (.fork (.fork .leaf r) (irnEncode es sf)) _ :=
        irpForkEC
          (irpForkEC (EvC.const _)
            (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) hq))
          (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
            ih)
      have hb : EvC (ext (ext ρ0 (irnSAgent adm prep q)) (.fork (.stem rest) s))
          (irnSBody adm prep q) (.fork (.fork .leaf r) (irnEncode es sf)) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tstem (lam_cost (gcAbs_cost (ext ρ0 rest) (irnSStepBody q)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hs)
      exact (irnFixC (B := irnSBody adm prep q) hb).cast (by omega)
  | @update rcv rest s a s' sf es A P c ha hp _ ih =>
      have hU : EvC (ext (ext (ext ρ0 rcv) rest) (.fork (irnSAgent adm prep q) s))
          (irnSUpdBody adm prep)
          (.fork (.stem (irnStatusTree (irnAccepted a))) (irnEncode es sf)) _ :=
        irpForkEC
          (EvC.app (EvC.const _)
            (EvC.app (EvC.const _)
              (EvC.app (EvC.const _) (EvC.var (some (some none))) ha)
              (irnStatusC a))
            (EvalC.leaf _))
          (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (irpForkEC (EvC.var (some none))
              (EvC.app (EvC.const _)
                (irpForkEC (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _))
                  (EvC.var (some (some none))))
                hp))
            ih)
      have hb : EvC (ext (ext ρ0 (irnSAgent adm prep q)) (.fork (.fork rcv rest) s))
          (irnSBody adm prep q)
          (.fork (.stem (irnStatusTree (irnAccepted a))) (irnEncode es sf)) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tfork
              (lam_cost (gcAbs_cost (ext ρ0 rcv) (Expr.abs (irnSUpdBody adm prep))))
              (lam_cost (gcAbs_cost (ext (ext ρ0 rcv) rest) (irnSUpdBody adm prep)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hU)
      exact (irnFixC (B := irnSBody adm prep q) hb).cast (by omega)

/-- **Generic status contract.** Exact run, unique output and count, and the
output decodes to exactly the trajectory's events and final state. -/
theorem irnSAgent_exact {adm prep q msgs s sf : Tree} {es : List irnEvent} {c : Nat}
    (h : irnSRun adm prep q msgs s es sf c) :
    EvalC (irnSAgent adm prep q) (.fork msgs s) (irnEncode es sf) c ∧
    (∀ out m, EvalC (irnSAgent adm prep q) (.fork msgs s) out m →
      out = irnEncode es sf ∧ m = c) ∧
    irnDecode (irnEncode es sf) = some (es, sf) := by
  refine ⟨irnSAgentC h, fun out m h' => ?_, irnDecode_encode es sf⟩
  obtain ⟨e1, e2⟩ := (irnSAgentC h).det h'
  exact ⟨e1.symm, e2.symm⟩

/-! ## Product instance: status agrees with the actual receiver -/

/-- The actual compiled admission tree on EVERY raw received tree, exactly. -/
theorem irnAdmissionC (rcv : Tree) :
    ∃ A, EvalC irpProductAdmission rcv (irnAdmitRaw rcv) (A + 18) := by
  obtain ⟨_, A, hA⟩ := gcRunC_of_run (irnAdmitRaw_run rcv)
  refine ⟨A, ?_⟩
  rw [irpProductAdmission,
    fxEntry_eq (show irpProductProgram[11]? = some irpProductAdmitBody from rfl)]
  exact gcEntry (gcSim hA)

/-- Rejected status ⇒ the receiver returns the old state byte-for-byte;
accepted status ⇒ it installs the admitted package under the old guard. -/
theorem irnStatus_receiver (s0 rcv : Tree) :
    (irnAccepted (irnAdmitRaw rcv) = false → irnRecvResult s0 rcv = s0) ∧
    (irnAccepted (irnAdmitRaw rcv) = true →
      ∃ ast exe, irnAdmitRaw rcv = .fork ast exe ∧
        irnRecvResult s0 rcv = .fork (irnGuard s0) (.fork ast exe)) := by
  cases h : irnAdmitRaw rcv with
  | leaf => exact ⟨fun _ => by simp only [irnRecvResult, h], fun hc => by simp [irnAccepted] at hc⟩
  | stem u => exact ⟨fun _ => by simp only [irnRecvResult, h], fun hc => by simp [irnAccepted] at hc⟩
  | fork ast exe =>
      exact ⟨fun hc => by simp [irnAccepted] at hc,
        fun _ => ⟨ast, exe, rfl, by simp only [irnRecvResult, h]⟩⟩

def irnSMsg (ns : List Nat) (n : Nat) : Tree :=
  .fork (irpEnvBytes ns)
    (irs14TmCode (.pair (irpNatSource irpUsedFamily) (irpNatSource (irpActiveFold n))))

theorem irnSMsg_admit (ns : List Nat) (n : Nat) (ha : irpNatNeed irpUsedFamily ≤ ns.length)
    (hb : irpNatNeed (irpActiveFold n) ≤ ns.length) :
    irnAdmitRaw (irnSMsg ns n) = irpProductPacket ns irpUsedFamily (irpActiveFold n) :=
  irpProductResult_valid ns irpUsedFamily (irpActiveFold n) ha hb

/-- Install `[2]`; query; corrupted environment; query; reinstall `[2]` over
the identical state; query; install `[8]` (same source, new environment);
query; end. -/
def irnSStream (n : Nat) : Tree :=
  .fork (irnSMsg [2] n) (.stem (.fork (irnBenchBadReceived n) (.stem
    (.fork (irnSMsg [2] n) (.stem (.fork (irnSMsg [8] n) (.stem .leaf)))))))

def irnSObs (ns : List Nat) (head n : Nat) : Tree :=
  .fork (num head) (num (irpNatValue (irpCloseValues ns (fun _ => 0)) (irpActiveFold n)))

def irnSEvents (n : Nat) : List irnEvent :=
  [.update true, .query (irnSObs [2] 5 n), .update false, .query (irnSObs [2] 5 n),
    .update true, .query (irnSObs [2] 5 n), .update true, .query (irnSObs [8] 11 n)]

/-- **Status benchmark, components exported.** The second `[2]` install starts
and ends at the same state `s1` and is reported accepted: status comes from
the admission run, not from a state comparison. -/
theorem irnStatus_bench (p old : Tree) (n : Nat) :
    ∃ A₂ Ab A₈ P₁ R P₂ P₈ E₂ E₈,
      EvalC irpProductAdmission (irnSMsg [2] n)
        (irpProductPacket [2] irpUsedFamily (irpActiveFold n)) A₂ ∧
      EvalC irpProductAdmission (irnBenchBadReceived n) .leaf Ab ∧
      EvalC irpProductAdmission (irnSMsg [8] n)
        (irpProductPacket [8] irpUsedFamily (irpActiveFold n)) A₈ ∧
      EvalC irpProductReceiver (.fork (.fork p old) (irnSMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) P₁ ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnBenchBadReceived n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) R ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) P₂ ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [8] n))
        (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) P₈ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
        (irnSObs [2] 5 n) E₂ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))
        (irnSObs [8] 11 n) E₈ ∧
      EvalC (irnSAgent irpProductAdmission irpProductReceiver irpProductQuery)
        (.fork (irnSStream n) (.fork p old))
        (irnEncode (irnSEvents n) (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))
        (2 * A₂ + Ab + A₈ + P₁ + R + P₂ + P₈ + 3 * E₂ + E₈ + 4138) ∧
      (∀ out m, EvalC (irnSAgent irpProductAdmission irpProductReceiver irpProductQuery)
          (.fork (irnSStream n) (.fork p old)) out m →
        out = irnEncode (irnSEvents n)
          (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) ∧
        m = 2 * A₂ + Ab + A₈ + P₁ + R + P₂ + P₈ + 3 * E₂ + E₈ + 4138) ∧
      irnDecode (irnEncode (irnSEvents n)
          (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))) =
        some (irnSEvents n, .fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  -- admissions: the actual compiled admission tree
  obtain ⟨A₂', hA₂⟩ := irnAdmissionC (irnSMsg [2] n)
  rw [irnSMsg_admit [2] n ha₂ hb₂] at hA₂
  obtain ⟨A₈', hA₈⟩ := irnAdmissionC (irnSMsg [8] n)
  rw [irnSMsg_admit [8] n ha₈ hb₈] at hA₈
  obtain ⟨Ab', hAb⟩ := irnAdmissionC (irnBenchBadReceived n)
  rw [irnBench_badEnv_rejected] at hAb
  -- receiver runs, each on the state actually reached
  have hv₁ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₂ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₈ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  obtain ⟨P₁, hP₁⟩ := hv₁.cost
  obtain ⟨P₂, hP₂⟩ := hv₂.cost
  obtain ⟨P₈, hP₈⟩ := hv₈.cost
  obtain ⟨R', hR⟩ := irnRecv_counted (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
    (irnBenchBadReceived n)
  rw [irnRecv_reject (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
    (irnBenchBadReceived n) (fun ast exe h => by rw [irnBench_badEnv_rejected] at h; cases h)] at hR
  -- queries of the returned states
  have hq₂ := (irpProductReturned_query p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂ hv₁).2
  have hq₈ := (irpProductReturned_query p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈ hv₈).2
  rw [irpUsedFamily_values.1] at hq₂
  rw [irpUsedFamily_values.2] at hq₈
  obtain ⟨E₂, hE₂⟩ := hq₂.cost
  obtain ⟨E₈, hE₈⟩ := hq₈.cost
  have s₂ : irnStatusCost (irpProductPacket [2] irpUsedFamily (irpActiveFold n)) = 3 := rfl
  have s₈ : irnStatusCost (irpProductPacket [8] irpUsedFamily (irpActiveFold n)) = 3 := rfl
  have sb : irnStatusCost Tree.leaf = 1 := rfl
  have hrun := irnSAgentC ((irnSRun.update hA₂ hP₁ (irnSRun.query hE₂
    (irnSRun.update hAb hR (irnSRun.query hE₂
      (irnSRun.update hA₂ hP₂ (irnSRun.query hE₂
        (irnSRun.update hA₈ hP₈ (irnSRun.query hE₈ (irnSRun.done _))))))))).cast
    (c' := 2 * (A₂' + 18) + (Ab' + 18) + (A₈' + 18) + P₁ + (R' + 18) + P₂ + P₈ + 3 * E₂ + E₈ + 4138)
    (by omega))
  refine ⟨A₂' + 18, Ab' + 18, A₈' + 18, P₁, R' + 18, P₂, P₈, E₂, E₈,
    hA₂, hAb, hA₈, hP₁, hR, hP₂, hP₈, hE₂, hE₈, hrun, fun out m h => ?_, irnDecode_encode _ _⟩
  obtain ⟨e1, e2⟩ := hrun.det h
  exact ⟨e1.symm, e2.symm⟩

end TreeCalculus
