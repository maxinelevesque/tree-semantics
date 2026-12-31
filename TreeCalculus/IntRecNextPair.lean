/-
# One admission run: a receiver returning status and next state together

Source draft (Item06 lane 3, response to Status review T2/T6/T7, 17 November
2026). NOT COMPILED. Imports only the reviewed, compiled `IntRecNextStatus`
(with Runtime and Loop beneath it). No earlier byte or policy changes: the
accepted parser, compiler, closing and admission bodies are reused unchanged.

**Receiver.** `irnPairReceiver` is the accepted product FO program with ONE
new body appended at index 13. On `fork s0 rcv` it calls the accepted
admission body once and executes one `case` on its actual result:

* `leaf`/`stem` (rejected): return `fork leaf s0`, the old state unchanged;
* `fork ast exe` (accepted): return `fork (stem leaf) (fork guard (fork ast exe))`.

The status is read from the executed branch, not from a state comparison and
not from a host classification.

**Exact composition from one admission run** (`irnRecv_components`, every raw
`s0`, `rcv`). With `A` the FO weight of that single admission run:

* the accepted admission tree costs `A + 18`;
* the accepted receiver costs `A + irnOldC + 18`;
* the pair receiver costs `A + irnPairC + 18`;
* `irnPairC = irnOldC + 18` (rejected) or `+ 27` (accepted);
* both constants depend on the old state only through its constructor shape,
  hence `irnRecv_count_indep`: receiver counts on fork-shaped states agree for
  any guard and old package.

`irnPair_agree`: any run of the pair receiver returns exactly the status of
the actual admission result and the accepted receiver's next state. A
rejected status retains the old state byte-for-byte; an accepted status
installs the admitted package under the old guard.

**Agent.** `irnPAgent pr q` consumes the actual pair once through a fixed
continuation. Same message format and same tagged output grammar as
`irnSAgent` (`irnEncode`). Counts: end 148, query `E + 292`, update `P + 616`.

**Benchmark** `irnPair_bench`: the same stream, initial state, events and
final state as `irnStatus_bench`. It exports every admission, accepted-receiver,
pair-receiver and query run on the actual states, and both agents' exact runs.
The difference is derived from the runs, not from bounds:
`status = pair + 2A₂ + Ab + A₈ + 331`, i.e. per update `A + 81` (accepted) or
`A + 88` (rejected) more in the double-validation agent, where `A` is the
same single admission weight on both sides.

Not proved: raw-stream totality (queries), a converse, a physical speedup,
authentication or replay semantics, state-dependent transformation. The
comparison is in `EvalC` rule counts for this stream only.
-/
import TreeCalculus.IntRecNextStatus

namespace TreeCalculus
open Tree Expr

/-! ## The pair receiver: one admission call, one executed branch -/

theorem irnGcRunC_append {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gcRunC P env e r k n) (Q : List FO) : gcRunC (P ++ Q) env e r k n := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih ih' => exact .fork ih ih'
  | caseLeaf _ _ ih ih' => exact .caseLeaf ih ih'
  | caseStem _ _ ih ih' => exact .caseStem ih ih'
  | caseFork _ _ ih ih' => exact .caseFork ih ih'
  | call _ hP _ ih ih' => exact .call ih (irpGet_append _ _ _ _ hP) ih'

/-- On `fork s0 rcv`: one admission call (index 11), then one executed case. -/
def irnPairBody : FO := .case (.var 0) .leaf .leaf
  (.case (.call 11 (.var 0)) (.fork .leaf (.var 1)) (.fork .leaf (.var 2))
    (.fork (.stem .leaf) (.fork (.case (.var 3) .leaf .leaf (.var 1)) (.fork (.var 1) (.var 0)))))

def irnPairProgram : List FO := irpProductProgram ++ [irnPairBody]
def irnPairReceiver : Tree := fxEntry irnPairProgram 13

def irnPairResult (s0 rcv : Tree) : Tree :=
  .fork (irnStatusTree (irnAccepted (irnAdmitRaw rcv))) (irnRecvResult s0 rcv)

/-- Old-state shape cost of reading the guard. -/
def irnGuardC : Tree → Nat
  | .leaf => 86
  | .stem _ => 190
  | .fork _ _ => 515

/-- FO weight of the accepted receive body beyond its admission call. -/
def irnOldC (s0 a : Tree) : Nat :=
  match a with
  | .leaf => 690
  | .stem _ => 808
  | .fork _ _ => irnGuardC s0 + 1140

/-- FO weight of the pair body beyond its admission call. -/
def irnPairC (s0 a : Tree) : Nat :=
  match a with
  | .leaf => 708
  | .stem _ => 826
  | .fork _ _ => irnGuardC s0 + 1167

theorem irnPairC_eq (s0 a : Tree) :
    irnPairC s0 a = irnOldC s0 a + (if irnAccepted a then 27 else 18) := by
  cases a <;> simp [irnPairC, irnOldC, irnAccepted] <;> omega

theorem irnOldRecv_gc (s0 rcv : Tree) {kA A : Nat}
    (hA : gcRunC irpProductProgram [rcv] irpProductAdmitBody (irnAdmitRaw rcv) kA A) :
    ∃ k, gcRunC irpProductProgram [.fork s0 rcv] irpProductReceiveBody (irnRecvResult s0 rcv) k
      (A + irnOldC s0 (irnAdmitRaw rcv)) := by
  cases h : irnAdmitRaw rcv with
  | leaf =>
      rw [h] at hA
      simp only [irnRecvResult, h]
      exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseLeaf (.call (.var rfl) rfl hA) (.var rfl)))
        (by simp only [irnOldC] <;> omega)⟩
  | stem u =>
      rw [h] at hA
      simp only [irnRecvResult, h]
      exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseStem (.call (.var rfl) rfl hA) (.var rfl)))
        (by simp only [irnOldC] <;> omega)⟩
  | fork ast exe =>
      rw [h] at hA
      simp only [irnRecvResult, h]
      cases s0 with
      | leaf =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.caseLeaf (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))))
            (by simp only [irnOldC, irnGuardC] <;> omega)⟩
      | stem t =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.caseStem (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))))
            (by simp only [irnOldC, irnGuardC] <;> omega)⟩
      | fork g o =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.caseFork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl)))))
            (by simp only [irnOldC, irnGuardC] <;> omega)⟩

theorem irnPairRecv_gc (s0 rcv : Tree) {kA A : Nat}
    (hA : gcRunC irnPairProgram [rcv] irpProductAdmitBody (irnAdmitRaw rcv) kA A) :
    ∃ k, gcRunC irnPairProgram [.fork s0 rcv] irnPairBody (irnPairResult s0 rcv) k
      (A + irnPairC s0 (irnAdmitRaw rcv)) := by
  cases h : irnAdmitRaw rcv with
  | leaf =>
      rw [h] at hA
      simp only [irnPairResult, irnRecvResult, h]
      exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseLeaf (.call (.var rfl) rfl hA)
        (.fork .leaf (.var rfl)))) (by simp only [irnPairC] <;> omega)⟩
  | stem u =>
      rw [h] at hA
      simp only [irnPairResult, irnRecvResult, h]
      exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseStem (.call (.var rfl) rfl hA)
        (.fork .leaf (.var rfl)))) (by simp only [irnPairC] <;> omega)⟩
  | fork ast exe =>
      rw [h] at hA
      simp only [irnPairResult, irnRecvResult, h]
      cases s0 with
      | leaf =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.stem .leaf)
              (.fork (.caseLeaf (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))))))
            (by simp only [irnPairC, irnGuardC] <;> omega)⟩
      | stem t =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.stem .leaf)
              (.fork (.caseStem (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))))))
            (by simp only [irnPairC, irnGuardC] <;> omega)⟩
      | fork g o =>
          exact ⟨_, irpGCCast (.caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hA)
            (.fork (.stem .leaf)
              (.fork (.caseFork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl))))))
            (by simp only [irnPairC, irnGuardC] <;> omega)⟩

/-- **One admission run, three exact counts**, for every raw old state and
received tree. `A` is the FO weight of the single admission run. -/
theorem irnRecv_components (s0 rcv : Tree) :
    ∃ A,
      EvalC irpProductAdmission rcv (irnAdmitRaw rcv) (A + 18) ∧
      EvalC irpProductReceiver (.fork s0 rcv) (irnRecvResult s0 rcv)
        (A + irnOldC s0 (irnAdmitRaw rcv) + 18) ∧
      EvalC irnPairReceiver (.fork s0 rcv) (irnPairResult s0 rcv)
        (A + irnPairC s0 (irnAdmitRaw rcv) + 18) := by
  obtain ⟨_, A, hA⟩ := gcRunC_of_run (irnAdmitRaw_run rcv)
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [irpProductAdmission,
      fxEntry_eq (show irpProductProgram[11]? = some irpProductAdmitBody from rfl)]
    exact gcEntry (gcSim hA)
  · obtain ⟨k, hk⟩ := irnOldRecv_gc s0 rcv hA
    rw [irpProductReceiver,
      fxEntry_eq (show irpProductProgram[12]? = some irpProductReceiveBody from rfl)]
    exact gcEntry (gcSim hk)
  · obtain ⟨k, hk⟩ := irnPairRecv_gc s0 rcv (irnGcRunC_append hA [irnPairBody])
    rw [irnPairReceiver, fxEntry_eq (show irnPairProgram[13]? = some irnPairBody from rfl)]
    exact gcEntry (gcSim hk)

/-- **Status/receiver agreement on the executed run.** Whatever the actual
pair receiver returns on `fork s0 rcv` is the status of the actual admission
result together with the accepted receiver's next state. -/
theorem irnPair_agree {s0 rcv st s' : Tree} {m : Nat}
    (h : EvalC irnPairReceiver (.fork s0 rcv) (.fork st s') m) :
    st = irnStatusTree (irnAccepted (irnAdmitRaw rcv)) ∧ s' = irnRecvResult s0 rcv ∧
    (st = .leaf → s' = s0) ∧
    (st = .stem .leaf → ∃ ast exe, irnAdmitRaw rcv = .fork ast exe ∧
      s' = .fork (irnGuard s0) (.fork ast exe)) := by
  obtain ⟨A, -, -, hP⟩ := irnRecv_components s0 rcv
  have e := (hP.det h).1
  simp only [irnPairResult] at e
  injection e with e1 e2
  subst e1
  subst e2
  refine ⟨rfl, rfl, fun hst => ?_, fun hst => ?_⟩
  · cases hb : irnAccepted (irnAdmitRaw rcv) with
    | false => exact (irnStatus_receiver s0 rcv).1 hb
    | true => rw [hb] at hst; simp [irnStatusTree] at hst
  · cases hb : irnAccepted (irnAdmitRaw rcv) with
    | true => exact (irnStatus_receiver s0 rcv).2 hb
    | false => rw [hb] at hst; simp [irnStatusTree] at hst

/-- Receiver counts on fork-shaped old states do not depend on the guard or
the old package (X1/T6 for counts, fork-shaped states). -/
theorem irnRecv_count_indep {p X p' Y rcv r r' : Tree} {m m' : Nat}
    (h : EvalC irpProductReceiver (.fork (.fork p X) rcv) r m)
    (h' : EvalC irpProductReceiver (.fork (.fork p' Y) rcv) r' m') : m = m' := by
  obtain ⟨A, hA, hO, -⟩ := irnRecv_components (.fork p X) rcv
  obtain ⟨A', hA', hO', -⟩ := irnRecv_components (.fork p' Y) rcv
  have e1 := (hA.det hA').2
  have e2 := (hO.det h).2
  have e3 := (hO'.det h').2
  have e4 : irnOldC (.fork p X) (irnAdmitRaw rcv) = irnOldC (.fork p' Y) (irnAdmitRaw rcv) := by
    cases irnAdmitRaw rcv <;> rfl
  omega

/-! ## The pair-consuming agent -/

/-- Continuation on `fork (fork p rest) (fork st s')` with `p = fork self s`:
emit `stem st`, then recur on `fork rest s'`. -/
def irnPContBody : Expr (Option Empty) :=
  r15CodeForkE
    (.app (.const .leaf) (.app (.const fstT) (.app (.const sndT) (.var none))))
    (.app (.app (.const fstT) (.app (.const fstT) (.app (.const fstT) (.var none))))
      (r15CodeForkE (.app (.const sndT) (.app (.const fstT) (.var none)))
        (.app (.const sndT) (.app (.const sndT) (.var none)))))
def irnPCont : Tree := lam ρ0 irnPContBody

/-- Update arm: run `pr` ONCE on `fork s rcv`, pass the pair to the continuation. -/
def irnPUpdBody (pr : Tree) : Expr (Option (Option (Option Empty))) :=
  .app (.const irnPCont)
    (r15CodeForkE (r15CodeForkE (.var none) (.var (some none)))
      (.app (.const pr) (r15CodeForkE (.app (.const sndT) (.var none)) (.var (some (some none))))))
def irnPUpd (pr : Tree) : Tree := lam ρ0 (Expr.abs (Expr.abs (irnPUpdBody pr)))

def irnPTri (pr q : Tree) : Tree := .fork (.fork irnSEnd (irnSStep q)) (irnPUpd pr)

def irnPBody (pr q : Tree) : Expr (Option (Option Empty)) :=
  .app (.app (.const (irnPTri pr q)) (.app (.const fstT) (.var none)))
    (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none)))

def irnPAgent (pr q : Tree) : Tree := fxFix (lam ρ0 (Expr.abs (irnPBody pr q)))

theorem irnPContBody_overhead : overhead irnPContBody = 43 := by
  first | rfl | (simp [irnPContBody, r15CodeForkE, overhead]; done)
theorem irnPBody_overhead (pr q : Tree) : overhead (irnPBody pr q) = 19 := by
  first | rfl | (simp [irnPBody, r15CodeForkE, overhead]; done)
theorem irnPBody_absCost (pr q : Tree) : gcAbsCost (irnPBody pr q) = 19 := by
  first | rfl | (simp [irnPBody, r15CodeForkE, gcAbsCost]; done)
theorem irnPBody_absOverhead (pr q : Tree) : overhead (Expr.abs (irnPBody pr q)) = 42 := by
  first | rfl | (simp [irnPBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnPUpdBody_overhead (pr : Tree) : overhead (irnPUpdBody pr) = 25 := by
  first | rfl | (simp [irnPUpdBody, r15CodeForkE, overhead]; done)
theorem irnPUpdBody_absCost (pr : Tree) : gcAbsCost (irnPUpdBody pr) = 29 := by
  first | rfl | (simp [irnPUpdBody, r15CodeForkE, gcAbsCost]; done)
theorem irnPUpdBody_absOverhead (pr : Tree) : overhead (Expr.abs (irnPUpdBody pr)) = 62 := by
  first | rfl | (simp [irnPUpdBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnPUpdBody_absAbsCost (pr : Tree) : gcAbsCost (Expr.abs (irnPUpdBody pr)) = 88 := by
  first | rfl | (simp [irnPUpdBody, r15CodeForkE, gcAbsCost, Expr.abs]; done)
theorem irnPUpdBody_absAbsOverhead (pr : Tree) :
    overhead (Expr.abs (Expr.abs (irnPUpdBody pr))) = 180 := by
  first | rfl | (simp [irnPUpdBody, r15CodeForkE, overhead, Expr.abs]; done)

/-- Trajectory: actual runs of `pr` and `q` on reached states; the update
event is the status component that `pr` actually returned. -/
inductive irnPRun (pr q : Tree) : Tree → Tree → List irnEvent → Tree → Nat → Prop where
  | done (s : Tree) : irnPRun pr q .leaf s [] s 148
  | query {rest s r sf : Tree} {es : List irnEvent} {E c : Nat} :
      EvalC q s r E → irnPRun pr q rest s es sf c →
      irnPRun pr q (.stem rest) s (.query r :: es) sf (c + E + 292)
  | update {rcv rest s s' sf : Tree} {es : List irnEvent} {b : Bool} {P c : Nat} :
      EvalC pr (.fork s rcv) (.fork (irnStatusTree b) s') P → irnPRun pr q rest s' es sf c →
      irnPRun pr q (.fork rcv rest) s (.update b :: es) sf (c + P + 616)

theorem irnPRun.cast {pr q m s sf : Tree} {es : List irnEvent} {c c' : Nat}
    (h : irnPRun pr q m s es sf c) (e : c = c') : irnPRun pr q m s es sf c' := e ▸ h

theorem irnPAgentC {pr q msgs s sf : Tree} {es : List irnEvent} {c : Nat}
    (h : irnPRun pr q msgs s es sf c) :
    EvalC (irnPAgent pr q) (.fork msgs s) (irnEncode es sf) c := by
  have c0 := irnSEndBody_overhead
  have c1 := irnPBody_overhead pr q
  have c2 := irnPBody_absCost pr q
  have c3 := irnPBody_absOverhead pr q
  have c4 := irnSStepBody_overhead q
  have c5 := irnSStepBody_absCost q
  have c6 := irnSStepBody_absOverhead q
  have k0 := irnPContBody_overhead
  have u1 := irnPUpdBody_overhead pr
  have u2 := irnPUpdBody_absCost pr
  have u3 := irnPUpdBody_absOverhead pr
  have u4 := irnPUpdBody_absAbsCost pr
  have u5 := irnPUpdBody_absAbsOverhead pr
  induction h with
  | done s =>
      have hW : EvC (ext ρ0 (.fork (irnPAgent pr q) s)) irnSEndBody (.stem s) _ :=
        EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) (EvalC.leaf _)
      have hb : EvC (ext (ext ρ0 (irnPAgent pr q)) (.fork .leaf s)) (irnPBody pr q) (.stem s) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tleaf _ _ _))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hW)
      exact (irnFixC (B := irnPBody pr q) hb).cast (by omega)
  | @query rest s r sf es E c hq _ ih =>
      have hs : EvC (ext (ext ρ0 rest) (.fork (irnPAgent pr q) s)) (irnSStepBody q)
          (.fork (.fork .leaf r) (irnEncode es sf)) _ :=
        irpForkEC
          (irpForkEC (EvC.const _)
            (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) hq))
          (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
            ih)
      have hb : EvC (ext (ext ρ0 (irnPAgent pr q)) (.fork (.stem rest) s)) (irnPBody pr q)
          (.fork (.fork .leaf r) (irnEncode es sf)) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tstem (lam_cost (gcAbs_cost (ext ρ0 rest) (irnSStepBody q)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hs)
      exact (irnFixC (B := irnPBody pr q) hb).cast (by omega)
  | @update rcv rest s s' sf es b P c hp _ ih =>
      have hC : EvC (ext ρ0 (.fork (.fork (.fork (irnPAgent pr q) s) rest)
            (.fork (irnStatusTree b) s'))) irnPContBody
          (.fork (.stem (irnStatusTree b)) (irnEncode es sf)) _ :=
        irpForkEC
          (EvC.app (EvC.const _)
            (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) (gcFst _ _))
            (EvalC.leaf _))
          (EvC.app
            (EvC.app (EvC.const _)
              (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _)) (gcFst _ _))
              (gcFst _ _))
            (irpForkEC
              (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _)) (gcSnd _ _))
              (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) (gcSnd _ _)))
            ih)
      have hU : EvC (ext (ext (ext ρ0 rcv) rest) (.fork (irnPAgent pr q) s)) (irnPUpdBody pr)
          (.fork (.stem (irnStatusTree b)) (irnEncode es sf)) _ :=
        EvC.app (EvC.const _)
          (irpForkEC (irpForkEC (EvC.var none) (EvC.var (some none)))
            (EvC.app (EvC.const _)
              (irpForkEC (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _))
                (EvC.var (some (some none))))
              hp))
          (lam_cost hC)
      have hb : EvC (ext (ext ρ0 (irnPAgent pr q)) (.fork (.fork rcv rest) s)) (irnPBody pr q)
          (.fork (.stem (irnStatusTree b)) (irnEncode es sf)) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tfork
              (lam_cost (gcAbs_cost (ext ρ0 rcv) (Expr.abs (irnPUpdBody pr))))
              (lam_cost (gcAbs_cost (ext (ext ρ0 rcv) rest) (irnPUpdBody pr)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hU)
      exact (irnFixC (B := irnPBody pr q) hb).cast (by omega)

theorem irnPAgent_exact {pr q msgs s sf : Tree} {es : List irnEvent} {c : Nat}
    (h : irnPRun pr q msgs s es sf c) :
    EvalC (irnPAgent pr q) (.fork msgs s) (irnEncode es sf) c ∧
    (∀ out m, EvalC (irnPAgent pr q) (.fork msgs s) out m → out = irnEncode es sf ∧ m = c) ∧
    irnDecode (irnEncode es sf) = some (es, sf) := by
  refine ⟨irnPAgentC h, fun out m h' => ?_, irnDecode_encode es sf⟩
  obtain ⟨e1, e2⟩ := (irnPAgentC h).det h'
  exact ⟨e1.symm, e2.symm⟩

/-! ## Product messages: components from one admission run -/

theorem irnGood_components (p X : Tree) (ns : List Nat) (n : Nat)
    (ha : irpNatNeed irpUsedFamily ≤ ns.length) (hb : irpNatNeed (irpActiveFold n) ≤ ns.length) :
    ∃ A,
      EvalC irpProductAdmission (irnSMsg ns n) (irpProductPacket ns irpUsedFamily (irpActiveFold n))
        (A + 18) ∧
      EvalC irpProductReceiver (.fork (.fork p X) (irnSMsg ns n))
        (.fork p (irpProductPacket ns irpUsedFamily (irpActiveFold n))) (A + 1655 + 18) ∧
      EvalC irnPairReceiver (.fork (.fork p X) (irnSMsg ns n))
        (.fork (.stem .leaf) (.fork p (irpProductPacket ns irpUsedFamily (irpActiveFold n))))
        (A + 1682 + 18) := by
  obtain ⟨A, h1, h2, h3⟩ := irnRecv_components (.fork p X) (irnSMsg ns n)
  have e1 := irnSMsg_admit ns n ha hb
  have e2 : irnRecvResult (.fork p X) (irnSMsg ns n) =
      .fork p (irpProductPacket ns irpUsedFamily (irpActiveFold n)) :=
    irnRecvResult_valid p X ns irpUsedFamily (irpActiveFold n) ha hb
  simp only [irnPairResult] at h3
  rw [e1] at h1 h2 h3
  rw [e2] at h2 h3
  exact ⟨A, h1, h2, h3⟩

theorem irnBad_components (s0 : Tree) (n : Nat) :
    ∃ A,
      EvalC irpProductAdmission (irnBenchBadReceived n) .leaf (A + 18) ∧
      EvalC irpProductReceiver (.fork s0 (irnBenchBadReceived n)) s0 (A + 690 + 18) ∧
      EvalC irnPairReceiver (.fork s0 (irnBenchBadReceived n)) (.fork .leaf s0) (A + 708 + 18) := by
  obtain ⟨A, h1, h2, h3⟩ := irnRecv_components s0 (irnBenchBadReceived n)
  have e2 : irnRecvResult s0 (irnBenchBadReceived n) = s0 :=
    irnRecv_reject s0 (irnBenchBadReceived n)
      (fun ast exe h => by rw [irnBench_badEnv_rejected] at h; cases h)
  simp only [irnPairResult] at h3
  rw [irnBench_badEnv_rejected] at h1 h2 h3
  rw [e2] at h2 h3
  exact ⟨A, h1, h2, h3⟩

/-- **Same stream, both agents, exact difference.** Stream, initial state,
events and final state are those of `irnStatus_bench`. Every admission,
receiver, pair-receiver and query run is exported on its actual state.
`A₂`, `Ab`, `A₈` are FO weights of the single admission runs; the reinstall's
admission run is the same run (by determinism). -/
theorem irnPair_bench (p old : Tree) (n : Nat) :
    ∃ A₂ Ab A₈ E₂ E₈,
      EvalC irpProductAdmission (irnSMsg [2] n)
        (irpProductPacket [2] irpUsedFamily (irpActiveFold n)) (A₂ + 18) ∧
      EvalC irpProductAdmission (irnBenchBadReceived n) .leaf (Ab + 18) ∧
      EvalC irpProductAdmission (irnSMsg [8] n)
        (irpProductPacket [8] irpUsedFamily (irpActiveFold n)) (A₈ + 18) ∧
      -- the pair receiver, one run per update, on the states actually reached
      EvalC irnPairReceiver (.fork (.fork p old) (irnSMsg [2] n))
        (.fork (.stem .leaf) (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))))
        (A₂ + 1682 + 18) ∧
      EvalC irnPairReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnBenchBadReceived n))
        (.fork .leaf (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))) (Ab + 708 + 18) ∧
      EvalC irnPairReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [2] n))
        (.fork (.stem .leaf) (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))))
        (A₂ + 1682 + 18) ∧
      EvalC irnPairReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [8] n))
        (.fork (.stem .leaf) (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))
        (A₈ + 1682 + 18) ∧
      -- the accepted receiver on the same inputs, same admission weights
      EvalC irpProductReceiver (.fork (.fork p old) (irnSMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (A₂ + 1655 + 18) ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnBenchBadReceived n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (Ab + 690 + 18) ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (A₂ + 1655 + 18) ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnSMsg [8] n))
        (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) (A₈ + 1655 + 18) ∧
      -- the following queries, on the actual returned states
      EvalC irpProductQuery (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
        (irnSObs [2] 5 n) E₂ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))
        (irnSObs [8] 11 n) E₈ ∧
      -- one-admission agent
      EvalC (irnPAgent irnPairReceiver irpProductQuery) (.fork (irnSStream n) (.fork p old))
        (irnEncode (irnSEvents n) (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))
        (2 * A₂ + Ab + A₈ + 3 * E₂ + E₈ + 9606) ∧
      -- double-validation agent, same input and same output
      EvalC (irnSAgent irpProductAdmission irpProductReceiver irpProductQuery)
        (.fork (irnSStream n) (.fork p old))
        (irnEncode (irnSEvents n) (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))
        (4 * A₂ + 2 * Ab + 2 * A₈ + 3 * E₂ + E₈ + 9937) ∧
      4 * A₂ + 2 * Ab + 2 * A₈ + 3 * E₂ + E₈ + 9937 =
        (2 * A₂ + Ab + A₈ + 3 * E₂ + E₈ + 9606) + (2 * A₂ + Ab + A₈ + 331) ∧
      (∀ out m, EvalC (irnPAgent irnPairReceiver irpProductQuery)
          (.fork (irnSStream n) (.fork p old)) out m →
        out = irnEncode (irnSEvents n)
          (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) ∧
        m = 2 * A₂ + Ab + A₈ + 3 * E₂ + E₈ + 9606) := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  obtain ⟨A₂, hd₁, ho₁, hp₁⟩ := irnGood_components p old [2] n ha₂ hb₂
  obtain ⟨Ab, hdb, hob, hpb⟩ :=
    irnBad_components (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) n
  obtain ⟨A₂', hd₂, ho₂, hp₂⟩ :=
    irnGood_components p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)) [2] n ha₂ hb₂
  obtain ⟨A₈, hd₈, ho₈, hp₈⟩ :=
    irnGood_components p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)) [8] n ha₈ hb₈
  have eA : A₂' = A₂ := by have := (hd₁.det hd₂).2; omega
  rw [eA] at hd₂ ho₂ hp₂
  have hv₁ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₈ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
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
  have hPair := irnPAgentC ((irnPRun.update (b := true) hp₁ (irnPRun.query hE₂
    (irnPRun.update (b := false) hpb (irnPRun.query hE₂
      (irnPRun.update (b := true) hp₂ (irnPRun.query hE₂
        (irnPRun.update (b := true) hp₈ (irnPRun.query hE₈ (irnPRun.done _))))))))).cast
    (c' := 2 * A₂ + Ab + A₈ + 3 * E₂ + E₈ + 9606) (by omega))
  have hStat := irnSAgentC ((irnSRun.update hd₁ ho₁ (irnSRun.query hE₂
    (irnSRun.update hdb hob (irnSRun.query hE₂
      (irnSRun.update hd₂ ho₂ (irnSRun.query hE₂
        (irnSRun.update hd₈ ho₈ (irnSRun.query hE₈ (irnSRun.done _))))))))).cast
    (c' := 4 * A₂ + 2 * Ab + 2 * A₈ + 3 * E₂ + E₈ + 9937) (by omega))
  refine ⟨A₂, Ab, A₈, E₂, E₈, hd₁, hdb, hd₈, hp₁, hpb, hp₂, hp₈, ho₁, hob, ho₂, ho₈, hE₂, hE₈,
    hPair, hStat, by omega, fun out m h => ?_⟩
  obtain ⟨e1, e2⟩ := hPair.det h
  exact ⟨e1.symm, e2.symm⟩

end TreeCalculus
