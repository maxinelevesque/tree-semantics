/-
# A standalone received-code installation and subsequent query

UNCOMPILED draft. Received data is a finite Nat environment and an unpaired
open AST. The actual tree program validates that environment, derives its
depth, gates/transforms/compiles the AST, closes BOTH returned slots with that
same environment, and installs the actual returned package. A subsequent
query projects its executable from actual returned state and invokes it.
Rejection returns the prior state byte-for-byte. The protected observation
is an independently specified source-number function; an arbitrary protected
state component is also preserved.

Not proved here. This is an honest standalone receiver, not Item2 checker
admission of arbitrary generated programs. No physical transport/heap bound,
speedup from subtracting upper bounds, categorical model or source FairBot
is claimed. Component evaluation counts are retained separately.
-/
import TreeCalculus.IntRecPushEnvironment

namespace TreeCalculus
open Tree Expr

def irpEnvBytes : List Nat → Tree
  | [] => .leaf
  | n :: ns => .fork (num n) (irpEnvBytes ns)

def irpEnvRead : Tree → Option (List Nat)
  | .leaf => some []
  | .stem _ => none
  | .fork n ns => if r15CodeIsNum n then
      (irpEnvRead ns).map (List.cons (irpUnary n)) else none

theorem irpEnvRead_complete (ns : List Nat) : irpEnvRead (irpEnvBytes ns) = some ns := by
  induction ns <;> simp_all [irpEnvBytes, irpEnvRead, r15CodeIsNum_num, irpUnary_num]

theorem irpEnvRead_sound (t : Tree) (ns : List Nat) (h : irpEnvRead t = some ns) :
    t = irpEnvBytes ns := by
  induction t generalizing ns with
  | leaf => simpa [irpEnvRead, irpEnvBytes] using congrArg irpEnvBytes (Option.some.inj h)
  | stem t ih => cases h
  | fork n t ihn iht =>
      cases hn : r15CodeIsNum n with
      | false => simp [irpEnvRead, hn] at h
      | true =>
          obtain ⟨i, rfl⟩ := (r15CodeIsNum_spec n).mp hn
          cases ht : irpEnvRead t with
          | none => simp [irpEnvRead, hn, ht] at h
          | some xs =>
              have he : i :: xs = ns := by simpa [irpEnvRead, hn, ht, irpUnary_num] using h
              subst ns
              simp only [irpEnvBytes, iht xs ht]

def irpEnvBody : FO := .case (.var 0) (.stem .leaf) .leaf
  (irpFOIf (.call 1 (.var 1))
    (.case (.call 7 (.var 0)) .leaf (.stem (.stem (.var 0))) .leaf) .leaf)

def irpCloseBody : FO := .case (.var 0) .leaf .leaf
  (.case (.var 1) (.var 0) .leaf
    (.case (.var 2) .leaf .leaf
      (.call 8 (.fork (.var 2)
        (.fork
          (.fork (irpFOConst (num 3))
            (.fork (.fork (irpFOConst (num 2)) (.fork (irpFOConst (irs14TyCode .nat)) (.var 1)))
              (.fork (irpFOConst (num 14)) (.var 3))))
          (irpFOApply (irpFOLam (.var 0)) (irpFOK (.var 3))))))))

def irpAdmitBody : FO := .case (.var 0) .leaf .leaf
  (.case (.call 7 (.var 1)) .leaf
    (.case (.call 3 (.fork (.var 0) (.var 1))) .leaf .leaf
      (.call 8 (.fork (.var 4) (.fork (.var 1) (.var 0))))) .leaf)

def irpReceiveBody : FO := .case (.var 0) .leaf .leaf
  (.case (.call 9 (.var 0)) (.var 1) (.var 2)
    (.fork (.case (.var 3) .leaf .leaf (.var 1)) (.fork (.var 1) (.var 0))))

def irpReceiverProgram : List FO :=
  irpProgram ++ [irpEnvBody, irpCloseBody, irpAdmitBody, irpReceiveBody]

def irpAdmission : Tree := fxEntry irpReceiverProgram 9
def irpReceiver : Tree := fxEntry irpReceiverProgram 10

theorem irpGet_append {α : Type} (P Q : List α) (i : Nat) (a : α)
    (h : P[i]? = some a) : (P ++ Q)[i]? = some a := by
  induction P generalizing i with
  | nil => simp at h
  | cons p P ih => cases i <;> simp_all

theorem irpRun_append {P env e r} (h : Run P env e r) (Q : List FO) :
    Run (P ++ Q) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem h ih => exact .stem ih
  | fork h h' ih ih' => exact .fork ih ih'
  | caseLeaf h h' ih ih' => exact .caseLeaf ih ih'
  | caseStem h h' ih ih' => exact .caseStem ih ih'
  | caseFork h h' ih ih' => exact .caseFork ih ih'
  | call h hP h' ih ih' => exact .call ih (irpGet_append _ _ _ _ hP) ih'

def irpDepthResult : Option (List Nat) → Tree
  | none => .leaf
  | some ns => .stem (num ns.length)

theorem irpEnv_run (t : Tree) :
    Run irpReceiverProgram [t] irpEnvBody (irpDepthResult (irpEnvRead t)) := by
  induction t with
  | leaf => exact .caseLeaf (.var rfl) (.stem .leaf)
  | stem t ih => exact .caseStem (.var rfl) .leaf
  | fork n ns ihn ihns =>
      apply Run.caseFork (.var rfl)
      cases hn : r15CodeIsNum n with
      | false =>
          simp only [irpEnvRead, hn, Bool.false_eq_true, ↓reduceIte, irpDepthResult]
          exact irpFOIf_no (.call (.var rfl) rfl
            (by
              simpa [hn, r15CodeBit, irpReceiverProgram] using
                irpRun_append (irpNum_run n) [irpEnvBody, irpCloseBody, irpAdmitBody, irpReceiveBody])) .leaf
      | true =>
          apply irpFOIf_yes (.call (.var rfl) rfl
            (by
              simpa [hn, r15CodeBit, irpReceiverProgram] using
                irpRun_append (irpNum_run n) [irpEnvBody, irpCloseBody, irpAdmitBody, irpReceiveBody]))
          cases hns : irpEnvRead ns with
          | none =>
              simp only [irpEnvRead, hn, ↓reduceIte, hns, Option.map_none, irpDepthResult]
              exact .caseLeaf (.call (.var rfl) rfl (by simpa [hns, irpDepthResult] using ihns)) .leaf
          | some xs =>
              simp only [irpEnvRead, hn, ↓reduceIte, hns, Option.map_some, irpDepthResult,
                List.length_cons, num]
              exact .caseStem (.call (.var rfl) rfl
                (by simpa [hns, irpDepthResult] using ihns)) (.stem (.stem (.var rfl)))

theorem irpClose_run (ns : List Nat) (ast exe : Tree) :
    Run irpReceiverProgram [.fork (irpEnvBytes ns) (.fork ast exe)] irpCloseBody
      (.fork (irpCloseAst ns ast) (irpCloseCode ns exe)) := by
  induction ns generalizing ast exe with
  | nil => exact .caseFork (.var rfl) (.caseLeaf (.var rfl) (.var rfl))
  | cons n ns ih =>
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.call (body := irpCloseBody) (a := .fork (irpEnvBytes ns)
        (.fork (irpWrapAst (num n) ast) (irpApply (irpLam exe) (irpK (num n)))))
      · irp_build
      · rfl
      · exact ih _ _

def irpAdmissionResult (env t : Tree) : Tree :=
  match irpEnvRead env with
  | none => .leaf
  | some ns => match irpRead ns.length t with
    | none => .leaf
    | some e => .fork
        (irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold e))))
        (irpCloseCode ns (irpNatCompile (irpNatFold e)))

theorem irpAdmit_run (env t : Tree) :
    Run irpReceiverProgram [.fork env t] irpAdmitBody (irpAdmissionResult env t) := by
  apply Run.caseFork (.var rfl)
  cases he : irpEnvRead env with
  | none =>
      simp only [irpAdmissionResult, he]
      exact .caseLeaf (.call (.var rfl) rfl (by simpa [he, irpDepthResult] using irpEnv_run env)) .leaf
  | some ns =>
      apply Run.caseStem (.call (.var rfl) rfl (by simpa [he, irpDepthResult] using irpEnv_run env))
      have hr := irpRun_append (irpRead_run t ns.length)
        [irpEnvBody, irpCloseBody, irpAdmitBody, irpReceiveBody]
      cases ht : irpRead ns.length t with
      | none =>
          simp only [irpAdmissionResult, he, ht]
          exact .caseLeaf (.call (.fork (.var rfl) (.var rfl)) rfl
            (by simpa [ht, irpResult, irpReceiverProgram] using hr)) .leaf
      | some e =>
          simp only [irpAdmissionResult, he, ht]
          apply Run.caseFork (.call (.fork (.var rfl) (.var rfl)) rfl
            (by simpa [ht, irpResult, irpPacket, irpReceiverProgram] using hr))
          have henv : env = irpEnvBytes ns := irpEnvRead_sound env ns he
          subst env
          exact .call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl (irpClose_run ns _ _)

theorem irpAdmission_exact (env t : Tree) :
    Eval irpAdmission (.fork env t) (irpAdmissionResult env t) := by
  obtain ⟨k, n, hn⟩ := gcRunC_of_run (irpAdmit_run env t)
  rw [irpAdmission, fxEntry_eq (show irpReceiverProgram[9]? = some irpAdmitBody from rfl)]
  exact (gcEntry (gcSim hn)).eval

def irpReceiveResult (state received : Tree) : Tree :=
  match received with
  | .fork env t => match irpAdmissionResult env t with
    | .fork ast exe => match state with
      | .fork guard _ => .fork guard (.fork ast exe)
      | _ => .fork .leaf (.fork ast exe)
    | _ => state
  | _ => state

/-- Rejection from the actual admission program preserves even an arbitrary
old state. Successful installation retains the actual returned package. -/
theorem irpReceive_run (state env t : Tree) :
    Run irpReceiverProgram [.fork state (.fork env t)] irpReceiveBody
      (irpReceiveResult state (.fork env t)) := by
  apply Run.caseFork (.var rfl)
  cases ha : irpAdmissionResult env t with
  | leaf =>
      simp only [irpReceiveResult, ha]
      exact .caseLeaf (.call (.var rfl) rfl (by simpa [ha] using irpAdmit_run env t)) (.var rfl)
  | stem a =>
      simp only [irpReceiveResult, ha]
      exact .caseStem (.call (.var rfl) rfl (by simpa [ha] using irpAdmit_run env t)) (.var rfl)
  | fork ast exe =>
      simp only [irpReceiveResult, ha]
      apply Run.caseFork (.call (.var rfl) rfl (by simpa [ha] using irpAdmit_run env t))
      cases state with
      | leaf => exact .fork (.caseLeaf (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))
      | stem s => exact .fork (.caseStem (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))
      | fork p old => exact .fork (.caseFork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl))

theorem irpReceiver_exact (state env t : Tree) :
    Eval irpReceiver (.fork state (.fork env t)) (irpReceiveResult state (.fork env t)) := by
  obtain ⟨k, n, hn⟩ := gcRunC_of_run (irpReceive_run state env t)
  rw [irpReceiver, fxEntry_eq (show irpReceiverProgram[10]? = some irpReceiveBody from rfl)]
  exact (gcEntry (gcSim hn)).eval

def irpQueryBody : Expr (Option Empty) :=
  .app (.app (.const sndT) (.app (.const sndT) (.var none))) (.const .leaf)
def irpQuery : Tree := lam ρ0 irpQueryBody

theorem irpQuery_run {guard ast exe r : Tree} (h : Eval exe .leaf r) :
    Eval irpQuery (.fork guard (.fork ast exe)) r :=
  lam_spec (.app (.app (.const _) (.app (.const _) (.var none) (sndT_eval _ _))
    (sndT_eval _ _)) (.const _) h)

theorem irpReceiver_rejection (state env t : Tree) (h : irpAdmissionResult env t = .leaf) :
    Eval irpReceiver (.fork state (.fork env t)) state := by
  simpa only [irpReceiveResult, h] using irpReceiver_exact state env t

/-- Subsequent query reads the ACTUAL returned state. Protected value is
specified before inspecting optimizer implementation or returned executable. -/
theorem irpReceiver_subsequent (guard old : Tree) (ns : List Nat) (e : irpNat)
    (hd : irpNatNeed e ≤ ns.length) {state' : Tree}
    (h : Eval irpReceiver
      (.fork (.fork guard old) (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))) state') :
    Eval fstT state' guard ∧
    Eval irpQuery state' (num (irpNatValue (irpCloseValues ns (fun _ => 0)) e)) := by
  have he := h.det (irpReceiver_exact (.fork guard old) (irpEnvBytes ns)
    (irs14TmCode (irpNatSource e)))
  have hs : state' = .fork guard
      (.fork (irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold e))))
        (irpCloseCode ns (irpNatCompile (irpNatFold e)))) := by
    simpa only [irpReceiveResult, irpAdmissionResult, irpEnvRead_complete,
      irpRead_complete e ns.length hd] using he
  rw [hs]
  exact ⟨fstT_eval _ _, irpQuery_run (irpCaptured_run ns e hd)⟩

end TreeCalculus
