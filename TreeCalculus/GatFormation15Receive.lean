/-
# Actual serialized paid receive, including raw-input admission

Four explicit FO bodies perform unary validation, frame/optional-code
validation, payment and message parsing. Success rebuilds the complete
serialized state with the actually installed code. Arbitrary raw inputs are
total; invalid inputs and refused installations return `leaf`.

Not proved here: heap allocation or storage costs. The runtime theorem counts
ordinary tree evaluation, including all compiler and unary-scan overhead.
Uncompiled continuation source; no local or remote compiler has run.
-/
import TreeCalculus.GatFormation15State
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat

open Tree

def r15FormFinish (anchor tail message : Tree) : Tree :=
  match r15FormParse message with
  | none => .leaf
  | some b => .stem (.fork anchor (.fork (r15FormSlotCode (some b))
      (.fork tail (.stem (.fork .leaf message)))))

def r15FormCore (anchor allowance message : Tree) : Tree :=
  match allowance with
  | .stem tail => if r15FormUnary tail then r15FormFinish anchor tail message else .leaf
  | _ => .leaf

/-- Successful parsing need only traverse fields used for admission. Occupied
and malformed slots both refuse; arbitrary old code is accepted iff optional. -/
def r15FormRawReceive : Tree → Tree
  | .fork (.fork anchor (.fork .leaf (.fork allowance .leaf))) message =>
      r15FormCore anchor allowance message
  | .fork (.fork anchor (.fork .leaf (.fork allowance (.stem _)))) message =>
      r15FormCore anchor allowance message
  | _ => .leaf

def r15FormScanF : Tree.FO :=
  .case (.var 0) (.stem .leaf) (.call 0 (.var 0)) .leaf

/-- The finite message parser has the same environment positions in its two
successful branches: anchor 5, predecessor allowance 3, actual message 2. -/
def r15FormFinishSuccessF (b : Bool) : Tree.FO :=
  .stem (.fork (.var 5) (.fork
    (if b then .stem (.stem .leaf) else .stem .leaf)
    (.fork (.var 3) (.stem (.fork .leaf (.var 2))))))

def r15FormFinishF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf
        (.case (.var 0) .leaf
          (.case (.var 0) (r15FormFinishSuccessF false) .leaf .leaf) .leaf)
        (.case (.var 1)
          (.case (.var 0) (r15FormFinishSuccessF true) .leaf .leaf) .leaf .leaf)))

def r15FormCoreF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.call 0 (.var 0)) .leaf
          (.call 3 (.fork (.var 5) (.fork (.var 1) (.var 2)))) .leaf) .leaf))

def r15FormReceiveCoreCallF (shift : Nat) : Tree.FO :=
  .call 2 (.fork (.var (5 + shift)) (.fork (.var (1 + shift)) (.var (6 + shift))))

def r15FormReceiveF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 1)
          (.case (.var 0) .leaf .leaf
            (.case (.var 0) (r15FormReceiveCoreCallF 0) (r15FormReceiveCoreCallF 1) .leaf))
          .leaf .leaf)))

def r15FormReceiveProg : List Tree.FO :=
  [r15FormScanF, r15FormReceiveF, r15FormCoreF, r15FormFinishF]

def r15FormReceiveCode : Tree := Tree.fxEntry r15FormReceiveProg 1

theorem r15Form_scan_cost (t : Tree) :
    Tree.gcRunLe r15FormReceiveProg [t] r15FormScanF
      (if r15FormUnary t then Tree.tt else Tree.ff) (10 * t.size + 10) := by
  induction t with
  | leaf => unfold r15FormScanF r15FormUnary; gc_run
  | fork a b => unfold r15FormScanF r15FormUnary; gc_run
  | stem t ih =>
    unfold r15FormScanF r15FormUnary
    refine Tree.gcRunLe.weaken (by repeat first | exact ih | gc_step) ?_
    simp only [Tree.size]
    omega

theorem r15Form_finish_cost (anchor tail message : Tree) :
    Tree.gcRunLe r15FormReceiveProg [.fork anchor (.fork tail message)]
      r15FormFinishF (r15FormFinish anchor tail message) 100 := by
  rcases message with _ | (_ | (_ | _ | _) | _) | ⟨(_ | _ | _), (_ | _ | _)⟩
  all_goals
    simp only [r15FormFinishF, r15FormFinish, r15FormParse, r15FormFinishSuccessF,
      r15FormSlotCode]
    gc_run

theorem r15Form_core_cost (anchor allowance message : Tree) :
    Tree.gcRunLe r15FormReceiveProg [.fork anchor (.fork allowance message)]
      r15FormCoreF (r15FormCore anchor allowance message)
      (1000 * allowance.size + 1000) := by
  cases allowance with
  | leaf => unfold r15FormCoreF r15FormCore; gc_run
  | fork a b => unfold r15FormCoreF r15FormCore; gc_run
  | stem tail =>
    have hs := r15Form_scan_cost tail
    have hf := r15Form_finish_cost anchor tail message
    cases hu : r15FormUnary tail
    all_goals
      simp only [hu, Bool.false_eq_true, ite_false, ite_true] at hs
      unfold r15FormCoreF r15FormCore
      simp only [hu, Bool.false_eq_true, ite_false, ite_true]
      refine Tree.gcRunLe.weaken (by repeat first | exact hs | exact hf | gc_step) ?_
      simp only [Tree.size]
      omega

def r15FormReceiveFOBound (input : Tree) : Nat := 10000 * (input.size + 1)

theorem r15Form_raw_receive_cost (input : Tree) :
    Tree.gcRunLe r15FormReceiveProg [input] r15FormReceiveF
      (r15FormRawReceive input) (r15FormReceiveFOBound input) := by
  rcases input with _ | _ | ⟨(_ | _ | ⟨anchor,(_ | _ | ⟨slot,rest⟩)⟩),message⟩
  all_goals first
    | (unfold r15FormReceiveF r15FormRawReceive r15FormReceiveFOBound; gc_run)
    | skip
  cases slot with
  | stem t => unfold r15FormReceiveF r15FormRawReceive r15FormReceiveFOBound; gc_run
  | fork a b => unfold r15FormReceiveF r15FormRawReceive r15FormReceiveFOBound; gc_run
  | leaf =>
    rcases rest with _ | _ | ⟨allowance,(_ | _ | ⟨a,b⟩)⟩
    all_goals first
      | (unfold r15FormReceiveF r15FormRawReceive r15FormReceiveFOBound; gc_run)
      | (have hc := r15Form_core_cost anchor allowance message
         unfold r15FormReceiveF r15FormRawReceive r15FormReceiveCoreCallF
           r15FormReceiveFOBound
         refine Tree.gcRunLe.weaken (by repeat first | exact hc | gc_step) ?_
         simp only [Tree.size]
         omega)

theorem r15Form_receive_prog_vars (f : Nat) (body : Tree.FO)
    (h : r15FormReceiveProg[f]? = some body) : Tree.gcVarsLe 16 body = true := by
  have hall : r15FormReceiveProg.all (Tree.gcVarsLe 16) = true := by decide
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def r15FormReceiveRuntimeBound (input : Tree) : Nat :=
  512 * r15FormReceiveFOBound input + 18

/-- Actual tree runtime includes parsing, unary scan, frame reconstruction,
fixed-point dispatch, environment lookup and the function-entry overhead. -/
theorem r15Form_raw_receive_exec (input : Tree) :
    ∃ n, Tree.EvalC r15FormReceiveCode input (r15FormRawReceive input) n ∧
      n ≤ r15FormReceiveRuntimeBound input := by
  obtain ⟨k,n,hr,hk⟩ := (r15Form_raw_receive_cost input).toRunC
  have hb := Tree.gcRunC_le (V := 16) (W := 512) (by decide) (by decide)
    (by decide : r15FormReceiveProg.length + 162 ≤ 512)
    r15Form_receive_prog_vars hr (by decide : Tree.gcVarsLe 16 r15FormReceiveF = true)
  exact ⟨n+18, gcEntry_sim (P := r15FormReceiveProg) (f := 1) rfl hr,
    by unfold r15FormReceiveRuntimeBound; omega⟩

/-- Native-state exactness is deliberately quantified over ALL native states,
including arbitrary anchors and incoherent old slot/code combinations. -/
theorem r15Form_raw_receive_native (s : r15FormState) (message : Tree) :
    r15FormRawReceive (.fork (r15FormStateCode s) message) =
      r15FormStateResult (r15FormReceive s message) := by
  cases s with
  | mk anchor slot allowance code =>
    cases slot with
    | some b =>
      cases hm : r15FormParse message <;> cases b <;> cases code <;>
        simp [r15FormRawReceive, r15FormStateCode, r15FormSlotCode,
          r15FormOptionalCode, r15FormReceive, r15FormInstall, r15FormStateResult, hm]
    | none =>
      cases allowance with
      | zero =>
        cases hm : r15FormParse message <;> cases code <;>
          simp [r15FormRawReceive, r15FormStateCode, r15FormSlotCode,
            r15FormOptionalCode, r15FormCore, Tree.num,
            r15FormReceive, r15FormInstall, r15FormStateResult, hm]
      | succ n =>
        cases code <;>
          simp only [r15FormStateCode, r15FormSlotCode, r15FormOptionalCode,
            r15FormRawReceive, Tree.num, r15FormCore, r15Form_unary_num,
            ite_true]
        all_goals
          cases hm : r15FormParse message with
          | none => simp [r15FormFinish, r15FormReceive, hm, r15FormStateResult]
          | some b =>
            have he : message = r15FormMessage b := by
              rcases message with _ | (_ | (_ | _ | _) | _) | ⟨(_ | _ | _),(_ | _ | _)⟩
              all_goals simp_all [r15FormParse, r15FormMessage, r15FormTarget, r15FormObjCode]
            subst message
            cases b <;> rfl

theorem r15Form_receive_native_exec (s : r15FormState) (message : Tree) :
    ∃ n, Tree.EvalC r15FormReceiveCode (.fork (r15FormStateCode s) message)
      (r15FormStateResult (r15FormReceive s message)) n ∧
      n ≤ r15FormReceiveRuntimeBound (.fork (r15FormStateCode s) message) := by
  simpa only [r15Form_raw_receive_native] using
    r15Form_raw_receive_exec (.fork (r15FormStateCode s) message)

theorem r15Form_receive_native_exact (s : r15FormState) (message r : Tree) :
    Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode s) message) r ↔
      r = r15FormStateResult (r15FormReceive s message) := by
  obtain ⟨n,hn,_⟩ := r15Form_receive_native_exec s message
  constructor
  · intro h
    exact h.det hn.eval
  · rintro rfl
    exact hn.eval

theorem r15Form_raw_success_valid (state message : Tree)
    (h : r15FormRawReceive (.fork state message) ≠ .leaf) :
    ∃ s, r15FormStateDecode state = some s := by
  rcases state with _ | _ | ⟨anchor,(_ | _ | ⟨slot,rest⟩)⟩
  all_goals try (simp [r15FormRawReceive] at h)
  cases slot with
  | stem t => simp at h
  | fork a b => simp at h
  | leaf =>
    rcases rest with _ | _ | ⟨allowance,code⟩
    all_goals try (simp at h)
    cases code with
    | fork a b => simp at h
    | leaf =>
      cases allowance with
      | leaf => simp [r15FormCore] at h
      | fork a b => simp [r15FormCore] at h
      | stem tail =>
        cases hu : r15FormUnary tail
        · simp [r15FormCore, hu] at h
        · obtain ⟨n,hn⟩ := (r15Form_unary_iff tail).1 hu
          exact ⟨⟨anchor,none,n+1,none⟩,
            by simp [r15FormStateDecode, r15FormSlotDecode,
              r15FormNatDecode, hn, r15FormOptionalDecode]⟩
    | stem oldCode =>
      cases allowance with
      | leaf => simp [r15FormCore] at h
      | fork a b => simp [r15FormCore] at h
      | stem tail =>
        cases hu : r15FormUnary tail
        · simp [r15FormCore, hu] at h
        · obtain ⟨n,hn⟩ := (r15Form_unary_iff tail).1 hu
          exact ⟨⟨anchor,none,n+1,some oldCode⟩,
            by simp [r15FormStateDecode, r15FormSlotDecode,
              r15FormNatDecode, hn, r15FormOptionalDecode]⟩

theorem r15Form_invalid_state_rejected (state message : Tree)
    (h : r15FormStateDecode state = none) :
    r15FormRawReceive (.fork state message) = .leaf := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨s,hs⟩ := r15Form_raw_success_valid state message hn
  rw [h] at hs
  cases hs

/-- Complete raw boundary: decode first is the mathematical specification;
the actual machine implements it without an uncharged host admission step. -/
theorem r15Form_receive_boundary (state message : Tree) :
    r15FormRawReceive (.fork state message) =
      r15FormStateResult ((r15FormStateDecode state).bind
        (fun s => r15FormReceive s message)) := by
  cases hs : r15FormStateDecode state with
  | none => simpa [hs, r15FormStateResult] using r15Form_invalid_state_rejected state message hs
  | some s =>
    have he := r15Form_state_decode_sound state s hs
    subst state
    simp only [Option.bind_some, r15Form_raw_receive_native]

theorem r15Form_receive_success_failure_exact (state message : Tree)
    (result : Option r15FormState) :
    Tree.Eval r15FormReceiveCode (.fork state message) (r15FormStateResult result) ↔
      (r15FormStateDecode state).bind (fun s => r15FormReceive s message) = result := by
  obtain ⟨n,hn,_⟩ := r15Form_raw_receive_exec (.fork state message)
  rw [r15Form_receive_boundary] at hn
  constructor
  · intro h
    exact (r15Form_state_result_injective (h.det hn.eval)).symm
  · intro h
    simpa only [h] using hn.eval

theorem r15Form_compiled_malformed_message (s : r15FormState) (message : Tree)
    (h : r15FormParse message = none) :
    Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode s) message) .leaf := by
  obtain ⟨n,hn,_⟩ := r15Form_receive_native_exec s message
  simpa only [r15Form_malformed_rejected s message h, r15FormStateResult] using hn.eval

theorem r15Form_compiled_invalid_state (state message : Tree)
    (h : r15FormStateDecode state = none) :
    Tree.Eval r15FormReceiveCode (.fork state message) .leaf := by
  obtain ⟨n,hn,_⟩ := r15Form_raw_receive_exec (.fork state message)
  simpa only [r15Form_invalid_state_rejected state message h] using hn.eval

theorem r15Form_compiled_occupied_refusal (s : r15FormState) (b : Bool)
    (occupied : s.slot = some b) (message : Tree) :
    Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode s) message) .leaf := by
  obtain ⟨n,hn,_⟩ := r15Form_receive_native_exec s message
  cases hm : r15FormParse message
  all_goals simpa [r15FormReceive, hm, r15FormInstall, occupied,
    r15FormStateResult] using hn.eval

theorem r15Form_compiled_zero_refusal (s : r15FormState)
    (empty : s.allowance = 0) (message : Tree) :
    Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode s) message) .leaf := by
  obtain ⟨n,hn,_⟩ := r15Form_receive_native_exec s message
  cases hs : s.slot <;> cases hm : r15FormParse message
  all_goals simpa [r15FormReceive, hm, r15FormInstall, hs, empty,
    r15FormStateResult] using hn.eval

theorem r15Form_compiled_payment {s t : r15FormState} {b : Bool}
    (h : Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode s) (r15FormMessage b))
      (.stem (r15FormStateCode t))) :
    t.anchor = s.anchor ∧ t.slot = some b ∧ t.allowance + 1 = s.allowance ∧
      t.code = some (r15FormInstalledCode b) := by
  have hs := (r15Form_receive_success_failure_exact (r15FormStateCode s)
    (r15FormMessage b) (some t)).1 h
  simp only [r15Form_state_decode_code, Option.bind_some, r15FormReceive,
    r15Form_parse_message] at hs
  exact r15Form_install_preserves hs

/-- The literal stronger residual from the first checkpoint, now supplied
with concrete codec and program witnesses rather than an assumed field. -/
theorem r15Form_full_state_compiler :
    ∃ stateCode : r15FormState → Tree,
      Function.Injective stateCode ∧
      ∃ receiveCode : Tree, ∀ (s : r15FormState) (message : Tree),
        Tree.Eval receiveCode (.fork (stateCode s) message)
          (match r15FormReceive s message with
           | none => .leaf
           | some t => .stem (stateCode t)) := by
  refine ⟨r15FormStateCode,r15Form_state_code_injective,r15FormReceiveCode,?_⟩
  intro s message
  obtain ⟨n,hn,_⟩ := r15Form_receive_native_exec s message
  exact hn.eval

end Gat
end TreeCalculus
