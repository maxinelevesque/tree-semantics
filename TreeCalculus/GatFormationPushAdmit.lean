/-
# N5 push A: failure-aware admission and installed use over the raw receiver

The accepted raw receiver `r15FormReceiveCode` is reused unchanged. This new
wrapper inspects its actual success tag BEFORE any stored-code use:

* refusal (raw `leaf`) returns `fork state leaf`: the supplied raw state is
  retained byte-for-byte, with no debit and no code use;
* success (raw `stem t`) reads the stored code out of the actual returned
  state `t`, applies it to that state's own anchor, and returns
  `stem (fork t result)`.

`gfp_admit_exec` is an all-raw statement: for every raw state tree and every
raw message tree the compiled wrapper terminates with the specified output.
Success outputs are stems and refusals are forks, so the two outcomes are
distinguished by an executable tag. `gfp_admit_success_debit` derives the
protected anchor, selected slot, one-token debit and stored code from any
successful wrapper output.

Regression control: the accepted predecessor `r15FormPaidReceiver` does not
test the success tag. `gfp_paid_predecessor_malformed` proves in Lean that on
every malformed message it returns `stem leaf` (not the raw refusal `leaf`),
after the raw receiver itself refused. The predecessor's bytes are unchanged.

Distinctions kept explicit. Admission here is the raw receiver's syntax,
state-shape, slot and allowance checks. It is not GAT proof validity, origin
or authentication: serialized states and messages are forgeable and
replayable. The one-slot grammar still refuses a second installation, so this
wrapper alone is not a recurrent formation protocol (see GatFormationPushRetract
and GatFormationPushSession for the recurrent Signal-based mechanism).

Not proved here: heap/allocation costs, physical timing or a sandbox for raw
programs. New source; UNCOMPILED until a parent-granted remote check.
-/
import TreeCalculus.GatFormation15Paid

namespace TreeCalculus
namespace Gat

/-! ## Regression: the accepted paid wrapper does not propagate raw refusal -/

/-- The predecessor's stored-code projection on the raw refusal `leaf`. -/
theorem gfp_get_stored_leaf : Tree.EvalC r15FormGetStoredCode .leaf .leaf 13 :=
  r15Form_compose_cost
    (r15Form_compose_cost
      (r15Form_compose_cost
        (r15Form_compose_cost (Tree.EvalC.tleaf .leaf Tree.idT .leaf)
          (Tree.EvalC.tleaf .leaf .leaf (.fork .leaf Tree.idT)))
        (Tree.EvalC.tleaf .leaf .leaf (.fork .leaf Tree.idT)))
      (Tree.EvalC.tleaf .leaf .leaf (.fork .leaf Tree.idT)))
    (Tree.EvalC.tleaf .leaf Tree.idT .leaf)

theorem gfp_use_program_leaf : Tree.EvalC r15FormUseProgram .leaf (.stem .leaf) 7 :=
  Tree.EvalC.s (r15Form_id_cost .leaf) (Tree.EvalC.k (r15FormObjCode .anchor) .leaf)
    (Tree.EvalC.leaf (r15FormObjCode .anchor))

/-- The static review deduction, now a Lean theorem: after the actual raw
receiver refuses a malformed message, the predecessor still projects and
"uses" code and returns `stem leaf`, which is not the refusal sentinel. -/
theorem gfp_paid_predecessor_malformed (message : Tree) (h : r15FormParse message = none) :
    ∃ n,
      Tree.EvalC r15FormReceiveCode (.fork (r15FormStateCode r15FormInitial) message) .leaf n ∧
      Tree.EvalC r15FormPaidReceiver message (.stem .leaf) (n + 33) := by
  obtain ⟨n, hn, _⟩ := r15Form_receive_native_exec r15FormInitial message
  rw [r15Form_malformed_rejected r15FormInitial message h] at hn
  change Tree.EvalC r15FormReceiveCode (.fork (r15FormStateCode r15FormInitial) message) .leaf n at hn
  refine ⟨n, hn, ?_⟩
  exact (r15Form_compose_cost (r15Form_compose_cost (r15Form_pair_initial_exec message) hn)
    (r15Form_compose_cost gfp_get_stored_leaf gfp_use_program_leaf)).cast (by omega)

theorem gfp_paid_predecessor_not_refusal (message : Tree) (h : r15FormParse message = none) :
    ¬ Tree.Eval r15FormPaidReceiver message .leaf := by
  intro he
  obtain ⟨n, _, hp⟩ := gfp_paid_predecessor_malformed message h
  have hc := he.det hp.eval
  cases hc

/-- The concrete regression instance named by the review: message `leaf`. -/
theorem gfp_paid_predecessor_leaf_control :
    Tree.Eval r15FormReceiveCode (.fork (r15FormStateCode r15FormInitial) .leaf) .leaf ∧
    Tree.Eval r15FormPaidReceiver .leaf (.stem .leaf) ∧
    ¬ Tree.Eval r15FormPaidReceiver .leaf .leaf := by
  obtain ⟨n, hn, hp⟩ := gfp_paid_predecessor_malformed .leaf rfl
  exact ⟨hn.eval, hp.eval, gfp_paid_predecessor_not_refusal .leaf rfl⟩

/-! ## The failure-aware wrapper -/

def gfpPair (f g : Tree) : Tree := .fork (.stem (r15FormCompose .leaf f)) g

theorem gfp_pair_exec {f g x a b : Tree} {u v : Nat}
    (hf : Tree.EvalC f x a u) (hg : Tree.EvalC g x b v) :
    Tree.EvalC (gfpPair f g) x (.fork a b) (u + v + 5) :=
  (Tree.EvalC.s (r15Form_compose_cost hf (Tree.EvalC.leaf a)) hg (Tree.EvalC.stem a b)).cast (by omega)

/-- Refusal policy: retain the supplied raw state and tag it with `leaf`. -/
def gfpRefuseFn : Tree := .fork (.stem .leaf) (.fork .leaf .leaf)

theorem gfp_refuse_exec (state : Tree) : Tree.EvalC gfpRefuseFn state (.fork state .leaf) 4 :=
  Tree.EvalC.s (Tree.EvalC.leaf state) (Tree.EvalC.k .leaf state) (Tree.EvalC.stem state .leaf)

/-- Read the optional stored-code field of an actual returned state. -/
def gfpGetCode : Tree :=
  r15FormCompose r15FormUnwrap (r15FormCompose Tree.sndT (r15FormCompose Tree.sndT Tree.sndT))

def gfpInstalledFrame (anchor slot allowance : Tree) (b : Bool) : Tree :=
  .fork anchor (.fork slot (.fork allowance (.stem (r15FormInstalledCode b))))

theorem gfp_get_code_exec (anchor slot allowance : Tree) (b : Bool) :
    Tree.EvalC gfpGetCode (gfpInstalledFrame anchor slot allowance b) (r15FormInstalledCode b) 29 :=
  r15Form_compose_cost
    (r15Form_compose_cost
      (r15Form_compose_cost
        (Tree.gcSnd anchor (.fork slot (.fork allowance (.stem (r15FormInstalledCode b)))))
        (Tree.gcSnd slot (.fork allowance (.stem (r15FormInstalledCode b)))))
      (Tree.gcSnd allowance (.stem (r15FormInstalledCode b))))
    (r15Form_unwrap_exec (r15FormInstalledCode b))

/-- Apply the stored code to the returned state's own (arbitrary) anchor. -/
def gfpUseState : Tree := .fork (.stem gfpGetCode) Tree.fstT

theorem gfp_use_state_exec (anchor slot allowance : Tree) (b : Bool) :
    Tree.EvalC gfpUseState (gfpInstalledFrame anchor slot allowance b) (r15FormMessage b) 34 :=
  Tree.EvalC.s (gfp_get_code_exec anchor slot allowance b)
    (Tree.gcFst anchor (.fork slot (.fork allowance (.stem (r15FormInstalledCode b)))))
    (Tree.EvalC.k (r15FormMessage b) anchor)

/-- Success: build `K (stem (fork state result))`, ignoring the old state. -/
def gfpSuccessFn : Tree :=
  r15FormCompose (.stem .leaf) (r15FormCompose .leaf (gfpPair Tree.idT gfpUseState))

theorem gfp_success_exec (anchor slot allowance : Tree) (b : Bool) :
    Tree.EvalC gfpSuccessFn (gfpInstalledFrame anchor slot allowance b)
      (.fork .leaf (.stem (.fork (gfpInstalledFrame anchor slot allowance b) (r15FormMessage b)))) 49 :=
  r15Form_compose_cost
    (r15Form_compose_cost
      (gfp_pair_exec (r15Form_id_cost (gfpInstalledFrame anchor slot allowance b))
        (gfp_use_state_exec anchor slot allowance b))
      (Tree.EvalC.leaf (.fork (gfpInstalledFrame anchor slot allowance b) (r15FormMessage b))))
    (Tree.EvalC.stem .leaf (.stem (.fork (gfpInstalledFrame anchor slot allowance b) (r15FormMessage b))))

/-- Inspect the raw receiver's tag: leaf refuses, stem succeeds, and the
(unreachable) fork shape also refuses. -/
def gfpAdmitDispatch : Tree :=
  .fork (.fork gfpRefuseFn gfpSuccessFn) (.fork .leaf (.fork .leaf gfpRefuseFn))

/-- Input: `fork state message`. The raw receiver runs first; its tag selects
a function that is then applied to the ORIGINAL raw state. -/
def gfpAdmit : Tree := .fork (.stem (r15FormCompose gfpAdmitDispatch r15FormReceiveCode)) Tree.fstT

def gfpParsedResult (message : Tree) : Tree :=
  match r15FormParse message with
  | none => .leaf
  | some b => r15FormMessage b

def gfpAdmitOut (state message : Tree) : Option r15FormState → Tree
  | none => .fork state .leaf
  | some t => .stem (.fork (r15FormStateCode t) (gfpParsedResult message))

/-- Mathematical specification on ALL raw inputs: decode, then native receive. -/
def gfpAdmitSpec (state message : Tree) : Tree :=
  gfpAdmitOut state message ((r15FormStateDecode state).bind (fun s => r15FormReceive s message))

theorem gfp_admit_exec (state message : Tree) :
    ∃ n, Tree.EvalC gfpAdmit (.fork state message) (gfpAdmitSpec state message) n := by
  obtain ⟨n, hn, _⟩ := r15Form_raw_receive_exec (.fork state message)
  rw [r15Form_receive_boundary] at hn
  unfold gfpAdmitSpec
  cases hr : (r15FormStateDecode state).bind (fun s => r15FormReceive s message) with
  | none =>
    rw [hr] at hn
    change Tree.EvalC r15FormReceiveCode (.fork state message) .leaf n at hn
    exact ⟨n + 11, (Tree.EvalC.s
      (r15Form_compose_cost hn
        (Tree.EvalC.tleaf gfpRefuseFn gfpSuccessFn (.fork .leaf (.fork .leaf gfpRefuseFn))))
      (Tree.gcFst state message) (gfp_refuse_exec state)).cast (by omega)⟩
  | some t =>
    rw [hr] at hn
    change Tree.EvalC r15FormReceiveCode (.fork state message) (.stem (r15FormStateCode t)) n at hn
    cases hs : r15FormStateDecode state with
    | none =>
      rw [hs] at hr
      simp at hr
    | some s =>
      rw [hs] at hr
      change r15FormReceive s message = some t at hr
      cases hp : r15FormParse message with
      | none =>
        rw [r15FormReceive, hp] at hr
        simp at hr
      | some b =>
        have hi : r15FormInstall s b = some t := by
          rw [r15FormReceive, hp] at hr
          exact hr
        obtain ⟨_, hslot, _, hcode⟩ := r15Form_install_preserves hi
        cases t with
        | mk anchor slot allowance code =>
          change slot = some b at hslot
          change code = some (r15FormInstalledCode b) at hcode
          subst hslot
          subst hcode
          have hres : gfpParsedResult message = r15FormMessage b := by
            simp only [gfpParsedResult, hp]
          refine ⟨n + 57, ?_⟩
          show Tree.EvalC gfpAdmit (.fork state message)
            (.stem (.fork (r15FormStateCode ⟨anchor, some b, allowance, some (r15FormInstalledCode b)⟩)
              (gfpParsedResult message))) (n + 57)
          rw [hres]
          exact (Tree.EvalC.s
            (r15Form_compose_cost hn (Tree.EvalC.tstem
              (gfp_success_exec anchor (r15FormSlotCode (some b)) (Tree.num allowance) b)))
            (Tree.gcFst state message)
            (Tree.EvalC.k (.stem (.fork (gfpInstalledFrame anchor (r15FormSlotCode (some b))
              (Tree.num allowance) b) (r15FormMessage b))) state)).cast (by omega)

theorem gfp_admit_exact (state message r : Tree) :
    Tree.Eval gfpAdmit (.fork state message) r ↔ r = gfpAdmitSpec state message := by
  obtain ⟨n, hn⟩ := gfp_admit_exec state message
  constructor
  · intro h
    exact h.det hn.eval
  · rintro rfl
    exact hn.eval

/-- Refusal retains the exact supplied raw state. -/
theorem gfp_admit_refusal (state message : Tree)
    (h : (r15FormStateDecode state).bind (fun s => r15FormReceive s message) = none) :
    Tree.Eval gfpAdmit (.fork state message) (.fork state .leaf) := by
  obtain ⟨n, hn⟩ := gfp_admit_exec state message
  unfold gfpAdmitSpec at hn
  rw [h] at hn
  exact hn.eval

theorem gfp_admit_success (s : r15FormState) (message : Tree) (b : Bool) (t : r15FormState)
    (hp : r15FormParse message = some b) (hi : r15FormInstall s b = some t) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode s) message)
      (.stem (.fork (r15FormStateCode t) (r15FormMessage b))) := by
  obtain ⟨n, hn⟩ := gfp_admit_exec (r15FormStateCode s) message
  have hr : (r15FormStateDecode (r15FormStateCode s)).bind (fun s => r15FormReceive s message) = some t := by
    rw [r15Form_state_decode_code]
    change r15FormReceive s message = some t
    rw [r15FormReceive, hp]
    exact hi
  have hres : gfpParsedResult message = r15FormMessage b := by
    simp only [gfpParsedResult, hp]
  unfold gfpAdmitSpec at hn
  rw [hr] at hn
  change Tree.EvalC gfpAdmit (.fork (r15FormStateCode s) message)
    (.stem (.fork (r15FormStateCode t) (gfpParsedResult message))) n at hn
  rw [hres] at hn
  exact hn.eval

/-- Success and refusal are separated by an executable output tag. -/
theorem gfp_admit_tag (state message : Tree) :
    (∃ t, gfpAdmitSpec state message = .stem t) ∨ gfpAdmitSpec state message = .fork state .leaf := by
  unfold gfpAdmitSpec
  cases (r15FormStateDecode state).bind (fun s => r15FormReceive s message) with
  | none => exact Or.inr rfl
  | some t => exact Or.inl ⟨_, rfl⟩

/-- Any successful wrapper output on a serialized native state was produced
by an actual one-token installation of the parsed message at that state. -/
theorem gfp_admit_success_debit (s : r15FormState) (b : Bool) (t : r15FormState) (r : Tree)
    (h : Tree.Eval gfpAdmit (.fork (r15FormStateCode s) (r15FormMessage b))
      (.stem (.fork (r15FormStateCode t) r))) :
    t.anchor = s.anchor ∧ t.slot = some b ∧ t.allowance + 1 = s.allowance ∧
      t.code = some (r15FormInstalledCode b) ∧ r = r15FormMessage b := by
  have he := (gfp_admit_exact _ _ _).1 h
  cases hi : r15FormInstall s b with
  | none =>
    have hr : (r15FormStateDecode (r15FormStateCode s)).bind
        (fun s => r15FormReceive s (r15FormMessage b)) = none := by
      rw [r15Form_state_decode_code]
      change r15FormReceive s (r15FormMessage b) = none
      rw [r15FormReceive, r15Form_parse_message]
      exact hi
    unfold gfpAdmitSpec at he
    rw [hr] at he
    simp [gfpAdmitOut] at he
  | some t' =>
    have hs := gfp_admit_success s (r15FormMessage b) b t' (r15Form_parse_message b) hi
    have he2 := h.det hs
    injection he2 with he3
    injection he3 with ht hrr
    have htt : t = t' := r15Form_state_code_injective ht
    subst htt
    obtain ⟨h1, h2, h3, h4⟩ := r15Form_install_preserves hi
    exact ⟨h1, h2, h3, h4, hrr⟩

/-! ## Nonvacuous positive and negative controls -/

theorem gfp_admit_initial (b : Bool) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode r15FormInitial) (r15FormMessage b))
      (.stem (.fork (r15FormStateCode (r15FormReady b)) (r15FormMessage b))) :=
  gfp_admit_success r15FormInitial (r15FormMessage b) b (r15FormReady b)
    (r15Form_parse_message b) (r15Form_initial_install b)

/-- Malformed message: refusal retains the state (contrast the predecessor). -/
theorem gfp_admit_malformed_retains (s : r15FormState) (message : Tree)
    (h : r15FormParse message = none) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode s) message) (.fork (r15FormStateCode s) .leaf) := by
  apply gfp_admit_refusal
  rw [r15Form_state_decode_code]
  exact r15Form_malformed_rejected s message h

theorem gfp_admit_leaf_control :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode r15FormInitial) .leaf)
      (.fork (r15FormStateCode r15FormInitial) .leaf) ∧
    Tree.Eval r15FormPaidReceiver .leaf (.stem .leaf) :=
  ⟨gfp_admit_malformed_retains r15FormInitial .leaf rfl, gfp_paid_predecessor_leaf_control.2.1⟩

theorem gfp_admit_invalid_state (state message : Tree) (h : r15FormStateDecode state = none) :
    Tree.Eval gfpAdmit (.fork state message) (.fork state .leaf) := by
  apply gfp_admit_refusal
  simp [h]

theorem gfp_admit_occupied_retains (s : r15FormState) (c : Bool) (hs : s.slot = some c)
    (message : Tree) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode s) message) (.fork (r15FormStateCode s) .leaf) := by
  apply gfp_admit_refusal
  rw [r15Form_state_decode_code]
  change r15FormReceive s message = none
  cases hm : r15FormParse message with
  | none => exact r15Form_malformed_rejected s message hm
  | some b =>
    rw [r15FormReceive, hm]
    change r15FormInstall s b = none
    cases s with
    | mk anchor slot allowance code =>
      change slot = some c at hs
      subst hs
      first
        | rfl
        | simp [r15FormInstall]

theorem gfp_admit_zero_retains (s : r15FormState) (hs : s.allowance = 0) (message : Tree) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode s) message) (.fork (r15FormStateCode s) .leaf) := by
  apply gfp_admit_refusal
  rw [r15Form_state_decode_code]
  change r15FormReceive s message = none
  cases hm : r15FormParse message with
  | none => exact r15Form_malformed_rejected s message hm
  | some b =>
    rw [r15FormReceive, hm]
    change r15FormInstall s b = none
    cases s with
    | mk anchor slot allowance code =>
      change allowance = 0 at hs
      subst hs
      cases slot <;> first
        | rfl
        | simp [r15FormInstall]

/-- Persistence of the returned state across a second receipt: the state
returned by the first success is retained, not reset, when the one-slot
grammar refuses another installation. -/
theorem gfp_admit_second_receipt (b : Bool) (message : Tree) :
    Tree.Eval gfpAdmit (.fork (r15FormStateCode (r15FormReady b)) message)
      (.fork (r15FormStateCode (r15FormReady b)) .leaf) :=
  gfp_admit_occupied_retains (r15FormReady b) b rfl message

end Gat
end TreeCalculus
