/-
# Executable communication, paid reciprocal creation, and erased views

Messages are a two-element alphabet with equal expanded encoding size. The
encoder is an actual first-projection tree: it discloses the selected message
and ignores an arbitrary private payload. Delivery, decoding into installed
code, and use of that code all have exact `EvalC` traces. Both recipients
start with no task arrow; success is constructed after payment.

The accessible-policy type contains only public anchors/targets, allowance,
received message history, elapsed rule count and word size. Erasure preserves
the latter observables. In particular it does not expose private input trees,
private sender code, or a bit-dependent timing trace. The general lower bound
quantifies over every deterministic function on this view, not a selected list
of algorithms. Its conclusion rules out every program in the admitted grammar.

Not proved here: a compiled malformed-input recognizer or GAT certificate
checker, private-input setup costs, actual heap allocation/live/peak bounds,
arbitrary distributed schedulers, randomized policies, convergence, or actual
imported external communication instances. This finite protocol uses a typed message domain;
`r15FormReceive` rejects malformed raw trees at the native source level.
All new proofs remain uncompiled pending a parent-granted remote build slot.
-/
import TreeCalculus.GatFormation15

namespace TreeCalculus
namespace Gat

open Tree

def r15FormMessage (b : Bool) : Tree := r15FormObjCode (r15FormTarget b)

def r15FormParse : Tree → Option Bool
  | .stem (.stem .leaf) => some false
  | .fork .leaf .leaf => some true
  | _ => none

theorem r15Form_parse_message (b : Bool) :
    r15FormParse (r15FormMessage b) = some b := by
  cases b <;> rfl

theorem r15Form_message_injective {a b : Bool}
    (h : r15FormMessage a = r15FormMessage b) : a = b :=
  r15Form_target_injective (r15Form_objCode_injective h)

theorem r15Form_message_size (b : Bool) : Tree.size (r15FormMessage b) = 3 :=
  r15Form_target_code_size b

/-- Private input is `(selected finite presentation, arbitrary private data)`.
The encoder does not transmit or inspect the second component. -/
def r15FormPrivateInput (b : Bool) (privateData : Tree) : Tree :=
  .fork (r15FormMessage b) privateData

def r15FormEncoder : Tree := .fork (.fork .leaf .leaf) (.stem .leaf)
def r15FormWire : Tree := Tree.idT
def r15FormDecoder : Tree := .stem .leaf

theorem r15Form_encoder_exec (b : Bool) (privateData : Tree) :
    Tree.EvalC r15FormEncoder (r15FormPrivateInput b privateData)
      (r15FormMessage b) 3 :=
  .tfork (.stem _ _) (.k _ _)

theorem r15Form_wire_exec (b : Bool) :
    Tree.EvalC r15FormWire (r15FormMessage b) (r15FormMessage b) 4 :=
  r15Form_id_cost _

/-- The receiver constructs code `K target`, not just a target label. -/
theorem r15Form_decoder_exec (b : Bool) :
    Tree.EvalC r15FormDecoder (r15FormMessage b) (r15FormInstalledCode b) 1 :=
  .stem _ _

theorem r15Form_encoder_private_noninterference (b : Bool) (u v : Tree)
    (r s : Tree) (n m : Nat)
    (hu : Tree.EvalC r15FormEncoder (r15FormPrivateInput b u) r n)
    (hv : Tree.EvalC r15FormEncoder (r15FormPrivateInput b v) s m) :
    r = s ∧ n = m := by
  obtain ⟨rfl, rfl⟩ := hu.det (r15Form_encoder_exec b u)
  obtain ⟨rfl, rfl⟩ := hv.det (r15Form_encoder_exec b v)
  exact ⟨rfl, rfl⟩

/-- Concrete staging retains each actual input/output boundary. -/
def r15FormRound (b : Bool) (privateData : Tree) : Prop :=
  Tree.EvalC r15FormEncoder (r15FormPrivateInput b privateData) (r15FormMessage b) 3 ∧
  Tree.EvalC r15FormWire (r15FormMessage b) (r15FormMessage b) 4 ∧
  Tree.EvalC r15FormDecoder (r15FormMessage b) (r15FormInstalledCode b) 1 ∧
  Tree.EvalC (r15FormInstalledCode b) (r15FormObjCode .anchor) (r15FormMessage b) 1

theorem r15Form_round_exec (b : Bool) (privateData : Tree) :
    r15FormRound b privateData :=
  ⟨r15Form_encoder_exec b privateData, r15Form_wire_exec b,
    r15Form_decoder_exec b, r15Form_installed_exec b⟩

/-- A closed tree for encoder, wire and code construction together. -/
def r15FormReceiverProgram : Tree :=
  r15FormCompose r15FormDecoder (r15FormCompose r15FormWire r15FormEncoder)

theorem r15Form_receiver_program_exec (b : Bool) (privateData : Tree) :
    Tree.EvalC r15FormReceiverProgram (r15FormPrivateInput b privateData)
      (r15FormInstalledCode b) 12 := by
  exact r15Form_compose_cost
    (r15Form_compose_cost (r15Form_encoder_exec b privateData) (r15Form_wire_exec b))
    (r15Form_decoder_exec b)

/-- Erasure occurs at the receiver interface, after the same noiseless wire.
It returns a fixed inert code in exactly the same one rule as decoding.
Neither the raw wire input nor the sender's private code enters policy state. -/
def r15FormErasingDecoder : Tree :=
  .fork .leaf (.fork .leaf (r15FormObjCode .anchor))

def r15FormErasedReceiverProgram : Tree :=
  r15FormCompose r15FormErasingDecoder (r15FormCompose r15FormWire r15FormEncoder)

theorem r15Form_erasing_decoder_exec (message : Tree) :
    Tree.EvalC r15FormErasingDecoder message (.fork .leaf (r15FormObjCode .anchor)) 1 :=
  .k _ _

theorem r15Form_erased_receiver_exec (b : Bool) (privateData : Tree) :
    Tree.EvalC r15FormErasedReceiverProgram (r15FormPrivateInput b privateData)
      (.fork .leaf (r15FormObjCode .anchor)) 12 :=
  r15Form_compose_cost
    (r15Form_compose_cost (r15Form_encoder_exec b privateData) (r15Form_wire_exec b))
    (r15Form_erasing_decoder_exec _)

def r15FormObserveCode : Tree → Option Bool
  | .fork .leaf payload => r15FormParse payload
  | _ => none

theorem r15Form_observe_decoded_code (b : Bool) :
    r15FormObserveCode (r15FormInstalledCode b) = some b :=
  r15Form_parse_message b

theorem r15Form_observe_erased_code :
    r15FormObserveCode (.fork .leaf (r15FormObjCode .anchor)) = none := rfl

/-- Installation allowance and retained public anchor are separate from time. -/
structure r15FormState where
  anchor : Tree
  slot : Option Bool
  allowance : Nat
  code : Option Tree
  deriving DecidableEq, Repr

def r15FormInitial : r15FormState := ⟨r15FormObjCode .anchor, none, 1, none⟩
def r15FormReady (b : Bool) : r15FormState :=
  ⟨r15FormObjCode .anchor, some b, 0, some (r15FormInstalledCode b)⟩

/-- A primitive costs one installation token. There is no overwrite primitive. -/
def r15FormInstall (s : r15FormState) (b : Bool) : Option r15FormState :=
  match s.slot, s.allowance with
  | none, n + 1 => some { s with slot := some b, allowance := n, code := some (r15FormInstalledCode b) }
  | _, _ => none

def r15FormReceive (s : r15FormState) (message : Tree) : Option r15FormState :=
  match r15FormParse message with
  | none => none
  | some b => r15FormInstall s b

theorem r15Form_initial_install (b : Bool) :
    r15FormInstall r15FormInitial b = some (r15FormReady b) := rfl

theorem r15Form_initial_receive (b : Bool) :
    r15FormReceive r15FormInitial (r15FormMessage b) = some (r15FormReady b) := by
  rw [r15FormReceive, r15Form_parse_message]
  rfl

theorem r15Form_malformed_rejected (s : r15FormState) (message : Tree)
    (h : r15FormParse message = none) : r15FormReceive s message = none := by
  simp [r15FormReceive, h]

theorem r15Form_anchor_message_rejected (s : r15FormState) :
    r15FormReceive s (r15FormObjCode .anchor) = none := rfl

theorem r15Form_second_install_rejected (a b : Bool) :
    r15FormInstall (r15FormReady a) b = none := rfl

theorem r15Form_zero_budget_rejected (anchor : Tree) (b : Bool) :
    r15FormInstall ⟨anchor, none, 0, none⟩ b = none := rfl

theorem r15Form_install_preserves {s t : r15FormState} {b : Bool}
    (h : r15FormInstall s b = some t) :
    t.anchor = s.anchor ∧ t.slot = some b ∧ t.allowance + 1 = s.allowance ∧
      t.code = some (r15FormInstalledCode b) := by
  cases s with
  | mk anchor slot allowance code =>
    cases slot <;> cases allowance <;> simp_all [r15FormInstall]
    subst t
    simp

/-- Arbitrary finite traces are generated only by the charged primitive. -/
inductive r15FormTrace : r15FormState → r15FormState → Nat → Prop where
  | nil (s) : r15FormTrace s s 0
  | step {s t u k b} : r15FormInstall s b = some t →
      r15FormTrace t u k → r15FormTrace s u (k + 1)

theorem r15Form_trace_preserves {s t : r15FormState} {k : Nat}
    (h : r15FormTrace s t k) :
    t.anchor = s.anchor ∧ t.allowance + k = s.allowance := by
  induction h with
  | nil s => exact ⟨rfl, by omega⟩
  | step hs ht ih =>
    have hp := r15Form_install_preserves hs
    have hallowance := hp.2.2.1
    have hrest := ih.2
    exact ⟨ih.1.trans hp.1, by omega⟩

theorem r15Form_trace_budget {t : r15FormState} {k : Nat}
    (h : r15FormTrace r15FormInitial t k) : k ≤ 1 := by
  have hp := (r15Form_trace_preserves h).2
  change t.allowance + k = 1 at hp
  omega

/-- Completed installation slots are absorbing for the primitive update
relation. This is not a liveness claim for a policy that chooses to wait. -/
theorem r15Form_ready_absorbing (b : Bool) {t : r15FormState} {k : Nat}
    (h : r15FormTrace (r15FormReady b) t k) : t = r15FormReady b ∧ k = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | step hstep hrest => simp [r15FormInstall, r15FormReady] at hstep

/-- Stored executable code agrees with the admitted primitive, derived from
the actual installation operation rather than required as a success field. -/
def r15FormCodeCoherent (s : r15FormState) : Prop :=
  s.code = s.slot.map r15FormInstalledCode

theorem r15Form_install_code_coherent {s t : r15FormState} {b : Bool}
    (h : r15FormInstall s b = some t) : r15FormCodeCoherent t := by
  obtain ⟨_, hslot, _, hcode⟩ := r15Form_install_preserves h
  simp [r15FormCodeCoherent, hslot, hcode]

theorem r15Form_trace_code_coherent {s t : r15FormState} {k : Nat}
    (h : r15FormTrace s t k) (hs : r15FormCodeCoherent s) :
    r15FormCodeCoherent t := by
  revert hs
  induction h with
  | nil s => exact fun hs => hs
  | step hstep hrest ih =>
    intro _
    exact ih (r15Form_install_code_coherent hstep)

theorem r15Form_receive_actual_code (b : Bool) :
    ∃ (t : r15FormState) (code : Tree),
      r15FormReceive r15FormInitial (r15FormMessage b) = some t ∧
      t.code = some code ∧ t.allowance = 0 ∧
      Tree.EvalC r15FormDecoder (r15FormMessage b) code 1 ∧
      Tree.EvalC code t.anchor (r15FormMessage b) 1 := by
  exact ⟨r15FormReady b, r15FormInstalledCode b, r15Form_initial_receive b,
    rfl, rfl, r15Form_decoder_exec b, r15Form_installed_exec b⟩

theorem r15Form_formation (b : Bool) :
    ¬ r15FormSolves r15FormInitial.slot b ∧
    r15FormTrace r15FormInitial (r15FormReady b) 1 ∧
    r15FormSolves (r15FormReady b).slot b ∧
    Tree.EvalC (r15FormInstalledCode b) (r15FormReady b).anchor (r15FormMessage b) 1 := by
  refine ⟨r15Form_before_install b, ?_, ?_, r15Form_installed_exec b⟩
  · exact .step (r15Form_initial_install b) (.nil _)
  · exact ⟨.make b rfl⟩

/-- Selected private information is the only variable observation. Fixed
headers include both publicly distinguishable targets, budget, size and time. -/
structure r15FormView where
  anchor : Tree
  leftTarget : Tree
  rightTarget : Tree
  allowance : Nat
  history : List (Option Bool)
  elapsed : Nat
  wordSize : Nat
  deriving DecidableEq, Repr

def r15FormDeliveredView (b : Bool) : r15FormView :=
  ⟨r15FormObjCode .anchor, r15FormMessage false, r15FormMessage true,
    1, [some b], 8, 3⟩

def r15FormErase (v : r15FormView) : r15FormView :=
  { v with history := v.history.map (fun _ => none) }

def r15FormErasedView (b : Bool) : r15FormView :=
  r15FormErase (r15FormDeliveredView b)

theorem r15Form_same_erased_view (a b : Bool) :
    r15FormErasedView a = r15FormErasedView b := rfl

theorem r15Form_public_targets_distinct :
    (r15FormDeliveredView false).leftTarget ≠
      (r15FormDeliveredView false).rightTarget := by
  decide

/-- The view's timing and size fields are tied to the actual stage counts. -/
theorem r15Form_view_accounting (b : Bool) :
    (r15FormDeliveredView b).elapsed = 3 + 4 + 1 ∧
    (r15FormDeliveredView b).wordSize = Tree.size (r15FormMessage b) ∧
    (r15FormErasedView b).allowance = r15FormInitial.allowance := by
  exact ⟨rfl, (r15Form_message_size b).symm, rfl⟩

/-- All deterministic accessible policies, even noncomputable functions, are
covered by the lower bound. Thus every executable one is covered as well. -/
abbrev r15FormPolicy := r15FormView → Option Bool

def r15FormSignalPolicy (v : r15FormView) : Option Bool :=
  match v.history with
  | some b :: _ => some b
  | _ => none

def r15FormApplyChoice : Option Bool → r15FormState
  | none => r15FormInitial
  | some b => r15FormReady b

def r15FormChoiceCharge : Option Bool → Nat
  | none => 0
  | some _ => 1

theorem r15Form_choice_permitted (choice : Option Bool) :
    r15FormTrace r15FormInitial (r15FormApplyChoice choice) (r15FormChoiceCharge choice) ∧
    r15FormChoiceCharge choice ≤ 1 := by
  cases choice with
  | none => exact ⟨.nil _, by decide⟩
  | some b => exact ⟨.step (r15Form_initial_install b) (.nil _), by simp [r15FormChoiceCharge]⟩

theorem r15Form_accessible_positive (b : Bool) :
    r15FormApplyChoice (r15FormSignalPolicy (r15FormDeliveredView b)) = r15FormReady b ∧
    r15FormSolves (r15FormApplyChoice
      (r15FormSignalPolicy (r15FormDeliveredView b))).slot b := by
  exact ⟨rfl, ⟨.make b rfl⟩⟩

/-- The positive accessible decision and the actual decoder install the same
executable tree in the same paid state; execution then creates the target. -/
theorem r15Form_accessible_policy_compiled (b : Bool) (privateData : Tree) :
    let t := r15FormApplyChoice (r15FormSignalPolicy (r15FormDeliveredView b))
    t.code = some (r15FormInstalledCode b) ∧
    r15FormTrace r15FormInitial t 1 ∧
    Tree.EvalC r15FormReceiverProgram (r15FormPrivateInput b privateData)
      (r15FormInstalledCode b) 12 ∧
    Tree.EvalC (r15FormInstalledCode b) t.anchor (r15FormMessage b) 1 := by
  exact ⟨rfl, .step (r15Form_initial_install b) (.nil _),
    r15Form_receiver_program_exec b privateData, r15Form_installed_exec b⟩

/-- General erased-signal theorem. The only information hypothesis is literal
equality of the complete accessible views of the two private worlds. -/
theorem r15Form_erased_signal_lower_bound {V : Type}
    (observe : Bool → V) (same : observe false = observe true)
    (policy : V → Option Bool) :
    ∃ b : Bool, ¬ r15FormSolves (r15FormApplyChoice (policy (observe b))).slot b := by
  have hobs : ∀ b, observe b = observe false := by
    intro b
    cases b
    · rfl
    · exact same.symm
  cases hc : policy (observe false) with
  | none =>
    refine ⟨false, ?_⟩
    rw [hc]
    exact r15Form_before_install false
  | some c =>
    refine ⟨!c, ?_⟩
    rw [hobs (!c), hc]
    change ¬ r15FormSolves (some c) (!c)
    cases c <;> simp [r15Form_solves_iff]

theorem r15Form_all_accessible_policies_fail_when_erased (policy : r15FormPolicy) :
    ∃ b : Bool,
      ¬ r15FormSolves (r15FormApplyChoice (policy (r15FormErasedView b))).slot b :=
  r15Form_erased_signal_lower_bound r15FormErasedView
    (r15Form_same_erased_view false true) policy

/-- The failure also excludes actual executions of every admitted program,
not merely a Boolean success flag. -/
theorem r15Form_erased_operational_lower_bound (policy : r15FormPolicy) :
    ∃ b : Bool, ∀ (y : r15FormObj)
      (p : r15FormArrow (r15FormApplyChoice (policy (r15FormErasedView b))).slot .anchor y),
      ¬ Tree.Eval (r15FormCompile p) (r15FormObjCode .anchor) (r15FormMessage b) := by
  obtain ⟨b, hb⟩ := r15Form_all_accessible_policies_fail_when_erased policy
  refine ⟨b, ?_⟩
  intro y p hp
  exact hb ((r15Form_solves_iff _ b).2 (r15Form_operational_no_bypass p b hp))

/-- Even a policy observing the entire erased decoder output and its exact
closed-program runtime cannot recover the private task. These observations
come from actual executions, rather than an assumed observation-equivalence
field. Public initial state, allowance and erased history are fixed and may
be built into the arbitrary policy parameter. -/
theorem r15Form_actual_erasure_lower_bound
    (policy : Tree → Nat → Option Bool) (privateData : Tree) :
    ∃ b : Bool, ∀ (r : Tree) (n : Nat),
      Tree.EvalC r15FormErasedReceiverProgram (r15FormPrivateInput b privateData) r n →
      ¬ r15FormSolves (r15FormApplyChoice (policy r n)).slot b := by
  obtain ⟨b, hb⟩ := r15Form_erased_signal_lower_bound
    (fun _ : Bool => ((.fork .leaf (r15FormObjCode .anchor) : Tree), (12 : Nat)))
    rfl (fun observation => policy observation.1 observation.2)
  refine ⟨b, ?_⟩
  intro r n h
  obtain ⟨rfl, rfl⟩ := h.det (r15Form_erased_receiver_exec b privateData)
  exact hb

end Gat
end TreeCalculus
