/-
# Two-party mutual formation and a three-agent paid cycle

The first message creates B's missing arrow. B runs that very installed code,
then combines its actual result with B's private bit to compute the response.
The response creates A's missing arrow, and A runs it to terminal success.
`r15Form_mutual_program_exec` is one closed tree executing this entire data
flow, with an exact cost independent of both private bits and private payload.
The source installation trace separately charges two primitive tokens.

The three-agent variant continues the same actual response construction
around A → B → C → A. Each of the three installation slots changes once.

Not proved here: GAT authentication, a compiled arbitrary-tree admission
checker, external communication interoperability, allocation/live/peak memory, randomized
policies, or convergence. The code runtime is not identified with source
installation allowance or expanded syntax size. All new source is uncompiled
until the parent grants and completes a remote check.
-/
import TreeCalculus.GatFormation15Protocol

namespace TreeCalculus
namespace Gat

open Tree

/-- A finite Boolean transformation compiled directly to tree triage.
Both valid input shapes take exactly three rules, including both branches. -/
def r15FormMapCode (f : Bool → Bool) : Tree :=
  .fork
    (.fork .leaf (.fork (.fork .leaf (.fork .leaf (r15FormMessage (f false)))) .leaf))
    (.fork .leaf (.fork .leaf (r15FormMessage (f true))))

theorem r15Form_map_exec (f : Bool → Bool) (b : Bool) :
    Tree.EvalC (r15FormMapCode f) (r15FormMessage b) (r15FormMessage (f b)) 3 := by
  cases b
  · exact .tstem (.tstem (.k _ _))
  · exact .tfork (.k _ _) (.k _ _)

/-- The private response rule is identity or complement, so the repaired
receiver's actual output affects its response in either private world. -/
def r15FormReplyBit (privateBit received : Bool) : Bool :=
  if privateBit then !received else received

theorem r15Form_reply_injective (privateBit : Bool) {a b : Bool}
    (h : r15FormReplyBit privateBit a = r15FormReplyBit privateBit b) : a = b := by
  cases privateBit <;> cases a <;> cases b <;> simp_all [r15FormReplyBit]

/-- Apply a received program to the public anchor. -/
def r15FormUseProgram : Tree :=
  .fork (.stem Tree.idT) (.fork .leaf (r15FormObjCode .anchor))

theorem r15Form_use_exec (b : Bool) :
    Tree.EvalC r15FormUseProgram (r15FormInstalledCode b) (r15FormMessage b) 7 :=
  .s (r15Form_id_cost _) (.k _ _) (r15Form_installed_exec b)

/-- This program receives the actual installed B code as its input. -/
def r15FormReplyProgram (privateB : Bool) : Tree :=
  r15FormCompose (r15FormMapCode (r15FormReplyBit privateB)) r15FormUseProgram

theorem r15Form_reply_exec (a privateB : Bool) :
    Tree.EvalC (r15FormReplyProgram privateB) (r15FormInstalledCode a)
      (r15FormMessage (r15FormReplyBit privateB a)) 12 :=
  r15Form_compose_cost (r15Form_use_exec a)
    (r15Form_map_exec (r15FormReplyBit privateB) a)

/-- Deliver B's reply and build the new code for A. -/
def r15FormRelayProgram (privateB : Bool) : Tree :=
  r15FormCompose r15FormDecoder
    (r15FormCompose r15FormWire (r15FormReplyProgram privateB))

theorem r15Form_relay_exec (a privateB : Bool) :
    Tree.EvalC (r15FormRelayProgram privateB) (r15FormInstalledCode a)
      (r15FormInstalledCode (r15FormReplyBit privateB a)) 21 :=
  r15Form_compose_cost
    (r15Form_compose_cost (r15Form_reply_exec a privateB)
      (r15Form_wire_exec (r15FormReplyBit privateB a)))
    (r15Form_decoder_exec (r15FormReplyBit privateB a))

/-- One executable tree, with B's private response rule fixed in B's code.
That code is not a field of the receiver's accessible view. -/
def r15FormMutualProgram (privateB : Bool) : Tree :=
  r15FormCompose r15FormUseProgram
    (r15FormCompose (r15FormRelayProgram privateB) r15FormReceiverProgram)

theorem r15Form_mutual_program_exec (a privateB : Bool) (privateData : Tree) :
    Tree.EvalC (r15FormMutualProgram privateB) (r15FormPrivateInput a privateData)
      (r15FormMessage (r15FormReplyBit privateB a)) 44 :=
  r15Form_compose_cost
    (r15Form_compose_cost (r15Form_receiver_program_exec a privateData)
      (r15Form_relay_exec a privateB))
    (r15Form_use_exec (r15FormReplyBit privateB a))

theorem r15Form_mutual_program_exact (a privateB : Bool) (privateData r : Tree)
    (n : Nat) :
    Tree.EvalC (r15FormMutualProgram privateB) (r15FormPrivateInput a privateData) r n ↔
      r = r15FormMessage (r15FormReplyBit privateB a) ∧ n = 44 := by
  constructor
  · intro h
    exact h.det (r15Form_mutual_program_exec a privateB privateData)
  · rintro ⟨rfl, rfl⟩
    exact r15Form_mutual_program_exec a privateB privateData

theorem r15Form_mutual_computes (a privateB : Bool) (privateData : Tree) :
    Tree.ap 44 (r15FormMutualProgram privateB) (r15FormPrivateInput a privateData) =
      some (r15FormMessage (r15FormReplyBit privateB a)) :=
  (r15Form_mutual_program_exec a privateB privateData).ap

theorem r15Form_receiver_code_size : Tree.size r15FormReceiverProgram = 21 := rfl

theorem r15Form_mutual_code_size (privateB : Bool) :
    Tree.size (r15FormMutualProgram privateB) = 87 := by
  cases privateB <;> rfl

/-- Local payments and concrete operational cuts of the two-party protocol.
These are derived conjunctions, not an interface assuming terminal success. -/
theorem r15Form_mutual_creation (a privateB : Bool) (privateData : Tree) :
    ¬ r15FormSolves r15FormInitial.slot a ∧
    ¬ r15FormSolves r15FormInitial.slot (r15FormReplyBit privateB a) ∧
    r15FormReceive r15FormInitial (r15FormMessage a) = some (r15FormReady a) ∧
    Tree.EvalC r15FormUseProgram (r15FormInstalledCode a) (r15FormMessage a) 7 ∧
    Tree.EvalC (r15FormMapCode (r15FormReplyBit privateB)) (r15FormMessage a)
      (r15FormMessage (r15FormReplyBit privateB a)) 3 ∧
    r15FormReceive r15FormInitial (r15FormMessage (r15FormReplyBit privateB a)) =
      some (r15FormReady (r15FormReplyBit privateB a)) ∧
    r15FormSolves (r15FormReady a).slot a ∧
    r15FormSolves (r15FormReady (r15FormReplyBit privateB a)).slot
      (r15FormReplyBit privateB a) ∧
    Tree.EvalC (r15FormMutualProgram privateB) (r15FormPrivateInput a privateData)
      (r15FormMessage (r15FormReplyBit privateB a)) 44 := by
  exact ⟨r15Form_before_install a, r15Form_before_install _,
    r15Form_initial_receive a, r15Form_use_exec a,
    r15Form_map_exec _ a, r15Form_initial_receive _,
    ⟨.make a rfl⟩, ⟨.make _ rfl⟩,
    r15Form_mutual_program_exec a privateB privateData⟩

/-- Protected observations survive both actual local updates. -/
theorem r15Form_mutual_protected (a privateB : Bool) :
    (r15FormReady a).anchor = r15FormInitial.anchor ∧
    (r15FormReady (r15FormReplyBit privateB a)).anchor = r15FormInitial.anchor ∧
    r15FormMessage false ≠ r15FormMessage true ∧
    r15FormInitial.allowance + r15FormInitial.allowance =
      (r15FormReady a).allowance +
        (r15FormReady (r15FormReplyBit privateB a)).allowance + 2 := by
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- Different actual replies require different installed A programs. -/
theorem r15Form_reply_controls_creation (a : Bool) :
    r15FormInstalledCode (r15FormReplyBit false a) ≠
      r15FormInstalledCode (r15FormReplyBit true a) := by
  cases a <;> decide

/-- Two-party failure follows already at the first erased recipient, for
every pair of deterministic accessible policies at the same one-token budget. -/
theorem r15Form_mutual_erased_lower_bound (policyB policyA : r15FormPolicy) :
    ∃ a privateB : Bool,
      ¬ (r15FormSolves (r15FormApplyChoice (policyB (r15FormErasedView a))).slot a ∧
        r15FormSolves (r15FormApplyChoice
          (policyA (r15FormErasedView (r15FormReplyBit privateB a)))).slot
          (r15FormReplyBit privateB a)) := by
  obtain ⟨a, ha⟩ := r15Form_all_accessible_policies_fail_when_erased policyB
  exact ⟨a, false, fun h => ha h.1⟩

/-- Continue B's reply through C's private rule before delivery back to A. -/
def r15FormCycleProgram (privateB privateC : Bool) : Tree :=
  r15FormCompose r15FormUseProgram
    (r15FormCompose (r15FormRelayProgram privateC)
      (r15FormCompose (r15FormRelayProgram privateB) r15FormReceiverProgram))

theorem r15Form_cycle_program_exec (a privateB privateC : Bool) (privateData : Tree) :
    Tree.EvalC (r15FormCycleProgram privateB privateC) (r15FormPrivateInput a privateData)
      (r15FormMessage (r15FormReplyBit privateC (r15FormReplyBit privateB a))) 67 :=
  r15Form_compose_cost
    (r15Form_compose_cost
      (r15Form_compose_cost (r15Form_receiver_program_exec a privateData)
        (r15Form_relay_exec a privateB))
      (r15Form_relay_exec (r15FormReplyBit privateB a) privateC))
    (r15Form_use_exec (r15FormReplyBit privateC (r15FormReplyBit privateB a)))

theorem r15Form_cycle_computes (a privateB privateC : Bool) (privateData : Tree) :
    Tree.ap 67 (r15FormCycleProgram privateB privateC) (r15FormPrivateInput a privateData) =
      some (r15FormMessage (r15FormReplyBit privateC (r15FormReplyBit privateB a))) :=
  (r15Form_cycle_program_exec a privateB privateC privateData).ap

theorem r15Form_cycle_code_size (privateB privateC : Bool) :
    Tree.size (r15FormCycleProgram privateB privateC) = 139 := by
  cases privateB <;> cases privateC <;> rfl

theorem r15Form_three_agent_creation (a privateB privateC : Bool) :
    r15FormTrace r15FormInitial (r15FormReady a) 1 ∧
    r15FormTrace r15FormInitial (r15FormReady (r15FormReplyBit privateB a)) 1 ∧
    r15FormTrace r15FormInitial
      (r15FormReady (r15FormReplyBit privateC (r15FormReplyBit privateB a))) 1 ∧
    r15FormSolves (r15FormReady a).slot a ∧
    r15FormSolves (r15FormReady (r15FormReplyBit privateB a)).slot
      (r15FormReplyBit privateB a) ∧
    r15FormSolves
      (r15FormReady (r15FormReplyBit privateC (r15FormReplyBit privateB a))).slot
      (r15FormReplyBit privateC (r15FormReplyBit privateB a)) := by
  exact ⟨.step (r15Form_initial_install _) (.nil _),
    .step (r15Form_initial_install _) (.nil _),
    .step (r15Form_initial_install _) (.nil _),
    ⟨.make _ rfl⟩, ⟨.make _ rfl⟩, ⟨.make _ rfl⟩⟩

/-- The channel is unchanged and noiseless under a semantically wrong
interpretation. Complementing just the installation, while retaining the
protected targets, fails on both actual task instances. -/
theorem r15Form_wrong_decoder_control (b : Bool) :
    Tree.EvalC r15FormWire (r15FormMessage b) (r15FormMessage b) 4 ∧
    Tree.EvalC (r15FormMapCode Bool.not) (r15FormMessage b) (r15FormMessage (!b)) 3 ∧
    Tree.EvalC r15FormDecoder (r15FormMessage (!b)) (r15FormInstalledCode (!b)) 1 ∧
    ¬ r15FormSolves (some (!b)) b :=
  ⟨r15Form_wire_exec b, r15Form_map_exec Bool.not b,
    r15Form_decoder_exec (!b), r15Form_wrong_install b⟩

/-- On a uniform two-point source, the correct and flipped installation
messages have the same multiset law. This is a finite permutation statement;
no probability or entropy theory is silently assumed. -/
theorem r15Form_same_message_multiset :
    List.Perm [r15FormMessage false, r15FormMessage true]
      [r15FormMessage (!false), r15FormMessage (!true)] := by
  exact List.Perm.swap _ _ []

/-- Unnormalized probabilities for an explicitly uniform two-point source.
Both frequencies have common denominator two; this definition makes the
source choice explicit without importing a probability library. -/
def r15FormFrequency (encode : Bool → Tree) (message : Tree) : Nat :=
  (if encode false = message then 1 else 0) +
    (if encode true = message then 1 else 0)

theorem r15Form_same_uniform_message_law (message : Tree) :
    r15FormFrequency r15FormMessage message =
      r15FormFrequency (fun b => r15FormMessage (!b)) message := by
  exact Nat.add_comm _ _

/-- Separate resource statements: source primitive allowance, staged rule
applications, closed compiled rule applications, expanded messages and code.
No field is described as allocation or peak space. -/
theorem r15Form_resource_accounting (a privateB privateC : Bool) :
    (r15FormReady a).allowance + 1 = r15FormInitial.allowance ∧
    (3 + 4 + 1 + 1 + 3 + 4 + 1 + 1 : Nat) = 18 ∧
    (12 + 21 + 2 + 7 + 2 : Nat) = 44 ∧
    (12 + 21 + 2 + 21 + 2 + 7 + 2 : Nat) = 67 ∧
    Tree.size (r15FormMessage a) = 3 ∧
    Tree.size (r15FormInstalledCode (r15FormReplyBit privateB a)) = 5 ∧
    Tree.size (r15FormMessage
      (r15FormReplyBit privateC (r15FormReplyBit privateB a))) = 3 := by
  exact ⟨rfl, rfl, rfl, rfl, r15Form_message_size _,
    r15Form_installed_code_size _, r15Form_message_size _⟩

/-! Explicit positive and adversarial executable examples. -/

theorem r15Form_example_mutual_left :
    Tree.EvalC (r15FormMutualProgram false) (r15FormPrivateInput false .leaf)
      (r15FormMessage false) 44 := r15Form_mutual_program_exec false false .leaf

theorem r15Form_example_mutual_flip :
    Tree.EvalC (r15FormMutualProgram true) (r15FormPrivateInput false .leaf)
      (r15FormMessage true) 44 := r15Form_mutual_program_exec false true .leaf

theorem r15Form_example_cycle :
    Tree.EvalC (r15FormCycleProgram true false) (r15FormPrivateInput false .leaf)
      (r15FormMessage true) 67 := r15Form_cycle_program_exec false true false .leaf

theorem r15Form_example_erased_signal :
    r15FormApplyChoice (r15FormSignalPolicy (r15FormErasedView true)) = r15FormInitial ∧
    ¬ r15FormSolves (r15FormApplyChoice
      (r15FormSignalPolicy (r15FormErasedView true))).slot true :=
  ⟨rfl, r15Form_before_install true⟩

theorem r15Form_example_blind_left_fails :
    ¬ r15FormSolves (r15FormApplyChoice (some false)).slot true := by
  exact r15Form_wrong_install true

end Gat
end TreeCalculus
