/-
# Finite conceptual presentations, noiseless messages and protected tasks

The two task values are interpretations of different constants in a genuine
GAT model. They remain distinct modulo derivable equality, not merely as raw
proof strings. Actual finite encoder, wire and receiver programs implement a
task-sufficient projection; it forgets a private history bit. A coarse encoder
has exact wire delivery but cannot solve both protected tasks with a receiver
whose stipulated view contains only the delivered message.

Not proved here. Source-encoding timing and raw sender code are outside that
last receiver view; no erased-history impossibility with observable timing is
claimed. No entropy is asserted without a distribution. Neither these
encoders nor their syntactic presentations are asserted to be functors into
a discrete category. Formation and imported external communication adapters remain separate.
-/
import TreeCalculus.GatNetwork15Extraction
import TreeCalculus.GatNetwork15Agents

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def r15NetBoolPres : Pres := [.sort [],.op [] ⟨0,[]⟩,.op [] ⟨0,[]⟩]

def r15NetBoolModel : SetModel Bool where
  mem _ _ _ := True
  op f _ := decide (f = 2)

def r15NetConceptTerm (bit : Bool) : Tm := .op (if bit then 2 else 1) []

theorem r15NetBoolModel_valid : r15NetBoolModel.IsModel r15NetBoolPres := by
  intro k D hk
  cases k with
  | zero =>
    simp [r15NetBoolPres] at hk
    subst D
    trivial
  | succ k =>
    cases k with
    | zero =>
      simp [r15NetBoolPres] at hk
      subst D
      intro ρ hρ
      trivial
    | succ k =>
      cases k with
      | zero =>
        simp [r15NetBoolPres] at hk
        subst D
        intro ρ hρ
        trivial
      | succ k => simp [r15NetBoolPres] at hk

theorem r15NetConcept_checked (bit : Bool) :
    check r15NetBoolPres (.tm [] (r15NetConceptTerm bit) ⟨0,[]⟩) (.op (.argsNil .teleNil)) = true := by
  cases bit <;> decide +kernel

theorem r15NetConcept_semantics (bit : Bool) :
    r15NetBoolModel.ev [] (r15NetConceptTerm bit) = bit := by cases bit <;> rfl

/-- Semantic distinction survives the presentation's proof equations. -/
theorem r15NetConcept_not_equal :
    ¬ Derivable r15NetBoolPres (.tmEq [] (r15NetConceptTerm false) (r15NetConceptTerm true) ⟨0,[]⟩) := by
  intro h
  have hs := SetModel.gat_sound (by decide +kernel : r15NetBoolPres.scoped = true)
    r15NetBoolModel_valid h
  have he := (hs [] (by trivial)).2
  rw [r15NetConcept_semantics,r15NetConcept_semantics] at he
  cases he

/-- A task value and a retained private history are distinct conceptual data. -/
def r15NetConceptCode (bit history : Bool) : Tree :=
  .fork (gtTm (r15NetConceptTerm bit)) (gtBool history)

def r15NetEncodeRows (coarse : Bool) : List (Tree × Tree) :=
  [(r15NetConceptCode false false,gtBool false),
   (r15NetConceptCode false true,gtBool false),
   (r15NetConceptCode true false,gtBool (!coarse)),
   (r15NetConceptCode true true,gtBool (!coarse))]

def r15NetEncode (coarse : Bool) : Tree := r15NetTableCode (r15NetEncodeRows coarse)

/-- Delivered words are wrapped; malformed physical inputs get the error leaf. -/
def r15NetWireRows : List (Tree × Tree) :=
  [(gtBool false,.stem (gtBool false)),(gtBool true,.stem (gtBool true))]

def r15NetWire : Tree := r15NetTableCode r15NetWireRows

def r15NetObserveRows : List (Tree × Tree) :=
  [(.stem (gtBool false),gtBool false),(.stem (gtBool true),gtBool true)]

def r15NetObserve : Tree := r15NetTableCode r15NetObserveRows

theorem r15NetEncode_run (coarse bit history : Bool) :
    Tree.EvalC (r15NetEncode coarse) (r15NetConceptCode bit history)
      (gtBool (bit && !coarse))
      (r15NetTableW (r15NetEncodeRows coarse) (r15NetConceptCode bit history) + 18) := by
  have h := r15NetTable_evalC (r15NetEncodeRows coarse) (r15NetConceptCode bit history)
  cases coarse <;> cases bit <;> cases history <;> exact h

theorem r15NetWire_no_error (bit : Bool) :
    Tree.EvalC r15NetWire (gtBool bit) (.stem (gtBool bit))
      (r15NetTableW r15NetWireRows (gtBool bit) + 18) := by
  have h := r15NetTable_evalC r15NetWireRows (gtBool bit)
  cases bit <;> exact h

theorem r15NetWire_malformed : Tree.Eval r15NetWire (.fork .leaf .leaf) .leaf :=
  (r15NetTable_evalC r15NetWireRows (.fork .leaf .leaf)).eval

theorem r15NetObserve_run (bit : Bool) :
    Tree.EvalC r15NetObserve (.stem (gtBool bit)) (gtBool bit)
      (r15NetTableW r15NetObserveRows (.stem (gtBool bit)) + 18) := by
  have h := r15NetTable_evalC r15NetObserveRows (.stem (gtBool bit))
  cases bit <;> exact h

/-- The sent message forgets history, while the native presentation retains it. -/
theorem r15NetHistory_collision (bit : Bool) :
    r15NetConceptCode bit false ≠ r15NetConceptCode bit true ∧
    r15NetLookup (r15NetEncodeRows false) (r15NetConceptCode bit false) =
      r15NetLookup (r15NetEncodeRows false) (r15NetConceptCode bit true) := by
  cases bit <;> constructor
  all_goals first | (intro h; cases h) | rfl

/-- Task-sufficient selection realizes the semantic value of the chosen constant. -/
theorem r15NetMessage_task (bit history : Bool) :
    Tree.Eval (r15NetEncode false) (r15NetConceptCode bit history) (gtBool bit) ∧
    Tree.Eval r15NetWire (gtBool bit) (.stem (gtBool bit)) ∧
    Tree.Eval r15NetObserve (.stem (gtBool bit)) (gtBool (r15NetBoolModel.ev [] (r15NetConceptTerm bit))) := by
  refine ⟨?_,(r15NetWire_no_error bit).eval,?_⟩
  · simpa using (r15NetEncode_run false bit history).eval
  · rw [r15NetConcept_semantics]
    exact (r15NetObserve_run bit).eval

/-- The coarse code loses a distinction that the actual model preserves. -/
theorem r15NetCoarse_collision :
    r15NetLookup (r15NetEncodeRows true) (r15NetConceptCode false false) = gtBool false ∧
    r15NetLookup (r15NetEncodeRows true) (r15NetConceptCode true false) = gtBool false := ⟨rfl,rfl⟩

/-- No deterministic tree receiver observing this one delivered word solves
both task alternatives. This uses evaluation determinism, not an assumed loss axiom. -/
theorem r15NetCoarse_no_receiver (receiver : Tree) :
    ¬ (Tree.Eval receiver (.stem (gtBool false)) (gtBool false) ∧
       Tree.Eval receiver (.stem (gtBool false)) (gtBool true)) := by
  rintro ⟨hf,ht⟩
  have h := Tree.Eval.det hf ht
  cases h

end Gat
end TreeCalculus
