/-
# Three-context constraints extracted from paid tree executions

The local candidate checker validates both a Boolean pair and its certificate.
`r15NetExtract_iff` links *actual paid executions* to the independently stated
coordination task. Every singleton projection is inhabited. The negative
fixture has no joint assignment; the positive fixture has exactly two and an
actual deterministic realization program. A changed test, malformed certificate
and insufficient execution allowance invalidate the relevant operational claim.

Not proved here. The task is protocol compatibility, not game equilibrium.
No cohomology, distributed synthesis from private signals, formation theorem,
heap bound, classifying topos or external communication correspondence is claimed.
-/
import TreeCalculus.GatNetwork15Codec

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def r15NetPair (a b : Bool) : Tree := .fork (gtBool a) (gtBool b)

def r15NetTestInput (a b : Bool) (certificate : Tree) : Tree :=
  .fork (r15NetPair a b) certificate

/-- The certificate retains the first participant's proposed value. -/
def r15NetTestRows (flip : Bool) : List (Tree × Tree) :=
  if flip then
    [(r15NetTestInput false true (gtBool false),Tree.tt),
     (r15NetTestInput true false (gtBool true),Tree.tt)]
  else
    [(r15NetTestInput false false (gtBool false),Tree.tt),
     (r15NetTestInput true true (gtBool true),Tree.tt)]

def r15NetTest (flip : Bool) : Tree := r15NetTableCode (r15NetTestRows flip)

/-- An independently specified local task, not an assumed program endpoint. -/
def r15NetRelation (flip a b : Bool) : Prop := if flip then a ≠ b else a = b

theorem r15NetTest_spec (flip a b : Bool) (w : Tree) :
    Tree.Eval (r15NetTest flip) (r15NetTestInput a b w) Tree.tt ↔
      r15NetRelation flip a b ∧ w = gtBool a := by
  unfold r15NetTest
  rw [r15NetTable_exact]
  cases flip <;> cases a <;> cases b <;>
    simp [r15NetTestRows,r15NetLookup,r15NetTestInput,r15NetPair,
      r15NetRelation,gtBool,Tree.tt]

def r15NetTestCost (flip a b : Bool) (w : Tree) : Nat :=
  r15NetTableW (r15NetTestRows flip) (r15NetTestInput a b w) + 18

theorem r15NetTest_paid_iff (flip a b : Bool) (w : Tree) (budget : Nat) :
    r15NetPaid (r15NetTest flip) (r15NetTestInput a b w) Tree.tt budget ↔
      r15NetRelation flip a b ∧ w = gtBool a ∧ r15NetTestCost flip a b w ≤ budget := by
  rw [r15NetTest,r15NetTable_paid_iff]
  have hs := r15NetTest_spec flip a b w
  rw [r15NetTest,r15NetTable_exact] at hs
  exact ⟨fun ⟨h,hk⟩ => ⟨(hs.1 h).1,(hs.1 h).2,hk⟩,
    fun ⟨hr,hw,hk⟩ => ⟨hs.2 ⟨hr,hw⟩,hk⟩⟩

/-- A conservative explicit bound for the entire finite candidate domain. -/
def r15NetTestBudget : Nat := 100000

theorem r15NetTest_cost_bound (flip a b : Bool) :
    r15NetTestCost flip a b (gtBool a) ≤ r15NetTestBudget := by
  cases flip <;> cases a <;> cases b <;> decide +kernel

theorem r15NetTest_funded (flip a b : Bool) :
    r15NetPaid (r15NetTest flip) (r15NetTestInput a b (gtBool a)) Tree.tt r15NetTestBudget ↔
      r15NetRelation flip a b := by
  rw [r15NetTest_paid_iff]
  simp only [r15NetTest_cost_bound,and_true]

/-- A malformed proof is rejected even when the pair itself is admissible. -/
theorem r15NetTest_bad_certificate (flip a b : Bool) :
    ¬ Tree.Eval (r15NetTest flip)
      (r15NetTestInput a b (.fork .leaf .leaf)) Tree.tt := by
  rw [r15NetTest_spec]
  cases a <;> simp [gtBool]

theorem r15NetTest_bad_message (flip : Bool) :
    Tree.Eval (r15NetTest flip) (.stem (.fork .leaf .leaf)) Tree.ff := by
  apply (r15NetTable_exact _ _ _).2
  cases flip <;> rfl

theorem r15NetTest_insufficient (flip a b : Bool) (budget : Nat)
    (h : budget < r15NetTestCost flip a b (gtBool a)) :
    ¬ r15NetPaid (r15NetTest flip) (r15NetTestInput a b (gtBool a)) Tree.tt budget := by
  rw [r15NetTest_paid_iff]
  rintro ⟨_,_,hk⟩
  omega

/-- Four candidate pairs are physically tested, rather than postulating a local set. -/
def r15NetCandidates : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

def r15NetAccepted (flip : Bool) : List (Bool × Bool) :=
  r15NetCandidates.filter fun ab =>
    decide (r15NetLookup (r15NetTestRows flip)
      (r15NetTestInput ab.1 ab.2 (gtBool ab.1)) = Tree.tt)

theorem r15NetAccepted_exact (flip : Bool) :
    r15NetAccepted flip = if flip then [(false,true),(true,false)]
      else [(false,false),(true,true)] := by cases flip <;> decide +kernel

theorem r15NetAccepted_runs (flip : Bool) (a b : Bool) :
    (a,b) ∈ r15NetAccepted flip ↔
      r15NetPaid (r15NetTest flip) (r15NetTestInput a b (gtBool a)) Tree.tt r15NetTestBudget := by
  rw [r15NetTest_funded,r15NetAccepted_exact]
  cases flip <;> cases a <;> cases b <;> simp [r15NetRelation]

/-- Both overlap projections contain both Boolean values, including the negative fixture. -/
theorem r15NetSingletons (flip bit : Bool) :
    (∃ b, (bit,b) ∈ r15NetAccepted flip) ∧ (∃ a, (a,bit) ∈ r15NetAccepted flip) := by
  refine ⟨⟨if flip then !bit else bit,?_⟩,⟨if flip then !bit else bit,?_⟩⟩
  all_goals cases flip <;> cases bit <;> simp [r15NetAccepted_exact]

abbrev r15NetProfile := Bool × Bool × Bool

/-- The cover AB, BC, CA and its overlap maps are the displayed projections. -/
def r15NetRestrict (edge : Fin 3) (x : r15NetProfile) : Bool × Bool :=
  match edge.val with
  | 0 => (x.1,x.2.1)
  | 1 => (x.2.1,x.2.2)
  | _ => (x.2.2,x.1)

theorem r15NetOverlap (x : r15NetProfile) :
    (r15NetRestrict 0 x).2 = (r15NetRestrict 1 x).1 ∧
    (r15NetRestrict 1 x).2 = (r15NetRestrict 2 x).1 ∧
    (r15NetRestrict 2 x).2 = (r15NetRestrict 0 x).1 := ⟨rfl,rfl,rfl⟩

/-- Independent coordination specification, with no reference to the checker. -/
def r15NetTask (lastFlip : Bool) (x : r15NetProfile) : Prop :=
  x.1 = x.2.1 ∧ x.2.1 = x.2.2 ∧ r15NetRelation lastFlip x.2.2 x.1

def r15NetExtract (lastFlip : Bool) (x : r15NetProfile) : Prop :=
  r15NetPaid (r15NetTest false) (r15NetTestInput x.1 x.2.1 (gtBool x.1)) Tree.tt r15NetTestBudget ∧
  r15NetPaid (r15NetTest false) (r15NetTestInput x.2.1 x.2.2 (gtBool x.2.1)) Tree.tt r15NetTestBudget ∧
  r15NetPaid (r15NetTest lastFlip) (r15NetTestInput x.2.2 x.1 (gtBool x.2.2)) Tree.tt r15NetTestBudget

theorem r15NetExtract_iff (lastFlip : Bool) (x : r15NetProfile) :
    r15NetExtract lastFlip x ↔ r15NetTask lastFlip x := by
  simp only [r15NetExtract,r15NetTask,r15NetTest_funded,r15NetRelation,Bool.false_eq_true,ite_false]

theorem r15NetNegative : ¬ ∃ x, r15NetExtract true x := by
  rintro ⟨x,hx⟩
  obtain ⟨hab,hbc,hca⟩ := (r15NetExtract_iff true x).1 hx
  exact hca (hab.trans hbc).symm

/-- Exactly two joint profiles, so the positive control is nonconstant. -/
theorem r15NetPositive_exact (x : r15NetProfile) :
    r15NetExtract false x ↔ x = (false,false,false) ∨ x = (true,true,true) := by
  rw [r15NetExtract_iff]
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> simp [r15NetTask,r15NetRelation]

/-- Replacing the executable closing test invalidates the old task comparison. -/
theorem r15NetChangedTest :
    r15NetTask false (false,false,false) ∧ ¬ r15NetExtract true (false,false,false) := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · intro h
    exact r15NetNegative ⟨_,h⟩

def r15NetProfileCode (x : r15NetProfile) : Tree :=
  .fork (gtBool x.1) (.fork (gtBool x.2.1) (gtBool x.2.2))

def r15NetScheduleRows : List (Tree × Tree) :=
  [(gtBool false,r15NetProfileCode (false,false,false)),
   (gtBool true,r15NetProfileCode (true,true,true))]

def r15NetSchedule : Tree := r15NetTableCode r15NetScheduleRows

/-- A public Boolean seed selects and computes one of the two compatible profiles.
The output is then fed to AB, BC, CA in that deterministic order. -/
theorem r15NetSchedule_realizes (seed : Bool) :
    Tree.EvalC r15NetSchedule (gtBool seed) (r15NetProfileCode (seed,seed,seed))
      (r15NetTableW r15NetScheduleRows (gtBool seed) + 18) ∧
    r15NetExtract false (seed,seed,seed) := by
  constructor
  · have h := r15NetTable_evalC r15NetScheduleRows (gtBool seed)
    cases seed <;> exact h
  · exact (r15NetPositive_exact _).2 (by cases seed <;> simp)

/-- Exact time for schedule generation followed by the three local validations. -/
def r15NetScheduleCost (seed : Bool) : Nat :=
  r15NetTableW r15NetScheduleRows (gtBool seed) + 18 +
    r15NetTestCost false seed seed (gtBool seed) +
    r15NetTestCost false seed seed (gtBool seed) +
    r15NetTestCost false seed seed (gtBool seed)

theorem r15NetSchedule_cost_bound (seed : Bool) : r15NetScheduleCost seed ≤ 400000 := by
  cases seed <;> decide +kernel

/-- A local operational instruction retains code, input, output and time.
There are no assumed correctness fields. -/
structure r15NetStage where
  code : Tree
  input : Tree
  output : Tree
  steps : Nat

/-- Finite schedules are interpreted by actual primitive tree executions. -/
def r15NetTrace (stages : List r15NetStage) : Prop :=
  ∀ s ∈ stages, Tree.EvalC s.code s.input s.output s.steps

def r15NetScheduleInstructions (seed : Bool) : List r15NetStage :=
  [⟨r15NetSchedule,gtBool seed,r15NetProfileCode (seed,seed,seed),
      r15NetTableW r15NetScheduleRows (gtBool seed)+18⟩,
   ⟨r15NetTest false,r15NetTestInput seed seed (gtBool seed),Tree.tt,
      r15NetTestCost false seed seed (gtBool seed)⟩,
   ⟨r15NetTest false,r15NetTestInput seed seed (gtBool seed),Tree.tt,
      r15NetTestCost false seed seed (gtBool seed)⟩,
   ⟨r15NetTest false,r15NetTestInput seed seed (gtBool seed),Tree.tt,
      r15NetTestCost false seed seed (gtBool seed)⟩]

/-- The schedule emits a compatible profile and runs its AB, BC, CA tests in order. -/
theorem r15NetSchedule_trace (seed : Bool) : r15NetTrace (r15NetScheduleInstructions seed) := by
  have hs := (r15NetSchedule_realizes seed).1
  have ht : Tree.EvalC (r15NetTest false) (r15NetTestInput seed seed (gtBool seed))
      Tree.tt (r15NetTestCost false seed seed (gtBool seed)) := by
    have h := r15NetTable_evalC (r15NetTestRows false) (r15NetTestInput seed seed (gtBool seed))
    cases seed <;> exact h
  intro stage hstage
  simp only [r15NetScheduleInstructions,List.mem_cons,List.not_mem_nil,or_false] at hstage
  rcases hstage with rfl | rfl | rfl | rfl
  · exact hs
  all_goals exact ht

/-- The general fixed-point criterion is distinct from any game-theoretic claim. -/
theorem r15NetCycle_fixed {A B C : Type} (f : A → B) (g : B → C) (h : C → A) :
    (∃ a b c, f a = b ∧ g b = c ∧ h c = a) ↔ ∃ a, h (g (f a)) = a := by
  constructor
  · rintro ⟨a,b,c,rfl,rfl,ha⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,f a,g (f a),rfl,rfl,ha⟩

end Gat
end TreeCalculus
