/-
# Strict candidate savings and an exact compiled runtime comparison

Root counts and runtime are proved separately. The concrete weighted-interpreter
certificates price the whole entry, including construction, queries, extension,
binary increment and control. The cold entry rebuilds after failure.
UNCOMPILED proof-only repair after consolidation-08: normalize ground numeral
expressions before arithmetic and the unchanged kernel computations.
-/
import TreeCalculus.GatSearch15ControllerSemantics

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def r15SearchControllerRetainedGeneration (n d : Nat) : Nat :=
  r15SearchGenerationCount 0 (r15SearchRows 0) n+
    r15SearchGenerationCount n (r15SearchRows n) d

def r15SearchControllerColdGeneration (n d : Nat) : Nat :=
  r15SearchGenerationCount 0 (r15SearchRows 0) n+
    r15SearchGenerationCount 0 (r15SearchRows 0) (n+d)

theorem r15SearchController_generation_saved (n d : Nat) :
    r15SearchControllerColdGeneration n d =
      r15SearchControllerRetainedGeneration n d+gsc14AllCount n := by
  have h0 := r15SearchGeneration_exact 0 n
  have h1 := r15SearchGeneration_exact n d
  have h2 := r15SearchGeneration_exact 0 (n+d)
  simp only [Nat.zero_add,gsc14AllCount] at h0 h2
  unfold r15SearchControllerColdGeneration r15SearchControllerRetainedGeneration
  omega

theorem r15SearchController_prefix_positive (n : Nat) (hn : 0<n) : 0<gsc14AllCount n := by
  have hp : ∀ m, 0<gsc14AllCount (m+1) := by
    intro m
    induction m with
    | zero => simp [gsc14AllCount,gsc14SizedCount]
    | succ m ih => rw [gsc14AllCount]; omega
  cases n with
  | zero => omega
  | succ n => exact hp n

/-- Applies to a workload actually reaching both queries. No runtime inference. -/
theorem r15SearchController_generation_strict (n d : Nat) (hn : 0<n) :
    r15SearchControllerRetainedGeneration n d < r15SearchControllerColdGeneration n d := by
  rw [r15SearchController_generation_saved]
  have hp := r15SearchController_prefix_positive n hn
  omega

theorem r15SearchController_generation_example :
    r15SearchControllerRetainedGeneration 4 1=17 ∧
      r15SearchControllerColdGeneration 4 1=25 := by
  have h0 := r15SearchGeneration_exact 0 4
  have h1 := r15SearchGeneration_exact 4 1
  have h2 := r15SearchGeneration_exact 0 (4+1)
  simp [gsc14AllCount,gsc14SizedCount,gsc14SplitCount] at h0 h1 h2
  unfold r15SearchControllerRetainedGeneration r15SearchControllerColdGeneration
  change
    r15SearchGenerationCount 0 (r15SearchRows 0) 4+
      r15SearchGenerationCount 4 (r15SearchRows 4) 1=17 ∧
    r15SearchGenerationCount 0 (r15SearchRows 0) 4+
      r15SearchGenerationCount 0 (r15SearchRows 0) 5=25
  omega

def r15SearchControllerExampleInput : Tree :=
  r15SearchControllerInput .leaf (gpwN 4) r15SearchKTarget 1 4

def r15SearchControllerExampleOutput : Tree :=
  r15SearchControllerOutput (5,some (gpwPK .leaf .leaf))

theorem r15SearchController_weighted_example :
    Tree.gcFOW r15SearchControllerProgram 160 [r15SearchControllerExampleInput]
      r15SearchControllerEntryF = some (r15SearchControllerExampleOutput,3552,410541) := by
  simp [r15SearchControllerExampleOutput,r15SearchControllerOutput,
    r15SearchStateTree,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchController_cold_weighted_example :
    Tree.gcFOW r15SearchControllerProgram 160 [r15SearchControllerExampleInput]
      r15SearchControllerColdEntryF = some (r15SearchControllerExampleOutput,4427,507873) := by
  simp [r15SearchControllerExampleOutput,r15SearchControllerOutput,
    r15SearchStateTree,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchController_exact_example :
    Tree.EvalC r15SearchControllerT r15SearchControllerExampleInput
      r15SearchControllerExampleOutput 410559 := by
  have h := Tree.gcFOW_sound r15SearchControllerProgram 160
    [r15SearchControllerExampleInput] r15SearchControllerEntryF
    r15SearchControllerExampleOutput 3552 410541 r15SearchController_weighted_example
  exact gcEntry_sim (P := r15SearchControllerProgram) (f := 31)
    (body := r15SearchControllerEntryF) rfl h

theorem r15SearchController_cold_exact_example :
    Tree.EvalC r15SearchControllerColdT r15SearchControllerExampleInput
      r15SearchControllerExampleOutput 507891 := by
  have h := Tree.gcFOW_sound r15SearchControllerProgram 160
    [r15SearchControllerExampleInput] r15SearchControllerColdEntryF
    r15SearchControllerExampleOutput 4427 507873 r15SearchController_cold_weighted_example
  exact gcEntry_sim (P := r15SearchControllerProgram) (f := 33)
    (body := r15SearchControllerColdEntryF) rfl h

/-- Every pair of actual runs on this workload has a strict time saving. -/
theorem r15SearchController_runtime_saving {r s : Tree} {a b : Nat}
    (ha : Tree.EvalC r15SearchControllerT r15SearchControllerExampleInput r a)
    (hb : Tree.EvalC r15SearchControllerColdT r15SearchControllerExampleInput s b) :
    r=s ∧ a+97332=b ∧ a<b := by
  obtain ⟨hr,hm⟩ := Tree.EvalC.det ha r15SearchController_exact_example
  obtain ⟨hs,hn⟩ := Tree.EvalC.det hb r15SearchController_cold_exact_example
  exact ⟨hr.trans hs.symm,by omega,by omega⟩

/-- A malformed unary numeral has a fork after finitely many stems. -/
def r15SearchControllerUnary : Tree → Bool
  | .leaf => true
  | .stem t => r15SearchControllerUnary t
  | .fork _ _ => false

theorem r15SearchControllerUnary_iff (t : Tree) :
    r15SearchControllerUnary t=true ↔ ∃ n, t=Tree.num n := by
  induction t with
  | leaf =>
    constructor
    · intro _; exact ⟨0,rfl⟩
    · intro _; rfl
  | stem t ih =>
    constructor
    · intro h
      obtain ⟨n,hn⟩ := ih.1 h
      exact ⟨n+1,by rw [hn]; rfl⟩
    · rintro ⟨n,hn⟩
      cases n with
      | zero => cases hn
      | succ n => exact ih.2 ⟨n,Tree.stem.inj hn⟩
  | fork a b ia ib =>
    constructor
    · intro h; cases h
    · rintro ⟨n,hn⟩; cases n <;> cases hn

def r15SearchControllerRejectBudget : Tree → Nat → List (List Tree) → Nat
  | .leaf,_,_ => 100
  | .fork _ _,_,_ => 100
  | .stem fuel,n,rows => r15SearchStepCost n rows+
    r15SearchControllerRejectBudget fuel (n+1) (r15SearchStep n rows)+1000

theorem r15SearchControllerReject_run (fuel : Tree) (n : Nat) (rows : List (List Tree))
    (h : r15SearchControllerUnary fuel=false) :
    Tree.gcRunLe r15SearchProgram [.fork fuel (r15SearchStateTree n rows)] r15SearchIterF
      .leaf (r15SearchControllerRejectBudget fuel n rows) := by
  revert h
  induction fuel generalizing n rows with
  | leaf => intro h; cases h
  | stem fuel ih =>
    intro h
    have is := r15SearchStep_run n rows
    have ir := ih (n+1) (r15SearchStep n rows) h
    simp only [r15SearchControllerRejectBudget]
    gc_run
  | fork a b ia ib => intro _; exact r15SearchIter_malformed _ a b

theorem r15SearchControllerReject_all (fuel : Tree) (n : Nat) (rows : List (List Tree))
    (h : ∀ d, fuel≠Tree.num d) :
    Tree.Eval r15SearchIterT (.fork fuel (r15SearchStateTree n rows)) .leaf := by
  have hf : r15SearchControllerUnary fuel=false := by
    cases hb : r15SearchControllerUnary fuel with
    | false => rfl
    | true => obtain ⟨d,hd⟩ := (r15SearchControllerUnary_iff fuel).1 hb; exact False.elim (h d hd)
  obtain ⟨k,w,hc,_⟩ := (r15SearchControllerReject_run fuel n rows hf).toRunC
  exact (gcEntry_sim (P := r15SearchProgram) (f := 25) (body := r15SearchIterF) rfl hc).eval

end Gat
end TreeCalculus
