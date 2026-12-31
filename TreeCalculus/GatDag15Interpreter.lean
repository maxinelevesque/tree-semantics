/-
# Actual recursive graph interpreter and paid tree runtime

Two first-order functions perform linear serialized lookup and fuel-bounded
address following. The compiled resolver returns the literal stored seed call.
A fixed tree wrapper then invokes that seed's actual program on its stored
input. Closed branch endpoints are never constructed.

Not proved here. The certificate validator is not compiled in this module.
Interpreter execution costs include the paid seed EvalC cost; validation costs
and allocation/peak-memory bounds are separate obligations.
-/
import TreeCalculus.GatDag15Graph
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def r15DagInterpreterNthF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf
    (.case (.var 2) (.stem (.var 1)) (.call 0 (.fork (.var 1) (.var 0))) (.stem (.var 3)))))

def r15DagInterpreterResolveF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 3) .leaf (.case (.call 0 (.fork (.var 2) (.var 1))) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.var 3) (.var 1))))) (.case (.var 0) (.call 1 (.fork (.var 4) (.fork (.var 6) (.var 1)))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) (.call 1 (.fork (.var 9) (.fork (.var 11) (.var 1)))) (.case (.var 0) (.call 1 (.fork (.var 10) (.fork (.var 12) (.var 4)))) .leaf .leaf) .leaf))) .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)))

def r15DagInterpreterProgram : List Tree.FO :=
  [r15DagInterpreterNthF, r15DagInterpreterResolveF]

def r15DagInterpreterInput (ns : List r15DagCallNode) (fuel root : Nat) : Tree :=
  .fork (r15DagIndex fuel) (.fork (r15DagCallCodeList ns) (r15DagIndex root))

def r15DagInterpreterResolveT : Tree := Tree.fxEntry r15DagInterpreterProgram 1

/-- On `stem (fork B x)` this calls B x; failure returns leaf. -/
def r15DagInterpreterApply : Tree := .fork (.fork .leaf gtlCall) .leaf

def r15DagInterpreterT : Tree := gfbComp r15DagInterpreterApply r15DagInterpreterResolveT

/-- Real first-order lookup cost, including decoding and recursive dispatch. -/
theorem r15DagInterpreterNth_cost (ns : List r15DagCallNode) (i : Nat) :
    Tree.gcRunLe r15DagInterpreterProgram
      [.fork (r15DagCallCodeList ns) (r15DagIndex i)] r15DagInterpreterNthF
      (gtOpt r15DagCallNodeCode (r15DagLookup ns i)) (100 * (i + 1)) := by
  induction ns generalizing i with
  | nil =>
    cases i <;> simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup, gtOpt]
    all_goals unfold r15DagInterpreterNthF; gc_run
  | cons n ns ih =>
    cases i with
    | zero =>
      simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup, gtOpt]
      unfold r15DagInterpreterNthF
      gc_run
    | succ i =>
      have hh := ih i
      simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup]
      unfold r15DagInterpreterNthF
      gc_run

/-- Source-to-FO adequacy along an arbitrary actual selected graph path.
This is a counted Run proof, not a host lookup counter. -/
theorem r15DagInterpreterResolve_cost {ns : List r15DagCallNode} {i d l w : Nat}
    {q : r15DagCall} (h : r15DagGraphPath ns i q d l w) (fuel : Nat) (hf : d ≤ fuel) :
    Tree.gcRunLe r15DagInterpreterProgram [r15DagInterpreterInput ns fuel i]
      r15DagInterpreterResolveF (.stem (r15DagCallCode q)) (100 * l + 500 * d) := by
  induction h generalizing fuel with
  | @seed i B x p hn =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hh := r15DagInterpreterNth_cost ns i
      rw [hn] at hh
      simp only [gtOpt, r15DagCallNodeCode] at hh
      unfold r15DagInterpreterResolveF r15DagInterpreterInput r15DagCallCode
      simp only [r15DagIndex]
      gc_run
  | @forward i j q d l w hn tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hr := ih fuel (by omega)
      have hh := r15DagInterpreterNth_cost ns i
      rw [hn] at hh
      simp only [gtOpt, r15DagCallNodeCode] at hh
      unfold r15DagInterpreterResolveF r15DagInterpreterInput
      simp only [r15DagIndex]
      gc_run
  | @left i j k q d l w hn tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hr := ih fuel (by omega)
      have hh := r15DagInterpreterNth_cost ns i
      rw [hn] at hh
      simp only [gtOpt, r15DagCallNodeCode, gtBool] at hh
      unfold r15DagInterpreterResolveF r15DagInterpreterInput
      simp only [r15DagIndex]
      gc_run
  | @right i j k q d l w hn tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hr := ih fuel (by omega)
      have hh := r15DagInterpreterNth_cost ns i
      rw [hn] at hh
      simp only [gtOpt, r15DagCallNodeCode, gtBool] at hh
      unfold r15DagInterpreterResolveF r15DagInterpreterInput
      simp only [r15DagIndex]
      gc_run

theorem r15DagInterpreter_vars {f : Nat} {body : Tree.FO}
    (hf : r15DagInterpreterProgram[f]? = some body) : Tree.gcVarsLe 30 body = true := by
  have hall : r15DagInterpreterProgram.all (Tree.gcVarsLe 30) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? hf)

/-- End-to-end counted execution of the compiled graph interpreter.
`seedSteps` is the actual stored program's work, never an assumed constant. -/
theorem r15DagInterpreter_run {ns : List r15DagCallNode} {i d l w fuel : Nat}
    {q : r15DagCall} {r : Tree} {seedSteps : Nat}
    (hp : r15DagGraphPath ns i q d l w) (hf : d ≤ fuel)
    (hs : Tree.EvalC q.1 q.2 r seedSteps) :
    ∃ m, Tree.EvalC r15DagInterpreterT (r15DagInterpreterInput ns fuel i) r m ∧
      m ≤ 500 * (100 * l + 500 * d) + seedSteps + 31 := by
  obtain ⟨k, weight, hc, hk⟩ := (r15DagInterpreterResolve_cost hp fuel hf).toRunC
  have hw := (Tree.gcRunC_le (P := r15DagInterpreterProgram) (V := 30) (W := 500)
    (by omega) (by omega) (by decide +kernel)
    (fun _ _ h => r15DagInterpreter_vars h) hc
    (by decide +kernel : Tree.gcVarsLe 30 r15DagInterpreterResolveF = true)).2
  have he := gcEntry_sim (P := r15DagInterpreterProgram) (f := 1)
    (body := r15DagInterpreterResolveF) rfl hc
  have ha : Tree.EvalC r15DagInterpreterApply (.stem (r15DagCallCode q)) r
      (seedSteps + 11) :=
    (Tree.EvalC.tstem (r15DagCall_runC hs)).cast (by omega)
  have hrun := Tree.EvalC.s (Tree.EvalC.k r15DagInterpreterApply
    (r15DagInterpreterInput ns fuel i)) he ha
  refine ⟨_, hrun, ?_⟩
  have hm := Nat.mul_le_mul_left 500 hk
  omega

theorem r15DagInterpreter_safe {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    (hv : r15DagGraphValidFrom P G 0 ns) {i d l w fuel : Nat} {q : r15DagCall}
    (hp : r15DagGraphPath ns i q d l w) (hf : d ≤ fuel) {r : Tree}
    (h : Tree.Eval r15DagInterpreterT (r15DagInterpreterInput ns fuel i) r) :
    Tree.Eval G r Tree.tt := by
  obtain ⟨v, hs, hg⟩ := r15DagGraphPath_terminal_safe hv hp
  obtain ⟨n, hn⟩ := hs.cost
  obtain ⟨m, hm, _⟩ := r15DagInterpreter_run hp hf hn
  have he := Tree.Eval.det h hm.eval
  simpa [he] using hg

/-- Every in-range root of a successfully checked graph really terminates.
Seed checking supplies termination; strict addresses supply finite path depth. -/
theorem r15DagInterpreter_total {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    (hv : r15DagGraphValidateFrom P G 0 ns = true) (i : Nat) (hi : i < ns.length) :
    ∃ r m, Tree.EvalC r15DagInterpreterT (r15DagInterpreterInput ns (i + 1) i) r m ∧
      Tree.Eval G r Tree.tt := by
  have hok := (r15DagGraph_validate_iff P G ns 0).1 hv
  obtain ⟨q, d, l, w, hp, hd⟩ := r15DagGraph_path_exists hok i hi
  obtain ⟨r, hs, hg⟩ := r15DagGraphPath_terminal_safe hok hp
  obtain ⟨seedSteps, hc⟩ := hs.cost
  obtain ⟨m, hm, _⟩ := r15DagInterpreter_run hp hd hc
  exact ⟨r, m, hm, hg⟩

end Gat
end TreeCalculus
