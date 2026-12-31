/-
# The compact interpreter preserves the old exact expanded-endpoint contract

Expansion witnesses below are derived from actual `r15DagCallCheck` acceptance.
They are specifications used in the proof, not a trusted input to execution.

Not proved here. Validation still runs as a total Lean function; compiled
interpreter execution and its costs are supplied by GatDag15Interpreter.
-/
import TreeCalculus.GatDag15Interpreter
import TreeCalculus.GatDag15Examples

namespace TreeCalculus
namespace Gat

theorem r15DagGraphLookup_append {α : Type} (s t : List α) (i : Nat) (hi : i < s.length) :
    r15DagLookup (s ++ t) i = r15DagLookup s i := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem r15DagGraphLookup_boundary {α : Type} (s : List α) (a : α) (t : List α) :
    r15DagLookup (s ++ a :: t) s.length = some a := by
  induction s with
  | nil => rfl
  | cons b s ih => exact ih

theorem r15DagGraphExpansion_append {ns : List r15DagCallNode} {i : Nat}
    {q : r15DagCall} (h : r15DagGraphExpansion ns i q) (tail : List r15DagCallNode) :
    r15DagGraphExpansion (ns ++ tail) i q := by
  induction h with
  | seed hn => exact .seed ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn)
  | forward hn _ ih =>
    exact .forward ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn) ih
  | branch hn _ _ ihl ihr =>
    exact .branch ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn) ihl ihr

def r15DagGraphMatches (ns : List r15DagCallNode) (s : r15DagCallStore) : Prop :=
  ∀ i q, r15DagLookup s i = some q → r15DagGraphExpansion ns i q

theorem r15DagGraphMatches_step {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    {s : r15DagCallStore} (hlen : ns.length = s.length) (hm : r15DagGraphMatches ns s)
    {n : r15DagCallNode} {q : r15DagCall} (h : r15DagCallStep P G s n = some q) :
    r15DagGraphMatches (ns ++ [n]) (s ++ [q]) := by
  have hnew : r15DagGraphExpansion (ns ++ [n]) ns.length q := by
    have hn := r15DagGraphLookup_boundary ns n []
    cases n with
    | seed B x p =>
      by_cases hp : gtlSeedCheck P G B x p = true
      · simp [r15DagCallStep, hp] at h
        subst q
        exact .seed hn
      · simp [r15DagCallStep, hp] at h
    | forward j =>
      cases hj : r15DagLookup s j with
      | none => simp [r15DagCallStep, hj] at h
      | some a =>
        simp [r15DagCallStep, hj] at h
        subst q
        exact .forward hn (r15DagGraphExpansion_append (hm j a hj) _)
    | branch j k b =>
      cases hj : r15DagLookup s j with
      | none => simp [r15DagCallStep, hj] at h
      | some left =>
        cases hk : r15DagLookup s k with
        | none => simp [r15DagCallStep, hj, hk] at h
        | some right =>
          simp [r15DagCallStep, hj, hk] at h
          subst q
          exact .branch hn (r15DagGraphExpansion_append (hm j left hj) _)
            (r15DagGraphExpansion_append (hm k right hk) _)
  intro i a hi
  by_cases hlt : i < s.length
  · rw [r15DagGraphLookup_append _ _ _ hlt] at hi
    exact r15DagGraphExpansion_append (hm i a hi) _
  · have hr := r15DagLookup_range hi
    simp only [List.length_append, List.length_singleton] at hr
    have he : i = s.length := by omega
    subst i
    rw [r15DagCallLookup_last] at hi
    simp only [Option.some.injEq] at hi
    subst a
    simpa only [hlen] using hnew

theorem r15DagGraphMatches_run {P : GtiSch} {G : Tree} (todo : List r15DagCallNode)
    {done : List r15DagCallNode} {s out : r15DagCallStore}
    (hlen : done.length = s.length) (hm : r15DagGraphMatches done s)
    (h : r15DagCallRun P G s todo = some out) : r15DagGraphMatches (done ++ todo) out := by
  induction todo generalizing done s with
  | nil => simp only [r15DagCallRun, Option.some.injEq] at h; subst out; simpa using hm
  | cons n todo ih =>
    cases hn : r15DagCallStep P G s n with
    | none => simp [r15DagCallRun, hn] at h
    | some q =>
      have hm' := r15DagGraphMatches_step hlen hm hn
      have hh := ih (done := done ++ [n]) (s := s ++ [q])
        (by simp [hlen]) hm' (by simpa [r15DagCallRun, hn] using h)
      simpa only [List.append_assoc, List.singleton_append] using hh

theorem r15DagGraphStep_valid {P : GtiSch} {G : Tree} {s : r15DagCallStore}
    {n : r15DagCallNode} {q : r15DagCall} (h : r15DagCallStep P G s n = some q) :
    r15DagGraphNodeOK P G s.length n := by
  cases n with
  | seed B x p =>
    by_cases hp : gtlSeedCheck P G B x p = true
    · exact hp
    · simp [r15DagCallStep, hp] at h
  | forward j =>
    cases hj : r15DagLookup s j with
    | none => simp [r15DagCallStep, hj] at h
    | some a => exact r15DagLookup_range hj
  | branch j k b =>
    cases hj : r15DagLookup s j with
    | none => simp [r15DagCallStep, hj] at h
    | some a =>
      cases hk : r15DagLookup s k with
      | none => simp [r15DagCallStep, hj, hk] at h
      | some c => exact ⟨r15DagLookup_range hj, r15DagLookup_range hk⟩

theorem r15DagGraphRun_valid {P : GtiSch} {G : Tree} (ns : List r15DagCallNode)
    {s out : r15DagCallStore} (h : r15DagCallRun P G s ns = some out) :
    r15DagGraphValidFrom P G s.length ns := by
  induction ns generalizing s with
  | nil => trivial
  | cons n ns ih =>
    cases hn : r15DagCallStep P G s n with
    | none => simp [r15DagCallRun, hn] at h
    | some q =>
      refine ⟨r15DagGraphStep_valid hn, ?_⟩
      have hh := ih (s := s ++ [q]) (by simpa [r15DagCallRun, hn] using h)
      simpa using hh

/-- No change to the old exact endpoint meaning is hidden behind an address. -/
theorem r15DagGraph_old_contract {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    {root : Nat} {target : r15DagCall} (h : r15DagCallCheck P G ns root target = true) :
    r15DagGraphValidFrom P G 0 ns ∧ r15DagGraphExpansion ns root target := by
  cases hr : r15DagCallRun P G [] ns with
  | none => simp [r15DagCallCheck, hr] at h
  | some s =>
    have hi : r15DagLookup s root = some target := by simpa [r15DagCallCheck, hr] using h
    have hm := r15DagGraphMatches_run ns (done := []) rfl
      (by intro i q he; simp [r15DagLookup] at he) hr
    exact ⟨r15DagGraphRun_valid ns hr, hm root target hi⟩

/-- Both programs have exactly the same Eval behavior at the old certified call.
The graph interpreter input retains addresses; it contains no expanded target. -/
theorem r15DagInterpreter_old_exact {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    {root : Nat} {target : r15DagCall} (h : r15DagCallCheck P G ns root target = true)
    (r : Tree) :
    Tree.Eval r15DagInterpreterT (r15DagInterpreterInput ns (root + 1) root) r ↔
      Tree.Eval target.1 target.2 r := by
  obtain ⟨hv, hx⟩ := r15DagGraph_old_contract h
  obtain ⟨q, d, l, w, hp, hbridge⟩ := r15DagGraphExpansion_path hx
  obtain ⟨v, hs, hg⟩ := r15DagGraphPath_terminal_safe hv hp
  obtain ⟨seedSteps, hc⟩ := hs.cost
  have hd := r15DagGraphPath_depth hv hp
  obtain ⟨m, hi, _⟩ := r15DagInterpreter_run hp hd hc
  have he := hbridge v seedSteps hc
  constructor
  · intro hr
    have e := Tree.Eval.det hr hi.eval
    simpa [e] using he.eval
  · intro hr
    have e := Tree.Eval.det hr he.eval
    simpa [e] using hi.eval

/-- Counted correspondence retains both expanded wrapper work and compact
interpreter work, and pays the identical literal seed execution in each. -/
theorem r15DagInterpreter_old_counted {P : GtiSch} {G : Tree}
    {ns : List r15DagCallNode} {root : Nat} {target : r15DagCall}
    (h : r15DagCallCheck P G ns root target = true) :
    ∃ q d l w, r15DagGraphPath ns root q d l w ∧ d ≤ root + 1 ∧
      ∀ r seedSteps, Tree.EvalC q.1 q.2 r seedSteps →
        Tree.EvalC target.1 target.2 r (seedSteps + w) ∧
        ∃ m, Tree.EvalC r15DagInterpreterT (r15DagInterpreterInput ns (root + 1) root) r m ∧
          m ≤ 500 * (100 * l + 500 * d) + seedSteps + 31 := by
  obtain ⟨hv, hx⟩ := r15DagGraph_old_contract h
  obtain ⟨q, d, l, w, hp, he⟩ := r15DagGraphExpansion_path hx
  have hd := r15DagGraphPath_depth hv hp
  refine ⟨q, d, l, w, hp, hd, ?_⟩
  intro r seedSteps hs
  exact ⟨he r seedSteps hs, r15DagInterpreter_run hp hd hs⟩

/-- Concrete nonconstant-guard execution by the actual compact interpreter.
Only the selected literal stored seed call is invoked in either case. -/
theorem r15DagGraph_two_actions (P : GtiSch) :
    Tree.Eval r15DagInterpreterT
      (r15DagInterpreterInput (r15DagTwoActions ++ [.branch 0 1 true]) 3 2) .leaf ∧
    Tree.Eval r15DagInterpreterT
      (r15DagInterpreterInput (r15DagTwoActions ++ [.branch 0 1 false]) 3 2) (.stem .leaf) := by
  constructor
  · exact (r15DagInterpreter_old_exact (r15DagTwoActions_checked P true) .leaf).2
      r15DagTwoActions_run.1.eval
  · exact (r15DagInterpreter_old_exact (r15DagTwoActions_checked P false) (.stem .leaf)).2
      r15DagTwoActions_run.2.eval

/-- The genuine four-node diamond executes safely in compact graph form. -/
theorem r15DagGraph_diamond (P : GtiSch) (b : Bool) :
    ∃ r m, Tree.EvalC r15DagInterpreterT
      (r15DagInterpreterInput (r15DagDiamond (.fork .leaf .leaf) .leaf r15DagLeafProof b) 4 3) r m ∧
      Tree.Eval r15DagGoal r Tree.tt := by
  have hc := r15DagDiamond_checked (r15DagLeafProof_checked P) b
  have hv := (r15DagGraph_old_contract hc).1
  exact r15DagInterpreter_total
    ((r15DagGraph_validate_iff _ _ _ _).2 hv) 3 (by simp [r15DagDiamond])

end Gat
end TreeCalculus
