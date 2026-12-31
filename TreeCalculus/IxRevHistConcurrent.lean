/-
# A concurrent history has no unique unlabelled last step

**`concurrent_collision`** gives two well-formed, nonisomorphic predecessors
of the same net, both reachable from one capped compiled circuit. The two
independent interactions are ordinary leaf applications; neither K nor
leaf triage occurs. This separates scheduling ambiguity from the seam gap.
**`not_reachable_unlabelled_loop`** refutes unlabelled predecessor uniqueness
even on reachable capped states.

Not proved here. The example does not refute record-labelled inversion:
the two last steps create different selected records. A global labelled
loop lemma and arbitrary-run eager projection remain open. RevTC is deferred.
-/
import TreeCalculus.IxRevHistLoop

namespace TreeCalculus.Ix.Rev.Hist

namespace Concurrency

def code : TC.Code := .fork (.app .leaf .leaf) (.app .leaf .leaf)
def start : Net historySig := compileCode code
def leftResult : Net historySig := fire start Tag.AL.rule (.base 1) (.base 2)
def rightResult : Net historySig := fire start Tag.AL.rule (.base 4) (.base 5)
def finish : Net historySig := fire leftResult Tag.AL.rule (.base 4) (.base 5)

theorem start_wf : WF start := compileCode_wf _

theorem left_enabled : Enabled start Tag.AL.rule (.base 1) (.base 2) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩

theorem right_enabled : Enabled start Tag.AL.rule (.base 4) (.base 5) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩

theorem start_left : Step historyTable start leftResult :=
  .fire Tag.AL.mem_table left_enabled.left left_enabled.right left_enabled.joined left_enabled.oriented

theorem start_right : Step historyTable start rightResult :=
  .fire Tag.AL.mem_table right_enabled.left right_enabled.right right_enabled.joined right_enabled.oriented

theorem finish_eq : finish = fire rightResult Tag.AL.rule (.base 1) (.base 2) :=
  fire_commute start_wf (historyTable_wellFormed _ Tag.AL.mem_table)
    (historyTable_wellFormed _ Tag.AL.mem_table)
    left_enabled.left left_enabled.right right_enabled.left right_enabled.right
    left_enabled.joined right_enabled.joined (by decide) (by decide) (by decide) (by decide)

theorem left_finish : Step historyTable leftResult finish := by
  have he := left_enabled.residual start_wf (historyTable_wellFormed _ Tag.AL.mem_table)
    right_enabled (by unfold PairApart; decide)
  exact .fire Tag.AL.mem_table he.left he.right he.joined he.oriented

theorem right_finish : Step historyTable rightResult finish := by
  have he := right_enabled.residual start_wf (historyTable_wellFormed _ Tag.AL.mem_table)
    left_enabled (by unfold PairApart; decide)
  rw [finish_eq]
  exact .fire Tag.AL.mem_table he.left he.right he.joined he.oriented

theorem predecessors_not_iso : ¬ NetIso leftResult rightResult := by
  rintro ⟨e⟩
  have hl : leftResult.agents (.base 7) = some (.cap 13) := by decide
  have hk := (e.kinds (.base 7) (by rw [hl]; rfl)).trans hl
  have hstart := (cap_step_iff start_wf start_right _ _).mp hk
  have hcap : e.forward (.base 7) = .base 7 :=
    (compileCode_cap_unique code hstart).1
  have hp : HasPort leftResult (.auxiliary (.base 7) 2) := ⟨.cap 13, hl, by decide⟩
  have hwire := e.wiring _ hp
  have hleft : leftResult.wire (.auxiliary (.base 7) 2) =
      some (.principal (.made (.base 1) (.base 2) 0)) := by decide
  have hright : rightResult.wire (.auxiliary (.base 7) 2) =
      some (.auxiliary (.base 1) 2) := by decide
  simp only [mapPort, hcap, hleft, hright, Option.map_some] at hwire
  cases hwire

end Concurrency

/-- A commuting pair of forward steps supplies distinct unlabelled predecessors. -/
theorem concurrent_collision :
    WF Concurrency.leftResult ∧ WF Concurrency.rightResult ∧
    Step historyTable Concurrency.leftResult Concurrency.finish ∧
    Step historyTable Concurrency.rightResult Concurrency.finish ∧
    ¬ NetIso Concurrency.leftResult Concurrency.rightResult :=
  ⟨Concurrency.start_left.wf historyTable_wellFormed Concurrency.start_wf,
    Concurrency.start_right.wf historyTable_wellFormed Concurrency.start_wf,
    Concurrency.left_finish, Concurrency.right_finish, Concurrency.predecessors_not_iso⟩

/-- Reachability from a common compiled input does not select the last event. -/
theorem not_reachable_unlabelled_loop :
    ¬ (∀ (c : TC.Code) (N M G : Net historySig) (n m : Nat),
      Steps historyTable (compileCode c) n N → Steps historyTable (compileCode c) m M →
      Step historyTable N G → Step historyTable M G → NetIso N M) := by
  intro h
  exact Concurrency.predecessors_not_iso
    (h Concurrency.code _ _ _ 1 1 (.step Concurrency.start_left (.refl _))
      (.step Concurrency.start_right (.refl _)) Concurrency.left_finish Concurrency.right_finish)

end TreeCalculus.Ix.Rev.Hist
