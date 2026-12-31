/-
# A non-vacuous sharing separation on the same S program

**`need_cost`** and **`name_cost`** prove that every finishing schedule
of the common compiled S program costs 18 and 21 interactions respectively.
Both tables return the same strict value with no other agents or loops.
**`need_body_work`** and **`name_body_work`** charge the suspended argument's
evaluation 2 and 4 actual events: one forcing/application versus two.
**`strict_separation`** states both strict work inequalities.

The original P name is consumed once in both runs. The name table copies
its body into two fresh P cells, so generic name linearity misses this
separation. Attribution follows those canonical P descendants explicitly.

Not proved here. The body-work counts 2 and 4 are counts of the supplied
audit label lists, each shown to occur in the run; that these lists contain
every body event of the run (completeness, by a structural filter of the full
trace) is not proved. The totals 18 and 21 do not depend on this attribution.
This is one S occurrence and two demanded copies, not an
arbitrary-S or arbitrary-k cost theorem. General lazy soundness, standardization,
application-key memoization comparisons, and family optimality remain open.
-/
import TreeCalculus.IxLazyShareNeedExample
import TreeCalculus.IxLazyShareNameExample

namespace TreeCalculus.Ix.Lazy.SharingExample

/-- The argument's two body interactions in the need run. -/
def needBodyAudit : SpineAudit :=
  [(.forcing, (NeedRun.n2_0, .base 6)), (.applying, (NeedRun.n6_0, .base 7))]

/-- The two fresh suspension copies each contribute a forcing and an A/L. -/
def nameBodyAudit : SpineAudit :=
  [(.forcing, (NameRun.n6_0, NameRun.n10_0)),
   (.applying, (NameRun.n13_0, NameRun.n11_0)),
   (.forcing, (NameRun.n9_0, NameRun.n10_1)),
   (.applying, (NameRun.n15_0, NameRun.n11_1))]

theorem need_body_labels : needBodyAudit.map Prod.snd = NeedRun.argumentBody := rfl
theorem name_body_labels : nameBodyAudit.map Prod.snd = NameRun.argumentBody := rfl

/-- Every charged need event belongs to the original argument suspension. -/
theorem need_body_origin : ∀ e ∈ needBodyAudit, attribution e = some (.base 6) := by decide

/-- The name run's charged events belong to the two copied descendants of
the same original suspension. Both body copies are actually forced. -/
theorem name_body_origin : ∀ e ∈ nameBodyAudit,
    ∃ p, attribution e = some p ∧ .base 6 ∈ p.ancestors := by
  intro e he
  simp only [nameBodyAudit, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    first | exact ⟨NameRun.n10_0, rfl, by decide⟩ | exact ⟨NameRun.n10_1, rfl, by decide⟩

/-- A genuine suspended argument faces S's duplicator before being forced. -/
theorem need_argument_suspension : NeedRun.after5.agents (.base 6) = some (.old .P) :=
  NeedRun.enabled6.right

/-- The name-table copying event also encounters that same original P. -/
theorem name_argument_suspension : NameRun.after9.agents (.base 6) = some (.old .P) :=
  NameRun.enabled10.right

/-- Name linearity holds in both examples, despite different body work. -/
theorem original_name_once :
    Need.consumptionCount (.base 6) NeedRun.labels = 1 ∧
      Need.consumptionCount (.base 6) NameRun.labels = 1 := by decide

/-- Exact total work in every finishing need-table schedule. -/
theorem need_cost {G : Net Need.needSig} {es : List Event.Label}
    (h : Event.Run Need.needTable start es G) (hn : Normal Need.needTable G) :
    Need.cost es = 18 := by
  have eq := Need.cost_eq_finishing_steps start_wf h hn NeedRun.run.steps NeedRun.normal
  exact eq

/-- Exact total work in every finishing name-table schedule. -/
theorem name_cost {G : Net Need.needSig} {es : List Event.Label}
    (h : Event.Run CallByName.nameTable start es G) (hn : Normal CallByName.nameTable G) :
    Need.cost es = 21 := by
  have eq := Event.work_eq_length CallByName.nameTable_wellFormed
    CallByName.nameTable_deterministic start_wf h hn NameRun.run.steps NameRun.normal
  exact eq

/-- Evaluation of z is one D/P plus one A/L in every finishing schedule. -/
theorem need_body_work {G : Net Need.needSig} {es : List Event.Label}
    (h : Event.Run Need.needTable start es G) (hn : Normal Need.needTable G) :
    Need.attributedWork NeedRun.argumentBody es = 2 := by
  have he := Need.attributedWork_invariant start_wf NeedRun.run NeedRun.normal h hn NeedRun.argumentBody
  exact he.symm.trans NeedRun.argument_body_work

/-- Evaluation of z's two copied suspensions performs two forcings and two
applications in every finishing schedule of the name table. -/
theorem name_body_work {G : Net Need.needSig} {es : List Event.Label}
    (h : Event.Run CallByName.nameTable start es G) (hn : Normal CallByName.nameTable G) :
    Need.attributedWork NameRun.argumentBody es = 4 := by
  have hp := NameRun.run.perm CallByName.nameTable_wellFormed
    CallByName.nameTable_deterministic start_wf NameRun.normal h hn
  have he : Need.attributedWork NameRun.argumentBody NameRun.labels =
      Need.attributedWork NameRun.argumentBody es := (hp.filter _).length_eq
  exact he.symm.trans NameRun.argument_body_work

/-- The sharing statement fails for call by name on an inhabited program,
both in total interaction work and in work attributed to the argument body. -/
theorem strict_separation :
    Need.cost NeedRun.labels < Need.cost NameRun.labels ∧
      Need.attributedWork NeedRun.argumentBody NeedRun.labels <
        Need.attributedWork NameRun.argumentBody NameRun.labels := by
  rw [NeedRun.work, NameRun.work, NeedRun.argument_body_work, NameRun.argument_body_work]
  decide

/-- Both returned nets have the same strict readback and no garbage. -/
theorem same_value :
    Need.Output NeedRun.after17 value ∧ Need.Output NameRun.after20 value ∧
      Need.readback NeedRun.after17 4 (.free 0) = some value ∧
      Need.readback NameRun.after20 4 (.free 0) = some value :=
  ⟨NeedRun.output, NameRun.output,
    Lazy.output_readback NeedRun.output 4 (by decide),
    Lazy.output_readback NameRun.output 4 (by decide)⟩

end TreeCalculus.Ix.Lazy.SharingExample
