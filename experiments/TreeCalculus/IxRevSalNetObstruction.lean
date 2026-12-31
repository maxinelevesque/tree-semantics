/-
# An obstruction for literal reversibility on the indirection quotient

**`Overlap.coincident_failure`** first isolates a definitional problem:
even the reversible singleton table `[a[f(e)] ⋈ b[]]` fails literal
Definition 2 over `→+`, because the source of a coincident peak has no
interaction predecessor. Thus the meaningful net statement uses distinct
net classes.

For the two-rule table of `IxRevSalNetTable`, **`net_peak`** constructs
distinct net predecessors of one reduct. **`no_incoming`** excludes any
net predecessor of either source, for all representatives and contexts:
every rule creates `f`, the sources lack `f`, and indirection and renaming
preserve presence of agents. **`quotient_reading_obstruction`** combines
well-formedness, determinism, literal W3 reversibility and failure of the
distinct-arm net diamond. **`distinct_plus_obstruction`** proves failure
also for configuration `→+` with genuinely distinct net arms.

This concerns one formal reading of [Sal18], arXiv:1806.07275v4,
Definitions 3--5 and Proposition 6: clash compares whole pre-indirection
contribution multisets. It does not establish that this predicate captures
the stronger graphical no-overlap gloss after Definition 5. Here the two
inverse occurrences share an `f` cell: the first creates its `e` neighbor,
whereas the second meets an `e` already in the context. Their whole
contributions have unequal lengths. The example therefore distinguishes
these two premises even when indirection is invisible.

Symmetric equations are the Jiresch 2012 section 2.2 convention. Arity,
linearity and freshness are proved, and all displayed source names are
internal. The agent-presence argument works under arbitrary wire-name
renaming; it has no dependence on fixing free labels.

Not proved here. A general theorem under a graphical no-overlap hypothesis,
equivalence with Fernández--Mackie 1999 or `Ix.Net`, and any claim about
other interpretations of the proposition are not established.
-/
import TreeCalculus.IxRevSalNetPeak

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

private theorem avoids_sourceR (sym : Kind) :
    Avoids sym sourceR ↔ sym ≠ .a ∧ sym ≠ .b := by
  change ((∀ t ∈ ([.name 10] : List (Term Kind)), avoidsTerm sym t) ∧
    ∀ e ∈ [Equation.mk (K := Kind) (.agent .a [.name 10]) (.agent .b [])],
      avoidsEquation sym e) ↔ _
  simp [avoidsTerm, ne_comm]

private theorem avoids_sourceS (sym : Kind) :
    Avoids sym sourceS ↔ sym ≠ .k ∧ sym ≠ .l ∧ sym ≠ .e := by
  change ((∀ t ∈ ([.name 10] : List (Term Kind)), avoidsTerm sym t) ∧
    ∀ e ∈ [Equation.mk (K := Kind) (.agent .k [.name 10]) (.agent .l [.agent .e []])],
      avoidsEquation sym e) ↔ _
  simp [avoidsTerm, ne_comm]

theorem sources_avoid_f : Avoids Kind.f sourceR ∧ Avoids Kind.f sourceS :=
  ⟨(avoids_sourceR .f).mpr (by decide), (avoids_sourceS .f).mpr (by decide)⟩

theorem sources_differ_on_a : ¬ Avoids Kind.a sourceR ∧ Avoids Kind.a sourceS :=
  ⟨fun h => ((avoids_sourceR .a).mp h).1 rfl, (avoids_sourceS .a).mpr (by decide)⟩

/-- The sources differ in agent kinds, independently of indirections and labels. -/
theorem sources_not_equivalent : ¬ Equivalent sourceR sourceS :=
  fun he => sources_differ_on_a.1 ((he.avoids Kind.a).mpr sources_differ_on_a.2)

/-- Any suffix of indirections still contains every kind produced by its
initial interaction; this excludes both sources as `→+` targets. -/
theorem no_plus_incoming :
    (∀ c, ¬ Repair.InteractionPlus table c sourceR) ∧
    (∀ c, ¬ Repair.InteractionPlus table c sourceS) := by
  constructor
  · rintro c ⟨b, n, hi, hs⟩
    exact produces_interaction produces_f hi
      (((Equivalent.of_run hs).avoids Kind.f).mpr sources_avoid_f.1)
  · rintro c ⟨b, n, hi, hs⟩
    exact produces_interaction produces_f hi
      (((Equivalent.of_run hs).avoids Kind.f).mpr sources_avoid_f.2)

/-- A single nontrivial reversible rule already shows why coincident arms
must be excluded from the net version of Definition 2. -/
theorem coincident_failure : Reversible [capRule] ∧ ¬ PlusUpwardDiamond [capRule] := by
  have hrev : Reversible [capRule] := by
    constructor
    · intro r hr s hs p q _ _ hc
      have hr' := List.mem_singleton.mp hr
      have hs' := List.mem_singleton.mp hs
      subst r
      subst s
      exact capRule_no_clash p q hc
    · intro r hr
      exact (List.mem_singleton.mp hr) ▸ capRule_connected
  have hprod : Produces [capRule] Kind.f := by
    intro r hr
    have hr' := List.mem_singleton.mp hr
    subst r
    exact ⟨sprout ground, by simp [capRule], sprout_contains_f _⟩
  have hp : Repair.InteractionPlus [capRule] sourceR target :=
    Repair.InteractionPlus.of_interaction_indirection singleton_interaction indirections.2
  refine ⟨hrev, ?_⟩
  intro hd
  obtain ⟨c, ⟨b, n, hi, hs⟩, _⟩ := hd sourceR sourceR target hp hp
  exact produces_interaction hprod hi
    (((Equivalent.of_run hs).avoids Kind.f).mpr sources_avoid_f.1)

def netR : Object signature := of sourceR sourceR_wf
def netS : Object signature := of sourceS sourceS_wf
def netTarget : Object signature := of target target_wf

/-- Two distinct classes reduce by exactly one interaction each to the same class. -/
theorem net_peak : netR ≠ netS ∧ Step table netR netTarget ∧ Step table netS netTarget :=
  ⟨fun he => sources_not_equivalent ((of_eq_iff sourceR_wf sourceS_wf).mp he),
    step_of_plus sourceR_wf target_wf plus_peak.1,
    step_of_plus sourceS_wf target_wf plus_peak.2⟩

/-- There is no incoming step into either source, even after changing
representatives by any finite sequence of alpha and bidirectional indirection. -/
theorem no_incoming : (∀ N, ¬ Step table N netR) ∧ (∀ N, ¬ Step table N netS) :=
  ⟨produces_no_incoming produces_f sourceR_wf sources_avoid_f.1,
    produces_no_incoming produces_f sourceS_wf sources_avoid_f.2⟩

/-- The W3 literal predicate does not imply the distinct-arm diamond for
the specified alpha/indirection quotient reading. -/
theorem quotient_reading_obstruction :
    (∀ r ∈ table, r.WF) ∧ Deterministic table ∧ Reversible table ∧ ¬ UpwardDiamond table := by
  refine ⟨table_wf, deterministic, reversible, ?_⟩
  intro hd
  obtain ⟨N, hN, _⟩ := hd netR netS netTarget net_peak.1 net_peak.2.1 net_peak.2.2
  exact no_incoming.1 N hN

/-- The same example is non-degenerate even as a peak on configurations:
its arms are distinct modulo alpha and all wire subdivision. -/
theorem distinct_plus_obstruction : ¬ DistinctPlusUpwardDiamond table := by
  intro hd
  obtain ⟨c, hc, _⟩ := hd sourceR sourceS target sources_not_equivalent plus_peak.1 plus_peak.2
  exact no_plus_incoming.1 c hc

/-- The literal `→+` diamond fails on the same distinct peak as well. -/
theorem plus_obstruction : ¬ PlusUpwardDiamond table := by
  intro hd
  obtain ⟨c, hc, _⟩ := hd sourceR sourceS target plus_peak.1 plus_peak.2
  exact no_plus_incoming.1 c hc

end TreeCalculus.Ix.Rev.Sal.Net.Overlap
