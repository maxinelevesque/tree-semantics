/-
# A three-event combinator run with a cause acting only by rewiring

`rewireNet` has two initially independent active pairs: a gamma pair and an
epsilon pair. Gamma annihilation joins two other, already existing epsilon
agents. **`rewire_run`** records three events; **`rewire_swap_run`** witnesses
the independence of the initial two. **`rewire_not_initial`** checks that the
third event is initially disabled and **`rewire_old_agents`** checks that
neither of its agents is a gamma creation. **`rewire_causal_order`** identifies
the only strict causal pair and **`rewire_span`** proves span two;
**`rewire_work`** proves work three.

Not proved here. The general linear-extension realization and executable
parallel rounds remain open as described in `IxEventOrder`. This example uses
W1's `combTable`, independently of every W2 tree-calculus table.
-/
import TreeCalculus.IxEventSpan

namespace TreeCalculus.Ix.Event

/-- Gamma annihilation; its boundary splicing enables the third event. -/
def rewireA : Label := (.base 0, .base 1)
/-- An initially independent epsilon annihilation. -/
def rewireB : Label := (.base 2, .base 3)
/-- Two old epsilon agents joined by the gamma event. -/
def rewireC : Label := (.base 4, .base 5)

/-- Six base agents, with one internal gamma auxiliary wire and two waiting
old epsilon principal ports. The independent epsilon pair has no auxiliaries. -/
def rewireNet : Net combSignature where
  agents := fun n =>
    if n = .base 0 ∨ n = .base 1 then some .gamma
    else if n = .base 2 ∨ n = .base 3 ∨ n = .base 4 ∨ n = .base 5
      then some .epsilon else none
  wire := wireOf
    [(.principal (.base 0), .principal (.base 1)),
     (.principal (.base 2), .principal (.base 3)),
     (.auxiliary (.base 0) 0, .principal (.base 4)),
     (.auxiliary (.base 1) 1, .principal (.base 5)),
     (.auxiliary (.base 0) 1, .auxiliary (.base 1) 0)]
  interface := 0
  loops := 0

/-- The concrete example satisfies full W1 net well-formedness. -/
theorem rewire_wf : WF rewireNet := by
  constructor
  · refine ⟨[.base 0, .base 1, .base 2, .base 3, .base 4, .base 5], fun n => ?_⟩
    by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
      by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
      by_cases h4 : n = .base 4 <;> by_cases h5 : n = .base 5 <;>
      simp [rewireNet, h0, h1, h2, h3, h4, h5] <;> rfl
  · exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
        by_cases h4 : n = .base 4 <;> by_cases h5 : n = .base 5 <;>
        simp [rewireNet, HasPort, wireOf_support, wireEnds, h0, h1, h2, h3, h4, h5] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [rewireNet, HasPort, wireOf_support, wireEnds, h0, h1, combSignature] <;>
        first | omega | (split <;> simp_all [combSignature] <;> omega)
    | free i => simp [rewireNet, HasPort, wireOf_support, wireEnds]
  · intro a b ha hb hab
    have base_only : ∀ n, (rewireNet.agents n).isSome → ∃ i, n = .base i := by
      intro n hn
      cases n with
      | base i => exact ⟨i, rfl⟩
      | made c d k => simp [rewireNet] at hn
    obtain ⟨i, rfl⟩ := base_only a ha
    obtain ⟨j, rfl⟩ := base_only b hb
    simpa [Name.ancestors] using hab

/-- Intermediate net after the gamma splicing. -/
def rewireAfterA := Ix.fire rewireNet combGammaGamma rewireA.1 rewireA.2
/-- Intermediate net after the first two events. -/
def rewireAfterAB := Ix.fire rewireAfterA combEpsilonEpsilon rewireB.1 rewireB.2
/-- Final net (one scalar loop, no agents). -/
def rewireFinal := Ix.fire rewireAfterAB combEpsilonEpsilon rewireC.1 rewireC.2

theorem rewire_step_A : LStep combTable rewireNet rewireA rewireAfterA :=
  .fire (by decide) ⟨by decide, by decide, by decide, .inr (by decide)⟩

theorem rewire_step_B : LStep combTable rewireNet rewireB
    (Ix.fire rewireNet combEpsilonEpsilon rewireB.1 rewireB.2) :=
  .fire (by decide) ⟨by decide, by decide, by decide, .inr (by decide)⟩

theorem rewire_step_AB : LStep combTable rewireAfterA rewireB rewireAfterAB :=
  .fire (by decide) ⟨by decide, by decide, by decide, .inr (by decide)⟩

theorem rewire_step_ABC : LStep combTable rewireAfterAB rewireC rewireFinal :=
  .fire (by decide) ⟨by decide, by decide, by decide, .inr (by decide)⟩

/-- The third event really is enabled by the first event alone. -/
theorem rewire_enabled_after_A : Enabled rewireAfterA combEpsilonEpsilon rewireC.1 rewireC.2 :=
  ⟨by decide, by decide, by decide, .inr (by decide)⟩

/-- An actual labelled three-event run. -/
theorem rewire_run : Run combTable rewireNet [rewireA, rewireB, rewireC] rewireFinal :=
  .cons rewire_step_A (.cons rewire_step_AB (.cons rewire_step_ABC (.nil _)))

/-- The final net has no remaining agents. -/
theorem rewire_final_empty (n : Name) : rewireFinal.agents n = none := by
  cases n with
  | base i =>
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
      by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;>
      by_cases h4 : i = 4 <;> by_cases h5 : i = 5 <;>
      simp [rewireFinal, rewireAfterAB, rewireAfterA, rewireA, rewireB, rewireC,
        fire, createdIndex, rewireNet, h0, h1, h2, h3, h4, h5]
  | made a b k =>
    simp [rewireFinal, rewireAfterAB, rewireAfterA, rewireA, rewireB, rewireC,
      fire, createdIndex, rewireNet, combGammaGamma, combEpsilonEpsilon]
    split <;> (try split) <;> (try split) <;> rfl

/-- Thus the explicit run finishes, with no assumption of normalization. -/
theorem rewire_final_normal : Normal combTable rewireFinal := by
  intro M hs
  cases hs with
  | fire hr ha hb hj ho => rw [rewire_final_empty] at ha; cases ha

/-- The concrete witness used for intrinsic events, causal time and span. -/
def rewireComputation : Finishing combTable rewireNet :=
  ⟨[rewireA, rewireB, rewireC], rewireFinal, rewire_run, rewire_final_normal⟩

/-- Commuting the initial independent events gives the same finishing net. -/
theorem rewire_swap_run : Run combTable rewireNet [rewireB, rewireA, rewireC] rewireFinal := by
  obtain ⟨C, hab, hba⟩ := labelled_diamond combTable_wellFormed combTable_deterministic
    rewire_wf rewire_step_A rewire_step_B (by decide)
  have heq := hab.deterministic combTable_deterministic rewire_step_AB
  subst C
  exact .cons rewire_step_B (.cons hba (.cons rewire_step_ABC (.nil _)))

/-- The third event can also precede the independent epsilon event. -/
theorem rewire_ACB_run : Run combTable rewireNet [rewireA, rewireC, rewireB] rewireFinal := by
  have hc : LStep combTable rewireAfterA rewireC
      (Ix.fire rewireAfterA combEpsilonEpsilon rewireC.1 rewireC.2) :=
    .fire (by decide) rewire_enabled_after_A
  obtain ⟨C, hbc, hcb⟩ := labelled_diamond combTable_wellFormed combTable_deterministic
    (rewire_step_A.wf combTable_wellFormed rewire_wf) rewire_step_AB hc (by decide)
  have heq := hbc.deterministic combTable_deterministic rewire_step_ABC
  subst C
  exact .cons rewire_step_A (.cons hc (.cons hcb (.nil _)))

/-- Initially the old epsilon agents do not face each other. -/
theorem rewire_not_initial {M : Net combSignature} : ¬ LStep combTable rewireNet rewireC M := by
  intro hs
  have hj : rewireNet.wire (.principal rewireC.1) = some (.principal rewireC.2) := by
    cases hs with
    | fire hr he => exact he.joined
  have hn : rewireNet.wire (.principal rewireC.1) ≠ some (.principal rewireC.2) := by decide
  exact hn hj

/-- Neither consumed epsilon name is created by the causal gamma event. -/
theorem rewire_old_agents : ∀ k,
    rewireC.1 ≠ .made rewireA.1 rewireA.2 k ∧
    rewireC.2 ≠ .made rewireA.1 rewireA.2 k := by
  intro k
  constructor <;> intro h <;> cases h

/-- The intrinsic work of this nonempty terminating computation is three. -/
theorem rewire_work : work rewireComputation.events = 3 := rfl

/-- The cardinality of the intrinsic event carrier is also three. -/
theorem rewire_intrinsic_work : rewireComputation.work combTable_wellFormed
    combTable_deterministic rewire_wf = 3 := rfl

/-- The independent epsilon firing alone cannot enable the waiting old pair. -/
theorem rewire_not_after_B {M : Net combSignature} :
    ¬ LStep combTable
      (Ix.fire rewireNet combEpsilonEpsilon rewireB.1 rewireB.2) rewireC M := by
  intro hs
  have hj : (Ix.fire rewireNet combEpsilonEpsilon rewireB.1 rewireB.2).wire
      (.principal rewireC.1) = some (.principal rewireC.2) := by
    cases hs with
    | fire hr he => exact he.joined
  have hn : (Ix.fire rewireNet combEpsilonEpsilon rewireB.1 rewireB.2).wire
      (.principal rewireC.1) ≠ some (.principal rewireC.2) := by decide
  exact hn hj

/-- The gamma event is a strict cause of the old epsilon event. Thus causality
cannot be reduced to consumption of agents created by a predecessor. -/
theorem rewire_cause : Causes combTable rewireNet rewireA rewireC := by
  intro es F hr hn
  have hp := hr.perm combTable_wellFormed combTable_deterministic rewire_wf hn
    rewire_run rewire_final_normal
  cases hr with
  | nil => have hh := hp.length_eq; simp at hh
  | @cons N M F e es hs rest =>
    have he : e ∈ [rewireA, rewireB, rewireC] := hp.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [List.idxOf_cons, rewireA, rewireC]
    · have hm := hs.deterministic combTable_deterministic rewire_step_B
      subst M
      have hp' : es.Perm [rewireA, rewireC] :=
        (hp.trans (List.Perm.swap rewireB rewireA [rewireC])).cons_inv
      cases rest with
      | nil => have hh := hp'.length_eq; simp at hh
      | @cons M K F e es hs' rest' =>
        have he : e ∈ [rewireA, rewireC] := hp'.mem_iff.mp (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp [List.idxOf_cons, rewireA, rewireB, rewireC]
        · exact False.elim (rewire_not_after_B hs')
    · exact False.elim (rewire_not_initial hs)

/-- Among intrinsic events the only strict causal pair is gamma then waiting
old epsilon. The two initially enabled events are incomparable. -/
theorem rewire_causal_order {a b : Label}
    (ha : Occurs combTable rewireNet a) (hb : Occurs combTable rewireNet b) :
    Causes combTable rewireNet a b ↔ a = rewireA ∧ b = rewireC := by
  constructor
  · intro hc
    have h1 := hc _ _ rewire_run rewire_final_normal
    have h2 := hc _ _ rewire_swap_run rewire_final_normal
    have h3 := hc _ _ rewire_ACB_run rewire_final_normal
    have ha := (event_invariance combTable_wellFormed combTable_deterministic
      rewire_wf rewire_run rewire_final_normal a).mp ha
    have hb := (event_invariance combTable_wellFormed combTable_deterministic
      rewire_wf rewire_run rewire_final_normal b).mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [List.idxOf_cons, rewireA, rewireB, rewireC]
  · rintro ⟨rfl, rfl⟩
    exact rewire_cause

/-- The three-event computation has two causal levels. This counts abstract
causal levels, independently of the still-open general round realization. -/
theorem rewire_span : rewireComputation.span combTable_wellFormed
    combTable_deterministic rewire_wf = 2 := by
  let p := rewireComputation.finitePast combTable_wellFormed
    combTable_deterministic rewire_wf
  let a : Events combTable rewireNet :=
    ⟨rewireA, ⟨_, _, rewire_run, rewire_final_normal, by simp⟩⟩
  let c : Events combTable rewireNet :=
    ⟨rewireC, ⟨_, _, rewire_run, rewire_final_normal, by simp⟩⟩
  have lower := Causal.depth_strict p (d := a) (e := c) rewire_cause
  have fits := rewireComputation.depth_fits_span combTable_wellFormed
    combTable_deterministic rewire_wf c
  have upper : rewireComputation.span combTable_wellFormed
      combTable_deterministic rewire_wf ≤ 2 := by
    let sched : Causal.Schedule rewireComputation.time :=
      { stage := fun e => if e.val = rewireC then 1 else 0
        strict := by
          intro d e h
          obtain ⟨hd, he⟩ := (rewire_causal_order d.property e.property).mp h
          simp [hd, he, rewireA, rewireC] }
    apply rewireComputation.span_le_rounds combTable_wellFormed
      combTable_deterministic rewire_wf sched 2
    intro e
    change (if e.val = rewireC then 1 else 0) < 2
    split <;> decide
  change Causal.depth p c < _ at fits
  omega

end TreeCalculus.Ix.Event
