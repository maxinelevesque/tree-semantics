/-
# Existence of finite linear textual representatives

**`representative_exists`** constructs an Ix representative of every frozen
`Fragment`, using `canonicalNaming`. Unique textual output occurrences make
wiring functional; the structural naming relation then supplies `WF` and port
polarity through the preceding modules. The construction uses classical choice
of the unique agent kind and unique wire partner, without adding axioms.

Not proved here. A reduct naming compatible with canonical Ix firing is not
constructed, and forward/backward one-interaction simulation is not established.
-/
import TreeCalculus.IxPolarSimUnique

namespace TreeCalculus.Ix.Polar

private theorem edge_sink_unique {N : INet.Net} (ν : TextAgent → Name)
    (hν : ∀ a b, ν a = ν b → a = b) {p p' q : Port}
    (he : TextEdge N ν p q) (he' : TextEdge N ν p' q) : p = p' := by
  obtain ⟨r, pos, w, ho, hs, hp⟩ := he
  obtain ⟨s, path, v, ho', hs', hp'⟩ := he'
  have hc : consumerPort ν r pos = consumerPort ν s path := hs.consumer.symm.trans hs'.consumer
  obtain ⟨rfl, rfl⟩ := consumerPort_injective ν hν r s pos path hc
  have hw := occurrence_unique ho ho'
  subst v
  exact hp.symm.trans hp'

private theorem edge_source_unique {N : INet.Net} (hf : Fragment N)
    (ν : TextAgent → Name) (hν : ∀ a b, ν a = ν b → a = b) {p q q' : Port}
    (he : TextEdge N ν p q) (he' : TextEdge N ν p q') : q = q' := by
  obtain ⟨r, pos, w, ho, hs, hp⟩ := he
  obtain ⟨s, path, v, ho', hs', hp'⟩ := he'
  have heq := hp.trans hp'.symm
  cases w <;> cases v <;>
    simp only [producerPort, Port.principal.injEq, Port.auxiliary.injEq, reduceCtorEq] at heq
  all_goals try
    have hsite := TextAgent.cons.inj (hν _ _ heq)
    obtain ⟨rfl, rfl⟩ := hsite
    exact hs.consumer.trans hs'.consumer.symm
  case port.port n b m c =>
    have hnm : n = m := TextAgent.dup.inj (hν _ _ heq.1)
    have hbc : b = c := by cases b <;> cases c <;> simp_all
    subst m c
    have hfree := occurrence_free hf.valid ho
    have hn : (N.dup n).isSome := by
      cases hn : N.dup n with
      | none => exact False.elim (hfree hn)
      | some _ => rfl
    obtain ⟨rfl, rfl⟩ := port_occurrence_unique hf.linear hn ho ho'
    exact hs.consumer.trans hs'.consumer.symm

private theorem producer_sink_disjoint {N : INet.Net} (ν : TextAgent → Name)
    (hν : ∀ a b, ν a = ν b → a = b) {r s : TextRoot} {pos path : List Bool}
    {w : INet.W} {p : Port} (hs : SinkAt N ν s path p) : producerPort ν r pos w ≠ p := by
  cases w <;> cases hs <;> intro he <;>
    simp only [producerPort, Port.principal.injEq, Port.auxiliary.injEq, reduceCtorEq] at he
  all_goals first
    | have hx := hν _ _ he; cases hx
    | have hx := hν _ _ he.1; cases hx

private theorem edge_source_sink_disjoint {N : INet.Net} (ν : TextAgent → Name)
    (hν : ∀ a b, ν a = ν b → a = b) {p q u : Port}
    (he : TextEdge N ν p q) (he' : TextEdge N ν u p) : False := by
  obtain ⟨r, pos, w, _, _, hp⟩ := he
  obtain ⟨_, _, _, _, hs, _⟩ := he'
  exact producer_sink_disjoint ν hν hs hp

private theorem adjacency_unique {N : INet.Net} (hf : Fragment N)
    (ν : TextAgent → Name) (hν : ∀ a b, ν a = ν b → a = b) {p q q' : Port}
    (he : TextEdge N ν p q ∨ TextEdge N ν q p)
    (he' : TextEdge N ν p q' ∨ TextEdge N ν q' p) : q = q' := by
  rcases he with he | he <;> rcases he' with he' | he'
  · exact edge_source_unique hf ν hν he he'
  · exact False.elim (edge_source_sink_disjoint ν hν he he')
  · exact False.elim (edge_source_sink_disjoint ν hν he' he)
  · exact edge_sink_unique ν hν he he'

private noncomputable def realizeFunction {A B : Type} (rel : A → B → Prop) : A → Option B := by
  classical
  exact fun a => if h : ∃ b, rel a b then some (Classical.choose h) else none

private theorem realizeFunction_iff {A B : Type} (rel : A → B → Prop)
    (hu : ∀ a b c, rel a b → rel a c → b = c) (a : A) (b : B) :
    realizeFunction rel a = some b ↔ rel a b := by
  classical
  by_cases h : ∃ c, rel a c
  · rw [realizeFunction, dite_eq_left h]
    constructor
    · intro he
      have hb := Option.some.inj he
      exact hb ▸ Classical.choose_spec h
    · intro hb
      exact congrArg some (hu a _ b (Classical.choose_spec h) hb)
  · simp only [realizeFunction, dite_eq_right h, reduceCtorEq, false_iff]
    exact fun hb => h ⟨b, hb⟩

/-- Every finite, linear, fully covered textual net has a structural Ix representative. -/
theorem representative_exists {N : INet.Net} (hf : Fragment N) :
    ∃ M : Net netsSignature, R N M := by
  let ν := canonicalNaming N
  let agentRel := fun a k => ∃ x, TextKind N x k ∧ ν.name x = a
  let wireRel := fun p q => TextEdge N ν.name p q ∨ TextEdge N ν.name q p
  have ha : ∀ a k l, agentRel a k → agentRel a l → k = l := by
    rintro a k l ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩
    have he : x = y := initialTextName_injective x y (hxa.trans hya.symm)
    subst y
    exact textKind_unique hx hy
  have hw : ∀ p q u, wireRel p q → wireRel p u → q = u := by
    intro p q u he he'
    exact adjacency_unique hf ν.name initialTextName_injective he he'
  let M : Net netsSignature :=
    ⟨realizeFunction agentRel, realizeFunction wireRel, N.out.length, 0⟩
  refine ⟨M, hf, ν, ?_, ?_, rfl, rfl⟩
  · exact fun a k => realizeFunction_iff agentRel ha a k
  · exact fun p q => realizeFunction_iff wireRel hw p q

/-- Representatives exist with all four W1 invariants and source/sink polarity. -/
theorem representative_exists_wf {N : INet.Net} (hf : Fragment N) :
    ∃ M : Net netsSignature, R N M ∧ WF M ∧ Invariant netsAssignment (fun _ => false) M := by
  obtain ⟨M, hr⟩ := representative_exists hf
  exact ⟨M, hr, hr.wf, hr.invariant⟩

end TreeCalculus.Ix.Polar
