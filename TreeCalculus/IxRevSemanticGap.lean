/-
# Single-redex collisions include disjoint inverse insertions

**`unary_collision`** inserts the connected unary wire rule `A ⋈ A` on
either of two free wires. Each well-formed source has exactly one active pair;
both reducts have wires 0--1 and 2--3. Fixed free labels prevent a source
isomorphism. **`unary_bodyReversible`** checks the finite rule-local criterion;
`unaryWireRule_no_bodyClash` excludes exchanging the same unary pair.

The unary rule is expected reversible in Salikhmetov's sense. This regression
separates `SingleRedexCollision`, which measures failure of whole-net predecessor
uniqueness, from his clash. Disjoint inverse insertions can have a common
predecessor and need not obstruct a backward diamond.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. Reversibility of the unary rule in his sense is not formalized.
The collision disproves completeness of `BodyClash` for whole-net collisions;
`bodyClash_collision` proves the forward implication for well-formed rules.
-/
import TreeCalculus.IxRevSelf

namespace TreeCalculus.Ix.Rev

/-- Insert the unary active pair into one of two distinctly labelled wires. -/
def unaryInsertion (later : Bool) : Net unarySignature where
  agents := fun n => if n = .base 0 ∨ n = .base 1 then some () else none
  wire := wireOf (if later then
      [(.principal (.base 0), .principal (.base 1)),
       (.auxiliary (.base 0) 0, .free 2), (.auxiliary (.base 1) 0, .free 3),
       (.free 0, .free 1)] else
      [(.principal (.base 0), .principal (.base 1)),
       (.auxiliary (.base 0) 0, .free 0), (.auxiliary (.base 1) 0, .free 1),
       (.free 2, .free 3)])
  interface := 4
  loops := 0

theorem unaryInsertion_wf (later : Bool) : WF (unaryInsertion later) := by
  constructor
  · refine ⟨[.base 0, .base 1], fun n => ?_⟩
    by_cases h : n = .base 0 ∨ n = .base 1 <;> simp [unaryInsertion, h] <;> rfl
  · cases later <;> exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;> cases later <;>
        simp [unaryInsertion, HasPort, wireOf_support, wireEnds, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;> cases later <;>
        simp [unaryInsertion, HasPort, wireOf_support, wireEnds, h0, h1, unarySignature] <;> omega
    | free i =>
      cases later <;> simp [unaryInsertion, HasPort, wireOf_support, wireEnds] <;> omega
  · intro a b ha hb hab
    have present : ∀ n, ((unaryInsertion later).agents n).isSome →
        n = .base 0 ∨ n = .base 1 := by
      intro n h
      by_cases he : n = .base 0 ∨ n = .base 1
      · exact he
      · simp [unaryInsertion, he] at h
    rcases present a ha with rfl | rfl <;> rcases present b hb with rfl | rfl <;>
      simp_all [Name.ancestors]

theorem unaryInsertion_singleRedex (later : Bool) :
    SingleRedex [unaryWireRule] unaryWireRule (unaryInsertion later) (.base 0) (.base 1) := by
  refine ⟨by decide, by simp [unaryInsertion, unaryWireRule],
    by simp [unaryInsertion, unaryWireRule], ?_, .inr (by decide), ?_⟩
  · cases later <;> decide
  · intro a b h
    have present : ∀ n, ((unaryInsertion later).agents n).isSome →
        n = .base 0 ∨ n = .base 1 := by
      intro n hn
      by_cases he : n = .base 0 ∨ n = .base 1
      · exact he
      · simp [unaryInsertion, he] at hn
    have ne := h.ne (unaryInsertion_wf later).wiring
    rcases present a h.left with rfl | rfl <;>
      rcases present b h.right with rfl | rfl <;> simp_all

theorem unaryInsertion_not_iso : ¬ NetIso (unaryInsertion false) (unaryInsertion true) := by
  rintro ⟨e⟩
  have edge := e.wiring (.free 0) (by show 0 < 4; decide)
  simp [mapPort, unaryInsertion, wireOf] at edge

private theorem unary_reduct_agents (later : Bool) (n : Name) :
    (fire (unaryInsertion later) unaryWireRule (.base 0) (.base 1)).agents n = none := by
  by_cases he : n = .base 0 ∨ n = .base 1
  · simp [fire, he]
  · cases hc : createdIndex (.base 0) (.base 1) n with
    | none => simp [fire, he, hc, unaryInsertion]
    | some k => simp [fire, he, hc, unaryWireRule]

/-- Both insertions contract to the same pair of free wires, with no loops. -/
theorem unaryInsertion_reduct_eq :
    fire (unaryInsertion false) unaryWireRule (.base 0) (.base 1) =
      fire (unaryInsertion true) unaryWireRule (.base 0) (.base 1) := by
  have wf (later : Bool) : WF (fire (unaryInsertion later) unaryWireRule (.base 0) (.base 1)) := by
    have h := unaryInsertion_singleRedex later
    exact fire_wf (unaryInsertion_wf later) unaryWireRule_wellFormed h.left h.right h.joined
  have none_at (later : Bool) (p : Port)
      (h : ¬ HasPort (fire (unaryInsertion later) unaryWireRule (.base 0) (.base 1)) p) :=
    (wf later).wire_none_of_noPort p h
  apply Net.ext'
  · intro n
    rw [unary_reduct_agents false, unary_reduct_agents true]
  · intro p
    cases p with
    | principal n =>
      rw [none_at false _ (by simp [HasPort, unary_reduct_agents]),
        none_at true _ (by simp [HasPort, unary_reduct_agents])]
    | auxiliary n i =>
      rw [none_at false _ (by simp [HasPort, unary_reduct_agents]),
        none_at true _ (by simp [HasPort, unary_reduct_agents])]
    | free i =>
      by_cases hi : i < 4
      · have finite : ∀ j ∈ List.range 4,
            (fire (unaryInsertion false) unaryWireRule (.base 0) (.base 1)).wire (.free j) =
            (fire (unaryInsertion true) unaryWireRule (.base 0) (.base 1)).wire (.free j) := by decide
        exact finite i (List.mem_range.mpr hi)
      · rw [none_at false _ (by exact hi), none_at true _ (by exact hi)]
  · rfl
  · decide

/-- Disjoint inverse insertions collide as whole nets. This separates
`SingleRedexCollision` from the intended textual clash: the unary wire rule is
connected and expected reversible in Salikhmetov's sense. -/
theorem unary_collision : SingleRedexCollision [unaryWireRule] unaryWireRule unaryWireRule := by
  refine ⟨_, _, _, _, _, _, unaryInsertion_wf false, unaryInsertion_wf true,
    unaryInsertion_singleRedex false, unaryInsertion_singleRedex true,
    unaryInsertion_not_iso, ?_⟩
  rw [unaryInsertion_reduct_eq]
  exact NetIso.refl _

/-- The connected unary wire rule passes the finite rule-local criterion. -/
theorem unary_bodyReversible : BodyReversible [unaryWireRule] := by decide

end TreeCalculus.Ix.Rev
