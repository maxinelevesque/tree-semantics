/-
# A scalar-sensitive self-collision for gamma annihilation

**`comb_gamma_self_collision`** exhibits two well-formed single-redex gamma
nets with nonisomorphic auxiliary wiring and equal one-loop reducts. Their
outside matchings are conjugates of gamma's matching under the boundary
three-cycle `[1,2,0,3]`; **`gamma_gluing_sigma`** checks that calculation.
Exchanging the agents does not identify the sources. The separate
`comb_gamma_self_collision_by_body` uses the general body-criterion theorem.
These are whole-net collisions, with no textual clash claim.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. Self-gluing through arbitrary boundary permutations is not established.
Body-automorphism self-witnesses are covered by `self_body_iso_collision`.
-/
import TreeCalculus.IxRevRealize

namespace TreeCalculus.Ix.Rev

/-- A gamma pair with straight cross-pair auxiliary wiring. -/
def gammaStraightNet : Net combSignature :=
  { deltaLoopNet with agents := fun n =>
      if (n = Name.base 0 ∨ n = Name.base 1) then some CombKind.gamma else none }

/-- A gamma pair whose two auxiliaries are wired together on each agent. -/
def gammaInternalNet : Net combSignature where
  agents := gammaStraightNet.agents
  wire := wireOf [(.principal (.base 0), .principal (.base 1)),
    (.auxiliary (.base 0) 0, .auxiliary (.base 0) 1),
    (.auxiliary (.base 1) 0, .auxiliary (.base 1) 1)]
  interface := 0
  loops := 0

private theorem gamma_present (n : Name) :
    (gammaStraightNet.agents n).isSome ↔ n = .base 0 ∨ n = .base 1 := by
  by_cases h : n = .base 0 ∨ n = .base 1 <;> simp [gammaStraightNet, h] <;> rfl

theorem gammaStraightNet_wf : WF gammaStraightNet := by
  constructor
  · exact ⟨[.base 0, .base 1], fun n => by simpa using gamma_present n⟩
  · exact deltaLoopNet_wf.wiring
  · intro p
    have h := deltaLoopNet_wf.coverage p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [gammaStraightNet, deltaLoopNet, HasPort, wireOf_support, wireEnds, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases he : n = .base 0 ∨ n = .base 1 <;>
        simpa [gammaStraightNet, deltaLoopNet, HasPort, he, combSignature] using h
    | free i => exact h
  · intro a b ha hb hab
    rcases (gamma_present a).mp ha with rfl | rfl <;>
      rcases (gamma_present b).mp hb with rfl | rfl <;> simp_all [Name.ancestors]

theorem gammaInternalNet_wf : WF gammaInternalNet := by
  constructor
  · exact gammaStraightNet_wf.finite
  · exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [gammaInternalNet, gammaStraightNet, HasPort, wireOf_support, wireEnds, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [gammaInternalNet, gammaStraightNet, HasPort, wireOf_support, wireEnds,
          h0, h1, combSignature] <;> omega
    | free i => simp [gammaInternalNet, HasPort, wireOf_support, wireEnds]
  · exact gammaStraightNet_wf.tidy

private theorem gamma_only (N : Net combSignature) (hn : WF N)
    (ha : N.agents = gammaStraightNet.agents) : ∀ a b, ActivePair N a b →
      (a = .base 0 ∧ b = .base 1) ∨ (a = .base 1 ∧ b = .base 0) := by
  intro a b h
  have ha' := h.left
  have hb' := h.right
  rw [ha] at ha' hb'
  have ne := h.ne hn.wiring
  rcases (gamma_present a).mp ha' with rfl | rfl <;>
    rcases (gamma_present b).mp hb' with rfl | rfl <;> simp_all

/-- Auxiliary port indices already separate the sources under every name map. -/
theorem gamma_sources_not_iso : ¬ NetIso gammaStraightNet gammaInternalNet := by
  rintro ⟨e⟩
  have present : (gammaInternalNet.agents (e.forward (.base 0))).isSome := by
    rw [e.kinds _ (by decide)]
    decide
  have casesName := (gamma_present _).mp present
  have edge := e.wiring (.auxiliary (.base 0) 0) (by exact ⟨.gamma, by decide, by decide⟩)
  rcases casesName with he | he <;>
    simp [gammaStraightNet, deltaLoopNet, gammaInternalNet, mapPort, he, wireOf] at edge

private theorem gamma_empty_agents {N : Net combSignature}
    (ha : N.agents = gammaStraightNet.agents) (n : Name) :
    (fire N combGammaGamma (.base 0) (.base 1)).agents n = none := by
  by_cases he : n = .base 0 ∨ n = .base 1
  · simp [fire, he]
  · cases hc : createdIndex (.base 0) (.base 1) n with
    | none => simp [fire, he, hc, ha, gammaStraightNet]
    | some k => simp [fire, he, hc, combGammaGamma]

private theorem closed_empty_wire {N : Net combSignature} (hn : WF N)
    (ha : ∀ n, N.agents n = none) (hi : N.interface = 0) (p : Port) : N.wire p = none := by
  have hp : ¬ HasPort N p := by
    cases p <;> simp [HasPort, ha, hi]
  cases he : N.wire p with
  | none => rfl
  | some q => exact False.elim (hp ((hn.coverage p).mp (by simp [he])))

/-- The boundary cycle used for self-gluing induces straight and internal
matchings on the two surviving pairs, respectively. The equality is of wire
stores at every valid boundary, so link orientation and order do not matter. -/
theorem gamma_gluing_sigma :
    Iso combGammaGamma
      { combGammaGamma with rhs := ⟨[], [(.boundary 0, .boundary 2), (.boundary 1, .boundary 3)], 0⟩ }
      [1, 2, 0, 3] [] ∧
    Iso combGammaGamma
      { combGammaGamma with rhs := ⟨[], [(.boundary 0, .boundary 1), (.boundary 2, .boundary 3)], 0⟩ }
      [2, 0, 1, 3] [] := by decide

/-- **Two different placements of the same annihilation rule collide**, with
nonisomorphic sources and literally equal scalar-sensitive reducts. -/
theorem comb_gamma_self_collision : SingleRedexCollision combTable combGammaGamma combGammaGamma := by
  have hr : SingleRedex combTable combGammaGamma gammaStraightNet (.base 0) (.base 1) :=
    ⟨by decide, by decide, by decide, by decide, .inr (by decide),
      gamma_only _ gammaStraightNet_wf rfl⟩
  have hs : SingleRedex combTable combGammaGamma gammaInternalNet (.base 0) (.base 1) :=
    ⟨by decide, by decide, by decide, by decide, .inr (by decide),
      gamma_only _ gammaInternalNet_wf rfl⟩
  refine ⟨_, _, _, _, _, _, gammaStraightNet_wf, gammaInternalNet_wf,
    hr, hs, gamma_sources_not_iso, ?_⟩
  have wr := fire_wf gammaStraightNet_wf (by decide : combGammaGamma.WellFormed)
    hr.left hr.right hr.joined
  have ws := fire_wf gammaInternalNet_wf (by decide : combGammaGamma.WellFormed)
    hs.left hs.right hs.joined
  have equality : fire gammaStraightNet combGammaGamma (.base 0) (.base 1) =
      fire gammaInternalNet combGammaGamma (.base 0) (.base 1) := by
    apply Net.ext'
    · intro n
      rw [gamma_empty_agents (N := gammaStraightNet) rfl,
        gamma_empty_agents (N := gammaInternalNet) rfl]
    · intro p
      rw [closed_empty_wire wr (gamma_empty_agents rfl) rfl,
        closed_empty_wire ws (gamma_empty_agents rfl) rfl]
    · rfl
    · decide
  rw [equality]
  exact NetIso.refl _

/-- The general body-clash realization theorem also covers this self-rule. -/
theorem comb_gamma_self_collision_by_body :
    SingleRedexCollision combTable combGammaGamma combGammaGamma :=
  bodyClash_collision (by decide) (by decide) (by decide) (by decide)
    comb_gamma_self_bodyClash

end TreeCalculus.Ix.Rev
