/-
# Single-redex collision witnesses for Lafont's combinators

**`comb_clash_realized`** retains the equality theorem: `deltaLoopNet` and
W1's `combLoopNet` are distinct well-formed sources with literally equal
empty reducts carrying two loops. **`comb_annihilations_collision`**
strengthens source distinctness to non-isomorphism and records single redexes.
**`comb_equal_boundary_collision`** specializes cross-gluing to all
combinator rules of different unordered kind pairs and equal positive boundary
size: gamma/gamma with delta/delta or gamma/delta, delta/delta with gamma/delta,
and gamma/epsilon with delta/epsilon. These are completed commuting diamonds,
without a whole-body isomorphism requirement. Delta annihilation and both
erasures also have body-criterion self-collisions; gamma is in `IxRevSelf`.
These witnesses concern whole-net predecessor uniqueness, not reversibility.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. This is a list of positive collision witnesses, not an exhaustive
decision procedure. `comb_not_salConnected` supplies the separate connectedness
obstruction to Salikhmetov's reversibility.
-/
import TreeCalculus.IxRevBodyRealize
import TreeCalculus.IxRevGlue
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Rev

/-- Delta annihilation with its own uncrossed outside matching. -/
def deltaLoopNet : Net combSignature where
  agents := fun n => if n = .base 0 ∨ n = .base 1 then some .delta else none
  wire := wireOf [(.principal (.base 0), .principal (.base 1)),
    (.auxiliary (.base 0) 0, .auxiliary (.base 1) 0),
    (.auxiliary (.base 0) 1, .auxiliary (.base 1) 1)]
  interface := 0
  loops := 0

/-- The delta source has finite, linear, completely covered wiring. -/
theorem deltaLoopNet_wf : WF deltaLoopNet := by
  constructor
  · refine ⟨[.base 0, .base 1], fun n => ?_⟩
    by_cases h : n = .base 0 ∨ n = .base 1 <;> simp [deltaLoopNet, h] <;> rfl
  · exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [deltaLoopNet, HasPort, wireOf_support, wireEnds, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [deltaLoopNet, HasPort, wireOf_support, wireEnds, h0, h1, combSignature] <;> omega
    | free i => simp [deltaLoopNet, HasPort, wireOf_support, wireEnds]
  · intro a b ha hb hab
    have present : ∀ n, (deltaLoopNet.agents n).isSome → n = .base 0 ∨ n = .base 1 := by
      intro n hn
      by_cases h : n = .base 0 ∨ n = .base 1
      · exact h
      · simp [deltaLoopNet, h] at hn
    rcases present a ha with rfl | rfl <;> rcases present b hb with rfl | rfl <;>
      simp_all [Name.ancestors]

/-- The second source also performs a genuine enabled table step. -/
theorem deltaLoopNet_step : Step combTable deltaLoopNet
    (fire deltaLoopNet combDeltaDelta (.base 0) (.base 1)) :=
  .fire (by decide) (by decide) (by decide) (by decide) (by exact Or.inr (by decide))

private theorem annihilation_agents {N : Net combSignature} {r : Rule combSignature}
    (hk : r.rhs.kinds = [])
    (hn : ∀ n, N.agents n = none ∨ n = .base 0 ∨ n = .base 1) (n : Name) :
    (fire N r (.base 0) (.base 1)).agents n = none := by
  by_cases he : n = .base 0 ∨ n = .base 1
  · simp [fire, he]
  · cases hi : createdIndex (.base 0) (.base 1) n with
    | some k => simp [fire, he, hi, hk]
    | none =>
      have hold : N.agents n = none := (hn n).elim id (fun h => False.elim (he h))
      simp [fire, he, hi, hold]

private theorem empty_wire {N : Net combSignature} (h : WF N)
    (ha : ∀ n, N.agents n = none) (hi : N.interface = 0) (p : Port) : N.wire p = none := by
  have hp : ¬ HasPort N p := by
    cases p with
    | principal n => simp [HasPort, ha]
    | auxiliary n i => simp [HasPort, ha]
    | free i => simp [HasPort, hi]
  cases he : N.wire p with
  | none => rfl
  | some q => exact False.elim (hp ((h.coverage p).1 (by simp [he])))

/-- **Two different well-formed sources produce equal reducts with two loops.** -/
theorem comb_clash_realized :
    combLoopNet ≠ deltaLoopNet ∧ WF combLoopNet ∧ WF deltaLoopNet ∧
      Step combTable combLoopNet (fire combLoopNet combGammaGamma (.base 0) (.base 1)) ∧
      Step combTable deltaLoopNet (fire deltaLoopNet combDeltaDelta (.base 0) (.base 1)) ∧
      fire combLoopNet combGammaGamma (.base 0) (.base 1) =
        fire deltaLoopNet combDeltaDelta (.base 0) (.base 1) := by
  have hg : ∀ n, (fire combLoopNet combGammaGamma (.base 0) (.base 1)).agents n = none :=
    annihilation_agents rfl (fun n => by
      by_cases h : n = .base 0 ∨ n = .base 1
      · exact .inr h
      · exact .inl (by simp [combLoopNet, h]))
  have hd : ∀ n, (fire deltaLoopNet combDeltaDelta (.base 0) (.base 1)).agents n = none :=
    annihilation_agents rfl (fun n => by
      by_cases h : n = .base 0 ∨ n = .base 1
      · exact .inr h
      · exact .inl (by simp [deltaLoopNet, h]))
  refine ⟨?_, combLoopNet_wf, deltaLoopNet_wf, combLoopNet_step, deltaLoopNet_step, ?_⟩
  · intro he
    have := congrArg (fun N : Net combSignature => N.agents (.base 0)) he
    change some CombKind.gamma = some CombKind.delta at this
    cases this
  · apply Net.ext'
    · intro n; rw [hg, hd]
    · intro p
      rw [empty_wire (combLoopNet_step.wf combTable_wellFormed combLoopNet_wf) hg rfl,
        empty_wire (deltaLoopNet_step.wf combTable_wellFormed deltaLoopNet_wf) hd rfl]
    · rfl
    · decide

/-- Each source has only its displayed unordered active pair. -/
theorem comb_clash_unique_pairs :
    (∀ a b, ActivePair combLoopNet a b →
      (a = .base 0 ∧ b = .base 1) ∨ (a = .base 1 ∧ b = .base 0)) ∧
    (∀ a b, ActivePair deltaLoopNet a b →
      (a = .base 0 ∧ b = .base 1) ∨ (a = .base 1 ∧ b = .base 0)) := by
  constructor <;> intro a b h
  · have ha : a = .base 0 ∨ a = .base 1 := by
      by_cases he : a = .base 0 ∨ a = .base 1
      · exact he
      · have := h.left; simp [combLoopNet, he] at this
    have hb : b = .base 0 ∨ b = .base 1 := by
      by_cases he : b = .base 0 ∨ b = .base 1
      · exact he
      · have := h.right; simp [combLoopNet, he] at this
    have hn := h.ne combLoopNet_wf.wiring
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · have ha : a = .base 0 ∨ a = .base 1 := by
      by_cases he : a = .base 0 ∨ a = .base 1
      · exact he
      · have := h.left; simp [deltaLoopNet, he] at this
    have hb : b = .base 0 ∨ b = .base 1 := by
      by_cases he : b = .base 0 ∨ b = .base 1
      · exact he
      · have := h.right; simp [deltaLoopNet, he] at this
    have hn := h.ne deltaLoopNet_wf.wiring
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- The literal two-loop collision has single-redex sources, with source
distinctness strengthened from inequality to non-isomorphism. -/
theorem comb_annihilations_collision : SingleRedexCollision combTable combGammaGamma combDeltaDelta := by
  have hr : SingleRedex combTable combGammaGamma combLoopNet (.base 0) (.base 1) :=
    ⟨by decide, by decide, by decide, by decide, .inr (by decide), comb_clash_unique_pairs.1⟩
  have hs : SingleRedex combTable combDeltaDelta deltaLoopNet (.base 0) (.base 1) :=
    ⟨by decide, by decide, by decide, by decide, .inr (by decide), comb_clash_unique_pairs.2⟩
  refine ⟨_, _, _, _, _, _, combLoopNet_wf, deltaLoopNet_wf, hr, hs,
    singleRedex_not_iso hr hs (by decide), ?_⟩
  rw [comb_clash_realized.2.2.2.2.2]
  exact NetIso.refl _

/-- All Lafont bodies satisfy the explicit principal-exposure hypothesis. -/
theorem comb_boundaryPrincipals : ∀ r ∈ combTable, BoundaryPrincipals r := by decide

/-- Every distinct unordered kind pair of equal positive boundary size in
the combinator table has a cross-gluing collision, whether or not its whole
RHS is isomorphic to the other one. -/
theorem comb_equal_boundary_collision {r s : Rule combSignature}
    (hr : r ∈ combTable) (hs : s ∈ combTable)
    (hm : boundarySize r = boundarySize s) (hpos : 0 < boundarySize r)
    (hd : ¬ SameKinds r s) : SingleRedexCollision combTable r s :=
  gluing_collision hr hs (combTable_wellFormed r hr) (combTable_wellFormed s hs)
    hm hpos hd (comb_boundaryPrincipals r hr) (comb_boundaryPrincipals s hs)

/-- The review's missing annihilation/commutation collision: zero versus
four created cells, with six versus two agents in its single-redex sources. -/
theorem comb_gamma_commutation_collision :
    SingleRedexCollision combTable combGammaGamma combGammaDelta :=
  comb_equal_boundary_collision (by decide) (by decide) rfl (by decide) (by decide)

theorem comb_delta_commutation_collision :
    SingleRedexCollision combTable combDeltaDelta combGammaDelta :=
  comb_equal_boundary_collision (by decide) (by decide) rfl (by decide) (by decide)

theorem comb_erasures_collision : SingleRedexCollision combTable combGammaEpsilon combDeltaEpsilon :=
  comb_equal_boundary_collision (by decide) (by decide) rfl (by decide) (by decide)

/-- Delta annihilation and both erasures have realized self-collisions. -/
theorem comb_delta_self_collision : SingleRedexCollision combTable combDeltaDelta combDeltaDelta :=
  bodyClash_collision (by decide) (by decide) (by decide) (by decide) comb_delta_self_bodyClash

theorem comb_gammaErasure_self_collision :
    SingleRedexCollision combTable combGammaEpsilon combGammaEpsilon :=
  bodyClash_collision (by decide) (by decide) (by decide) (by decide) comb_gammaErasure_self_bodyClash

theorem comb_deltaErasure_self_collision :
    SingleRedexCollision combTable combDeltaEpsilon combDeltaEpsilon :=
  bodyClash_collision (by decide) (by decide) (by decide) (by decide) comb_deltaErasure_self_bodyClash

end TreeCalculus.Ix.Rev
