/-
# Enabledness and normal forms under structural representation

**`R.enabled_forward`** and **`R.enabled_backward`** show that one side has
an enabled interaction exactly when the other does. They compare sources,
not reducts. Consequently **`R.normal_iff`** proves normal-form correspondence
for every existing structural representative, without assuming a simulation.

Not proved here. Matching enabledness does not identify the reducts. Neither
one-step forward/backward simulation up to `R`, representative existence,
nor exact-length run transfer is concluded from these source-only results.
-/
import TreeCalculus.IxPolarSimGraph

namespace TreeCalculus.Ix.Polar

private theorem constructor_kind {t : INet.W} (ht : t.isCons = true) :
    ∃ k, headKind t = some k ∧ netsAssignment.principal k = true := by
  cases t with
  | leaf => exact ⟨.leaf, rfl, rfl⟩
  | stem _ => exact ⟨.stem, rfl, rfl⟩
  | fork _ _ => exact ⟨.fork, rfl, rfl⟩
  | port _ _ => cases ht

private theorem principal_edge_redex {N : INet.Net} (ν : TextAgent → Name) {a b : Name}
    (he : TextEdge N ν (.principal a) (.principal b)) : ∃ N', INet.Step N N' := by
  obtain ⟨r, pos, w, ho, hs, hp⟩ := he
  cases hs with
  | dup n hn =>
    obtain ⟨v, hv, hvw⟩ := ho
    have ev : v = w := Option.some.inj hvw
    subst v
    have hc : w.isCons = true := by cases w <;> simp_all [producerPort, INet.W.isCons]
    exact ⟨_, .dup hv hc⟩
  | era n hn =>
    obtain ⟨v, hv, hvw⟩ := ho
    have ev : v = w := Option.some.inj hvw
    subst v
    have hc : w.isCons = true := by cases w <;> simp_all [producerPort, INet.W.isCons]
    exact ⟨_, .era hv hc⟩

/-- Any Ix interaction from a representative implies some textual interaction.
This deliberately makes no assertion about the two resulting nets. -/
theorem R.enabled_backward {N : INet.Net} {M M' : Net netsSignature} (hr : R N M)
    (hs : Step netsTable M M') : ∃ N', INet.Step N N' := by
  obtain ⟨ν, _, hw, _⟩ := hr.named
  obtain ⟨a, b, hp⟩ := hs.active
  rcases (hw _ _).1 hp.joined with he | he
  · exact principal_edge_redex ν.name he
  · exact principal_edge_redex ν.name he

private theorem consumer_enabled {N : INet.Net} {M : Net netsSignature}
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p)
    {r : TextRoot} {x : TextAgent} {c : NetsKind} {t : INet.W}
    (hc : TextKind N x c) (hcolor : netsAssignment.principal c = false)
    (ht : t.isCons = true) (ho : Occurrence N r [] t)
    (hs : SinkAt N ν.name r [] (.principal (ν.name x))) :
    ∃ M', Step netsTable M M' := by
  obtain ⟨k, hk, hkp⟩ := constructor_kind ht
  let y := TextAgent.cons r []
  have hy : TextKind N y k := ⟨t, ho, hk⟩
  have hp : producerPort ν.name r [] t = .principal (ν.name y) := by
    cases t <;> simp_all [INet.W.isCons, producerPort, y]
  have hedge : TextEdge N ν.name (.principal (ν.name y)) (.principal (ν.name x)) :=
    ⟨r, [], t, ho, hs, hp⟩
  obtain ⟨rule, hmem, hleft, hright⟩ := netsTable_covers c k hcolor hkp
  have hne : rule.left ≠ rule.right := by
    intro he
    have he' : c = k := hleft.symm.trans (he.trans hright)
    have bad : false = true := hcolor.symm.trans ((congrArg netsAssignment.principal he').trans hkp)
    cases bad
  refine ⟨_, .fire hmem ?_ ?_ ((hw _ _).2 (.inr hedge)) (.inl hne)⟩
  · rw [hleft]
    exact (ha _ _).2 ⟨x, hc, rfl⟩
  · rw [hright]
    exact (ha _ _).2 ⟨y, hy, rfl⟩

/-- Any textual interaction gives an enabled Ix interaction at its representative.
The assertion concerns existence of a step, not correspondence of its reduct. -/
theorem R.enabled_forward {N N' : INet.Net} {M : Net netsSignature} (hr : R N M)
    (hs : INet.Step N N') : ∃ M', Step netsTable M M' := by
  obtain ⟨ν, ha, hw, _⟩ := hr.named
  cases hs with
  | @dup n t hn ht =>
    have hp : (N.dup n).isSome := by simp [hn]
    exact consumer_enabled ν ha hw (r := .dup n) (x := .dup n) (c := .delta)
      ⟨hp, rfl⟩ rfl ht ⟨t, hn, rfl⟩ (.dup n hp)
  | @era n t hn ht =>
    have hp : (N.era n).isSome := by simp [hn]
    exact consumer_enabled ν ha hw (r := .era n) (x := .era n) (c := .epsilon)
      ⟨hp, rfl⟩ rfl ht ⟨t, hn, rfl⟩ (.era n hp)

/-- Normality corresponds exactly for existing structural representatives. -/
theorem R.normal_iff {N : INet.Net} {M : Net netsSignature} (hr : R N M) :
    Normal netsTable M ↔ INet.Normal N := by
  constructor
  · intro hm N' hs
    obtain ⟨M', hM'⟩ := hr.enabled_forward hs
    exact hm M' hM'
  · intro hn M' hs
    obtain ⟨N', hN'⟩ := hr.enabled_backward hs
    exact hn N' hN'

end TreeCalculus.Ix.Polar
