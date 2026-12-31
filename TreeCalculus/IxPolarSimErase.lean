/-
# One-step simulation of all three eraser interactions

**`R.fireEra`** relates every textual eraser reduct in the frozen fragment
to the canonical consumer-first Ix firing. It uses relocated old constructor
names and canonical child eraser creations. **`R.era_forward`** includes the
corresponding Ix step; **`R.era_backward`** reflects any particular eraser
firing, preserving both actual names and the rule.

Not proved here. Duplicator interactions are treated in `IxPolarSimCopy`;
full simulation and exact-count transfers are packaged in `IxPolarSimStep`
and `IxPolarSimTransfer`.
-/
import TreeCalculus.IxPolarSimEraseEdges
import TreeCalculus.IxPolarSimEraseLeaf
import TreeCalculus.IxPolarSimEdges

namespace TreeCalculus.Ix.Polar

/-- All eraser interactions preserve the structural relation under canonical firing. -/
theorem R.fireEra {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true)
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) :
    R (INet.fireEra N n t)
      (fire M (epsilonRule t) (ν.name (.era n)) (ν.name (.cons (.era n) []))) := by
  let a := ν.name (.era n)
  let b := ν.name (.cons (.era n) [])
  have he := named_era_enabled ν ha hw hn ht
  have hc := eraseOrigin_compatible hr.fragment.wf ν hn ht
  let ν' := residual_agentNaming hr.wf ν ha he.active.left he.active.right
    (eraseOrigin n) hc (eraseOrigin_injective hr.fragment.wf hn)
  have ha' : ∀ c k, (fire M (epsilonRule t) a b).agents c = some k ↔
      ∃ x, TextKind (INet.fireEra N n t) x k ∧ ν'.name x = c := by
    intro c k
    exact residual_agents_iff hr.wf ν ha he.active.left (eraseOrigin n) hc
      (eraseOrigin_old_covered hr.fragment.wf ν hn)
      (eraseOrigin_created_covered hr.fragment.wf hn ht) c k
  have hf' := fragment_step hr.fragment (INet.Step.era hn ht)
  apply relation_of_edges hf' ν' ((he.step (epsilonRule_mem t)).wf netsTable_wellFormed hr.wf)
    ha' hr.named.choose_spec.2.2.1
    ((nets_fire_loops hr.wf (epsilonRule_mem t) he).trans hr.named.choose_spec.2.2.2)
  intro p q hedge
  have hout : ¬ (p.owner = some a ∨ p.owner = some b) := by
    intro h
    rcases h with h | h
    · obtain ⟨x, k, hx, ex⟩ := textEdge_owner hf'.valid ν'.name hedge (.inl h)
      have hp := (ha' a k).2 ⟨x, hx, ex⟩
      simp [fire, a] at hp
    · obtain ⟨x, k, hx, ex⟩ := textEdge_owner hf'.valid ν'.name hedge (.inl h)
      have hp := (ha' b k).2 ⟨x, hx, ex⟩
      simp [fire, b] at hp
  obtain ⟨r, pos, w, ho, hs, hp⟩ := hedge
  have hoOld := ((occurrence_fireEra_origin hr.fragment.wf hn r pos w).1 ho).2
  obtain ⟨qOld, hsOld⟩ := occurrence_sink ν.name hoOld
  have hsOld' : SinkAt N ν.name (childRootOrigin .era n r pos).1
      (childRootOrigin .era n r pos).2
      (consumerPort ν.name (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2) := hsOld.consumer ▸ hsOld
  have hwire := (hw _ _).2 (.inl ⟨_, _, w, hoOld, hsOld', rfl⟩)
  have ep := erase_producer hr.fragment ν hn ht ho
  have eq := erase_consumer hr.fragment.wf ν hn ht ho hs
  have hpo : ¬ ((erasePortMap t a b
      (producerPort ν.name (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2 w)).owner = some a ∨
      (erasePortMap t a b
      (producerPort ν.name (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2 w)).owner = some b) := by
    change ¬ ((erasePortMap t (ν.name (.era n)) (ν.name (.cons (.era n) [])) _).owner = some a ∨ _)
    rw [ep]
    exact hp.symm ▸ hout
  have result := fire_epsilon_replug hr.wf he hwire hpo
  rw [ep, eq] at result
  exact hp ▸ result

/-- Every textual eraser interaction has a corresponding related Ix reduct. -/
theorem R.era_forward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true) :
    ∃ M', Step netsTable M M' ∧ R (INet.fireEra N n t) M' := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  exact ⟨_, (named_era_enabled ν ha hw hn ht).step (epsilonRule_mem t), hr.fireEra hn ht ν ha hw⟩

/-- Reflect the actual firing of any epsilon rule on a represented source. -/
theorem R.era_backward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {r : Rule netsSignature} {a b : Name} (hrule : r ∈ netsTable)
    (hleft : r.left = .epsilon) (he : Enabled M r a b) :
    ∃ N', INet.Step N N' ∧ R N' (fire M r a b) := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  rcases named_step_cases ν ha hw hrule he with
    ⟨n, t, hn, ht, ea, eb, er⟩ | ⟨n, t, hn, ht, ea, eb, er⟩
  · rw [er, deltaRule_left] at hleft
    cases hleft
  · subst r a b
    exact ⟨_, .era hn ht, hr.fireEra hn ht ν ha hw⟩

end TreeCalculus.Ix.Polar
