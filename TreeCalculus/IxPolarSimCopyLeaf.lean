/-
# One-step simulation of copying a leaf in arbitrary fragment context

**`R.fireDup_leaf`** relates a textual leaf-copy reduct to the canonical Ix
firing with both newly created leaf names. **`R.dup_leaf_forward`** gives the
forward step, and **`R.dup_leaf_backward`** reflects its particular fired pair.

Not proved here. Stem and fork copying is proved in `IxPolarSimCopy`;
the full simulations and unconditional exact-count transfers are packaged
in `IxPolarSimStep` and `IxPolarSimTransfer`.
-/
import TreeCalculus.IxPolarSimCopyLeafWire
import TreeCalculus.IxPolarSimEraseLeaf
import TreeCalculus.IxPolarSimEdges

namespace TreeCalculus.Ix.Polar

/-- Copying a leaf preserves the structural relation under canonical firing. -/
theorem R.fireDup_leaf {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) :
    R (INet.fireDup N n .leaf)
      (fire M (netsDeltaLeaf) (ν.name (.dup n)) (ν.name (.cons (.dup n) []))) := by
  let a := ν.name (.dup n)
  let b := ν.name (.cons (.dup n) [])
  have he := named_dup_enabled ν ha hw hn rfl
  have hc := copyLeafOrigin_compatible ν hn
  let ν' := residual_agentNaming hr.wf ν ha he.active.left he.active.right
    (copyLeafOrigin N n) hc (copyLeafOrigin_injective hr.fragment hn)
  have ha' : ∀ c k, (fire M (netsDeltaLeaf) a b).agents c = some k ↔
      ∃ x, TextKind (INet.fireDup N n .leaf) x k ∧ ν'.name x = c := by
    intro c k
    exact residual_agents_iff hr.wf ν ha he.active.left (copyLeafOrigin N n) hc
      (copyLeafOrigin_old_covered ν hn)
      (copyLeafOrigin_created_covered hr.fragment hn) c k
  have hf' := fragment_step hr.fragment (INet.Step.dup hn rfl)
  apply relation_of_edges hf' ν' ((he.step (deltaRule_mem .leaf)).wf netsTable_wellFormed hr.wf)
    ha' (by simpa only [fire, INet.fireDup, List.length_map] using hr.named.choose_spec.2.2.1)
    ((nets_fire_loops hr.wf (deltaRule_mem .leaf) he).trans hr.named.choose_spec.2.2.2)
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
  obtain ⟨_, old, hoOld, hew⟩ := occurrence_copy_leaf.mp ho
  subst w
  obtain ⟨qOld, hsOld⟩ := occurrence_sink ν.name hoOld
  have hsOld' : SinkAt N ν.name r
      pos
      (consumerPort ν.name r
        pos) := hsOld.consumer ▸ hsOld
  have hwire := (hw _ _).2 (.inl ⟨_, _, old, hoOld, hsOld', rfl⟩)
  have ep := copy_leaf_producer hr.fragment ν hn hoOld
  have eq := copy_leaf_consumer ν hn hs
  have hpo : ¬ ((copyLeafPortMap a b
      (producerPort ν.name r
        pos old)).owner = some a ∨
      (copyLeafPortMap a b
      (producerPort ν.name r
        pos old)).owner = some b) := by
    change ¬ ((copyLeafPortMap (ν.name (.dup n)) (ν.name (.cons (.dup n) [])) _).owner = some a ∨ _)
    rw [ep]
    exact hp.symm ▸ hout
  have result := fire_deltaLeaf_replug hr.wf he hwire hpo
  rw [ep, eq] at result
  exact hp ▸ result

/-- Every textual delta/leaf step has a corresponding related Ix reduct. -/
theorem R.dup_leaf_forward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} (hn : N.dup n = some .leaf) :
    ∃ M', Step netsTable M M' ∧ R (INet.fireDup N n .leaf) M' := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  exact ⟨_, (named_dup_enabled ν ha hw hn rfl).step (deltaRule_mem .leaf),
    hr.fireDup_leaf hn ν ha hw⟩

/-- Reflect the actual delta/leaf firing, retaining both canonical parents. -/
theorem R.dup_leaf_backward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {a b : Name} (he : Enabled M netsDeltaLeaf a b) :
    ∃ N', INet.Step N N' ∧ R N' (fire M netsDeltaLeaf a b) := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  rcases named_step_cases ν ha hw (deltaRule_mem .leaf) he with
    ⟨n, t, hn, ht, ea, eb, er⟩ | ⟨n, t, hn, ht, ea, eb, er⟩
  · have htl : t = .leaf := by
      cases t with
      | leaf => rfl
      | stem w => have hh := congrArg Rule.right er; cases hh
      | fork u v => have hh := congrArg Rule.right er; cases hh
      | port m c => cases ht
    subst t a b
    exact ⟨_, .dup hn rfl, hr.fireDup_leaf hn ν ha hw⟩
  · have hl := congrArg Rule.left er
    rw [epsilonRule_left] at hl
    cases hl

end TreeCalculus.Ix.Polar
