/-
# Full one-step simulation of duplicator interactions

**`R.fireDup`** relates each textual copy reduct in the frozen fragment to
the actual canonical Ix firing. The proof handles old replugged edges and
new internal head-child edges separately, including auxiliary adjacency
inside the firing pair. **`R.dup_forward`** gives the corresponding Ix step.

Not proved here. This module does not package both consumers into the full
forward and backward simulations or transfer runs and counts; those follow
in the simulation and transfer modules.
-/
import TreeCalculus.IxPolarSimCopyEdges
import TreeCalculus.IxPolarSimEraseLeaf
import TreeCalculus.IxPolarSimEdges

namespace TreeCalculus.Ix.Polar

/-- All duplicator interactions preserve the structural relation under canonical firing. -/
theorem R.fireDup {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) :
    R (INet.fireDup N n t)
      (fire M (deltaRule t) (ν.name (.dup n)) (ν.name (.cons (.dup n) []))) := by
  let a := ν.name (.dup n)
  let b := ν.name (.cons (.dup n) [])
  have he := named_dup_enabled ν ha hw hn ht
  have hc := copyOrigin_compatible hr.fragment.wf ν hn ht
  let ν' := residual_agentNaming hr.wf ν ha he.active.left he.active.right
    (copyOrigin N n) hc (copyOrigin_injective hr.fragment hn ht)
  have ha' : ∀ c k, (fire M (deltaRule t) a b).agents c = some k ↔
      ∃ x, TextKind (INet.fireDup N n t) x k ∧ ν'.name x = c := by
    intro c k
    exact residual_agents_iff hr.wf ν ha he.active.left (copyOrigin N n) hc
      (copyOrigin_old_covered hr.fragment.wf ν hn ht)
      (copyOrigin_created_covered hr.fragment hn ht) c k
  have hf' := fragment_step hr.fragment (INet.Step.dup hn ht)
  apply relation_of_edges hf' ν' ((he.step (deltaRule_mem t)).wf netsTable_wellFormed hr.wf)
    ha' (by simpa only [fire, INet.fireDup, List.length_map] using hr.named.choose_spec.2.2.1)
    ((nets_fire_loops hr.wf (deltaRule_mem t) he).trans hr.named.choose_spec.2.2.2)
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
  rcases occurrence_fireDup_cases ht ho with ⟨old, hoProp, hew⟩ |
    ⟨pre, i, child, hpos, hoProp, hb, hwnew⟩
  · subst w
    have hoOld := ((occurrence_relocateDup_origin hr.fragment.wf hn r pos old).1 hoProp).2
    obtain ⟨qProp, hsProp⟩ := occurrence_sink ν'.name hoProp
    have eqProp : qProp = q := hsProp.consumer.trans hs.consumer.symm
    have hsProp' : SinkAt (relocateDup N n t) ν'.name r pos q := eqProp ▸ hsProp
    obtain ⟨qOld, hsOld⟩ := occurrence_sink ν.name hoOld
    have hsOld' : SinkAt N ν.name (childRootOrigin .dup n r pos).1
        (childRootOrigin .dup n r pos).2
        (consumerPort ν.name (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2) := hsOld.consumer ▸ hsOld
    have hwire := (hw _ _).2 (.inl ⟨_, _, old, hoOld, hsOld', rfl⟩)
    have ep := copy_producer hr.fragment ν hn ht hoProp
    have eq := copy_relocated_consumer hr.fragment.wf ν hn ht hsProp'
    have hpo : ¬ ((copyPortMap t a b
        (producerPort ν.name (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2 old)).owner = some a ∨
        (copyPortMap t a b
        (producerPort ν.name (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2 old)).owner = some b) := by
      change ¬ ((copyPortMap t (ν.name (.dup n)) (ν.name (.cons (.dup n) [])) _).owner = some a ∨ _)
      rw [ep]
      exact hp.symm ▸ hout
    have result := fire_delta_replug hr.wf he hwire hpo
    rw [ep, eq] at result
    exact hp ▸ result
  · subst pos w
    have hhead : ν'.name (.cons r pre) = .made a b (if i then 1 else 0) := by
      change originName ν.name a b (copyOrigin N n (.cons r pre)) = _
      rw [copyOrigin_output hr.fragment.wf hn hoProp]
      rfl
    have hproducer : producerPort ν'.name r (pre ++ [child]) (.port (n ++ [child]) i) =
        .auxiliary (.made a b (if child then 3 else 2)) (if i then 1 else 0) := by
      change Port.auxiliary (originName ν.name a b (copyOrigin N n (.dup (n ++ [child])))) _ = _
      cases child <;> simp [copyOrigin, originName]
    have hconsumer : q = .auxiliary (.made a b (if i then 1 else 0)) (if child then 1 else 0) := by
      rw [hs.consumer]
      simp [consumerPort, List.reverse_append, hhead]
    rw [← hp, hproducer, hconsumer]
    exact fire_delta_internal hr.wf he i child hb

/-- Every textual duplicator interaction has a related Ix reduct. -/
theorem R.dup_forward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true) :
    ∃ M', Step netsTable M M' ∧ R (INet.fireDup N n t) M' := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  exact ⟨_, (named_dup_enabled ν ha hw hn ht).step (deltaRule_mem t), hr.fireDup hn ht ν ha hw⟩

end TreeCalculus.Ix.Polar
