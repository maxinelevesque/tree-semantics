/-
# Coverage of the canonical duplicator residual origins

**`copyOrigin_old_covered`** covers every surviving old agent.
**`copyOrigin_created_covered`** covers every RHS index of all three
copy rules. **`R.copy_agent_correspondence`** constructs an injective tidy
residual naming with exact agent-store correspondence under canonical firing.

Not proved here. The resulting naming does not yet relate the wires for
stem or fork copying. Full one-step simulation and unconditional run/count
transfers are not consequences of agent-store correspondence alone.
-/
import TreeCalculus.IxPolarSimCopyOrigin

namespace TreeCalculus.Ix.Polar

/-- An old constructor at a relocated origin retains that exact old identity. -/
theorem copyOrigin_old_constructor {N : INet.Net} {n : INet.Name}
    {r : TextRoot} {pos : List Bool} {k : NetsKind}
    (hk : TextKind N (.cons (childRootOrigin .dup n r pos).1
      (childRootOrigin .dup n r pos).2) k) :
    copyOrigin N n (.cons r pos) = .old (.cons (childRootOrigin .dup n r pos).1
      (childRootOrigin .dup n r pos).2) := by
  obtain ⟨w, ho, hk⟩ := hk
  have hs := siteWire_some.mpr ho
  cases w <;> simp [copyOrigin, hs] <;> cases hk

/-- Every surviving old identity has an agent with exactly that origin. -/
theorem copyOrigin_old_covered {N : INet.Net} (hw : INet.WF N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (y : TextAgent) (k : NetsKind) (hy : TextKind N y k)
    (hyd : ν.name y ≠ ν.name (.dup n))
    (hyc : ν.name y ≠ ν.name (.cons (.dup n) [])) :
    ∃ x, TextKind (INet.fireDup N n t) x k ∧ copyOrigin N n x = .old y := by
  cases y with
  | era m => exact ⟨.era m, by simpa [TextKind, INet.fireDup] using hy, rfl⟩
  | dup m =>
    have hm : m ≠ n := fun he => hyd (by simp [he])
    have hp : (N.dup n).isSome := by simp [hn]
    have h₀ := hw.1.ne_child hp hy.1 false
    have h₁ := hw.1.ne_child hp hy.1 true
    refine ⟨.dup m, ⟨?_, hy.2⟩, by simp [copyOrigin, h₀, h₁]⟩
    simpa [INet.fireDup, kids_other_eq N.dup n t hm h₀ h₁] using hy.1
  | cons r pos =>
    obtain ⟨w, ho, hk⟩ := hy
    have hne : (r, pos) ≠ (.dup n, []) := by
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hyc rfl
    obtain ⟨r', pos', _, hsite, ho'⟩ := occurrence_propagate_destination .dup hw.1 hn ho hne
    have hk' : TextKind (relocateDup N n t) (.cons r' pos') k := ⟨w, ho', hk⟩
    have hnew : TextKind (INet.fireDup N n t) (.cons r' pos') k :=
      (textKind_mapText_sig_cons _ ht n r' pos' k).2 (.inl hk')
    refine ⟨.cons r' pos', hnew, ?_⟩
    have hold : TextKind N (.cons (childRootOrigin .dup n r' pos').1
        (childRootOrigin .dup n r' pos').2) k := by simpa [hsite] using ⟨w, ho, hk⟩
    simpa [hsite] using copyOrigin_old_constructor (n := n) hold

/-- Every RHS creation index is represented by its output head or child duplicator. -/
theorem copyOrigin_created_covered {N : INet.Net} (hf : Fragment N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (i : Nat) (k : NetsKind) (hi : (deltaRule t).rhs.kinds[i]? = some k) :
    ∃ x, TextKind (INet.fireDup N n t) x k ∧ copyOrigin N n x = .created i := by
  have head : ∀ b : Bool, ∃ x, TextKind (INet.fireDup N n t) x (deltaRule t).right ∧
      copyOrigin N n x = .created (if b then 1 else 0) := by
    intro b
    obtain ⟨s, hs, _⟩ := hf.linear n b (by simp [hn])
    obtain ⟨pos, ho⟩ := uses_occurrence hs
    have hne : (s.1, pos) ≠ (.dup n, []) := by
      intro he
      obtain ⟨hr, hp⟩ := Prod.mk.inj he
      have ho' : Occurrence N (.dup n) [] (.port n b) := by simpa [hr, hp] using ho
      have eq := occurrence_unique ho' (show Occurrence N (.dup n) [] t from ⟨t, hn, rfl⟩)
      rw [← eq] at ht
      cases ht
    obtain ⟨r', pos', _, hsite, ho'⟩ := occurrence_propagate_destination .dup hf.wf.1 hn ho hne
    have hk := deltaRule_right ht
    have hnew : TextKind (INet.fireDup N n t) (.cons r' pos') (deltaRule t).right :=
      (textKind_mapText_sig_cons _ ht n r' pos' _).2 (.inr ⟨b, ho', hk⟩)
    refine ⟨.cons r' pos', hnew, ?_⟩
    have hlookup : siteWire N (childRootOrigin .dup n r' pos').1
        (childRootOrigin .dup n r' pos').2 = some (.port n b) := by
      simpa [hsite] using siteWire_some.mpr ho
    simp [copyOrigin, hlookup]
  have child : ∀ b : Bool, (t.child b).isSome →
      ∃ x, TextKind (INet.fireDup N n t) x .delta ∧
        copyOrigin N n x = .created (if b then 3 else 2) := by
    intro b hb
    refine ⟨.dup (n ++ [b]), ⟨?_, rfl⟩, ?_⟩
    · simpa only [INet.fireDup, Option.isSome_map, kids_child_eq hf.wf.1 hn b] using hb
    · cases b <;> simp [copyOrigin]
  cases t with
  | port m b => cases ht
  | leaf =>
    cases i with
    | zero => have hk : k = .leaf := (Option.some.inj hi).symm; subst k; exact head false
    | succ i => cases i with
      | zero => have hk : k = .leaf := (Option.some.inj hi).symm; subst k; exact head true
      | succ i => change (none : Option NetsKind) = some k at hi; cases hi
  | stem w =>
    cases i with
    | zero => have hk : k = .stem := (Option.some.inj hi).symm; subst k; exact head false
    | succ i => cases i with
      | zero => have hk : k = .stem := (Option.some.inj hi).symm; subst k; exact head true
      | succ i => cases i with
        | zero => have hk : k = .delta := (Option.some.inj hi).symm; subst k; exact child false rfl
        | succ i => change (none : Option NetsKind) = some k at hi; cases hi
  | fork u v =>
    cases i with
    | zero => have hk : k = .fork := (Option.some.inj hi).symm; subst k; exact head false
    | succ i => cases i with
      | zero => have hk : k = .fork := (Option.some.inj hi).symm; subst k; exact head true
      | succ i => cases i with
        | zero => have hk : k = .delta := (Option.some.inj hi).symm; subst k; exact child false rfl
        | succ i => cases i with
          | zero => have hk : k = .delta := (Option.some.inj hi).symm; subst k; exact child true rfl
          | succ i => change (none : Option NetsKind) = some k at hi; cases hi

/-- All three copy interactions have exact, injective, tidy residual agent naming. -/
theorem R.copy_agent_correspondence {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) :
    ∃ ν' : AgentNaming (INet.fireDup N n t),
      (∀ x, ν'.name x = originName ν.name (ν.name (.dup n))
        (ν.name (.cons (.dup n) [])) (copyOrigin N n x)) ∧
      ∀ a k, (fire M (deltaRule t) (ν.name (.dup n)) (ν.name (.cons (.dup n) []))).agents a = some k ↔
        ∃ x, TextKind (INet.fireDup N n t) x k ∧ ν'.name x = a := by
  have he := named_dup_enabled ν ha hw hn ht
  have hc := copyOrigin_compatible hr.fragment.wf ν hn ht
  let ν' := residual_agentNaming hr.wf ν ha he.active.left he.active.right
    (copyOrigin N n) hc (copyOrigin_injective hr.fragment hn ht)
  refine ⟨ν', fun _ => rfl, ?_⟩
  exact residual_agents_iff hr.wf ν ha he.active.left (copyOrigin N n) hc
    (copyOrigin_old_covered hr.fragment.wf ν hn ht)
    (copyOrigin_created_covered hr.fragment hn ht)

end TreeCalculus.Ix.Polar
