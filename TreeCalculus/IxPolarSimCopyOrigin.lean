/-
# Canonical residual origins for every duplicator interaction

`copyOrigin` relocates old constructor sites before classifying inserted
heads. Heads at the two output occurrences use RHS indices zero and one;
child duplicators use indices two and three. **`copyOrigin_compatible`**
and **`copyOrigin_injective`** verify kind compatibility and distinctness.

Not proved here. Compatibility and injectivity provide a residual naming;
wire correspondence after stem and fork copying is a separate obligation.
-/
import TreeCalculus.IxPolarSimCopyLeafOrigin
import TreeCalculus.IxPolarSimOriginSites

namespace TreeCalculus.Ix.Polar

/-- Relocate child syntax first, then distinguish old constructors from copied heads. -/
def copyOrigin (N : INet.Net) (n : INet.Name) : TextAgent → AgentOrigin
  | .dup m => if m = n ++ [false] then .created 2
      else if m = n ++ [true] then .created 3 else .old (.dup m)
  | .era m => .old (.era m)
  | .cons r pos =>
    let site := childRootOrigin .dup n r pos
    match siteWire N site.1 site.2 with
    | some (.port m b) => if m = n then .created (if b then 1 else 0)
        else .old (.cons site.1 site.2)
    | _ => .old (.cons site.1 site.2)

/-- Origins of live new constructors distinguish survivors and the two copied heads. -/
theorem copyOrigin_cons_cases {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    {r : TextRoot} {pos : List Bool} {k : NetsKind}
    (hx : TextKind (INet.fireDup N n t) (.cons r pos) k) :
    r ≠ .dup n ∧
      ((TextKind N (.cons (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2) k ∧
        copyOrigin N n (.cons r pos) = .old (.cons (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2)) ∨
       ∃ b, Occurrence N (childRootOrigin .dup n r pos).1
          (childRootOrigin .dup n r pos).2 (.port n b) ∧ headKind t = some k ∧
          copyOrigin N n (.cons r pos) = .created (if b then 1 else 0)) := by
  obtain ⟨hr, hcases⟩ := (textKind_fireDup_cons hw hn ht r pos k).1 hx
  refine ⟨hr, ?_⟩
  rcases hcases with hold | ⟨b, ho, hk⟩
  · refine .inl ⟨hold, ?_⟩
    obtain ⟨w, ho, hk⟩ := hold
    have hs := siteWire_some.mpr ho
    cases w <;> simp [copyOrigin, hs] <;> cases hk
  · exact .inr ⟨b, ho, hk, by simp [copyOrigin, siteWire_some.mpr ho]⟩

/-- Live duplicators after the step are survivors or the child-indexed creations. -/
theorem copyOrigin_dup_cases {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t)
    {m : INet.Name} {k : NetsKind} (hx : TextKind (INet.fireDup N n t) (.dup m) k) :
    (TextKind N (.dup m) k ∧ m ≠ n ∧ copyOrigin N n (.dup m) = .old (.dup m)) ∨
      ∃ b, m = n ++ [b] ∧ (t.child b).isSome ∧ k = .delta ∧
        copyOrigin N n (.dup m) = .created (if b then 3 else 2) := by
  have hp : (INet.kids n t N.dup m).isSome := by simpa only [INet.fireDup, Option.isSome_map] using hx.1
  by_cases h₀ : m = n ++ [false]
  · subst m
    exact .inr ⟨false, rfl, by simpa [kids_child_eq hw.1 hn] using hp, hx.2,
      by simp [copyOrigin]⟩
  by_cases h₁ : m = n ++ [true]
  · subst m
    exact .inr ⟨true, rfl, by simpa [kids_child_eq hw.1 hn] using hp, hx.2,
      by simp [copyOrigin]⟩
  have hm := (INet.kids_isSome hp).1
  exact .inl ⟨⟨by simpa [kids_other_eq N.dup n t hm h₀ h₁] using hp, hx.2⟩,
    hm, by simp [copyOrigin, h₀, h₁]⟩

/-- All canonical copy origins have the required RHS kind or a surviving old kind. -/
theorem copyOrigin_compatible {N : INet.Net} (hw : INet.WF N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true) :
    OriginCompatible N (INet.fireDup N n t) ν.name (deltaRule t)
      (ν.name (.dup n)) (ν.name (.cons (.dup n) [])) (copyOrigin N n) := by
  have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.dup n) []) (deltaRule t).right :=
    ⟨t, ⟨t, hn, rfl⟩, deltaRule_right ht⟩
  have old : ∀ x k, TextKind N x k → x ≠ .dup n → x ≠ .cons (.dup n) [] →
      TextKind N x k ∧ ν.name x ≠ ν.name (.dup n) ∧ ν.name x ≠ ν.name (.cons (.dup n) []) := by
    intro x k hx hxd hxc
    exact ⟨hx, fun h => hxd (ν.injective _ _ _ _ hx hd h),
      fun h => hxc (ν.injective _ _ _ _ hx hc h)⟩
  intro x k hx
  cases x with
  | era m =>
    have hold : TextKind N (.era m) k := by simpa [TextKind, INet.fireDup] using hx
    exact old _ _ hold (by simp) (by simp)
  | dup m =>
    rcases copyOrigin_dup_cases hw hn hx with ⟨hold, hm, ho⟩ | ⟨b, _, hb, rfl, ho⟩
    · rw [ho]
      exact old _ _ hold (by simpa using hm) (by simp)
    · rw [ho]
      cases t <;> cases b <;> simp_all [INet.W.child, deltaRule, netsDeltaLeaf,
        netsDeltaStem, netsDeltaFork, INet.W.isCons] <;> rfl
  | cons r pos =>
    obtain ⟨hr, hcases⟩ := copyOrigin_cons_cases hw hn ht hx
    rcases hcases with ⟨hold, ho⟩ | ⟨b, _, hk, ho⟩
    · rw [ho]
      apply old _ _ hold (by simp)
      intro he
      have hsite := TextAgent.cons.inj he
      exact childRootOrigin_ne_head .dup n r pos hr (Prod.ext hsite.1 hsite.2)
    · rw [ho]
      cases t <;> cases b <;> simp_all [headKind, deltaRule, netsDeltaLeaf,
        netsDeltaStem, netsDeltaFork] <;> rfl

/-- Live origins are injective; copied heads use linearity of the old output sites. -/
theorem copyOrigin_injective {N : INet.Net} (hf : Fragment N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (x y : TextAgent) (k l : NetsKind)
    (hx : TextKind (INet.fireDup N n t) x k) (hy : TextKind (INet.fireDup N n t) y l)
    (he : copyOrigin N n x = copyOrigin N n y) : x = y := by
  have cons_ne_dup : ∀ r pos m k l,
      TextKind (INet.fireDup N n t) (.cons r pos) k →
      TextKind (INet.fireDup N n t) (.dup m) l →
      copyOrigin N n (.cons r pos) ≠ copyOrigin N n (.dup m) := by
    intro r pos m k l hc hd heq
    rcases (copyOrigin_cons_cases hf.wf hn ht hc).2 with ⟨_, ho⟩ | ⟨b, _, _, ho⟩ <;>
      rcases copyOrigin_dup_cases hf.wf hn hd with ⟨_, _, hd⟩ | ⟨c, _, _, _, hd⟩ <;>
      rw [ho, hd] at heq
    · cases heq
    · cases heq
    · cases heq
    · cases b <;> cases c <;> cases heq
  have cons_ne_era : ∀ r pos m k,
      TextKind (INet.fireDup N n t) (.cons r pos) k →
      copyOrigin N n (.cons r pos) ≠ copyOrigin N n (.era m) := by
    intro r pos m k hc heq
    rcases (copyOrigin_cons_cases hf.wf hn ht hc).2 with ⟨_, ho⟩ | ⟨b, _, _, ho⟩ <;>
      rw [ho] at heq <;> cases heq
  cases x with
  | era m =>
    cases y with
    | era j => exact AgentOrigin.old.inj he
    | dup j =>
      rcases copyOrigin_dup_cases hf.wf hn hy with ⟨_, _, ho⟩ | ⟨b, _, _, _, ho⟩ <;>
        rw [ho] at he <;> cases he
    | cons r pos => exact False.elim (cons_ne_era r pos m l hy he.symm)
  | dup m =>
    cases y with
    | cons r pos => exact False.elim (cons_ne_dup r pos m l k hy hx he.symm)
    | era j =>
      rcases copyOrigin_dup_cases hf.wf hn hx with ⟨_, _, ho⟩ | ⟨b, _, _, _, ho⟩ <;>
        rw [ho] at he <;> cases he
    | dup j =>
      by_cases hm₀ : m = n ++ [false] <;> by_cases hm₁ : m = n ++ [true] <;>
        by_cases hj₀ : j = n ++ [false] <;> by_cases hj₁ : j = n ++ [true] <;>
        simp_all [copyOrigin]
  | cons r pos =>
    cases y with
    | dup j => exact False.elim (cons_ne_dup r pos j k l hx hy he)
    | era j => exact False.elim (cons_ne_era r pos j k hx he)
    | cons s path =>
      obtain ⟨hr, hx⟩ := copyOrigin_cons_cases hf.wf hn ht hx
      obtain ⟨hs, hy⟩ := copyOrigin_cons_cases hf.wf hn ht hy
      have site_inj : childRootOrigin .dup n r pos = childRootOrigin .dup n s path →
          TextAgent.cons r pos = .cons s path := by
        intro h
        obtain ⟨rfl, rfl⟩ := childRootOrigin_injective .dup n hr hs h
        rfl
      rcases hx with ⟨_, hx⟩ | ⟨b, hb, _, hx⟩ <;>
        rcases hy with ⟨_, hy⟩ | ⟨c, hc, _, hy⟩ <;> rw [hx, hy] at he
      · have h := TextAgent.cons.inj (AgentOrigin.old.inj he)
        exact site_inj (Prod.ext h.1 h.2)
      · cases he
      · cases he
      · have hbc : b = c := by cases b <;> cases c <;> simp_all
        subst c
        obtain ⟨hroot, hpos⟩ := port_occurrence_unique hf.linear (by simp [hn]) hb hc
        exact site_inj (Prod.ext hroot hpos)

end TreeCalculus.Ix.Polar
