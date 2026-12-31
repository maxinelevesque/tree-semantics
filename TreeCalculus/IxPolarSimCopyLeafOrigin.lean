/-
# Residual origins for copying a leaf

`copyLeafOrigin` assigns the two inserted leaf heads to canonical RHS
indices and keeps all surviving agents at their old names. The occurrence
lemmas account for leaf substitution at every syntax path.

Not proved here. These origins do not themselves prove wire correspondence
or a one-step simulation. Copying stems and forks is not covered.
-/
import TreeCalculus.IxPolarSimResidual
import TreeCalculus.IxPolarSimSubst

namespace TreeCalculus.Ix.Polar

/-- Look up the wire at a complete textual site. -/
def siteWire (N : INet.Net) (r : TextRoot) (pos : List Bool) : Option INet.W :=
  (rootWire N r).bind (fun w => atPosition w pos)

theorem siteWire_some {N : INet.Net} {r : TextRoot} {pos : List Bool} {w : INet.W} :
    siteWire N r pos = some w ↔ Occurrence N r pos w := by
  exact Option.bind_eq_some_iff

/-- Substituting leaves creates no additional child positions. -/
theorem position_sig_leaf (n : INet.Name) (w : INet.W) (pos : List Bool) :
    atPosition (INet.sig n .leaf w) pos = (atPosition w pos).map (INet.sig n .leaf) := by
  induction pos generalizing w with
  | nil => rfl
  | cons b bs ih =>
    cases w with
    | leaf => rfl
    | stem v => cases b; exact ih v; rfl
    | fork u v => cases b; exact ih u; exact ih v
    | port m i =>
      by_cases hm : m = n <;> cases b <;>
        simp [INet.sig, INet.W.subst, INet.W.head, hm, atPosition, INet.W.child]

/-- Copying a leaf removes just its consumer root before uniform substitution. -/
theorem rootWire_copy_leaf (N : INet.Net) (n : INet.Name) (r : TextRoot) :
    rootWire (INet.fireDup N n .leaf) r =
      if r = .dup n then none else (rootWire N r).map (INet.sig n .leaf) := by
  cases r <;> simp [rootWire, INet.fireDup, INet.kids, INet.W.childAt,
    INet.W.child, List.getElem?_map]
  split <;> rfl

/-- Every new leaf-copy occurrence is the substitution of exactly an old subtree. -/
theorem occurrence_copy_leaf {N : INet.Net} {n : INet.Name}
    {r : TextRoot} {pos : List Bool} {w : INet.W} :
    Occurrence (INet.fireDup N n .leaf) r pos w ↔ r ≠ .dup n ∧
      ∃ v, Occurrence N r pos v ∧ INet.sig n .leaf v = w := by
  simp only [Occurrence, rootWire_copy_leaf]
  by_cases hr : r = .dup n
  · simp [hr]
  · simp only [hr, ite_false, Option.map_eq_some_iff, and_iff_right hr]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, hp⟩
      rw [position_sig_leaf, Option.map_eq_some_iff] at hp
      obtain ⟨v, hv, he⟩ := hp
      exact ⟨v, ⟨u, hu, hv⟩, he⟩
    · rintro ⟨v, ⟨u, hu, hp⟩, he⟩
      exact ⟨INet.sig n .leaf u, ⟨u, hu, rfl⟩,
        by rw [position_sig_leaf, hp]; exact congrArg some he⟩

/-- Copies are placed at the two selected output sites, with no other creations. -/
def copyLeafOrigin (N : INet.Net) (n : INet.Name) : TextAgent → AgentOrigin
  | .cons r pos => match siteWire N r pos with
    | some (.port m b) => if m = n then .created (if b then 1 else 0) else .old (.cons r pos)
    | _ => .old (.cons r pos)
  | x => .old x

/-- At an old constructor site the origin is the same old constructor. -/
theorem copyLeafOrigin_old_cons {N : INet.Net} {n : INet.Name} {r : TextRoot}
    {pos : List Bool} {k : NetsKind} (hk : TextKind N (.cons r pos) k) :
    copyLeafOrigin N n (.cons r pos) = .old (.cons r pos) := by
  obtain ⟨w, ho, hk⟩ := hk
  have hs := siteWire_some.mpr ho
  cases w <;> simp [copyLeafOrigin, hs] <;> cases hk

/-- At an old selected output site the origin is its corresponding RHS head. -/
theorem copyLeafOrigin_copy {N : INet.Net} {n : INet.Name} {r : TextRoot}
    {pos : List Bool} {b : Bool} (ho : Occurrence N r pos (.port n b)) :
    copyLeafOrigin N n (.cons r pos) = .created (if b then 1 else 0) := by
  simp [copyLeafOrigin, siteWire_some.mpr ho]

private theorem leaf_site {N : INet.Net} {n : INet.Name}
    (hn : N.dup n = some .leaf) {pos : List Bool} {w : INet.W}
    (ho : Occurrence N (.dup n) pos w) : pos = [] ∧ w = .leaf := by
  obtain ⟨v, hv, hp⟩ := ho
  have ev : v = .leaf := Option.some.inj (hv.symm.trans hn)
  subst v
  cases pos with
  | nil => exact ⟨rfl, (Option.some.inj hp).symm⟩
  | cons b bs => cases b <;> simp [atPosition, INet.W.child] at hp

/-- The old site of a new constructor is either an old constructor or a selected output. -/
theorem copy_leaf_cons_cases {N : INet.Net} {n : INet.Name}
    {r : TextRoot} {pos : List Bool} {k : NetsKind}
    (hk : TextKind (INet.fireDup N n .leaf) (.cons r pos) k) :
    r ≠ .dup n ∧ (TextKind N (.cons r pos) k ∨
      ∃ b, Occurrence N r pos (.port n b) ∧ k = .leaf) := by
  obtain ⟨w, ho, hk⟩ := hk
  obtain ⟨hr, v, hoOld, rfl⟩ := occurrence_copy_leaf.mp ho
  refine ⟨hr, ?_⟩
  cases v with
  | leaf => exact .inl ⟨_, hoOld, hk⟩
  | stem u => exact .inl ⟨_, hoOld, hk⟩
  | fork u v => exact .inl ⟨_, hoOld, hk⟩
  | port m b =>
    by_cases hm : m = n
    · subst m
      have hk' : k = .leaf := by simpa [INet.sig, INet.W.subst, INet.W.head, headKind] using hk.symm
      exact .inr ⟨b, hoOld, hk'⟩
    · simp [INet.sig, INet.W.subst, hm, headKind] at hk

/-- The leaf-copy origins preserve kinds and exclude the two removed names. -/
theorem copyLeafOrigin_compatible {N : INet.Net} (ν : AgentNaming N)
    {n : INet.Name} (hn : N.dup n = some .leaf) :
    OriginCompatible N (INet.fireDup N n .leaf) ν.name netsDeltaLeaf
      (ν.name (.dup n)) (ν.name (.cons (.dup n) [])) (copyLeafOrigin N n) := by
  have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
  have hl : TextKind N (.cons (.dup n) []) .leaf := ⟨_, ⟨_, hn, rfl⟩, rfl⟩
  have old : ∀ x k, TextKind N x k → x ≠ .dup n → x ≠ .cons (.dup n) [] →
      TextKind N x k ∧ ν.name x ≠ ν.name (.dup n) ∧ ν.name x ≠ ν.name (.cons (.dup n) []) := by
    intro x k hx hxd hxl
    exact ⟨hx, fun h => hxd (ν.injective _ _ _ _ hx hd h),
      fun h => hxl (ν.injective _ _ _ _ hx hl h)⟩
  intro x k hx
  cases x with
  | dup m =>
    have hm : m ≠ n := by
      intro he
      subst m
      simp [TextKind, INet.fireDup, INet.kids] at hx
    have hold : TextKind N (.dup m) k := by
      simpa [TextKind, INet.fireDup, INet.kids, INet.W.childAt, INet.W.child, hm] using hx
    exact old _ _ hold (by simpa using hm) (by simp)
  | era m =>
    have hold : TextKind N (.era m) k := by simpa [TextKind, INet.fireDup] using hx
    exact old _ _ hold (by simp) (by simp)
  | cons r pos =>
    obtain ⟨hr, hcases⟩ := copy_leaf_cons_cases hx
    rcases hcases with hold | ⟨b, ho, rfl⟩
    · rw [copyLeafOrigin_old_cons hold]
      exact old _ _ hold (by simp) (fun he => hr (TextAgent.cons.inj he).1)
    · rw [copyLeafOrigin_copy ho]
      cases b <;> rfl

/-- Two distinct live leaf-copy agents have distinct origins, using output linearity. -/
theorem copyLeafOrigin_injective {N : INet.Net} (hf : Fragment N)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    (x y : TextAgent) (k l : NetsKind)
    (hx : TextKind (INet.fireDup N n .leaf) x k)
    (hy : TextKind (INet.fireDup N n .leaf) y l)
    (he : copyLeafOrigin N n x = copyLeafOrigin N n y) : x = y := by
  have cons_cases : ∀ r pos k, TextKind (INet.fireDup N n .leaf) (.cons r pos) k →
      copyLeafOrigin N n (.cons r pos) = .old (.cons r pos) ∨
      ∃ b, Occurrence N r pos (.port n b) ∧
        copyLeafOrigin N n (.cons r pos) = .created (if b then 1 else 0) := by
    intro r pos k hk
    rcases (copy_leaf_cons_cases hk).2 with hk | ⟨b, ho, _⟩
    · exact .inl (copyLeafOrigin_old_cons hk)
    · exact .inr ⟨b, ho, copyLeafOrigin_copy ho⟩
  cases x with
  | dup m =>
    cases y with
    | dup j => exact AgentOrigin.old.inj he
    | era j => cases he
    | cons r pos =>
      rcases cons_cases r pos l hy with ho | ⟨b, _, ho⟩ <;> rw [ho] at he <;> cases he
  | era m =>
    cases y with
    | dup j => cases he
    | era j => exact AgentOrigin.old.inj he
    | cons r pos =>
      rcases cons_cases r pos l hy with ho | ⟨b, _, ho⟩ <;> rw [ho] at he <;> cases he
  | cons r pos =>
    rcases cons_cases r pos k hx with hxold | ⟨b, hb, hxnew⟩
    · rw [hxold] at he
      cases y with
      | dup j => cases he
      | era j => cases he
      | cons s path =>
        rcases cons_cases s path l hy with hyold | ⟨c, _, hynew⟩
        · rw [hyold] at he; exact AgentOrigin.old.inj he
        · rw [hynew] at he; cases he
    · rw [hxnew] at he
      cases y with
      | dup j => cases he
      | era j => cases he
      | cons s path =>
        rcases cons_cases s path l hy with hyold | ⟨c, hc, hynew⟩
        · rw [hyold] at he; cases he
        · rw [hynew] at he
          have hbc : b = c := by cases b <;> cases c <;> simp_all
          subst c
          obtain ⟨rfl, rfl⟩ := port_occurrence_unique hf.linear (by simp [hn]) hb hc
          rfl

/-- Every old surviving agent is covered by the leaf-copy origins. -/
theorem copyLeafOrigin_old_covered {N : INet.Net} (ν : AgentNaming N)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    (y : TextAgent) (k : NetsKind) (hy : TextKind N y k)
    (hyd : ν.name y ≠ ν.name (.dup n))
    (hyc : ν.name y ≠ ν.name (.cons (.dup n) [])) :
    ∃ x, TextKind (INet.fireDup N n .leaf) x k ∧ copyLeafOrigin N n x = .old y := by
  cases y with
  | dup m =>
    have hm : m ≠ n := fun h => hyd (by simp [h])
    exact ⟨.dup m, by simpa [TextKind, INet.fireDup, INet.kids, INet.W.childAt,
      INet.W.child, hm] using hy, rfl⟩
  | era m => exact ⟨.era m, by simpa [TextKind, INet.fireDup] using hy, rfl⟩
  | cons r pos =>
    obtain ⟨w, ho, hk⟩ := hy
    have hr : r ≠ .dup n := by
      intro he
      subst r
      obtain ⟨rfl, _⟩ := leaf_site hn ho
      exact hyc rfl
    refine ⟨.cons r pos, ⟨INet.sig n .leaf w,
      occurrence_copy_leaf.mpr ⟨hr, w, ho, rfl⟩, ?_⟩, copyLeafOrigin_old_cons ⟨w, ho, hk⟩⟩
    cases w <;> first | exact hk | cases hk

/-- Both canonical leaf heads are covered by their unique textual output sites. -/
theorem copyLeafOrigin_created_covered {N : INet.Net} (hf : Fragment N)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    (i : Nat) (k : NetsKind) (hi : netsDeltaLeaf.rhs.kinds[i]? = some k) :
    ∃ x, TextKind (INet.fireDup N n .leaf) x k ∧ copyLeafOrigin N n x = .created i := by
  have make : ∀ b : Bool, ∃ x, TextKind (INet.fireDup N n .leaf) x .leaf ∧
      copyLeafOrigin N n x = .created (if b then 1 else 0) := by
    intro b
    obtain ⟨s, hs, _⟩ := hf.linear n b (by simp [hn])
    obtain ⟨pos, ho⟩ := uses_occurrence hs
    have hr : s.1 ≠ .dup n := by
      intro he
      have ho' : Occurrence N (.dup n) pos (.port n b) := he ▸ ho
      have h := (leaf_site hn ho').2
      cases h
    exact ⟨.cons s.1 pos, ⟨.leaf, occurrence_copy_leaf.mpr ⟨hr, .port n b, ho, by simp [INet.sig, INet.W.subst, INet.W.head]⟩, rfl⟩,
      copyLeafOrigin_copy ho⟩
  cases i with
  | zero => have hk : k = .leaf := (Option.some.inj hi).symm; subst k; exact make false
  | succ i => cases i with
    | zero => have hk : k = .leaf := (Option.some.inj hi).symm; subst k; exact make true
    | succ i => change (none : Option NetsKind) = some k at hi; cases hi

end TreeCalculus.Ix.Polar
