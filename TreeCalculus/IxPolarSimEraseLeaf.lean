/-
# One-step simulation of erasing a leaf in arbitrary fragment context

**`R.fireEra_leaf`** relates the textual reduct to the canonical Ix reduct
for every represented eraser whose input is a leaf. The proof restricts the
old occurrence naming to surviving agents and proves exact agreement of both
stores and wires. **`R.era_leaf_forward`** includes the enabled Ix step, and
**`R.era_leaf_backward`** reflects any firing of the eraser/leaf rule.
The context may contain arbitrary other fragment agents and cycles.

Not proved here. Other eraser interactions and duplicator interactions are
proved in `IxPolarSimErase` and `IxPolarSimCopy`. The full simulations and
unconditional count transfers are packaged in later modules.
-/
import TreeCalculus.IxPolarSimRedex
import TreeCalculus.IxPolarSimUnique

namespace TreeCalculus.Ix.Polar

private theorem atPosition_leaf (pos : List Bool) :
    atPosition .leaf pos = if pos = [] then some .leaf else none := by
  cases pos with
  | nil => rfl
  | cons b bs => cases b <;> rfl

private theorem leaf_root_occurrence {N : INet.Net} {n : INet.Name}
    (hn : N.era n = some .leaf) {pos : List Bool} {w : INet.W}
    (ho : Occurrence N (.era n) pos w) : pos = [] ∧ w = .leaf := by
  obtain ⟨v, hv, hp⟩ := ho
  have he : v = .leaf := Option.some.inj (hv.symm.trans hn)
  subst v
  rw [atPosition_leaf] at hp
  by_cases hpos : pos = []
  · exact ⟨hpos, (Option.some.inj (by simpa [hpos] using hp)).symm⟩
  · simp [hpos] at hp

private theorem rootWire_erase_leaf (N : INet.Net) (n : INet.Name) (r : TextRoot) :
    rootWire (INet.fireEra N n .leaf) r =
      if r = .era n then none else rootWire N r := by
  cases r <;> simp [rootWire, INet.fireEra, INet.kids, INet.W.childAt, INet.W.child]

private theorem occurrence_erase_leaf {N : INet.Net} {n : INet.Name}
    {r : TextRoot} {pos : List Bool} {w : INet.W} :
    Occurrence (INet.fireEra N n .leaf) r pos w ↔
      Occurrence N r pos w ∧ r ≠ .era n := by
  simp only [Occurrence, rootWire_erase_leaf]
  by_cases hr : r = .era n <;> simp [hr]

private theorem kind_erase_leaf {N : INet.Net} {n : INet.Name}
    (hn : N.era n = some .leaf) (x : TextAgent) (k : NetsKind) :
    TextKind (INet.fireEra N n .leaf) x k ↔
      TextKind N x k ∧ x ≠ .era n ∧ x ≠ .cons (.era n) [] := by
  cases x with
  | dup m => simp [TextKind, INet.fireEra]
  | era m =>
    by_cases hm : m = n <;>
      simp [TextKind, INet.fireEra, INet.kids, INet.W.childAt, INet.W.child, hm]
  | cons r pos =>
    constructor
    · rintro ⟨w, ho, hk⟩
      obtain ⟨ho, hr⟩ := occurrence_erase_leaf.mp ho
      exact ⟨⟨w, ho, hk⟩, by simp, fun he => hr (TextAgent.cons.inj he).1⟩
    · rintro ⟨⟨w, ho, hk⟩, _, hx⟩
      have hr : r ≠ .era n := by
        intro he
        subst r
        obtain ⟨rfl, _⟩ := leaf_root_occurrence hn ho
        exact hx rfl
      exact ⟨w, occurrence_erase_leaf.mpr ⟨ho, hr⟩, hk⟩

private theorem sink_erase_leaf {N : INet.Net} {n : INet.Name}
    (_hn : N.era n = some .leaf) (ν : TextAgent → Name)
    {r : TextRoot} {pos : List Bool} {p : Port}
    (hr : r ≠ .era n) :
    SinkAt (INet.fireEra N n .leaf) ν r pos p ↔ SinkAt N ν r pos p := by
  constructor
  · intro hs
    cases hs with
    | dup m hm => exact .dup m hm
    | era m hm =>
      have he : (N.era m).isSome := by
        by_cases hmn : m = n
        · exact False.elim (hr (by simp [hmn]))
        · simpa [INet.fireEra, INet.kids, INet.W.childAt, INet.W.child, hmn] using hm
      exact .era m he
    | output i hi => exact .output i hi
    | child b ho hc => exact .child b (occurrence_erase_leaf.mp ho).1 hc
  · intro hs
    cases hs with
    | dup m hm => exact .dup m hm
    | era m hm =>
      apply SinkAt.era
      have hmn : m ≠ n := fun he => hr (by simp [he])
      simpa [INet.fireEra, INet.kids, INet.W.childAt, INet.W.child, hmn] using hm
    | output i hi => exact .output i hi
    | child b ho hc => exact .child b (occurrence_erase_leaf.mpr ⟨ho, hr⟩) hc

/-- Every owned endpoint of a textual wire belongs to a live textual agent. -/
theorem textEdge_owner {N : INet.Net} (hv : INet.Valid N) (ν : TextAgent → Name)
    {p q : Port} (he : TextEdge N ν p q) {a : Name}
    (hp : p.owner = some a ∨ q.owner = some a) :
    ∃ x k, TextKind N x k ∧ ν x = a := by
  obtain ⟨r, pos, w, ho, hs, rfl⟩ := he
  rcases hp with hp | hp
  · cases w with
    | leaf => exact ⟨.cons r pos, .leaf, ⟨_, ho, rfl⟩, Option.some.inj hp⟩
    | stem v => exact ⟨.cons r pos, .stem, ⟨_, ho, rfl⟩, Option.some.inj hp⟩
    | fork u v => exact ⟨.cons r pos, .fork, ⟨_, ho, rfl⟩, Option.some.inj hp⟩
    | port m b =>
      have hf := occurrence_free hv ho
      have hm : (N.dup m).isSome := by
        cases hm : N.dup m with
        | none => exact False.elim (hf hm)
        | some v => rfl
      exact ⟨.dup m, .delta, ⟨hm, rfl⟩, Option.some.inj hp⟩
  · cases hs with
    | dup m hm => exact ⟨.dup m, .delta, ⟨hm, rfl⟩, Option.some.inj hp⟩
    | era m hm => exact ⟨.era m, .epsilon, ⟨hm, rfl⟩, Option.some.inj hp⟩
    | output i hi => cases hp
    | @child r pos t w b hoParent hcChild =>
      have hk : ∃ k, headKind t = some k := by
        cases t <;> cases b <;> simp [INet.W.child] at hcChild
        all_goals exact ⟨_, rfl⟩
      obtain ⟨k, hk⟩ := hk
      exact ⟨.cons r pos, k, ⟨t, hoParent, hk⟩, Option.some.inj hp⟩

private theorem erased_name_ne {N : INet.Net} {n : INet.Name}
    (hn : N.era n = some .leaf) (ν : AgentNaming N)
    {x : TextAgent} {k : NetsKind} (hx : TextKind (INet.fireEra N n .leaf) x k) :
    ν.name x ≠ ν.name (.era n) ∧ ν.name x ≠ ν.name (.cons (.era n) []) := by
  obtain ⟨hx, hxe, hxc⟩ := (kind_erase_leaf hn x k).1 hx
  have he : TextKind N (.era n) .epsilon := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.era n) []) .leaf := ⟨.leaf, ⟨.leaf, hn, rfl⟩, rfl⟩
  exact ⟨fun e => hxe (ν.injective _ _ _ _ hx he e),
    fun e => hxc (ν.injective _ _ _ _ hx hc e)⟩

private theorem edge_erase_leaf {N : INet.Net} {n : INet.Name}
    (hf : Fragment N) (hn : N.era n = some .leaf) (ν : AgentNaming N) (p q : Port) :
    TextEdge (INet.fireEra N n .leaf) ν.name p q ↔ TextEdge N ν.name p q ∧
      ¬ (p.owner = some (ν.name (.era n)) ∨ p.owner = some (ν.name (.cons (.era n) []))) ∧
      ¬ (q.owner = some (ν.name (.era n)) ∨ q.owner = some (ν.name (.cons (.era n) []))) := by
  constructor
  · intro he
    have outside : ∀ z, (z = p ∨ z = q) →
        ¬ (z.owner = some (ν.name (.era n)) ∨ z.owner = some (ν.name (.cons (.era n) []))) := by
      intro z hz hout
      rcases hout with hout | hout
      · have ho : p.owner = some (ν.name (.era n)) ∨ q.owner = some (ν.name (.era n)) := by
          rcases hz with rfl | rfl; exact .inl hout; exact .inr hout
        obtain ⟨x, k, hx, hxname⟩ := textEdge_owner (INet.Step.valid hf.valid (.era hn rfl)) ν.name he ho
        exact (erased_name_ne hn ν hx).1 hxname
      · have ho : p.owner = some (ν.name (.cons (.era n) [])) ∨
            q.owner = some (ν.name (.cons (.era n) [])) := by
          rcases hz with rfl | rfl; exact .inl hout; exact .inr hout
        obtain ⟨x, k, hx, hxname⟩ := textEdge_owner (INet.Step.valid hf.valid (.era hn rfl)) ν.name he ho
        exact (erased_name_ne hn ν hx).2 hxname
    obtain ⟨r, pos, w, ho, hs, hp⟩ := he
    obtain ⟨ho, hr⟩ := occurrence_erase_leaf.mp ho
    exact ⟨⟨r, pos, w, ho, (sink_erase_leaf hn ν.name hr).1 hs, hp⟩,
      outside p (.inl rfl), outside q (.inr rfl)⟩
  · rintro ⟨⟨r, pos, w, ho, hs, hp⟩, hpout, hqout⟩
    have hr : r ≠ .era n := by
      intro he
      subst r
      obtain ⟨rfl, rfl⟩ := leaf_root_occurrence hn ho
      have hq : q = .principal (ν.name (.era n)) := hs.consumer
      exact hqout (.inl (congrArg Port.owner hq))
    exact ⟨r, pos, w, occurrence_erase_leaf.mpr ⟨ho, hr⟩,
      (sink_erase_leaf hn ν.name hr).2 hs, hp⟩

private theorem fire_epsilonLeaf_agents {M : Net netsSignature} (hf : WF M)
    {a b : Name} (ha : (M.agents a).isSome) (c : Name) :
    (fire M netsEpsilonLeaf a b).agents c =
      if c = a ∨ c = b then none else M.agents c := by
  by_cases hc : c = a ∨ c = b
  · simp [fire, hc]
  · cases he : M.agents c with
    | none => cases hd : createdIndex a b c <;> simp [fire, hc, hd, he, netsEpsilonLeaf]
    | some k => simp [fire, hc, hf.createdIndex_none (b := b) (n := c) ha (by simp [he]), he]

private theorem fire_epsilonLeaf_wire {M : Net netsSignature} (hf : WF M)
    {a b : Name} (ha : (M.agents a).isSome) (p : Port) :
    (fire M netsEpsilonLeaf a b).wire p =
      if p.owner = some a ∨ p.owner = some b then none else M.wire p := by
  by_cases hp : p.owner = some a ∨ p.owner = some b
  · simp [fire, hp]
  · cases he : M.wire p with
    | none => cases hd : createdPort a b p <;>
        simp [fire, hp, initialWire, hd, he, netsEpsilonLeaf, Rule.joins,
          netsSignature, Wire.compose, wireOf]
    | some q =>
      have hd := hf.createdPort_none (b := b) (p := p) ha (by simp [he])
      simp [fire, hp, initialWire, hd, he, netsEpsilonLeaf, Rule.joins,
        netsSignature, Wire.compose]

/-- Erasing a leaf agrees with the canonical Ix firing, under a restricted
version of the original naming; no context restriction beyond `R` is needed. -/
theorem R.fireEra_leaf {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} (hn : N.era n = some .leaf) (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) :
    R (INet.fireEra N n .leaf)
      (fire M netsEpsilonLeaf (ν.name (.era n)) (ν.name (.cons (.era n) []))) := by
  let a := ν.name (.era n)
  let b := ν.name (.cons (.era n) [])
  have he : TextKind N (.era n) .epsilon := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.era n) []) .leaf := ⟨.leaf, ⟨.leaf, hn, rfl⟩, rfl⟩
  have hap : (M.agents a).isSome := by
    rw [(ha a .epsilon).2 ⟨.era n, he, rfl⟩]
    rfl
  let ν' : AgentNaming (INet.fireEra N n .leaf) :=
    { name := ν.name
      injective := fun x y k l hx hy hxy => ν.injective x y k l
        ((kind_erase_leaf hn x k).1 hx).1 ((kind_erase_leaf hn y l).1 hy).1 hxy
      tidy := fun x y k l hx hy hxy => ν.tidy x y k l
        ((kind_erase_leaf hn x k).1 hx).1 ((kind_erase_leaf hn y l).1 hy).1 hxy }
  refine ⟨fragment_step hr.fragment (.era hn rfl), ν', ?_, ?_, ?_, ?_⟩
  · intro c k
    change (fire M netsEpsilonLeaf a b).agents c = some k ↔
      ∃ x, TextKind (INet.fireEra N n .leaf) x k ∧ ν.name x = c
    rw [fire_epsilonLeaf_agents hr.wf (b := b) hap c]
    by_cases hout : c = a ∨ c = b
    · simp only [ite_eq_left hout, reduceCtorEq, false_iff]
      rintro ⟨x, hx, hxc⟩
      have hnne := erased_name_ne hn ν hx
      rcases hout with hout | hout
      · exact hnne.1 (hxc.trans hout)
      · exact hnne.2 (hxc.trans hout)
    · rw [ite_eq_right hout, ha]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxe : x ≠ .era n := fun e => hout (.inl (congrArg ν.name e))
        have hxc : x ≠ .cons (.era n) [] := fun e => hout (.inr (congrArg ν.name e))
        exact ⟨x, (kind_erase_leaf hn x k).2 ⟨hx, hxe, hxc⟩, rfl⟩
      · rintro ⟨x, hx, hxc⟩
        exact ⟨x, ((kind_erase_leaf hn x k).1 hx).1, hxc⟩
  · intro p q
    rw [fire_epsilonLeaf_wire hr.wf hap]
    change (if p.owner = some a ∨ p.owner = some b then none else M.wire p) = some q ↔ _
    by_cases hp : p.owner = some a ∨ p.owner = some b
    · simp only [ite_eq_left hp, reduceCtorEq, false_iff]
      intro hedge
      rcases hedge with hedge | hedge
      · exact ((edge_erase_leaf hr.fragment hn ν p q).1 hedge).2.1 hp
      · exact ((edge_erase_leaf hr.fragment hn ν q p).1 hedge).2.2 hp
    · rw [ite_eq_right hp, hw]
      constructor
      · intro hedge
        have hwire : M.wire p = some q := (hw _ _).2 hedge
        have hq : ¬ (q.owner = some a ∨ q.owner = some b) := by
          intro hq
          have hqa : q = .principal a ∨ q = .principal b := by
            cases q with
            | free i => cases hq <;> contradiction
            | principal c => simpa [Port.owner] using hq
            | auxiliary c i =>
              have hport := (hr.wire_hasPort hwire).2
              obtain ⟨k, hk, hi⟩ := hport
              rcases hq with hq | hq
              · have ec : c = a := Option.some.inj hq
                subst c
                have ek : k = .epsilon := Option.some.inj (hk.symm.trans ((ha _ _).2 ⟨_, he, rfl⟩))
                subst k
                exact False.elim (Nat.not_lt_zero i hi)
              · have ec : c = b := Option.some.inj hq
                subst c
                have ek : k = .leaf := Option.some.inj (hk.symm.trans ((ha _ _).2 ⟨_, hc, rfl⟩))
                subst k
                exact False.elim (Nat.not_lt_zero i hi)
          have hredex := named_era_enabled ν ha hw hn rfl
          rcases hqa with rfl | rfl
          · have eq := Option.some.inj ((hr.wiring.reverse hwire).symm.trans hredex.joined)
            exact hp (.inr (congrArg Port.owner eq))
          · have eq := Option.some.inj ((hr.wiring.reverse hwire).symm.trans
                (hr.wiring.reverse hredex.joined))
            exact hp (.inl (congrArg Port.owner eq))
        rcases hedge with hedge | hedge
        · exact .inl ((edge_erase_leaf hr.fragment hn ν p q).2 ⟨hedge, hp, hq⟩)
        · exact .inr ((edge_erase_leaf hr.fragment hn ν q p).2 ⟨hedge, hq, hp⟩)
      · intro hedge
        rcases hedge with hedge | hedge
        · exact .inl ((edge_erase_leaf hr.fragment hn ν p q).1 hedge).1
        · exact .inr ((edge_erase_leaf hr.fragment hn ν q p).1 hedge).1
  · exact hr.named.choose_spec.2.2.1
  · simpa [fire, netsEpsilonLeaf, Rule.joins, netsSignature, Wire.compose] using
      hr.named.choose_spec.2.2.2

/-- The forward simulation for every eraser/leaf step in the full fragment. -/
theorem R.era_leaf_forward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n : INet.Name} (hn : N.era n = some .leaf) :
    ∃ M', Step netsTable M M' ∧ R (INet.fireEra N n .leaf) M' := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  exact ⟨_, (named_era_enabled ν ha hw hn rfl).step (epsilonRule_mem .leaf),
    hr.fireEra_leaf hn ν ha hw⟩

/-- Reflection of the particular eraser/leaf firing, including its exact
canonical reduct; the source may be any structural fragment representative. -/
theorem R.era_leaf_backward {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {a b : Name} (he : Enabled M netsEpsilonLeaf a b) :
    ∃ N', INet.Step N N' ∧ R N' (fire M netsEpsilonLeaf a b) := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  rcases named_step_cases ν ha hw (epsilonRule_mem .leaf) he with
    ⟨n, t, hn, ht, ea, eb, er⟩ | ⟨n, t, hn, ht, ea, eb, er⟩
  · have hl := congrArg Rule.left er
    rw [deltaRule_left] at hl
    cases hl
  · have htl : t = .leaf := by
      cases t with
      | leaf => rfl
      | stem w => have hh := congrArg Rule.right er; cases hh
      | fork u v => have hh := congrArg Rule.right er; cases hh
      | port m c => cases ht
    subst t a b
    exact ⟨_, .era hn rfl, hr.fireEra_leaf hn ν ha hw⟩

end TreeCalculus.Ix.Polar
