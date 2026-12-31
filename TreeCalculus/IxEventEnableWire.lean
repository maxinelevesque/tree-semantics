/-
# Backward enabling from wire functionality and canonical freshness

**`backward_enabling`** proves that an event enabled after each of two distinct
co-enabled firings was enabled before either firing. A name present in both
reducts must be old: different canonical creators cannot introduce the same
name. An old principal has exactly one partner. That partner survives at least
one of the disjoint firings, so `fire_preserves_old_wire` identifies the common
result wire with the original one. Auxiliary adjacency and scalar loops are
unrestricted; neither a polarity hypothesis nor self-rule symmetry is needed.

Not proved here. The passage from this local backward square to universal
operational causes and linear-extension realization is in `IxEventEnable`.
No infinite event structure or renaming invariance is asserted.
-/
import TreeCalculus.IxEventOrder

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M G : Net S}

/-- A present reduct name cannot be one of the two consumed names. -/
theorem enable_present_survives {r : Rule S} {a b n : Name}
    (hn : ((Ix.fire N r a b).agents n).isSome) : n ≠ a ∧ n ≠ b := by
  constructor
  · intro h; subst n; simp [Ix.fire] at hn
  · intro h; subst n; simp [Ix.fire] at hn

/-- Distinct canonical creators have no common new agent. Consequently any
name present after both firings was already present before them. -/
theorem enable_common_old (hw : WF N) {r s : Rule S} {a b c d n : Name}
    (ha : (N.agents a).isSome) (hac : a ≠ c)
    (hn : ((Ix.fire N r a b).agents n).isSome)
    (hn' : ((Ix.fire N s c d).agents n).isSome) : (N.agents n).isSome := by
  rcases fire_present_cases hn with ⟨_, _, hold⟩ | ⟨k, rfl, _⟩
  · exact hold
  · rcases fire_present_cases hn' with ⟨_, _, hold⟩ | ⟨j, heq, _⟩
    · rw [hw.fresh ha k] at hold
      cases hold
    · exact False.elim (hac (Name.made.inj heq).1)

/-- A port owned by one disjoint pair is owned by neither agent of the other. -/
theorem enable_owner_apart {a b c d : Name} (hp : PairApart a b c d)
    {p : Port} (ho : p.owner = some a ∨ p.owner = some b) :
    ¬ (p.owner = some c ∨ p.owner = some d) := by
  intro ho'
  rcases ho with ha | hb <;> rcases ho' with hc | hd
  · exact hp.1 (Option.some.inj (ha.symm.trans hc))
  · exact hp.2.1 (Option.some.inj (ha.symm.trans hd))
  · exact hp.2.2.1 (Option.some.inj (hb.symm.trans hc))
  · exact hp.2.2.2 (Option.some.inj (hb.symm.trans hd))

/-- A common wire at an old surviving port cannot have two alternative
enabling routes through disjoint interfaces. -/
theorem enable_common_wire (hw : WF N) {r s : Rule S}
    (hr : r.WellFormed) (hs : s.WellFormed) {a b c d : Name}
    (ha : (N.agents a).isSome) (hc : (N.agents c).isSome)
    (hap : PairApart a b c d) {p q : Port}
    (hold : (N.wire p).isSome)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b))
    (hp' : ¬ (p.owner = some c ∨ p.owner = some d))
    (hfirst : (Ix.fire N r a b).wire p = some q)
    (hsecond : (Ix.fire N s c d).wire p = some q) : N.wire p = some q := by
  cases he : N.wire p with
  | none => simp [he] at hold
  | some t =>
    by_cases ht : t.owner = some a ∨ t.owner = some b
    · have hsurv := enable_owner_apart hap ht
      have hh := fire_preserves_old_wire hw hs hc he hp' hsurv
      exact hh.symm.trans hsecond
    · have hh := fire_preserves_old_wire hw hr ha he hp ht
      exact hh.symm.trans hfirst

/-- Two distinct initially enabled firings cannot alternatively enable the
same event. This is the net-specific backward square missing from abstract
persistence; it applies to every checked deterministic table on a WF net. -/
theorem backward_enabling (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {e f v : Label}
    (he : LStep T N e M) (hf : LStep T N f G) (hne : e ≠ f)
    (hv : ∃ P, LStep T M v P) (hv' : ∃ Q, LStep T G v Q) :
    ∃ P, LStep T N v P := by
  cases he with
  | @fire r a b hr er =>
    cases hf with
    | @fire s c d hs es =>
      have hp : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
        fun h => hne (enabled_label_eq hd hr hs er es h)
      have hap := er.active.disjoint hw.wiring es.active hp
      obtain ⟨P, hv⟩ := hv
      obtain ⟨Q, hv'⟩ := hv'
      cases hv with
      | @fire t x y htm et =>
        cases hv' with
        | fire hu eu =>
          have hx := enable_common_old hw er.active.left hap.1
            et.active.left eu.active.left
          have hy := enable_common_old hw er.active.left hap.1
            et.active.right eu.active.right
          have hxr := enable_present_survives et.active.left
          have hyr := enable_present_survives et.active.right
          have hxs := enable_present_survives eu.active.left
          have hleft : N.agents x = some t.left := by
            rw [← fire_agents_old hw er.active.left hx hxr.1 hxr.2]
            exact et.left
          have hright : N.agents y = some t.right := by
            rw [← fire_agents_old hw er.active.left hy hyr.1 hyr.2]
            exact et.right
          have hj : N.wire (.principal x) = some (.principal y) := by
            apply enable_common_wire hw (ht r hr) (ht s hs)
              er.active.left es.active.left hap
            · exact (hw.coverage _).mpr hx
            · simpa [Port.owner] using hxr
            · simpa [Port.owner] using hxs
            · exact et.joined
            · exact eu.joined
          exact ⟨_, .fire htm ⟨hleft, hright, hj, et.oriented⟩⟩

end TreeCalculus.Ix.Event
