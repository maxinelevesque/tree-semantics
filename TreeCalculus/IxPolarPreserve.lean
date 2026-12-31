/-
# Preservation and progress for port-polarized interaction nets

**`fire_invariant`** proves polarity preservation for the actual W1 firing
operation: RHS insertion, finite socket elimination, and final projection.
**`step_invariant`** and **`steps_invariant`** give preservation along table
steps and exact-length runs. The interface polarity remains fixed.
**`active_principals`** gives opposite principal polarities at every active
pair. **`normal_iff_no_activePair`** rules out stuck active pairs when the
table covers every sink-kind/source-kind combination.

Not proved here. Polarity does not rule out vicious circles or prove
normalization. No translation from `Nets.lean`, or equality under arbitrary
agent renaming, is asserted by these preservation and progress theorems.
-/
import TreeCalculus.IxPolar
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Polar

/-- Color on the temporary disjoint union: new ports use the RHS assignment,
old ports use the input net assignment. -/
def socketColor {S : Signature} (P : Assignment S) (ι : Nat → Bool)
    (N : Net S) (r : Rule S) (a b : Name) : Socket → Bool
  | .boundary i => rhsColor P r (.boundary i)
  | .port p => match createdPort a b p with
    | some q => rhsColor P r q
    | none => netColor P ι N p

/-- Embedded RHS endpoints retain their colors. -/
theorem socketColor_embed {S : Signature} (P : Assignment S) (ι : Nat → Bool)
    (N : Net S) (r : Rule S) (a b : Name) (p : RPort) :
    socketColor P ι N r a b (r.embed a b p) = rhsColor P r p := by
  cases p with
  | boundary i => rfl
  | cell k j => cases j <;>
      simp [socketColor, Rule.embed, Port.cell, createdPort, createdIndex]

/-- Disjoint insertion respects both the old and RHS wire polarities. -/
theorem initialWire_opposite {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {N : Net S} (hw : WF N) (hn : Invariant P ι N) {r : Rule S}
    (hr : RuleChecked P r) {a b : Name} (ha : (N.agents a).isSome) :
    Opposite (socketColor P ι N r a b) (initialWire N r a b) := by
  intro x y hxy
  have localEdge : ∀ p t, (wireOf r.rhs.links p).map (r.embed a b) = some t →
      rhsColor P r p ≠ socketColor P ι N r a b t := by
    intro p t he
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [socketColor_embed]
    exact hr.wiring p q hq
  cases x with
  | boundary i => exact localEdge (.boundary i) y hxy
  | port p =>
    cases hp : createdPort a b p with
    | some q =>
      have he : (wireOf r.rhs.links q).map (r.embed a b) = some y := by
        simpa [initialWire, hp] using hxy
      simpa [socketColor, hp] using localEdge q y he
    | none =>
      have he : (N.wire p).map Socket.port = some y := by
        simpa [initialWire, hp] using hxy
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      have hq' := hw.createdPort_none (b := b) ha (p := q)
        (by simp [hw.wiring.reverse hq])
      simpa [socketColor, hp, hq'] using hn p q hq

/-- The socket color agrees with the output agent store on every surviving
port, even at unused indices. -/
theorem socketColor_surviving {S : Signature} (P : Assignment S) (ι : Nat → Bool)
    (N : Net S) (r : Rule S) (a b : Name) (p : Port)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    socketColor P ι N r a b (.port p) = netColor P ι (fire N r a b) p := by
  cases p with
  | free i => rfl
  | principal n =>
    have hn : n ≠ a ∧ n ≠ b := by simpa [Port.owner] using hp
    cases hc : createdIndex a b n <;>
      simp [socketColor, createdPort, hc, netColor, fire, hn.1, hn.2, rhsColor,
        Assignment.slot]
  | auxiliary n i =>
    have hn : n ≠ a ∧ n ≠ b := by simpa [Port.owner] using hp
    cases hc : createdIndex a b n <;>
      simp [socketColor, createdPort, hc, netColor, fire, hn.1, hn.2, rhsColor,
        Assignment.slot]

/-- The old auxiliary side and inward-facing RHS boundary have opposite
colors. This is the boundary-sign convention needed by socket elimination. -/
theorem joins_opposite {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {N : Net S} (hw : WF N) {r : Rule S} {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right) :
    ∀ e ∈ r.joins a b, socketColor P ι N r a b e.1 ≠ socketColor P ι N r a b e.2 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have ca := hw.createdIndex_none (b := b) hpa hpa
  have cb := hw.createdIndex_none (b := b) hpa hpb
  by_cases hi : i < S.arity r.left
  · simp [Rule.oldAux, hi, socketColor, createdPort, ca, rhsColor, auxiliaryColor,
      netColor, ha]
  · simp [Rule.oldAux, hi, socketColor, createdPort, cb, rhsColor, auxiliaryColor,
      netColor, hb]

/-- **A well-formed, port-polarized firing preserves the net invariant.** -/
theorem fire_invariant {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {N : Net S} (hw : WF N) (hn : Invariant P ι N) {r : Rule S}
    (hr : r.WellFormed) (hp : RuleChecked P r) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) :
    Invariant P ι (fire N r a b) := by
  have hab : a ≠ b := (ActivePair.mk (by simp [ha]) (by simp [hb]) hj).ne hw.wiring
  have hc := compose_opposite (initialWire_opposite hw hn hp (by simp [ha]))
    (r.joins a b) (joins_opposite hw ha hb)
  intro p q hpq
  by_cases hp' : p.owner = some a ∨ p.owner = some b
  · simp [fire, hp'] at hpq
  cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
  | none => simp [fire, hp', he] at hpq
  | some t =>
    cases t with
    | boundary i => simp [fire, hp', he] at hpq
    | port t =>
      have eq : t = q := by simpa [fire, hp', he] using hpq
      subst t
      obtain ⟨u, eu, hu⟩ := composed_target_external hw hr ha hb hj hab hp' he
      have eu' : q = u := Socket.port.inj eu
      subst u
      have hh := hc (.port p) (.port q) he
      simpa only [socketColor_surviving P ι N r a b p hp',
        socketColor_surviving P ι N r a b q hu] using hh

/-- **Checked polarized tables preserve port polarity in one interaction.** -/
theorem step_invariant {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {T : Table S} (ht : WellFormed T) (hp : TableChecked P T)
    {N M : Net S} (hw : WF N) (hn : Invariant P ι N) (hs : Step T N M) :
    Invariant P ι M := by
  cases hs with
  | fire hr ha hb hj _ => exact fire_invariant hw hn (ht _ hr) (hp _ hr) ha hb hj

/-- The invariant is preserved along an exact-length run. -/
theorem steps_invariant {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {T : Table S} (ht : WellFormed T) (hp : TableChecked P T)
    {N M : Net S} {n : Nat} (hw : WF N) (hn : Invariant P ι N) (hs : Steps T N n M) :
    Invariant P ι M := by
  induction hs with
  | refl => exact hn
  | step s _ ih => exact ih (s.wf ht hw) (step_invariant ht hp hw hn s)

/-- Every active pair in a polarized net has opposite principal colors. -/
theorem active_principals {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {N : Net S} (hn : Invariant P ι N) {a b : Name} {α β : S.Kind}
    (ha : N.agents a = some α) (hb : N.agents b = some β) (hj : ActivePair N a b) :
    P.principal α ≠ P.principal β := by
  simpa [netColor, ha, hb] using hn _ _ hj.joined

/-- Coverage of every sink-kind/source-kind pair, oriented sink first. -/
def Covers {S : Signature} (P : Assignment S) (T : Table S) : Prop :=
  ∀ α β, P.principal α = false → P.principal β = true →
    ∃ r ∈ T, r.left = α ∧ r.right = β

/-- A complete polarized table has no irreducible active pair. -/
theorem normal_iff_no_activePair {S : Signature} {P : Assignment S} {ι : Nat → Bool}
    {T : Table S} (hc : Covers P T) {N : Net S} (hw : WF N) (hn : Invariant P ι N) :
    Normal T N ↔ ¬ ∃ a b, ActivePair N a b := by
  constructor
  · intro hnorm ⟨a, b, hp⟩
    cases ha : N.agents a with
    | none => have h := hp.left; simp [ha] at h
    | some α =>
      cases hb : N.agents b with
      | none => have h := hp.right; simp [hb] at h
      | some β =>
        have hab := active_principals hn ha hb hp
        have enabled : ∀ {x y : Name} {σ τ : S.Kind},
            N.agents x = some σ → N.agents y = some τ →
            N.wire (.principal x) = some (.principal y) →
            P.principal σ = false → P.principal τ = true → False := by
          intro x y σ τ hx hy hxy hs ht
          obtain ⟨r, hr, hl, hright⟩ := hc σ τ hs ht
          have hne : r.left ≠ r.right := by
            intro eq
            have ec : σ = τ := hl.symm.trans (eq.trans hright)
            have bad : false = true := hs.symm.trans ((congrArg P.principal ec).trans ht)
            cases bad
          exact hnorm _ (.fire hr (by simpa only [hl] using hx)
            (by simpa only [hright] using hy) hxy (.inl hne))
        cases hα : P.principal α <;> cases hβ : P.principal β
        · exact False.elim (hab (hα.trans hβ.symm))
        · exact enabled ha hb hp.joined hα hβ
        · exact enabled hb ha (hw.wiring.reverse hp.joined) hβ hα
        · exact False.elim (hab (hα.trans hβ.symm))
  · intro h M hs
    exact h hs.active

end TreeCalculus.Ix.Polar
