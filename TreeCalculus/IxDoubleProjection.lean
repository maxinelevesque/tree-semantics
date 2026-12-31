/-
# Comparing an intermediate net projection with the common socket store

`afterMap` observes a deleted principal at a spare empty socket. All live
ports and all auxiliary sockets keep their original identity. This permits
an injective simulation despite deletion of the old active principal wire.
**`arena_sequential_sim`** compares insertion into the projected first reduct
with insertion after the first eliminations in the common store.

Not proved here. Permuting the two complete interfaces and deriving the
net diamond are subsequent steps. No adjacency restriction is introduced.
-/
import TreeCalculus.IxDoubleStore

namespace TreeCalculus.Ix

def afterMap (t : Bool) (a b : Name) : Socket → Arena
  | .boundary i => .boundary t i
  | .port p => if p = .principal a ∨ p = .principal b then .dead p else .port p

def arenaRead : Arena → Socket
  | .port p => .port p
  | .dead p => .port p
  | .boundary _ i => .boundary i

theorem arenaRead_afterMap (t : Bool) (a b : Name) (z : Socket) :
    arenaRead (afterMap t a b z) = z := by
  cases z with
  | boundary i => rfl
  | port p => simp only [afterMap]; split <;> rfl

theorem afterMap_inj (t : Bool) (a b : Name) (p q : Socket)
    (h : afterMap t a b p = afterMap t a b q) : p = q := by
  simpa only [arenaRead_afterMap] using congrArg arenaRead h

theorem afterMap_external (t : Bool) (a b : Name) (p : Port)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    afterMap t a b (.port p) = .port p := by
  have hn : ¬ (p = .principal a ∨ p = .principal b) := by
    rintro (rfl | rfl) <;> simp [Port.owner] at hp
  simp [afterMap, hn]

theorem afterMap_embed {S : Signature} {N : Net S} (hw : WF N)
    (s : Rule S) {a b c d : Name} (ha : (N.agents a).isSome)
    (hb : (N.agents b).isSome) (hc : (N.agents c).isSome) (u : Bool) (q : RPort) :
    afterMap u a b (s.embed c d q) = arenaEmbed s c d u q := by
  cases q with
  | boundary i => rfl
  | cell k j =>
    have na : Name.made c d k ≠ a := by
      intro e
      have h := hw.createdIndex_none (b := d) hc ha
      rw [← e] at h
      simp [createdIndex] at h
    have nb : Name.made c d k ≠ b := by
      intro e
      have h := hw.createdIndex_none (b := d) hc hb
      rw [← e] at h
      simp [createdIndex] at h
    cases j <;> simp [Rule.embed, arenaEmbed, arenaMap, Port.cell, afterMap, na, nb]

theorem afterMap_joins {S : Signature} (s : Rule S) (a b c d : Name) (u : Bool) :
    ((s.joins c d).map fun e => (afterMap u a b e.1, afterMap u a b e.2)) =
      arenaJoins s c d u := by
  simp only [Rule.joins, arenaJoins, List.map_map]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  unfold Rule.oldAux
  split <;> rfl

theorem arena_composed_dead_none {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome)
    (t : Bool) (p : Port) :
    (Wire.compose (arenaInitial N r a b t) (arenaJoins r a b t)).1 (.dead p) = none :=
  Wire.compose_none (arenaInitial_valid hw hr ha t) rfl _

/-- Insertion into the first reduct is an injective observation of the
common store after the first joins. The disconnected old principal wire
is outside this observation; its deletion creates no scalar loop. -/
theorem arena_sequential_sim {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) (s : Rule S) {a b c d : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b))
    (hc : (N.agents c).isSome) (t u : Bool) :
    Wire.Sim (afterMap u a b) (initialWire (fire N r a b) s c d)
      (arenaInsert (Wire.compose (arenaInitial N r a b t) (arenaJoins r a b t)).1 s c d u) := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hab : a ≠ b := (ActivePair.mk hpa hpb hj).ne hw.wiring
  have hemb := afterMap_embed hw s (d := d) hpa hpb hc u
  have sim : Wire.Sim (arenaMap t)
      (Wire.compose (initialWire N r a b) (r.joins a b)).1
      (Wire.compose (arenaInitial N r a b t) (arenaJoins r a b t)).1 :=
    (Wire.sim_compose (arenaMap t) (arenaMap_inj t)
      (arenaInitial_sim N r a b t) (r.joins a b)).1
  intro z
  cases z with
  | boundary i =>
    simp only [afterMap, arenaInsert, Wire.patch, arenaDecode, ite_true,
      initialWire, Option.map_map]
    congr 1
    funext q
    exact (hemb q).symm
  | port p =>
    cases hd : createdPort c d p with
    | some q =>
      have ep := embed_rhsDecode s c d (.port p) q hd
      have hp : afterMap u a b (.port p) = .port p := by
        rw [← ep]
        simpa only [arenaEmbed, ep, arenaMap] using hemb q
      rw [hp]
      simp only [arenaInsert, Wire.patch, arenaDecode, hd, initialWire,
        Option.map_map]
      congr 1
      funext q
      exact (hemb q).symm
    | none =>
      by_cases hp : p.owner = some a ∨ p.owner = some b
      · cases p with
        | free i => simp [Port.owner] at hp
        | principal n =>
          have hn : n = a ∨ n = b := by simpa [Port.owner] using hp
          simp [afterMap, hn, arenaInsert, Wire.patch, arenaDecode,
            arena_composed_dead_none hw hr hpa t, initialWire, hd, fire, hp]
        | auxiliary n i =>
          have hn : n = a ∨ n = b := by simpa [Port.owner] using hp
          have he := composed_removed_auxiliary_none hw hr ha hb hab n i hn
          have hs := sim (.port (.auxiliary n i))
          simp only [arenaMap, he, Option.map_none] at hs
          simp [afterMap, arenaInsert, Wire.patch, arenaDecode, hd, hs,
            initialWire, fire, hp]
      · rw [afterMap_external u a b p hp]
        simp only [arenaInsert, Wire.patch, arenaDecode, hd, initialWire]
        have hs := sim (.port p)
        simp only [arenaMap] at hs
        rw [hs]
        cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
        | none => simp [fire, hp, he]
        | some q =>
          obtain ⟨v, rfl, hv⟩ := composed_target_external hw hr ha hb hj hab hp he
          simp [fire, hp, he, afterMap_external u a b v hv, arenaMap]

end TreeCalculus.Ix
