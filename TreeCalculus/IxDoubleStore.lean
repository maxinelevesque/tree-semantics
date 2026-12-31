/-
# A common socket store for two independently named firings

`Arena` gives each event a separate temporary boundary. `arenaInitial`
embeds one firing's complete socket store, and `arenaInsert` installs another
RHS. **`arenaInsert_compose`** moves that second insertion past the first
eliminations, preserving the complete wire store and loop scalar. The insertion lemmas below retain ordinary auxiliary adjacency and
all scalar loops; the tags separate temporary sockets only.

Not proved here. Net commutation requires comparing the intermediate net
projection with elimination in this common store.
-/
import TreeCalculus.IxFiring
import TreeCalculus.IxWireMap

namespace TreeCalculus.Ix

/-- Two tagged interfaces and spare observations for deleted principals. -/
inductive Arena where
  | port : Port → Arena
  | boundary : Bool → Nat → Arena
  | dead : Port → Arena
  deriving DecidableEq

def arenaMap (t : Bool) : Socket → Arena
  | .port p => .port p
  | .boundary i => .boundary t i

theorem arenaMap_inj (t : Bool) (p q : Socket) (h : arenaMap t p = arenaMap t q) : p = q := by
  cases p <;> cases q <;> simp_all [arenaMap]

def arenaOld (w : Wire Port) : Wire Arena
  | .port p => (w p).map Arena.port
  | _ => none

def arenaDecode (t : Bool) (a b : Name) : Arena → Option RPort
  | .port p => createdPort a b p
  | .boundary u i => if u = t then some (.boundary i) else none
  | .dead _ => none

def arenaEmbed {S : Signature} (r : Rule S) (a b : Name) (t : Bool) (p : RPort) : Arena :=
  arenaMap t (r.embed a b p)

def arenaInsert {S : Signature} (w : Wire Arena) (r : Rule S) (a b : Name) (t : Bool) : Wire Arena :=
  Wire.patch w (wireOf r.rhs.links) (arenaEmbed r a b t) (arenaDecode t a b)

def arenaInitial {S : Signature} (N : Net S) (r : Rule S) (a b : Name) (t : Bool) : Wire Arena :=
  arenaInsert (arenaOld N.wire) r a b t

def arenaJoins {S : Signature} (r : Rule S) (a b : Name) (t : Bool) : List (Arena × Arena) :=
  (r.joins a b).map fun e => (arenaMap t e.1, arenaMap t e.2)

theorem arenaDecode_embed {S : Signature} (r : Rule S) (a b : Name) (t : Bool) (p : RPort) :
    arenaDecode t a b (arenaEmbed r a b t p) = some p := by
  cases p with
  | boundary i => simp [arenaEmbed, arenaMap, Rule.embed, arenaDecode]
  | cell k j => cases j <;>
      simp [arenaEmbed, arenaMap, Rule.embed, Port.cell, arenaDecode, createdPort, createdIndex]

theorem arenaEmbed_decode {S : Signature} (r : Rule S) (a b : Name) (t : Bool)
    (z : Arena) (p : RPort) (h : arenaDecode t a b z = some p) : arenaEmbed r a b t p = z := by
  cases z with
  | dead q => cases h
  | port q =>
    have he := embed_rhsDecode r a b (.port q) p h
    exact congrArg (arenaMap t) he
  | boundary u i =>
    by_cases hu : u = t
    · subst u
      simp [arenaDecode] at h
      subst p; rfl
    · simp [arenaDecode, hu] at h

theorem arenaInitial_sim {S : Signature} (N : Net S) (r : Rule S) (a b : Name) (t : Bool) :
    Wire.Sim (arenaMap t) (initialWire N r a b) (arenaInitial N r a b t) := by
  intro z
  cases z with
  | boundary i => simp [arenaInitial, arenaInsert, Wire.patch, arenaDecode, arenaMap,
      initialWire, Option.map_map] <;> rfl
  | port p => cases hc : createdPort a b p <;>
      simp [arenaInitial, arenaInsert, Wire.patch, arenaDecode, arenaMap, initialWire,
        arenaOld, hc, Option.map_map] <;> rfl

theorem arenaOld_valid {w : Wire Port} (hw : Wire.Valid w) : Wire.Valid (arenaOld w) := by
  constructor
  · intro p q hp
    cases p with
    | port p =>
      cases he : w p with
      | none => simp [arenaOld, he] at hp
      | some r =>
        have eq : Arena.port r = q := Option.some.inj (by simpa [arenaOld, he] using hp)
        subst q
        simp [arenaOld, hw.reverse he]
    | boundary t i => cases hp
    | dead p => cases hp
  · intro p hp
    cases p with
    | port p =>
      cases he : w p with
      | none => simp [arenaOld, he] at hp
      | some q =>
        have eq : q = p := by simpa [arenaOld, he] using hp
        subst q; exact hw.no_fixed he
    | boundary t i => cases hp
    | dead p => cases hp

theorem arenaInitial_valid {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome) (t : Bool) :
    Wire.Valid (arenaInitial N r a b t) := by
  apply Wire.patch_valid (arenaOld_valid hw.wiring) hr.wiring.1
    (arenaEmbed r a b t) (arenaDecode t a b)
    (arenaDecode_embed r a b t) (arenaEmbed_decode r a b t)
  intro p
  cases p with
  | boundary i => rfl
  | cell k j => simp [arenaEmbed, Rule.embed, arenaMap, arenaOld, hw.wire_created_none ha k j]

/-- Different events decode disjoint creation ports. -/
theorem createdPort_exclusive {a b c d : Name} (hac : a ≠ c) {p : Port} {q : RPort}
    (h : createdPort a b p = some q) : createdPort c d p = none := by
  cases p with
  | free i => cases h
  | principal n =>
    cases hc : createdIndex a b n with
    | none => simp [createdPort, hc] at h
    | some k => simp [createdPort, createdIndex_exclusive hac hc]
  | auxiliary n i =>
    cases hc : createdIndex a b n with
    | none => simp [createdPort, hc] at h
    | some k => simp [createdPort, createdIndex_exclusive hac hc]

theorem arenaDecode_apart {a b c d : Name} (hac : a ≠ c) {t u : Bool} (htu : t ≠ u)
    (z : Arena) (p q : RPort) (hp : arenaDecode t a b z = some p)
    (hq : arenaDecode u c d z = some q) : False := by
  cases z with
  | dead p => cases hp
  | port p => rw [show arenaDecode u c d (.port p) = none from
      createdPort_exclusive hac hp] at hq; cases hq
  | boundary v i =>
    by_cases hvt : v = t
    · subst v; simp [arenaDecode, htu] at hq
    · simp [arenaDecode, hvt] at hp

theorem arenaInsert_comm {S : Signature} (w : Wire Arena) (r s : Rule S)
    {a b c d : Name} (hac : a ≠ c) {t u : Bool} (htu : t ≠ u) :
    arenaInsert (arenaInsert w r a b t) s c d u =
      arenaInsert (arenaInsert w s c d u) r a b t :=
  Wire.patch_patch _ _ _ _ _ _ _ (arenaDecode_apart hac htu)

/-- The second RHS occupies an empty region of the first inserted store. -/
theorem arenaInitial_empty {S : Signature} {N : Net S} (hw : WF N)
    (r s : Rule S) {a b c d : Name} (hc : (N.agents c).isSome)
    (hac : a ≠ c) {t u : Bool} (htu : t ≠ u) (p : RPort) :
    arenaInitial N r a b t (arenaEmbed s c d u p) = none := by
  cases p with
  | boundary i => simp [arenaInitial, arenaInsert, Wire.patch, arenaDecode,
      arenaEmbed, Rule.embed, arenaMap, Ne.symm htu, arenaOld]
  | cell k j =>
    have dec : createdPort a b (Port.cell (.made c d k) j) = none := by
      have hnew : createdPort c d (Port.cell (.made c d k) j) = some (.cell k j) := by
        cases j <;> simp [Port.cell, createdPort, createdIndex]
      exact createdPort_exclusive (Ne.symm hac) hnew
    simp [arenaInitial, arenaInsert, Wire.patch, arenaDecode, arenaEmbed, Rule.embed,
      arenaMap, dec, arenaOld, hw.wire_created_none hc k j]

/-- A join of the first event lies outside the second insertion region. -/
theorem arenaJoins_outside {S : Signature} {N : Net S} (hw : WF N) (r : Rule S)
    {a b c d : Name} (ha : (N.agents a).isSome) (hb : (N.agents b).isSome)
    (hc : (N.agents c).isSome) {t u : Bool} (htu : t ≠ u) :
    ∀ e ∈ arenaJoins r a b t,
      arenaDecode u c d e.1 = none ∧ arenaDecode u c d e.2 = none := by
  intro e he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  constructor
  · unfold Rule.oldAux
    split <;> simp [arenaMap, arenaDecode, createdPort,
      hw.createdIndex_none hc ha, hw.createdIndex_none hc hb]
  · simp [arenaMap, arenaDecode, htu]

/-- Inserting a disjoint RHS before or after the first eliminations agrees. -/
theorem arenaInsert_compose {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) (s : Rule S) {a b c d : Name}
    (ha : (N.agents a).isSome) (hb : (N.agents b).isSome) (hc : (N.agents c).isSome)
    (hac : a ≠ c) {t u : Bool} (htu : t ≠ u) :
    Wire.compose (arenaInsert (arenaInitial N r a b t) s c d u) (arenaJoins r a b t) =
      (arenaInsert (Wire.compose (arenaInitial N r a b t) (arenaJoins r a b t)).1 s c d u,
        (Wire.compose (arenaInitial N r a b t) (arenaJoins r a b t)).2) :=
  Wire.patch_compose (arenaInitial_valid hw hr ha t) _ _ _
    (arenaEmbed_decode s c d u) (arenaInitial_empty hw r s hc hac htu)
    _ (arenaJoins_outside hw r ha hb hc htu)

end TreeCalculus.Ix
