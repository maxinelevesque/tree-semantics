/-
# Permuting the two interfaces in a common store

**`arena_double_order`** proves equality of the complete common-store
compositions in opposite event orders, including their scalar loop counts.
Both interfaces are covered and jointly linear. Auxiliary wires between the
two active pairs are unrestricted.

Not proved here. Equality after the intermediate net projection and the
resulting net diamond are proved in later modules.
-/
import TreeCalculus.IxDoubleProjection

namespace TreeCalculus.Ix

theorem wireEnds_append {P : Type} (xs ys : List (P × P)) :
    wireEnds (xs ++ ys) = wireEnds xs ++ wireEnds ys := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e; simp [wireEnds, ih]

theorem wireEnds_map_eq {P Q : Type} (f : P → Q) (xs : List (P × P)) :
    wireEnds (xs.map fun e => (f e.1, f e.2)) = (wireEnds xs).map f := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e; simp [wireEnds, ih]

theorem arenaJoins_linear {S : Signature} (r : Rule S) {a b : Name} (hab : a ≠ b) (t : Bool) :
    (wireEnds (arenaJoins r a b t)).Nodup := by
  simp only [arenaJoins, Rule.joins, List.map_map]
  apply wireEnds_map_nodup _ _ _ List.nodup_range
  · intro i j he
    exact r.oldAux_injective hab i j (Arena.port.inj he)
  · intro i j he
    exact (Arena.boundary.inj he).2
  · intro i j he; cases he

theorem arenaJoins_mem {S : Signature} (r : Rule S) (a b : Name) (t : Bool) (z : Arena) :
    z ∈ wireEnds (arenaJoins r a b t) ↔
      ∃ i, i < S.arity r.left + S.arity r.right ∧
        (z = .port (r.oldAux a b i) ∨ z = .boundary t i) := by
  simp only [arenaJoins, Rule.joins, List.map_map, Function.comp_def, arenaMap]
  simpa only [List.mem_range] using wireEnds_map_mem
    (List.range (S.arity r.left + S.arity r.right))
    (fun i => Arena.port (r.oldAux a b i)) (Arena.boundary t) z

theorem arenaJoins_apart {S : Signature} (r s : Rule S) {a b c d : Name}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {t u : Bool} (htu : t ≠ u) :
    ∀ z ∈ wireEnds (arenaJoins r a b t),
      ∀ v ∈ wireEnds (arenaJoins s c d u), z ≠ v := by
  intro z hz v hv he
  obtain ⟨i, hi, hzi⟩ := (arenaJoins_mem r a b t z).mp hz
  obtain ⟨j, hj, hvj⟩ := (arenaJoins_mem s c d u v).mp hv
  rcases hzi with rfl | rfl <;> rcases hvj with rfl | rfl
  · unfold Rule.oldAux at he
    split at he <;> split at he <;> simp_all
  · cases he
  · cases he
  · exact htu (Arena.boundary.inj he).1

theorem arenaJoins_decode_none {S : Signature} {N : Net S} (hw : WF N) (r : Rule S)
    {a b c d : Name} (ha : (N.agents a).isSome) (hb : (N.agents b).isSome)
    (hc : (N.agents c).isSome) {t u : Bool} (htu : t ≠ u)
    (z : Arena) (hz : z ∈ wireEnds (arenaJoins r a b t)) :
    arenaDecode u c d z = none := by
  obtain ⟨i, hi, he⟩ := (arenaJoins_mem r a b t z).mp hz
  rcases he with rfl | rfl
  · unfold Rule.oldAux
    split <;> simp [arenaDecode, createdPort, hw.createdIndex_none hc ha, hw.createdIndex_none hc hb]
  · simp [arenaDecode, htu]

theorem arenaInitial_join_covered {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right) (t : Bool)
    (z : Arena) (hz : z ∈ wireEnds (arenaJoins r a b t)) :
    (arenaInitial N r a b t z).isSome := by
  rw [arenaJoins, wireEnds_map_eq] at hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  rw [arenaInitial_sim N r a b t q, Option.isSome_map]
  exact initialWire_join_covered hw hr ha hb q hq

/-- The finite trace law in the shared store, with both boundary tags and
all closed components retained. -/
theorem arena_double_order {S : Signature} {N : Net S} (hw : WF N)
    {r s : Rule S} (hr : r.WellFormed) (hs : s.WellFormed) {a b c d : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hc : N.agents c = some s.left) (hd : N.agents d = some s.right)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {t u : Bool} (htu : t ≠ u) :
    Wire.compose (arenaInsert (arenaInitial N r a b t) s c d u)
      (arenaJoins r a b t ++ arenaJoins s c d u) =
    Wire.compose (arenaInsert (arenaInitial N s c d u) r a b t)
      (arenaJoins s c d u ++ arenaJoins r a b t) := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hpc : (N.agents c).isSome := by simp [hc]
  have hpd : (N.agents d).isSome := by simp [hd]
  have comm := arenaInsert_comm (arenaOld N.wire) r s (b := b) (d := d) hac htu
  change arenaInsert (arenaInitial N r a b t) s c d u =
    arenaInsert (arenaInitial N s c d u) r a b t at comm
  rw [← comm]
  apply Wire.compose_perm
  · exact Wire.patch_valid (arenaInitial_valid hw hr hpa t) hs.wiring.1
      _ _ (arenaDecode_embed s c d u) (arenaEmbed_decode s c d u)
      (arenaInitial_empty hw r s hpc hac htu)
  · exact List.perm_append_comm
  · rw [wireEnds_append, List.nodup_append]
    exact ⟨arenaJoins_linear r hab t, arenaJoins_linear s hcd u,
      arenaJoins_apart r s hac had hbc hbd htu⟩
  · intro z hz
    rw [wireEnds_append, List.mem_append] at hz
    rcases hz with hz | hz
    · rw [arenaInsert, Wire.patch, arenaJoins_decode_none hw r hpa hpb hpc htu z hz]
      exact arenaInitial_join_covered hw hr ha hb t z hz
    · rw [comm]
      rw [arenaInsert, Wire.patch, arenaJoins_decode_none hw s hpc hpd hpa (Ne.symm htu) z hz]
      exact arenaInitial_join_covered hw hs hc hd u z hz

end TreeCalculus.Ix
