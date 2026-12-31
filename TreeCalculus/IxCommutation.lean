/-
# Disjoint net firings commute, with all scalar loops

**`fire_commute`** says that two disjoint enabled firings with well-formed
right-hand sides give exactly equal nets in either order. Auxiliary adjacency
is unrestricted. Canonical agent names, pointwise wiring, interface size,
and closed-loop counts all agree. The proof inserts both RHSs in a common
tagged socket store and permutes its two complete elimination interfaces.

Not proved here. Same-pair determinism and the net diamond, normal-form
uniqueness, exact finishing lengths, and normalization bounds are assembled
in `IxConfluence`. No tree-calculus compiler or event order is constructed.
-/
import TreeCalculus.IxDoubleOrder

namespace TreeCalculus.Ix

/-- Two sequential firings observed as one composition in the common store. -/
theorem arena_sequential_compose {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) (s : Rule S) {a b c d : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b))
    (hc : (N.agents c).isSome) (hac : a ≠ c) {t u : Bool} (htu : t ≠ u) :
    let C := Wire.compose (arenaInsert (arenaInitial N r a b t) s c d u)
      (arenaJoins r a b t ++ arenaJoins s c d u)
    let F := Wire.compose (initialWire (fire N r a b) s c d) (s.joins c d)
    Wire.Sim (afterMap u a b) F.1 C.1 ∧
      C.2 = (Wire.compose (initialWire N r a b) (r.joins a b)).2 + F.2 := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hfirst := Wire.sim_compose (arenaMap t) (arenaMap_inj t)
    (arenaInitial_sim N r a b t) (r.joins a b)
  have hsecond := Wire.sim_compose (afterMap u a b) (afterMap_inj u a b)
    (arena_sequential_sim hw hr s (d := d) ha hb hj hc t u) (s.joins c d)
  rw [afterMap_joins] at hsecond
  dsimp only
  rw [Wire.compose_append, arenaInsert_compose hw hr s hpa hpb hc hac htu]
  exact ⟨hsecond.1, congr (congrArg Nat.add hfirst.2) hsecond.2⟩

def socketOut : Socket → Option Port
  | .port p => some p
  | .boundary _ => none

def arenaOut : Arena → Option Port
  | .port p => some p
  | .dead p => some p
  | .boundary _ _ => none

theorem afterMap_out (t : Bool) (a b : Name) (o : Option Socket) :
    (o.map (afterMap t a b)).bind arenaOut = o.bind socketOut := by
  cases o with
  | none => rfl
  | some z => cases z with
    | boundary i => rfl
    | port p => simp only [Option.map_some, Option.bind_some, afterMap]; split <;> rfl

theorem fire_wire_out {S : Signature} (N : Net S) (r : Rule S) (a b : Name)
    (p : Port) (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    (fire N r a b).wire p =
      ((Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p)).bind socketOut := by
  simp only [fire, ite_eq_right hp]
  cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
  | none => rfl
  | some z => cases z <;> rfl

/-- At every surviving port, the sequential reduct is the projection of the
single common composition. No restriction on intermediate path adjacency. -/
theorem arena_sequential_wire {S : Signature} {N : Net S} (hw : WF N)
    {r : Rule S} (hr : r.WellFormed) (s : Rule S) {a b c d : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b))
    (hc : (N.agents c).isSome) (hac : a ≠ c) {t u : Bool} (htu : t ≠ u)
    (p : Port) (hp : ¬ (p.owner = some a ∨ p.owner = some b))
    (hq : ¬ (p.owner = some c ∨ p.owner = some d)) :
    (fire (fire N r a b) s c d).wire p =
      ((Wire.compose (arenaInsert (arenaInitial N r a b t) s c d u)
        (arenaJoins r a b t ++ arenaJoins s c d u)).1 (.port p)).bind arenaOut := by
  have he := (arena_sequential_compose hw hr s (d := d) ha hb hj hc hac htu).1 (.port p)
  rw [afterMap_external u a b p hp] at he
  rw [fire_wire_out _ s c d p hq, he, afterMap_out]

theorem HasPort_congr_agents {S : Signature} {N M : Net S}
    (ha : ∀ n, N.agents n = M.agents n) (hi : N.interface = M.interface) (p : Port) :
    HasPort N p ↔ HasPort M p := by
  cases p <;> simp only [HasPort, ha, hi]

theorem WF.wire_none_of_noPort {S : Signature} {N : Net S} (hw : WF N)
    (p : Port) (hp : ¬ HasPort N p) : N.wire p = none := by
  cases he : N.wire p with
  | none => rfl
  | some q => exact False.elim (hp ((hw.coverage p).mp (by simp [he])))

/-- **Disjoint enabled firings give identical nets in either order.**
Only RHS well-formedness and the source invariant are required; neither
polarity, determinism, self-symmetry, nor non-adjacency is a premise. -/
theorem fire_commute {S : Signature} {N : Net S} (hw : WF N)
    {r s : Rule S} (hr : r.WellFormed) (hs : s.WellFormed) {a b c d : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hc : N.agents c = some s.left) (hd : N.agents d = some s.right)
    (hj : N.wire (.principal a) = some (.principal b))
    (hk : N.wire (.principal c) = some (.principal d))
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    fire (fire N r a b) s c d = fire (fire N s c d) r a b := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hpc : (N.agents c).isSome := by simp [hc]
  have hpd : (N.agents d).isSome := by simp [hd]
  have hab := (ActivePair.mk hpa hpb hj).ne hw.wiring
  have hcd := (ActivePair.mk hpc hpd hk).ne hw.wiring
  have ha' : (fire N s c d).agents a = some r.left := by
    rw [fire_agents_old hw hpc hpa hac had]; exact ha
  have hb' : (fire N s c d).agents b = some r.right := by
    rw [fire_agents_old hw hpc hpb hbc hbd]; exact hb
  have hc' : (fire N r a b).agents c = some s.left := by
    rw [fire_agents_old hw hpa hpc (Ne.symm hac) (Ne.symm hbc)]; exact hc
  have hd' : (fire N r a b).agents d = some s.right := by
    rw [fire_agents_old hw hpa hpd (Ne.symm had) (Ne.symm hbd)]; exact hd
  have hj' : (fire N s c d).wire (.principal a) = some (.principal b) := by
    apply fire_preserves_old_wire hw hs hpc hj
    · simpa [Port.owner] using And.intro hac had
    · simpa [Port.owner] using And.intro hbc hbd
  have hk' : (fire N r a b).wire (.principal c) = some (.principal d) := by
    apply fire_preserves_old_wire hw hr hpa hk
    · simpa [Port.owner] using And.intro (Ne.symm hac) (Ne.symm hbc)
    · simpa [Port.owner] using And.intro (Ne.symm had) (Ne.symm hbd)
  have hwL := fire_wf (fire_wf hw hr ha hb hj) hs hc' hd' hk'
  have hwR := fire_wf (fire_wf hw hs hc hd hk) hr ha' hb' hj'
  have heA := fire_agents_commute hw r s hpa hpb hpc hpd hac had hbc hbd
  have order := arena_double_order hw hr hs ha hb hc hd hab hcd hac had hbc hbd
    (t := false) (u := true) (by decide)
  apply Net.ext' heA
  · intro p
    by_cases hp : p.owner = some a ∨ p.owner = some b
    · have noR := fire_removed_hasPort (fire N s c d) r a b p hp
      have noL : ¬ HasPort (fire (fire N r a b) s c d) p := by
        rw [HasPort_congr_agents heA rfl p]; exact noR
      rw [hwL.wire_none_of_noPort p noL, hwR.wire_none_of_noPort p noR]
    · by_cases hq : p.owner = some c ∨ p.owner = some d
      · have noL := fire_removed_hasPort (fire N r a b) s c d p hq
        have noR : ¬ HasPort (fire (fire N s c d) r a b) p := by
          rw [← HasPort_congr_agents heA rfl p]; exact noL
        rw [hwL.wire_none_of_noPort p noL, hwR.wire_none_of_noPort p noR]
      · rw [arena_sequential_wire hw hr s ha hb hj hpc hac (t := false) (u := true) (by decide) p hp hq,
          arena_sequential_wire hw hs r hc hd hk hpa (Ne.symm hac)
            (t := true) (u := false) (by decide) p hq hp, order]
  · rfl
  · have hL := (arena_sequential_compose hw hr s (d := d) ha hb hj hpc hac
        (t := false) (u := true) (by decide)).2
    have hR := (arena_sequential_compose hw hs r (d := b) hc hd hk hpa (Ne.symm hac)
        (t := true) (u := false) (by decide)).2
    have he := congrArg Prod.snd order
    rw [hL, hR] at he
    change N.loops + r.rhs.loops + (Wire.compose (initialWire N r a b) (r.joins a b)).2 +
        s.rhs.loops + (Wire.compose (initialWire (fire N r a b) s c d) (s.joins c d)).2 =
      N.loops + s.rhs.loops + (Wire.compose (initialWire N s c d) (s.joins c d)).2 +
        r.rhs.loops + (Wire.compose (initialWire (fire N s c d) r a b) (r.joins a b)).2
    omega

end TreeCalculus.Ix
