/-
# Firing a freely framed active pair

**`openPair_compose`** transports the complete RHS store to the created
cells and permuted free boundary, and proves that this elimination creates
no extra scalar loops. The argument eliminates independent free cables;
it places no restriction on internal principal connections in the RHS.

Not proved here. Transport of two isomorphic bodies to a `NetIso` of their
reducts is packaged in `IxRevBodyRealize`.
-/
import TreeCalculus.IxRevOpen

namespace TreeCalculus.Ix.Rev

def openCableOld {S : Signature} (r : Rule S) : RPort → Socket
  | .boundary i => .port (r.oldAux (.base 0) (.base 1) i)
  | .cell _ _ => .port (.principal (.base 0))

def openCableFree {S : Signature} {r : Rule S} (p : FinitePerm (boundarySize r)) : RPort → Socket
  | .boundary i => .port (.free (p.forward i))
  | .cell _ _ => .port (.principal (.base 0))

/-- The final embedding keeps undeclared boundary sockets absent and unchanged. -/
def openEmbed {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r)) : RPort → Socket
  | .boundary i => if i < boundarySize r then .port (.free (p.forward i)) else .boundary i
  | .cell k j => .port (Port.cell (.made (.base 0) (.base 1) k) j)

/-- **Free cable elimination realizes the RHS without producing any loop.** -/
theorem openPair_compose {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    (hr : r.WellFormed) :
    Wire.Sim (openEmbed r p) (wireOf r.rhs.links)
      (Wire.compose (initialWire (openPair r p) r (.base 0) (.base 1))
        (r.joins (.base 0) (.base 1))).1 ∧
    (Wire.compose (initialWire (openPair r p) r (.base 0) (.base 1))
        (r.joins (.base 0) (.base 1))).2 = 0 := by
  let bs := (List.range (boundarySize r)).map RPort.boundary
  let e := r.embed (.base 0) (.base 1)
  let x := openCableOld r
  let z := openCableFree p
  have inj : ∀ a b, e a = e b → a = b := by
    intro a b he
    have hd := congrArg (rhsDecode (.base 0) (.base 1)) he
    apply Option.some.inj
    simpa only [e, rhsDecode_embed] using hd
  have sim : Wire.Sim e (wireOf r.rhs.links)
      (initialWire (openPair r p) r (.base 0) (.base 1)) := by
    intro q
    cases q with
    | boundary i => rfl
    | cell k j =>
      cases j <;> simp [e, Rule.embed, Port.cell, initialWire, createdPort, createdIndex]
  have nd : bs.Nodup := by
    apply List.Pairwise.map _ _ List.nodup_range
    intro i j hij he
    exact hij (RPort.boundary.inj he)
  have xi : ∀ a ∈ bs, ∀ b ∈ bs, x a = x b → a = b := by
    intro a ha b hb he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact congrArg RPort.boundary (r.oldAux_injective (by decide) i j (Socket.port.inj he))
  have zi : ∀ a ∈ bs, ∀ b ∈ bs, z a = z b → a = b := by
    intro a ha b hb he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact congrArg RPort.boundary (p.injective (Port.free.inj (Socket.port.inj he)))
  have xz : ∀ a ∈ bs, ∀ b ∈ bs, x a ≠ z b := by
    intro a ha b hb he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    change Socket.port (r.oldAux (.base 0) (.base 1) i) = .port (.free (p.forward j)) at he
    unfold Rule.oldAux at he
    split at he <;> cases he
  have xf : ∀ a ∈ bs, ∀ b, x a ≠ e b := by
    intro a ha b he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    cases b with
    | boundary j => cases he
    | cell k j =>
      change Socket.port (r.oldAux (.base 0) (.base 1) i) =
        .port (Port.cell (.made (.base 0) (.base 1) k) j) at he
      unfold Rule.oldAux at he
      split at he <;> cases j <;> simp [Port.cell] at he
  have zf : ∀ a ∈ bs, ∀ b, z a ≠ e b := by
    intro a ha b he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    cases b with
    | boundary j => cases he
    | cell k j => cases j <;> cases he
  have cable : ∀ a ∈ bs,
      initialWire (openPair r p) r (.base 0) (.base 1) (x a) = some (z a) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have old := openPair_oldAux r p (List.mem_range.mp hi)
    have decode : createdPort (.base 0) (.base 1) (r.oldAux (.base 0) (.base 1) i) = none := by
      unfold Rule.oldAux
      split <;> simp [createdPort, createdIndex]
    simpa [x, z, openCableOld, openCableFree, initialWire, decode] using congrArg (Option.map Socket.port) old
  have covered : ∀ a ∈ bs, (wireOf r.rhs.links a).isSome := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact (hr.wiring.2 _).mpr ((r.boundary_mem_ports i).mpr (List.mem_range.mp hi))
  have result := sim_cables hr.wiring.1
    (initialWire_valid (openPair_wf r p) hr (by simp [openPair]))
    e inj sim bs nd x z xi zi xz xf zf cable covered
  have joins : bs.map (fun a => (x a, e a)) = r.joins (.base 0) (.base 1) := by
    simp [bs, x, e, openCableOld, Rule.embed, Rule.joins, boundarySize, List.map_map]
  have embed : (fun a => if a ∈ bs then z a else e a) = openEmbed r p := by
    funext a
    cases a with
    | boundary i => simp [bs, z, e, openCableFree, Rule.embed, openEmbed, List.mem_map]
    | cell k j => simp [bs, z, e, Rule.embed, openEmbed, List.mem_map]
  rw [joins, embed] at result
  exact result

/-- A body port in the reduct: created cell or permuted free boundary. -/
def livePort {S : Signature} {r : Rule S} (p : FinitePerm (boundarySize r)) : RPort → Port
  | .boundary i => .free (p.forward i)
  | .cell k j => Port.cell (.made (.base 0) (.base 1) k) j

theorem openEmbed_live {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    {q : RPort} (hq : q ∈ r.ports) : openEmbed r p q = .port (livePort p q) := by
  cases q with
  | boundary i => simp [openEmbed, livePort, (r.boundary_mem_ports i).mp hq, boundarySize]
  | cell k j => rfl

theorem livePort_owner {S : Signature} {r : Rule S} (p : FinitePerm (boundarySize r)) (q : RPort) :
    (livePort p q).owner ≠ some (.base 0) ∧ (livePort p q).owner ≠ some (.base 1) := by
  cases q with
  | boundary i => simp [livePort, Port.owner]
  | cell k j => cases j <;> simp [livePort, Port.cell, Port.owner]

/-- The freely framed firing has exactly the rule's RHS wire store. -/
theorem openPair_fire_wire {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    (hr : r.WellFormed) {q : RPort} (hq : q ∈ r.ports) :
    (fire (openPair r p) r (.base 0) (.base 1)).wire (livePort p q) =
      (wireOf r.rhs.links q).map (livePort p) := by
  have sim := (openPair_compose r p hr).1 q
  rw [openEmbed_live r p hq] at sim
  simp only [fire]
  rw [ite_eq_right (not_or.mpr (livePort_owner p q))]
  cases hw : wireOf r.rhs.links q with
  | none =>
    simp only [hw, Option.map_none] at sim ⊢
    rw [sim]
  | some u =>
    have hu : u ∈ r.ports := (hr.wiring.2 u).mp (by rw [hr.wiring.1.reverse hw]; rfl)
    simp only [hw, Option.map_some, openEmbed_live r p hu] at sim ⊢
    rw [sim]

theorem openPair_fire_loops {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    (hr : r.WellFormed) : (fire (openPair r p) r (.base 0) (.base 1)).loops = r.rhs.loops := by
  change 0 + r.rhs.loops + (Wire.compose
    (initialWire (openPair r p) r (.base 0) (.base 1)) (r.joins (.base 0) (.base 1))).2 = _
  rw [(openPair_compose r p hr).2]
  omega

/-- Every surviving name is a declared RHS creation; the old pair is gone. -/
theorem openPair_fire_present {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    {n : Name} (hn : ((fire (openPair r p) r (.base 0) (.base 1)).agents n).isSome) :
    ∃ k, n = .made (.base 0) (.base 1) k ∧ k < r.rhs.kinds.length := by
  rcases fire_present_cases hn with ⟨ha, hb, hold⟩ | ⟨k, rfl, hk⟩
  · exact False.elim (((openPair_present r p n).mp hold).elim ha hb)
  · refine ⟨k, rfl, ?_⟩
    by_cases hlt : k < r.rhs.kinds.length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at hk
      cases hk

/-- Every actual reduct port has a valid body-port representative. -/
theorem openPair_fire_port {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    {q : Port} (hq : HasPort (fire (openPair r p) r (.base 0) (.base 1)) q) :
    ∃ u ∈ r.ports, livePort p u = q := by
  cases q with
  | principal n =>
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present r p hq
    cases he : r.rhs.kinds[k]? with
    | none =>
      change ((fire (openPair r p) r (.base 0) (.base 1)).agents
        (.made (.base 0) (.base 1) k)).isSome at hq
      rw [fire_agents_created, he] at hq
      cases hq
    | some a => exact ⟨.cell k 0, (r.cell_mem_ports k 0).mpr ⟨a, he, by omega⟩, rfl⟩
  | auxiliary n i =>
    obtain ⟨a, ha, hi⟩ := hq
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present r p (n := n) (by simp [ha])
    rw [fire_agents_created] at ha
    exact ⟨.cell k (i + 1), (r.cell_mem_ports k (i + 1)).mpr ⟨a, ha, by omega⟩, rfl⟩
  | free i =>
    have hi : i < boundarySize r := hq
    exact ⟨.boundary (p.backward i), (r.boundary_mem_ports _).mpr (p.backward_lt i hi),
      by simp [livePort, p.right_inv]⟩

end TreeCalculus.Ix.Rev
