/-
# Isomorphism of nets with a fixed free interface

**`NetIso`** is a bijection of present names, preserving agent kinds and
every local port number, fixing all free ports and preserving scalar loops.
The maps are total functions but their inverse laws are required only on
the supports; unused history names impose no constraint. Reflexivity,
symmetry, transitivity, and transport of active pairs are proved.

Not proved here. Equivariance of the canonically oriented step relation is
not asserted; asymmetric self-rules need a separate treatment.
-/
import TreeCalculus.IxTable

namespace TreeCalculus.Ix.Rev

/-- Rename owners while fixing auxiliary indices and free ports. -/
def mapPort (f : Name → Name) : Port → Port
  | .principal n => .principal (f n)
  | .auxiliary n i => .auxiliary (f n) i
  | .free i => .free i

theorem mapPort_comp (f g : Name → Name) (p : Port) :
    mapPort g (mapPort f p) = mapPort (fun n => g (f n)) p := by
  cases p <;> rfl

/-- A support bijection, together with both directions of wiring transport. -/
structure NetRenaming {S : Signature} (N M : Net S) where
  forward : Name → Name
  backward : Name → Name
  left_inv : ∀ n, (N.agents n).isSome → backward (forward n) = n
  right_inv : ∀ n, (M.agents n).isSome → forward (backward n) = n
  kinds : ∀ n, (N.agents n).isSome → M.agents (forward n) = N.agents n
  kinds_back : ∀ n, (M.agents n).isSome → N.agents (backward n) = M.agents n
  wiring : ∀ p, HasPort N p →
    M.wire (mapPort forward p) = (N.wire p).map (mapPort forward)
  wiring_back : ∀ p, HasPort M p →
    N.wire (mapPort backward p) = (M.wire p).map (mapPort backward)
  interface : N.interface = M.interface
  loops : N.loops = M.loops

/-- Isomorphism ignores canonical creation histories on finite supports. -/
def NetIso {S : Signature} (N M : Net S) : Prop := Nonempty (NetRenaming N M)

theorem NetRenaming.hasPort {S : Signature} {N M : Net S} (e : NetRenaming N M)
    {p : Port} (h : HasPort N p) : HasPort M (mapPort e.forward p) := by
  cases p with
  | principal n =>
    change (M.agents (e.forward n)).isSome
    rw [e.kinds n h]
    exact h
  | auxiliary n i =>
    obtain ⟨k, hk, hi⟩ := h
    exact ⟨k, (e.kinds n (by simp [hk])).trans hk, hi⟩
  | free i =>
    change i < M.interface
    change i < N.interface at h
    rw [← e.interface]
    exact h

def NetRenaming.refl {S : Signature} (N : Net S) : NetRenaming N N where
  forward := id
  backward := id
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  kinds _ _ := rfl
  kinds_back _ _ := rfl
  wiring p _ := by cases p <;> simp [mapPort, show mapPort id = id from funext (fun p => by cases p <;> rfl)]
  wiring_back p _ := by cases p <;> simp [mapPort, show mapPort id = id from funext (fun p => by cases p <;> rfl)]
  interface := rfl
  loops := rfl

def NetRenaming.symm {S : Signature} {N M : Net S} (e : NetRenaming N M) :
    NetRenaming M N where
  forward := e.backward
  backward := e.forward
  left_inv := e.right_inv
  right_inv := e.left_inv
  kinds := e.kinds_back
  kinds_back := e.kinds
  wiring := e.wiring_back
  wiring_back := e.wiring
  interface := e.interface.symm
  loops := e.loops.symm

def NetRenaming.trans {S : Signature} {N M L : Net S}
    (e : NetRenaming N M) (f : NetRenaming M L) : NetRenaming N L where
  forward := fun n => f.forward (e.forward n)
  backward := fun n => e.backward (f.backward n)
  left_inv n hn := by
    rw [f.left_inv _ (by rw [e.kinds n hn]; exact hn), e.left_inv n hn]
  right_inv n hn := by
    rw [e.right_inv _ (by rw [f.kinds_back n hn]; exact hn), f.right_inv n hn]
  kinds n hn := (f.kinds _ (by rw [e.kinds n hn]; exact hn)).trans (e.kinds n hn)
  kinds_back n hn := (e.kinds_back _ (by rw [f.kinds_back n hn]; exact hn)).trans (f.kinds_back n hn)
  wiring p hp := by
    rw [← mapPort_comp, f.wiring _ (e.hasPort hp), e.wiring p hp]
    simp only [Option.map_map, Function.comp_def, mapPort_comp]
  wiring_back p hp := by
    have hmid : HasPort M (mapPort f.backward p) := f.symm.hasPort hp
    rw [← mapPort_comp, e.wiring_back _ hmid, f.wiring_back p hp]
    simp only [Option.map_map, Function.comp_def, mapPort_comp]
  interface := e.interface.trans f.interface
  loops := e.loops.trans f.loops

theorem NetIso.refl {S : Signature} (N : Net S) : NetIso N N := ⟨NetRenaming.refl N⟩
theorem NetIso.symm {S : Signature} {N M : Net S} (h : NetIso N M) : NetIso M N :=
  h.elim (fun e => ⟨e.symm⟩)
theorem NetIso.trans {S : Signature} {N M L : Net S}
    (h : NetIso N M) (g : NetIso M L) : NetIso N L :=
  h.elim (fun e => g.elim (fun f => ⟨e.trans f⟩))

/-- Principal adjacency and presence are invariant under support renaming. -/
theorem NetRenaming.active {S : Signature} {N M : Net S} (e : NetRenaming N M)
    {a b : Name} (h : ActivePair N a b) : ActivePair M (e.forward a) (e.forward b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e.kinds a h.left]; exact h.left
  · rw [e.kinds b h.right]; exact h.right
  · have hw := e.wiring (.principal a) h.left
    simpa [mapPort, h.joined] using hw

/-- Inverse owner maps invert every present port, including the fixed frees. -/
theorem mapPort_inverse {S : Signature} {N : Net S} (f g : Name → Name)
    (h : ∀ n, (N.agents n).isSome → g (f n) = n) {p : Port} (hp : HasPort N p) :
    mapPort g (mapPort f p) = p := by
  cases p with
  | principal n => simp [mapPort, h n hp]
  | auxiliary n i =>
    obtain ⟨k, hk, _⟩ := hp
    simp [mapPort, h n (by simp [hk])]
  | free i => rfl

/-- For a well-formed source, a support bijection and forward wiring
transport already imply backward wiring transport. -/
def NetRenaming.of_forward {S : Signature} {N M : Net S} (hn : WF N)
    (f g : Name → Name)
    (li : ∀ n, (N.agents n).isSome → g (f n) = n)
    (ri : ∀ n, (M.agents n).isSome → f (g n) = n)
    (kf : ∀ n, (N.agents n).isSome → M.agents (f n) = N.agents n)
    (kg : ∀ n, (M.agents n).isSome → N.agents (g n) = M.agents n)
    (wf : ∀ p, HasPort N p → M.wire (mapPort f p) = (N.wire p).map (mapPort f))
    (hi : N.interface = M.interface) (hl : N.loops = M.loops) : NetRenaming N M where
  forward := f
  backward := g
  left_inv := li
  right_inv := ri
  kinds := kf
  kinds_back := kg
  wiring := wf
  wiring_back p hp := by
    have back : HasPort N (mapPort g p) := by
      cases p with
      | principal n =>
        change (N.agents (g n)).isSome
        rw [kg n hp]
        exact hp
      | auxiliary n i =>
        obtain ⟨k, hk, hik⟩ := hp
        exact ⟨k, (kg n (by simp [hk])).trans hk, hik⟩
      | free i =>
        change i < N.interface
        rw [hi]
        exact hp
    have edge := wf _ back
    rw [mapPort_inverse g f ri hp] at edge
    cases hw : N.wire (mapPort g p) with
    | none =>
      simp only [hw, Option.map_none] at edge
      rw [edge]
      rfl
    | some q =>
      have hq : HasPort N q := (hn.coverage q).mp (by rw [hn.wiring.reverse hw]; rfl)
      simp only [hw, Option.map_some] at edge
      rw [edge, Option.map_some, mapPort_inverse f g li hq]
  interface := hi
  loops := hl

end TreeCalculus.Ix.Rev
