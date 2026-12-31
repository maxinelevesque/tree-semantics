/-
# Generic boundary returns for constructor regions

**`boundary_to_boundary`** follows a direct return across two eliminated
boundary sockets of an actual firing. **`RegionShape.return_frame`**
moves an entire surviving constructor region across this return. These
results include arbitrary containing signatures and canonical names.

Not proved here. The path equation does not erase discarded regions or
evaluate applications introduced by the rule. Loop preservation is a
separate local surgery obligation.
-/
import TreeCalculus.IxRegionFrame
import TreeCalculus.IxTreeReturn

namespace TreeCalculus.Ix.Region

/-- A boundary-to-boundary RHS link reconnects its surviving old endpoints. -/
theorem boundary_to_boundary {S : Signature} {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b) {i j : Nat} {p q : Port}
    (hi : i < S.arity r.left + S.arity r.right)
    (hj : j < S.arity r.left + S.arity r.right)
    (hp : N.wire (r.oldAux a b i) = some p)
    (hq : N.wire (r.oldAux a b j) = some q)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.boundary j))
    (pAway : ¬ (p.owner = some a ∨ p.owner = some b))
    (qAway : ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).wire p = some q := by
  have join (k : Nat) (hk : k < S.arity r.left + S.arity r.right) :
      (.port (r.oldAux a b k), Socket.boundary k) ∈ r.joins a b :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have old (k : Nat) (s : Port) (hs : N.wire (r.oldAux a b k) = some s) :
      initialWire N r a b (.port (r.oldAux a b k)) = some (.port s) := by
    have decode := hw.createdPort_none (b := b) hen.active.left (by rw [hs]; rfl)
    simp [initialWire, decode, hs]
  have ij : i ≠ j := by
    intro he
    subst j
    exact (wireOf_valid hr.1).no_fixed hlink
  have hl : initialWire N r a b (.boundary i) = some (.boundary j) := by
    simp [initialWire, hlink, Rule.embed]
  have result := TC.compose_reconnect_two (initialWire_valid hw hr hen.active.left)
    (r.joins_linear (hen.active.ne hw.wiring))
    (initialWire_join_covered hw hr hen.left hen.right)
    (join i hi) (join j hj) (by intro he; exact ij (Socket.boundary.inj he))
    (old i p hp) hl (old j q hq)
    (r.port_not_join a b p pAway) (r.port_not_join a b q qAway)
  simp [fire, pAway, result]

/-- Return an untouched region across a boundary-to-boundary rule connection. -/
theorem RegionShape.return_frame {S : Signature} {C : Constructors S} {N : Net S}
    (hw : WF N) {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (hen : Enabled N r a b) {i j : Nat} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N (r.oldAux a b i) t ns)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hi : i < S.arity r.left + S.arity r.right)
    (hj : j < S.arity r.left + S.arity r.right)
    (hq : N.wire (r.oldAux a b j) = some q)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.boundary j))
    (qAway : ¬ (q.owner = some a ∨ q.owner = some b)) :
    RegionShape C (fire N r a b) q t ns := by
  apply h.frame_retarget hw hr hen.active.left hn
  intro c hc
  have hca := hn c (h.root_mem hc)
  have pAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
    simpa only [Port.owner, Option.some.injEq, not_or] using hca
  exact (fire_wf hw hr hen.left hen.right hen.joined).wiring.reverse
    (boundary_to_boundary hw hr hen hi hj hc hq hlink pAway qAway)

end TreeCalculus.Ix.Region
