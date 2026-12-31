/-
# Boundary and textual edge replacement for copying a leaf

`copyLeafPlugs` reconnects each old duplicator output to its copied leaf.
**`fire_deltaLeaf_replug`** follows old wires through the canonical surgery.
**`copy_leaf_producer`** and **`copy_leaf_consumer`** compute textual
endpoints after substitution under the residual naming.

Not proved here. These component lemmas are assembled into the structural
one-step simulation in the next module. Stem and fork copying is not covered.
-/
import TreeCalculus.IxPolarSimCopyLeafOrigin
import TreeCalculus.IxPolarSimSurgery

namespace TreeCalculus.Ix.Polar

/-- Name copied leaf heads by the actual oriented firing and RHS index. -/
def copyLeafNaming (N : INet.Net) (ν : TextAgent → Name) (n : INet.Name) : TextAgent → Name :=
  fun x => originName ν (ν (.dup n)) (ν (.cons (.dup n) [])) (copyLeafOrigin N n x)

/-- Reconnect the two duplicator outputs to the principals of the two copies. -/
def copyLeafPortMap (a b : Name) (p : Port) : Port :=
  match p with
  | .auxiliary c i => if c = a ∧ i < 2 then .principal (.made a b i) else p
  | _ => p

def copyLeafPlugs (a b : Name) : List (BoundaryPlug Socket) :=
  [⟨.port (.auxiliary a 0), .boundary 0, .port (.principal (.made a b 0))⟩,
   ⟨.port (.auxiliary a 1), .boundary 1, .port (.principal (.made a b 1))⟩]

theorem copyLeaf_plugMap (a b : Name) (p : Port) :
    plugMap (copyLeafPlugs a b) (.port p) = .port (copyLeafPortMap a b p) := by
  cases p with
  | principal c => rfl
  | free i => rfl
  | auxiliary c i =>
    by_cases hc : c = a
    · subst c
      cases i with
      | zero => simp [copyLeafPlugs, plugMap, copyLeafPortMap]
      | succ i => cases i with
        | zero => simp [copyLeafPlugs, plugMap, copyLeafPortMap]
        | succ i => simp [copyLeafPlugs, plugMap, copyLeafPortMap]
    · simp [copyLeafPlugs, plugMap, copyLeafPortMap, hc]

/-- Old wires are replugged at both endpoints, including pair-internal auxiliary wires. -/
theorem fire_deltaLeaf_replug {M : Net netsSignature} (hm : WF M)
    {a b : Name} (he : Enabled M netsDeltaLeaf a b) {p q : Port}
    (hpq : M.wire p = some q)
    (hout : ¬ ((copyLeafPortMap a b p).owner = some a ∨
      (copyLeafPortMap a b p).owner = some b)) :
    (fire M netsDeltaLeaf a b).wire (copyLeafPortMap a b p) =
      some (copyLeafPortMap a b q) := by
  apply fire_replug_wire hm (netsTable_wellFormed _ (deltaRule_mem .leaf)) he
    (copyLeafPlugs a b) rfl ?_ ?_ ?_ hpq
    (copyLeaf_plugMap a b p) (copyLeaf_plugMap a b q) hout
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · cases hx
  · intro x hx y hy
    simp only [copyLeafPlugs, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> constructor <;> simp
  · intro x hx
    simp only [copyLeafPlugs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- Textual substitution replaces exactly the selected output producer endpoints. -/
theorem copy_leaf_producer {N : INet.Net} (hf : Fragment N) (ν : AgentNaming N)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    copyLeafPortMap (ν.name (.dup n)) (ν.name (.cons (.dup n) []))
      (producerPort ν.name r pos w) =
      producerPort (copyLeafNaming N ν.name n) r pos (INet.sig n .leaf w) := by
  have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
  cases w with
  | leaf =>
    have h := copyLeafOrigin_old_cons (n := n) (show TextKind N (.cons r pos) .leaf from ⟨_, ho, rfl⟩)
    simp [copyLeafPortMap, producerPort, INet.sig, INet.W.subst, copyLeafNaming, h, originName]
  | stem v =>
    have h := copyLeafOrigin_old_cons (n := n) (show TextKind N (.cons r pos) .stem from ⟨_, ho, rfl⟩)
    simp [copyLeafPortMap, producerPort, INet.sig, INet.W.subst, copyLeafNaming, h, originName]
  | fork u v =>
    have h := copyLeafOrigin_old_cons (n := n) (show TextKind N (.cons r pos) .fork from ⟨_, ho, rfl⟩)
    simp [copyLeafPortMap, producerPort, INet.sig, INet.W.subst, copyLeafNaming, h, originName]
  | port m b =>
    by_cases hm : m = n
    · subst m
      have h := copyLeafOrigin_copy ho
      cases b <;> simp [copyLeafPortMap, producerPort, INet.sig, INet.W.subst,
        INet.W.head, copyLeafNaming, h, originName]
    · have hfOld := occurrence_free hf.valid ho
      have hp : (N.dup m).isSome := by
        cases hp : N.dup m with
        | none => exact False.elim (hfOld hp)
        | some v => rfl
      have hm' : ν.name (.dup m) ≠ ν.name (.dup n) := by
        intro h
        exact hm (TextAgent.dup.inj (ν.injective (.dup m) (.dup n) .delta .delta ⟨hp, rfl⟩ hd h))
      simp [copyLeafPortMap, producerPort, INet.sig, INet.W.subst, hm, hm',
        copyLeafNaming, copyLeafOrigin, originName]

/-- All consumer endpoints survive leaf copying with the same name and slot. -/
theorem copy_leaf_consumer {N : INet.Net} (ν : AgentNaming N)
    {n : INet.Name} (hn : N.dup n = some .leaf)
    {r : TextRoot} {pos : List Bool} {q : Port}
    (hs : SinkAt (INet.fireDup N n .leaf) (copyLeafNaming N ν.name n) r pos q) :
    copyLeafPortMap (ν.name (.dup n)) (ν.name (.cons (.dup n) []))
      (consumerPort ν.name r pos) = q := by
  cases hs with
  | dup m hm => rfl
  | era m hm => rfl
  | output i hi => rfl
  | @child r pre parent v b hop hc =>
    obtain ⟨_, old, hoOld, he⟩ := occurrence_copy_leaf.mp hop
    subst parent
    have hk : ∃ k, headKind old = some k := by
      cases old with
      | leaf => exact ⟨_, rfl⟩
      | stem u => exact ⟨_, rfl⟩
      | fork u v => exact ⟨_, rfl⟩
      | port m c =>
        by_cases hm : m = n <;> cases b <;>
          simp [INet.sig, INet.W.subst, INet.W.head, hm, INet.W.child] at hc
    obtain ⟨k, hk⟩ := hk
    have hold : TextKind N (.cons r pre) k := ⟨old, hoOld, hk⟩
    have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
    have hne : ν.name (.cons r pre) ≠ ν.name (.dup n) := by
      intro h
      have bad := ν.injective _ _ _ _ hold hd h
      cases bad
    have horigin := copyLeafOrigin_old_cons (n := n) hold
    simp [consumerPort, List.reverse_append, copyLeafPortMap, hne,
      copyLeafNaming, horigin, originName]

end TreeCalculus.Ix.Polar
