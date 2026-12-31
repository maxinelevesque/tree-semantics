/-
# Endpoint identities for relocated duplicator interactions

`copyNaming` evaluates the copy origin map at the actual firing pair.
**`copy_producer`** and **`copy_relocated_consumer`** identify the endpoints
of every old occurrence after relocation and boundary replacement. Inserted
head-child ports are accounted for separately by internal RHS wires.

Not proved here. The endpoint identities are assembled into the actual
one-step simulation in the subsequent module.
-/
import TreeCalculus.IxPolarSimCopySites
import TreeCalculus.IxPolarSimCopyWire
import TreeCalculus.IxPolarSimEraseEdges

namespace TreeCalculus.Ix.Polar

/-- Names for all survivors, copied heads, and child duplicators. -/
def copyNaming (N : INet.Net) (ν : TextAgent → Name) (n : INet.Name) : TextAgent → Name :=
  fun x => originName ν (ν (.dup n)) (ν (.cons (.dup n) [])) (copyOrigin N n x)

/-- An output occurrence in the relocated syntax has its canonical copied-head origin. -/
theorem copyOrigin_output {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t)
    {r : TextRoot} {pos : List Bool} {i : Bool}
    (ho : Occurrence (relocateDup N n t) r pos (.port n i)) :
    copyOrigin N n (.cons r pos) = .created (if i then 1 else 0) := by
  have hoOld := ((occurrence_relocateDup_origin hw hn r pos (.port n i)).1 ho).2
  simp [copyOrigin, siteWire_some.mpr hoOld]

/-- Producer endpoints of old occurrences follow the copy boundary map exactly. -/
theorem copy_producer {N : INet.Net} (hf : Fragment N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    {r : TextRoot} {pos : List Bool} {w : INet.W}
    (ho : Occurrence (relocateDup N n t) r pos w) :
    copyPortMap t (ν.name (.dup n)) (ν.name (.cons (.dup n) []))
      (producerPort ν.name (childRootOrigin .dup n r pos).1
        (childRootOrigin .dup n r pos).2 w) =
      producerPort (copyNaming N ν.name n) r pos (INet.sig n t w) := by
  have hoOld := ((occurrence_relocateDup_origin hf.wf hn r pos w).1 ho).2
  have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.dup n) []) (deltaRule t).right :=
    ⟨t, ⟨t, hn, rfl⟩, deltaRule_right ht⟩
  cases w with
  | leaf =>
    have h := copyOrigin_old_constructor (n := n) (show TextKind N
      (.cons (childRootOrigin .dup n r pos).1 (childRootOrigin .dup n r pos).2) .leaf from ⟨_, hoOld, rfl⟩)
    simp [copyPortMap, producerPort, INet.sig, INet.W.subst, copyNaming, h, originName]
  | stem v =>
    have h := copyOrigin_old_constructor (n := n) (show TextKind N
      (.cons (childRootOrigin .dup n r pos).1 (childRootOrigin .dup n r pos).2) .stem from ⟨_, hoOld, rfl⟩)
    simp [copyPortMap, producerPort, INet.sig, INet.W.subst, copyNaming, h, originName]
  | fork u v =>
    have h := copyOrigin_old_constructor (n := n) (show TextKind N
      (.cons (childRootOrigin .dup n r pos).1 (childRootOrigin .dup n r pos).2) .fork from ⟨_, hoOld, rfl⟩)
    simp [copyPortMap, producerPort, INet.sig, INet.W.subst, copyNaming, h, originName]
  | port m i =>
    by_cases hm : m = n
    · subst m
      have h := copyOrigin_output hf.wf hn ho
      cases t <;> cases i <;> simp_all [INet.W.isCons, INet.sig, INet.W.subst, INet.W.head,
        producerPort, copyPortMap, copyNaming, originName]
    · have hfree := occurrence_free hf.valid hoOld
      have hp : (N.dup m).isSome := by
        cases hp : N.dup m with
        | none => exact False.elim (hfree hp)
        | some v => rfl
      have hma : ν.name (.dup m) ≠ ν.name (.dup n) := by
        intro he
        exact hm (TextAgent.dup.inj (ν.injective (.dup m) (.dup n) .delta .delta ⟨hp, rfl⟩ hd he))
      have hmb : ν.name (.dup m) ≠ ν.name (.cons (.dup n) []) := by
        intro he
        have bad := ν.injective (.dup m) (.cons (.dup n) []) .delta (deltaRule t).right ⟨hp, rfl⟩ hc he
        cases bad
      have h₀ := hf.wf.1.ne_child hd.1 hp false
      have h₁ := hf.wf.1.ne_child hd.1 hp true
      simp [copyPortMap, producerPort, INet.sig, INet.W.subst, hm, hma, hmb,
        copyNaming, copyOrigin, h₀, h₁, originName]

/-- Consumer endpoints of relocated old occurrences follow the same boundary map. -/
theorem copy_relocated_consumer {N : INet.Net} (hw : INet.WF N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    {r : TextRoot} {pos : List Bool} {q : Port}
    (hs : SinkAt (relocateDup N n t) (copyNaming N ν.name n) r pos q) :
    copyPortMap t (ν.name (.dup n)) (ν.name (.cons (.dup n) []))
      (consumerPort ν.name (childRootOrigin .dup n r pos).1
        (childRootOrigin .dup n r pos).2) = q := by
  have hd : TextKind N (.dup n) .delta := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.dup n) []) (deltaRule t).right :=
    ⟨t, ⟨t, hn, rfl⟩, deltaRule_right ht⟩
  have hab : ν.name (.cons (.dup n) []) ≠ ν.name (.dup n) := by
    intro he
    have bad := ν.injective _ _ _ _ hc hd he
    cases bad
  cases hs with
  | era m hm =>
    simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer,
      copyPortMap, copyNaming, copyOrigin, originName]
  | output i hi =>
    simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer, copyPortMap]
  | dup m hm =>
    by_cases h₀ : m = n ++ [false]
    · subst m
      have hchild : (t.child false).isSome := by
        simpa only [relocateDup, kids_child_eq hw.1 hn false] using hm
      have ha : 0 < eraseArity t := by cases t <;> simp_all [INet.W.child, eraseArity]
      simp [childRootOrigin, ConsumerStore.root, consumerPort, copyPortMap, hab, ha,
        copyNaming, copyOrigin, originName]
    by_cases h₁ : m = n ++ [true]
    · subst m
      have hchild : (t.child true).isSome := by
        simpa only [relocateDup, kids_child_eq hw.1 hn true] using hm
      have ha : 1 < eraseArity t := by cases t <;> simp_all [INet.W.child, eraseArity]
      simp [childRootOrigin, ConsumerStore.root, consumerPort, copyPortMap, hab, ha,
        copyNaming, copyOrigin, originName]
    · simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer, copyPortMap,
        copyNaming, copyOrigin, originName, h₀, h₁]
  | @child r pre parent v b hop hcchild =>
    obtain ⟨hr, hoOld⟩ := (occurrence_relocateDup_origin hw hn r pre parent).1 hop
    have hk : ∃ k, headKind parent = some k := by
      cases parent <;> cases b <;> simp [INet.W.child] at hcchild
      all_goals exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := hk
    have hold : TextKind N (.cons (childRootOrigin .dup n r pre).1
      (childRootOrigin .dup n r pre).2) k := ⟨parent, hoOld, hk⟩
    have hnea : ν.name (.cons (childRootOrigin .dup n r pre).1
      (childRootOrigin .dup n r pre).2) ≠ ν.name (.dup n) := by
      intro he
      have bad := ν.injective _ _ _ _ hold hd he
      cases bad
    have hneb : ν.name (.cons (childRootOrigin .dup n r pre).1
      (childRootOrigin .dup n r pre).2) ≠ ν.name (.cons (.dup n) []) := by
      intro he
      have bad := TextAgent.cons.inj (ν.injective _ _ _ _ hold hc he)
      exact childRootOrigin_ne_head .dup n r pre hr (Prod.ext bad.1 bad.2)
    have horigin := copyOrigin_old_constructor (n := n) hold
    have happend : childRootOrigin .dup n r (pre ++ [b]) =
        ((childRootOrigin .dup n r pre).1, (childRootOrigin .dup n r pre).2 ++ [b]) := by
      unfold childRootOrigin
      split <;> try rfl
      split <;> rfl
    rw [happend]
    simp [consumerPort, List.reverse_append, copyPortMap, hnea, hneb,
      copyNaming, horigin, originName]

end TreeCalculus.Ix.Polar
