/-
# Textual edges under eraser propagation

`eraseNaming` evaluates the eraser origin map at the actual firing pair.
**`erase_producer`** and **`erase_consumer`** identify the two endpoints of
every relocated occurrence with old endpoints after boundary replacement.

Not proved here. The endpoint identities are connected to an actual Ix
firing in the subsequent eraser simulation module.
-/
import TreeCalculus.IxPolarSimEraseOrigin
import TreeCalculus.IxPolarSimEraseWire

namespace TreeCalculus.Ix.Polar

/-- Evaluate residual erasure names at the actual consumer-first firing pair. -/
def eraseNaming (ν : TextAgent → Name) (n : INet.Name) : TextAgent → Name :=
  fun x => originName ν (ν (.era n)) (ν (.cons (.era n) [])) (eraseOrigin n x)

/-- Relocation commutes with extending a syntax path by a child edge. -/
theorem childRootOrigin_era_append (n : INet.Name) (r : TextRoot)
    (pos : List Bool) (b : Bool) :
    childRootOrigin .era n r (pos ++ [b]) =
      ((childRootOrigin .era n r pos).1, (childRootOrigin .era n r pos).2 ++ [b]) := by
  unfold childRootOrigin
  split <;> try rfl
  split <;> rfl

/-- The producer at a relocated occurrence is the unchanged old producer. -/
theorem erase_producer {N : INet.Net} (hf : Fragment N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true)
    {r : TextRoot} {pos : List Bool} {w : INet.W}
    (ho : Occurrence (INet.fireEra N n t) r pos w) :
    erasePortMap t (ν.name (.era n)) (ν.name (.cons (.era n) []))
      (producerPort ν.name (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2 w) =
      producerPort (eraseNaming ν.name n) r pos w := by
  cases w with
  | leaf => rfl
  | stem v => rfl
  | fork u v => rfl
  | port m b =>
    obtain ⟨_, hoOld⟩ := (occurrence_fireEra_origin hf.wf hn r pos (.port m b)).1 ho
    have hfOld := occurrence_free hf.valid hoOld
    have hm : (N.dup m).isSome := by
      cases hm : N.dup m with
      | none => exact False.elim (hfOld hm)
      | some v => rfl
    have hc : TextKind N (.cons (.era n) []) (epsilonRule t).right :=
      ⟨t, ⟨t, hn, rfl⟩, epsilonRule_right ht⟩
    have hne : ν.name (.dup m) ≠ ν.name (.cons (.era n) []) := by
      intro he
      have h := ν.injective (.dup m) (.cons (.era n) []) .delta (epsilonRule t).right ⟨hm, rfl⟩ hc he
      cases h
    simp [producerPort, erasePortMap, hne, eraseNaming, eraseOrigin, originName]

/-- The consumer at a relocated occurrence is its old consumer after plugging. -/
theorem erase_consumer {N : INet.Net} (hw : INet.WF N) (ν : AgentNaming N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true)
    {r : TextRoot} {pos : List Bool} {w : INet.W} {q : Port}
    (ho : Occurrence (INet.fireEra N n t) r pos w)
    (hs : SinkAt (INet.fireEra N n t) (eraseNaming ν.name n) r pos q) :
    erasePortMap t (ν.name (.era n)) (ν.name (.cons (.era n) []))
      (consumerPort ν.name (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2) = q := by
  cases hs with
  | dup m hm =>
    simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer,
      erasePortMap, eraseNaming, eraseOrigin, originName]
  | output i hi =>
    simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer,
      erasePortMap]
  | era m hm =>
    by_cases h₀ : m = n ++ [false]
    · subst m
      have hc : (t.child false).isSome := by
        simpa only [INet.fireEra, kids_child_eq hw.2 hn false] using hm
      have ha : 0 < eraseArity t := by
        cases t <;> simp_all [INet.W.child, eraseArity]
      simp [childRootOrigin, ConsumerStore.root, consumerPort, erasePortMap, ha,
        eraseNaming, eraseOrigin, originName]
    by_cases h₁ : m = n ++ [true]
    · subst m
      have hc : (t.child true).isSome := by
        simpa only [INet.fireEra, kids_child_eq hw.2 hn true] using hm
      have ha : 1 < eraseArity t := by
        cases t <;> simp_all [INet.W.child, eraseArity]
      simp [childRootOrigin, ConsumerStore.root, consumerPort, erasePortMap, ha,
        eraseNaming, eraseOrigin, originName]
    · simp [childRootOrigin, ConsumerStore.root, consumerPort, rootConsumer,
        erasePortMap, eraseNaming, eraseOrigin, originName, h₀, h₁]
  | @child r pre parent v b hop hc =>
    have hk : ∃ k, headKind parent = some k := by
      cases parent <;> cases b <;> simp [INet.W.child] at hc
      all_goals exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := hk
    have hcompat := eraseOrigin_compatible hw ν hn ht (.cons r pre) k ⟨parent, hop, hk⟩
    have hne : ν.name (.cons (childRootOrigin .era n r pre).1
        (childRootOrigin .era n r pre).2) ≠ ν.name (.cons (.era n) []) := hcompat.2.2
    rw [childRootOrigin_era_append]
    simp [consumerPort, List.reverse_append, erasePortMap, hne,
      eraseNaming, eraseOrigin, originName]

end TreeCalculus.Ix.Polar
