/-
# Uniqueness of textual wire endpoints

`consumerPort` computes the consumer at a root and syntax path. It is
injective when the chosen agent naming is injective. **`port_occurrence_unique`**
uses the frozen root-and-reference-index linearity condition to prove uniqueness
of a duplicator output at the finer root-and-syntax-path level.

Not proved here. These occurrence lemmas do not perform interaction surgery
or by themselves establish a forward or backward simulation.
-/
import TreeCalculus.IxPolarSimGraph

namespace TreeCalculus.Ix.Polar

/-- The consumer of a root, without descending into its syntax. -/
def rootConsumer (ν : TextAgent → Name) : TextRoot → Port
  | .dup n => .principal (ν (.dup n))
  | .era n => .principal (ν (.era n))
  | .output i => .free i

/-- Decode the last child edge of a path to find its consumer. -/
def consumerPort (ν : TextAgent → Name) (r : TextRoot) (pos : List Bool) : Port :=
  match pos.reverse with
  | [] => rootConsumer ν r
  | b :: pre => .auxiliary (ν (.cons r pre.reverse)) (if b then 1 else 0)

/-- Structural sinks agree with the computed consumer port. -/
theorem SinkAt.consumer {N : INet.Net} {ν : TextAgent → Name}
    {r : TextRoot} {pos : List Bool} {p : Port} (hs : SinkAt N ν r pos p) :
    p = consumerPort ν r pos := by
  cases hs <;> simp [consumerPort, rootConsumer, List.reverse_append]

/-- One root and child path have one subtree, independently of naming. -/
theorem occurrence_unique {N : INet.Net} {r : TextRoot} {pos : List Bool} {u v : INet.W}
    (hu : Occurrence N r pos u) (hv : Occurrence N r pos v) : u = v := by
  obtain ⟨a, ha, hau⟩ := hu
  obtain ⟨b, hb, hbv⟩ := hv
  have he : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  exact Option.some.inj (hau.symm.trans hbv)

/-- The live textual kind at a given textual agent is unique. -/
theorem textKind_unique {N : INet.Net} {x : TextAgent} {k l : NetsKind}
    (hk : TextKind N x k) (hl : TextKind N x l) : k = l := by
  cases x with
  | dup _ => exact hk.2.trans hl.2.symm
  | era _ => exact hk.2.trans hl.2.symm
  | cons r pos =>
    obtain ⟨u, hu, huk⟩ := hk
    obtain ⟨v, hv, hvl⟩ := hl
    have he := occurrence_unique hu hv
    subst v
    exact Option.some.inj (huk.symm.trans hvl)

private theorem child_reference {t w : INet.W} {b : Bool} (hc : t.child b = some w)
    {q : INet.Name × Bool} (hq : q ∈ references w) : q ∈ references t := by
  cases t <;> cases b <;> simp [INet.W.child] at hc
  · subst w; exact hq
  · subst w; exact List.mem_append_left _ hq
  · subst w; exact List.mem_append_right _ hq

private theorem position_reference {v w : INet.W} (pos : List Bool)
    (hp : atPosition v pos = some w) {q : INet.Name × Bool} (hq : q ∈ references w) :
    q ∈ references v := by
  induction pos generalizing v with
  | nil => have he : v = w := Option.some.inj hp; exact he ▸ hq
  | cons b bs ih =>
    obtain ⟨t, ht, hp'⟩ := Option.bind_eq_some_iff.mp hp
    exact child_reference ht (ih hp')

/-- A port occurrence yields one of the frozen reference-index uses. -/
theorem occurrence_port_use {N : INet.Net} {r : TextRoot} {pos : List Bool}
    {n : INet.Name} {b : Bool} (ho : Occurrence N r pos (.port n b)) :
    ∃ k, Uses N n b (r, k) := by
  obtain ⟨v, hv, hp⟩ := ho
  have hm : (n, b) ∈ references v := position_reference pos hp (by simp [references])
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨k, ?_⟩
  have he : rootReferences N r = references v := by
    cases r <;> simp_all [rootReferences, rootWire]
  simpa only [Uses, he] using hk

private theorem port_position_unique (v : INet.W) {n : INet.Name} {b : Bool}
    (hl : (references v).count (n, b) ≤ 1) :
    ∀ as bs, atPosition v as = some (.port n b) → atPosition v bs = some (.port n b) → as = bs := by
  induction v with
  | leaf =>
    intro as bs ha hb
    cases as with
    | nil => cases ha
    | cons c cs => cases c <;> simp [atPosition, INet.W.child] at ha
  | port m c =>
    intro as bs ha hb
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons d ds => simp [atPosition, INet.W.child] at hb
    | cons d ds => simp [atPosition, INet.W.child] at ha
  | stem v ih =>
    intro as bs ha hb
    cases as with
    | nil => cases ha
    | cons c cs =>
      cases bs with
      | nil => cases hb
      | cons d ds =>
        cases c <;> cases d <;> simp [atPosition, INet.W.child] at ha hb
        exact congrArg (List.cons false) (ih hl cs ds ha hb)
  | fork u v ihu ihv =>
    intro as bs ha hb
    cases as with
    | nil => cases ha
    | cons c cs =>
      cases bs with
      | nil => cases hb
      | cons d ds =>
        have hsum : (references u).count (n, b) + (references v).count (n, b) ≤ 1 := by
          simpa [references] using hl
        cases c <;> cases d <;> simp only [atPosition, INet.W.child, Option.bind_some] at ha hb
        · exact congrArg (List.cons false) (ihu (by omega) cs ds ha hb)
        · have hu : 0 < (references u).count (n, b) :=
            List.count_pos_iff.mpr (position_reference cs ha (by simp [references]))
          have hv : 0 < (references v).count (n, b) :=
            List.count_pos_iff.mpr (position_reference ds hb (by simp [references]))
          omega
        · have hv : 0 < (references v).count (n, b) :=
            List.count_pos_iff.mpr (position_reference cs ha (by simp [references]))
          have hu : 0 < (references u).count (n, b) :=
            List.count_pos_iff.mpr (position_reference ds hb (by simp [references]))
          omega
        · exact congrArg (List.cons true) (ihv (by omega) cs ds ha hb)

/-- A live output's unique reference-index use also has a unique syntax path. -/
theorem port_occurrence_unique {N : INet.Net} (hl : LinearCovered N)
    {n : INet.Name} {b : Bool} (hn : (N.dup n).isSome)
    {r s : TextRoot} {as bs : List Bool}
    (ha : Occurrence N r as (.port n b)) (hb : Occurrence N s bs (.port n b)) :
    r = s ∧ as = bs := by
  obtain ⟨i, hi⟩ := occurrence_port_use ha
  obtain ⟨j, hj⟩ := occurrence_port_use hb
  obtain ⟨u, hu, hunique⟩ := hl n b hn
  have he := (hunique (r, i) hi).trans (hunique (s, j) hj).symm
  have hrs : r = s := congrArg Prod.fst he
  subst s
  have hone : (rootReferences N r).count (n, b) = 1 :=
    (count_one_iff_unique_index _ _).2 ⟨i, hi, fun k hk =>
      congrArg Prod.snd ((hunique (r, k) hk).trans (hunique (r, i) hi).symm)⟩
  obtain ⟨v, hv, hva⟩ := ha
  obtain ⟨w, hw, hwb⟩ := hb
  have ev : v = w := Option.some.inj (hv.symm.trans hw)
  subst w
  have hroot : rootReferences N r = references v := by cases r <;> simp_all [rootReferences, rootWire]
  rw [hroot] at hone
  exact ⟨rfl, port_position_unique v (by omega) as bs hva hwb⟩

/-- Distinct syntax sites have distinct consumer ports under injective naming. -/
theorem consumerPort_injective (ν : TextAgent → Name)
    (hν : ∀ a b, ν a = ν b → a = b) (r s : TextRoot) (as bs : List Bool)
    (he : consumerPort ν r as = consumerPort ν s bs) : r = s ∧ as = bs := by
  rcases List.eq_nil_or_concat as with ha | ⟨pre, a, ha⟩ <;>
    rcases List.eq_nil_or_concat bs with hb | ⟨post, b, hb⟩
  · subst as bs
    cases r <;> cases s <;> simp only [consumerPort, List.reverse_nil, rootConsumer,
      Port.principal.injEq, Port.free.injEq, reduceCtorEq] at he
    · have hx := hν _ _ he; cases hx; exact ⟨rfl, rfl⟩
    · have hx := hν _ _ he; cases hx
    · have hx := hν _ _ he; cases hx
    · have hx := hν _ _ he; cases hx; exact ⟨rfl, rfl⟩
    · cases he; exact ⟨rfl, rfl⟩
  · subst as bs
    cases r <;> simp [consumerPort, rootConsumer, List.concat_eq_append, List.reverse_append] at he
  · subst as bs
    cases s <;> simp [consumerPort, rootConsumer, List.concat_eq_append, List.reverse_append] at he
  · subst as bs
    have hp : ν (.cons r pre) = ν (.cons s post) ∧
        (if a then 1 else 0) = (if b then 1 else 0) := by
      simpa [consumerPort, List.concat_eq_append, List.reverse_append] using he
    have hx := hν _ _ hp.1
    have hrs : r = s := (TextAgent.cons.inj hx).1
    have hpre : pre = post := (TextAgent.cons.inj hx).2
    have hab : a = b := by cases a <;> cases b <;> simp_all
    subst s post b
    exact ⟨rfl, rfl⟩

end TreeCalculus.Ix.Polar
