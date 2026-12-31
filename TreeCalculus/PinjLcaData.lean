/-
# Retractions and the countable-copy functor toward partial-injection GoI

**`natReflexive`** supplies the three object retractions for `U = Nat`:
`U ⊕ U` into `U`, `Empty` into `U`, and `Nat × U` into `U`.
**`bang`** is the countable-copy endofunctor on partial injections;
**`bang_identity`** and **`bang_composition`** prove its functor laws.
**`tensorator_inverse`** gives its sum-distribution isomorphism, and
**`bang_trace`** proves preservation of execution under this transport.

These choices follow Abramsky--Haghverdi--Scott (2002), Definition 4.1
and the partial-injection example in section 5; also Haghverdi--Scott
(2006), Definition 2 and Example 8. The tensor in those sources is sum:
the product `Nat × Nat` here is `TU`, not a second monoidal tensor.
Cantor pairing reuses the repository's committed `Gat.ginPair` proof.

Not proved here. The strong symmetric monoidal functor coherence and the
four monoidal natural retraction pairs for exponentials remain to be
packaged and proved. These object retractions and functor/trace laws alone
are not a GoI situation. No Int construction, combinatory application,
LCA equations, induced PCA, or comparison with the tree PCA is proved.
-/
import TreeCalculus.PinjMonoidal
import TreeCalculus.GatSelfCheckCode

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {U : Type z}

/-- Countably many copies of a carrier. -/
abbrev bangObj (A : Type u) := Nat × A

/-- A partial injection acts independently in each numbered copy. -/
def bang (f : Map A B) : Map (bangObj A) (bangObj B) := prod (id Nat) f

/-- The countable-copy operation preserves identities. -/
theorem bang_identity (A : Type u) : bang (id A) = id (bangObj A) := prod_id

/-- The countable-copy operation preserves composition. -/
theorem bang_composition (f : Map A B) (g : Map B C) :
    comp (bang f) (bang g) = bang (comp f g) := by
  simpa only [bang, comp_id] using (prod_comp (id Nat) (id Nat) f g)

/-- Even and odd addresses provide disjoint copies of the naturals. -/
def natSumCode : Nat ⊕ Nat → Nat
  | .inl n => 2 * n
  | .inr n => 2 * n + 1

/-- Distinct tagged addresses have distinct parity encodings. -/
theorem natSumCode_injective {x y} (h : natSumCode x = natSumCode y) : x = y := by
  cases x <;> cases y <;> simp_all [natSumCode] <;> omega

/-- The reflexive object's tensor embedding (tensor here means sum). -/
def natSum : Map (Nat ⊕ Nat) Nat := ofInjection natSumCode natSumCode_injective

/-- A countable pair embeds by the existing Cantor pairing. -/
def natCopies : Map (Nat × Nat) Nat :=
  ofInjection (fun p => TreeCalculus.Gat.ginPair p.1 p.2)
    (fun h => Prod.ext (TreeCalculus.Gat.ginPair_inj h).1
      (TreeCalculus.Gat.ginPair_inj h).2)

/-- The unique empty-domain graph embeds the sum tensor unit. -/
def emptyEmbed (A : Type u) : Map Empty A := ofInjection Empty.elim (by intro e; cases e)

/-- The three object retractions in AHS Definition 4.1, without asserting
any of the separate endofunctor or exponential naturality requirements. -/
structure ReflexiveData (U : Type u) (TU : Type v) where
  tensorEmbed : Map (U ⊕ U) U
  tensor_retract : comp tensorEmbed (dagger tensorEmbed) = id (U ⊕ U)
  unitEmbed : Map Empty U
  unit_retract : comp unitEmbed (dagger unitEmbed) = id Empty
  copiesEmbed : Map TU U
  copies_retract : comp copiesEmbed (dagger copiesEmbed) = id TU

/-- All three required object retractions for `U = Nat` and `TU = Nat × Nat`. -/
def natReflexive : ReflexiveData Nat (bangObj Nat) where
  tensorEmbed := natSum
  tensor_retract := injection_retract _ natSumCode_injective
  unitEmbed := emptyEmbed Nat
  unit_retract := injection_retract _ (by intro e; cases e)
  copiesEmbed := natCopies
  copies_retract := injection_retract _
    (fun h => Prod.ext (TreeCalculus.Gat.ginPair_inj h).1
      (TreeCalculus.Gat.ginPair_inj h).2)

/-- Distribute the common copy index through a sum tag. -/
def collect {X : Type u} {Y : Type v} : (Nat × X) ⊕ (Nat × Y) → Nat × (X ⊕ Y)
  | .inl (n, x) => (n, .inl x)
  | .inr (n, y) => (n, .inr y)

/-- Separate a sum tag from its copy index. -/
def distribute {X : Type u} {Y : Type v} : Nat × (X ⊕ Y) → (Nat × X) ⊕ (Nat × Y)
  | (n, .inl x) => .inl (n, x)
  | (n, .inr y) => .inr (n, y)

/-- The canonical sum-distribution isomorphism of the copy functor. -/
def tensorator (A : Type u) (B : Type v) :
    Map (bangObj A ⊕ bangObj B) (bangObj (A ⊕ B)) :=
  ofBijection collect distribute
    (by intro x; rcases x with (⟨n, a⟩ | ⟨n, b⟩) <;> rfl)
    (by intro x; rcases x with ⟨n, a | b⟩ <;> rfl)

/-- Both inverse equations for the countable-copy tensorator. -/
theorem tensorator_inverse (A : Type u) (B : Type v) :
    comp (tensorator A B) (dagger (tensorator A B)) = id (bangObj A ⊕ bangObj B) ∧
    comp (dagger (tensorator A B)) (tensorator A B) = id (bangObj (A ⊕ B)) :=
  ⟨Monoidal.graph_retract (fun _ _ => Iff.rfl),
    Monoidal.graph_inverse (fun _ _ => Iff.rfl) distribute
      (by intro x; rcases x with ⟨n, a | b⟩ <;> rfl)⟩

/-- Countable-copy action on a feedback map, with explicit sum transports. -/
def feedback (f : Map (A ⊕ U) (B ⊕ U)) :
    Map (bangObj A ⊕ bangObj U) (bangObj B ⊕ bangObj U) :=
  comp (comp (tensorator A U) (bang f)) (dagger (tensorator B U))

/-- Transporting feedback simply preserves the index and follows the old graph. -/
theorem feedback_rel (f : Map (A ⊕ U) (B ⊕ U)) (x y) :
    (feedback f).rel x y ↔
      (collect x).1 = (collect y).1 ∧ f.rel (collect x).2 (collect y).2 := by
  constructor
  · rintro ⟨q, ⟨p, hp, h⟩, hq⟩
    have ep : collect x = p := hp
    have eq : collect y = q := hq
    subst p
    subst q
    exact h
  · intro h
    exact ⟨collect y, ⟨collect x, rfl, h⟩, rfl⟩

/-- Add a fixed copy index to either kind of endpoint. -/
def indexed (n : Nat) {X : Type u} {Y : Type v} : X ⊕ Y → (Nat × X) ⊕ (Nat × Y)
  | .inl x => .inl (n, x)
  | .inr y => .inr (n, y)

/-- Lift a successful path to any fixed numbered copy. -/
theorem path_copy {f : Map (A ⊕ U) (B ⊕ U)} {x y us}
    (h : Path f x y us) (n : Nat) :
    Path (feedback f) (indexed n x) (indexed n y) (us.map (fun u => (n, u))) := by
  induction h with
  | @direct x h =>
    cases x <;> cases y <;> exact .direct ((feedback_rel _ _ _).mpr ⟨rfl, h⟩)
  | @step x u us h _ ih =>
    cases x <;> exact .step ((feedback_rel _ _ _).mpr ⟨rfl, h⟩) ih

/-- A path stays in one copy, and erasing copy indices gives an original path. -/
theorem path_uncopy {f : Map (A ⊕ U) (B ⊕ U)} {x y us}
    (h : Path (feedback f) x y us) :
    (collect x).1 = (collect y).1 ∧
      Path f (collect x).2 (collect y).2 (us.map Prod.snd) := by
  induction h with
  | direct h =>
    obtain ⟨hn, hf⟩ := (feedback_rel _ _ _).mp h
    exact ⟨hn, .direct hf⟩
  | step h _ ih =>
    obtain ⟨hn, hf⟩ := (feedback_rel _ _ _).mp h
    exact ⟨hn.trans ih.1, .step hf ih.2⟩

/-- The countable-copy endofunctor preserves the execution trace after its
canonical tensor transport, for arbitrary partial injections and feedback types. -/
theorem bang_trace (f : Map (A ⊕ U) (B ⊕ U)) :
    bang (trace f) = trace (feedback f) := by
  apply ext
  intro x y
  rcases x with ⟨n, a⟩
  rcases y with ⟨m, b⟩
  constructor
  · rintro ⟨hn, us, h⟩
    have e : n = m := hn
    subst m
    exact ⟨_, path_copy h n⟩
  · rintro ⟨us, h⟩
    obtain ⟨hn, hp⟩ := path_uncopy h
    exact ⟨hn, us.map Prod.snd, hp⟩

end TreeCalculus.Pinj.Lca
