/-
# Least tree-reflexive objects need not be the lazy trees

`TreeCalculus.Unfold` shows that in a least continuous tree-reflexive object
the unfolding into the lazy trees preserves application and is surjective, and
that the lazy trees are a retract of every least object. It leaves open whether
the unfolding is always injective, that is, whether every least object is
isomorphic to `Lazy.treeReflexive`. It is not, and this module says exactly
when it is.

The condition. Call `R` *approximated by its truncations* for the order `O`
(`TreeReflexive.TruncSup`) when every element is the supremum of its finite
truncations `Kleene.emb R.c (Coalg.trunc R.d n x)`. This concerns `c`, `d` and
the order only. For a least object it is equivalent to the unfolding being
injective, and to `R` being isomorphic to the lazy trees by a bijective
morphism in either direction, witnessed by the unfolding and by
`TreeReflexive.embL`; the unfolding is an order isomorphism onto inclusion.
It forces `c` to be a bijection.

The counterexample. The labelled lazy trees of `TreeCalculus.Dishonest` (a lazy
tree with a Boolean label at every path) form an ω-cpo under inclusion of trees
and pointwise `false ≤ true` on labels (`Lazy.labCpo`). The labelled structure
maps are continuous for it; `c` is below the identity, which gives continuity
of `c` for free (`TreeReflexive.c_cont_of_cd_le`). The least application for
these maps (`TreeReflexive.Cont.leastReflexive`) gives a least object
`Lazy.junkReflexive`. Its root label is forgotten by `d` and set to `false` by
`c`, so the empty tree labelled `true` at its root is an element of shape `⊥`
other than `c ⊥`. The unfolding identifies the two, so the object is not
isomorphic to the lazy trees, not even as a tree algebra; its closed theory is
nonetheless lazy-tree equality, by `Tm.least_closed_iff`. (The non-least
application of `TreeReflexive.labelled` is used only to have a tree-reflexive
structure with these maps to start the Kleene construction from; the least one
replaces it.)

* `TreeReflexive.Iso`, `TreeReflexive.Hom.symm`   isomorphisms: bijective morphisms; their
                                         inverses are morphisms
* `TreeReflexive.TruncSup`, `TreeReflexive.embL_unfold`
                                         every element is the supremum of its finite truncations
* **`TreeReflexive.IsLeast.unfold_injective_iff`**   in a least object, unfolding is injective
                                         exactly under that condition
* **`TreeReflexive.IsLeast.iso_iff`**, **`TreeReflexive.IsLeast.iso_iff'`**
                                         a least object is isomorphic to the lazy trees (in either
                                         direction) exactly under that condition
* `TreeReflexive.IsLeast.unfold_le_iff`, `TreeReflexive.IsLeast.c_surjective_of_truncSup`
                                         the unfolding is then an order isomorphism, and `c` a bijection
* `Lazy.treeReflexive_truncSup`          the lazy trees satisfy the condition
* `TreeReflexive.c_cont_of_cd_le`, `TreeReflexive.not_factorable_of_dC_bot`
* `Lazy.LabLe`, `Lazy.labCpo`, **`Lazy.labR_cont`**   the ω-cpo of labelled lazy trees; the
                                         labelled structure maps are continuous
* **`Lazy.junkReflexive`**, **`Lazy.junkReflexive_isLeast`**   a least object with junk
* `Lazy.junkBot`, `Lazy.junkLeaf`, `Lazy.junkBot_ne_bot`, `Lazy.junkReflexive_c_not_surjective`,
  `Lazy.junkReflexive_not_honest`        two elements of shape `⊥`; `c` is not surjective; the
                                         object is not honest
* **`Lazy.junk_unfold_not_injective`**, `Lazy.junk_stem_ne`, `Lazy.junk_not_truncSup`
                                         unfolding is not injective; the junk is stored by
                                         application, and the condition fails
* **`Lazy.junk_not_iso`**, **`Lazy.junk_no_injective_treeHom`**
                                         not isomorphic to the lazy trees, in either direction; no
                                         injective homomorphism of tree algebras into them at all
* **`Lazy.junk_closed_iff`**             its closed theory is still lazy-tree equality
* **`Lazy.exists_least_not_iso`**        the answer: not every least object is the lazy trees

Not proved here: whether `c` being a bijection suffices for a least object to
be isomorphic to the lazy trees. I expect not: the pairs of a lazy tree and a
set of its infinite branches, ordered componentwise by inclusion, should give
continuous structure maps with `c` a bijection and an unfolding that forgets
the set, but building the least application needs Kleene's construction for
structure maps that do not yet carry a tree-reflexive structure, and
`TreeReflexive.Cont.leastReflexive` starts from one; I have not generalized
it. Also not proved: an intrinsic description of the least objects other than
the lazy trees, or of the quotient they map onto; and anything about
tree-reflexive objects that are not least.
-/
import TreeCalculus.Unfold
import TreeCalculus.Dishonest

namespace TreeCalculus

universe u v

open Coalg PT

/-! ## Isomorphisms, and when a least object is one with the lazy trees -/

namespace TreeReflexive

variable {U : Type u} {V : Type v}

/-- An isomorphism of tree-reflexive objects: a bijective morphism, that is, a
bijection preserving `c`, `d` and application (its inverse is then a morphism
too, `TreeReflexive.Hom.symm`). -/
def Iso (R : TreeReflexive U) (R' : TreeReflexive V) : Prop :=
  ∃ h : U → V, R.Hom R' h ∧ Function.Injective h ∧ Function.Surjective h

/-- The inverse of a bijective morphism is a morphism. -/
theorem Hom.symm {R : TreeReflexive U} {R' : TreeReflexive V} {h : U → V} {g : V → U}
    (hh : R.Hom R' h) (hgh : ∀ x, g (h x) = x) (hhg : ∀ y, h (g y) = y) : R'.Hom R g := by
  have hinj : ∀ {x y : U}, h x = h y → x = y := fun {x y} e => by rw [← hgh x, e, hgh]
  have mapId : ∀ s : Shape V, Shape.map h (Shape.map g s) = s := by
    intro s; cases s <;> simp only [Shape.map, hhg]
  have mapId' : ∀ s : Shape U, Shape.map g (Shape.map h s) = s := by
    intro s; cases s <;> simp only [Shape.map, hgh]
  refine ⟨fun s => hinj ?_, fun y => ?_, fun a z => hinj ?_⟩
  · rw [hhg, hh.map_c, mapId]
  · rw [← hhg y, hh.map_d, mapId', hgh]
  · rw [hhg, hh.map_app, hhg, hhg]

/-- **Every element is the supremum of its finite truncations**, read in `U`
through `c`. An algebraicity condition on `c`, `d` and the order only. -/
def TruncSup (R : TreeReflexive U) (O : OmegaCPO U) : Prop :=
  ∀ x, O.sup (fun n => Kleene.emb R.c (trunc R.d n x)) = x

/-- `embL` after unfolding is the supremum of the finite truncations. No
hypothesis is needed. -/
theorem embL_unfold (R : TreeReflexive U) (O : OmegaCPO U) (x : U) :
    R.embL O (unfold R.d x) = O.sup fun n => Kleene.emb R.c (trunc R.d n x) := by
  unfold embL
  simp only [trunc_unfold]

namespace IsLeast
variable {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.IsLeast O)
include hR

/-- **In a least object, unfolding is injective exactly when every element is
the supremum of its finite truncations.** -/
theorem unfold_injective_iff : Function.Injective (unfold R.d) ↔ R.TruncSup O := by
  constructor
  · intro hinj x
    rw [← embL_unfold]
    exact hinj (congrFun hR.unfold_embL (unfold R.d x))
  · intro h x y e
    rw [← h x, ← h y, ← embL_unfold, ← embL_unfold, e]

/-- **A least object is isomorphic to the lazy trees exactly when every element
is the supremum of its finite truncations**; the isomorphism is then the
unfolding. -/
theorem iso_iff : R.Iso Lazy.treeReflexive ↔ R.TruncSup O := by
  constructor
  · rintro ⟨h, hh, hi, _⟩
    rw [← hR.unfold_injective_iff, ← unfold_unique hh.map_d]
    exact hi
  · intro h
    exact ⟨unfold R.d, (hR.final).1, (hR.unfold_injective_iff).mpr h, hR.unfold_surjective⟩

/-- The same with the lazy trees as source; the isomorphism is then `embL`. -/
theorem iso_iff' : Lazy.treeReflexive.Iso R ↔ R.TruncSup O := by
  constructor
  · rintro ⟨h, hh, hi, hs⟩
    rw [← hR.iso_iff]
    let g : U → Lazy := fun x => Classical.choose (hs x)
    have hhg : ∀ x, h (g x) = x := fun x => Classical.choose_spec (hs x)
    have hgh : ∀ I, g (h I) = I := fun I => hi (hhg (h I))
    refine ⟨g, hh.symm hgh hhg, fun x y e => ?_, fun I => ⟨h I, hgh I⟩⟩
    rw [← hhg x, ← hhg y, e]
  · intro h
    refine ⟨R.embL O, (hR.initial).1, fun I J e => ?_, fun x => ⟨unfold R.d x, ?_⟩⟩
    · have := congrArg (unfold R.d) e
      rwa [show unfold R.d (R.embL O I) = I from congrFun hR.unfold_embL I,
        show unfold R.d (R.embL O J) = J from congrFun hR.unfold_embL J] at this
    · rw [embL_unfold, h x]

/-- Under the condition the unfolding is moreover an order isomorphism. -/
theorem unfold_le_iff (h : R.TruncSup O) (x y : U) :
    Lazy.Incl (unfold R.d x) (unfold R.d y) ↔ O.le x y := by
  constructor
  · intro e
    have := hR.toCont.embL_mono e
    rwa [embL_unfold, embL_unfold, h x, h y] at this
  · exact hR.toCont.unfold_mono

/-- Under the condition `c` is surjective, so a bijection: the condition fails in
every least object with an element outside the image of `c`. -/
theorem c_surjective_of_truncSup (h : R.TruncSup O) : Function.Surjective R.c := by
  intro x
  refine ⟨Shape.map (R.embL O) (Lazy.d (unfold R.d x)), ?_⟩
  rw [← hR.toCont.embL_eq, embL_unfold, h x]

end IsLeast

/-- A structure map below the identity (`c (d x) ≤ x`) makes `c` continuous,
given monotonicity of `c` and `d`. -/
theorem c_cont_of_cd_le (R : TreeReflexive U) (O : OmegaCPO U)
    (c_mono : ∀ {s s' : Shape U}, Shape.Le O.le s s' → O.le (R.c s) (R.c s'))
    (d_mono : ∀ {x y : U}, O.le x y → Shape.Le O.le (R.d x) (R.d y))
    (hcd : ∀ x, O.le (R.c (R.d x)) x) (s : Nat → Shape U) (S : Shape U)
    (hs : ∀ k, Shape.Le O.le (s k) (s (k + 1))) (_ : ∀ k, Shape.Le O.le (s k) S)
    (hlub : ∀ S', (∀ k, Shape.Le O.le (s k) S') → Shape.Le O.le S S') :
    O.le (R.c S) (O.sup fun k => R.c (s k)) := by
  have hc : O.Chain (fun k => R.c (s k)) := fun k => c_mono (hs k)
  have hS : Shape.Le O.le S (R.d (O.sup fun k => R.c (s k))) := by
    apply hlub
    intro k
    have := d_mono (O.le_sup hc k)
    rwa [R.dc] at this
  exact O.le_trans (c_mono hS) (hcd _)

/-- An element of shape `⊥` is not a leaf, a stem or a fork. -/
theorem not_factorable_of_dC_bot (R : TreeReflexive U) {x : R.Carrier} (hx : R.dC x = .bot) :
    ¬ TreeAlgebra.Factorable x := by
  rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
  · rw [h, node_eq, dcC] at hx; cases hx
  · rw [h, stem_eq, dcC] at hx; cases hx
  · rw [h, fork_eq, dcC] at hx; cases hx

end TreeReflexive

/-! ## A least object with junk -/

namespace Lazy

/-- Labelled lazy trees: a lazy tree with a Boolean label at every path
(`TreeReflexive.LabU`). -/
abbrev LabL : Type := TreeReflexive.LabU Lazy

/-- The order: inclusion of the trees, and labels `false ≤ true` pointwise. -/
def LabLe (x y : LabL) : Prop := Incl x.1 y.1 ∧ ∀ p, x.2 p = true → y.2 p = true

/-- Suprema: the union of the trees, and a label is `true` when it is `true`
somewhere in the sequence. -/
noncomputable def labSup (x : Nat → LabL) : LabL :=
  (supL fun k => (x k).1, fun p => by classical exact decide (∃ k, (x k).2 p = true))

theorem labSup_snd (x : Nat → LabL) (p : List Bool) :
    (labSup x).2 p = true ↔ ∃ k, (x k).2 p = true := by
  unfold labSup
  simp only [decide_eq_true_eq]

/-- **Labelled lazy trees form an ω-cpo.** -/
noncomputable def labCpo : OmegaCPO LabL where
  le := LabLe
  le_refl _ := ⟨fun _ h => h, fun _ h => h⟩
  le_trans h1 h2 := ⟨fun e h => h2.1 e (h1.1 e h), fun p h => h2.2 p (h1.2 p h)⟩
  le_antisymm := by
    intro x y h1 h2
    apply Prod.ext
    · exact cpo.le_antisymm h1.1 h2.1
    · funext p
      cases e1 : x.2 p <;> cases e2 : y.2 p
      · rfl
      · exact absurd (h2.2 p e2) (by rw [e1]; nofun)
      · exact absurd (h1.2 p e1) (by rw [e2]; nofun)
      · rfl
  sup := labSup
  le_sup := by
    intro x hx k
    refine ⟨cpo.le_sup (x := fun k => (x k).1) (fun k => (hx k).1) k, fun p h => ?_⟩
    exact (labSup_snd x p).mpr ⟨k, h⟩
  sup_le := by
    intro x y hx h
    refine ⟨cpo.sup_le (x := fun k => (x k).1) (fun k => (hx k).1) (fun k => (h k).1),
      fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := (labSup_snd x p).mp hp
    exact (h k).2 p hk

/-- The labelled object of `TreeCalculus.Dishonest` over the lazy trees; only
its structure maps are used here. -/
noncomputable abbrev labR : TreeReflexive LabL := treeReflexive.labelled

/-- The shape of a labelled element, by the shape of its tree. -/
def labShape (ℓ : List Bool → Bool) : Shape Lazy → Shape LabL
  | .bot => .bot
  | .leaf => .leaf
  | .stem u => .stem (u, fun q => ℓ (false :: q))
  | .fork u v => .fork (u, fun q => ℓ (false :: q)) (v, fun q => ℓ (true :: q))

theorem labR_d (x : LabL) : labR.d x = labShape x.2 (d x.1) := by
  show treeReflexive.labD x = _
  unfold TreeReflexive.labD
  show _ = labShape x.2 (treeReflexive.d x.1)
  generalize treeReflexive.d x.1 = s
  cases s <;> rfl

theorem labR_c (s : Shape LabL) : labR.c s = treeReflexive.labC s := rfl

theorem labC_snd_nil (s : Shape LabL) : (treeReflexive.labC s).2 [] = false := by
  cases s <;> rfl

/-! ### Continuity of the labelled structure maps -/

theorem labR_bot_le (x : LabL) : LabLe (labR.c .bot) x :=
  ⟨treeReflexive_cont.bot_le x.1, fun _ h => by cases h⟩

theorem labR_c_mono {s s' : Shape LabL} (h : Shape.Le LabLe s s') :
    LabLe (labR.c s) (labR.c s') := by
  cases h with
  | bot => exact labR_bot_le _
  | leaf => exact ⟨fun _ h => h, fun _ h => h⟩
  | @stem a a' h =>
    refine ⟨(c_incl_iff (.stem a.1) (.stem a'.1)).mpr (.stem h.1), fun p hp => ?_⟩
    rcases p with _ | ⟨_ | _, q⟩
    · cases hp
    · exact h.2 q hp
    · cases hp
  | @fork a b a' b' ha hb =>
    refine ⟨(c_incl_iff (.fork a.1 b.1) (.fork a'.1 b'.1)).mpr (.fork ha.1 hb.1),
      fun p hp => ?_⟩
    rcases p with _ | ⟨_ | _, q⟩
    · cases hp
    · exact ha.2 q hp
    · exact hb.2 q hp

theorem labR_d_mono {x y : LabL} (h : LabLe x y) : Shape.Le LabLe (labR.d x) (labR.d y) := by
  rw [labR_d, labR_d]
  have hd : Shape.Le Incl (d x.1) (d y.1) := treeReflexive_cont.d_mono h.1
  generalize d x.1 = sx at hd ⊢
  generalize d y.1 = sy at hd ⊢
  cases hd with
  | bot => exact .bot _
  | leaf => exact .leaf
  | stem hu => exact .stem ⟨hu, fun q hq => h.2 _ hq⟩
  | fork hu hv => exact .fork ⟨hu, fun q hq => h.2 _ hq⟩ ⟨hv, fun q hq => h.2 _ hq⟩

/-- The structure map is below the identity: building an element from its shape
forgets its root label and the labels outside its tree. -/
theorem labR_cd_le (x : LabL) : LabLe (labR.c (labR.d x)) x := by
  rw [labR_d]
  have e := c_d x.1
  rcases hd : d x.1 with _ | _ | u | ⟨u, v⟩ <;> rw [hd] at e
  · exact labR_bot_le x
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [← e]; exact hp
    · cases p <;> cases hp
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [← e]; exact hp
    · rcases p with _ | ⟨_ | _, q⟩
      · cases hp
      · exact hp
      · cases hp
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [← e]; exact hp
    · rcases p with _ | ⟨_ | _, q⟩
      · cases hp
      · exact hp
      · exact hp

theorem labR_d_cont (x : Nat → LabL) (hx : labCpo.Chain x) (S : Shape LabL)
    (hS : ∀ k, Shape.Le LabLe (labR.d (x k)) S) : Shape.Le LabLe (labR.d (labCpo.sup x)) S := by
  have C := treeReflexive_cont
  let f : Nat → Lazy := fun k => (x k).1
  have hf : cpo.Chain f := fun k => (hx k).1
  have e1 : (labCpo.sup x).1 = cpo.sup f := rfl
  have hlab : ∀ {k k' : Nat} (p : List Bool), k ≤ k' → (x k).2 p = true → (x k').2 p = true :=
    fun p h hp => (hx.mono h).2 p hp
  rw [labR_d, e1]
  rcases hd : d (cpo.sup f) with _ | _ | u | ⟨u, v⟩
  · exact .bot _
  · obtain ⟨K, hK⟩ := C.ev_leaf hf hd
    have h0 := hS K
    have e : d (x K).1 = .leaf := hK K (Nat.le_refl K)
    rw [labR_d, e] at h0
    exact h0
  · obtain ⟨⟨K, hK⟩, hu⟩ := C.ev_stem hf hd
    have hS' : ∀ k, K ≤ k → Shape.Le LabLe
        (.stem (Shape.fst (c .bot) (d (f k)), fun q => (x k).2 (false :: q))) S := by
      intro k hk
      have h0 := hS k
      have e : d (x k).1 = _ := hK k hk
      rw [labR_d, e] at h0
      exact h0
    have h0 := hS' K (Nat.le_refl K)
    cases h0 with
    | @stem _ a' _ =>
      refine .stem ⟨?_, fun q hq => ?_⟩
      · show Incl u a'.1
        rw [hu]
        apply cpo.sup_le (C.fst_chain hf)
        intro k
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | stem h1 => exact cpo.le_trans ((C.fst_chain hf).mono (Nat.le_add_right k K)) h1.1
      · obtain ⟨k, hk⟩ := (labSup_snd x _).mp hq
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | stem h1 => exact h1.2 q (hlab _ (Nat.le_add_right k K) hk)
  · obtain ⟨⟨K, hK⟩, hu, hv⟩ := C.ev_fork hf hd
    have hS' : ∀ k, K ≤ k → Shape.Le LabLe
        (.fork (Shape.fst (c .bot) (d (f k)), fun q => (x k).2 (false :: q))
          (Shape.snd (c .bot) (d (f k)), fun q => (x k).2 (true :: q))) S := by
      intro k hk
      have h0 := hS k
      have e : d (x k).1 = _ := hK k hk
      rw [labR_d, e] at h0
      exact h0
    have h0 := hS' K (Nat.le_refl K)
    cases h0 with
    | @fork _ _ a' b' _ _ =>
      refine .fork ⟨?_, fun q hq => ?_⟩ ⟨?_, fun q hq => ?_⟩
      · show Incl u a'.1
        rw [hu]
        apply cpo.sup_le (C.fst_chain hf)
        intro k
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | fork h1 _ => exact cpo.le_trans ((C.fst_chain hf).mono (Nat.le_add_right k K)) h1.1
      · obtain ⟨k, hk⟩ := (labSup_snd x _).mp hq
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | fork h1 _ => exact h1.2 q (hlab _ (Nat.le_add_right k K) hk)
      · show Incl v b'.1
        rw [hv]
        apply cpo.sup_le (C.snd_chain hf)
        intro k
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | fork _ h1 => exact cpo.le_trans ((C.snd_chain hf).mono (Nat.le_add_right k K)) h1.1
      · obtain ⟨k, hk⟩ := (labSup_snd x _).mp hq
        have h1 := hS' (k + K) (Nat.le_add_left K k)
        cases h1 with
        | fork _ h1 => exact h1.2 q (hlab _ (Nat.le_add_right k K) hk)

/-- **The labelled structure maps are continuous.** -/
theorem labR_cont : labR.Cont labCpo where
  bot_le := labR_bot_le
  c_mono := labR_c_mono
  d_mono := labR_d_mono
  c_cont := labR.c_cont_of_cd_le labCpo labR_c_mono labR_d_mono labR_cd_le
  d_cont := labR_d_cont

/-! ### The least structure, and its junk -/

/-- **A least tree-reflexive object with junk**: the labelled lazy trees with
the labelled structure maps, and application the least fixed point of the
evaluator (`TreeReflexive.Cont.leastReflexive`). -/
noncomputable def junkReflexive : TreeReflexive LabL := labR_cont.leastReflexive

theorem junkReflexive_c (s : Shape LabL) : junkReflexive.c s = treeReflexive.labC s := rfl

theorem junkReflexive_d (x : LabL) : junkReflexive.d x = labShape x.2 (d x.1) := labR_d x

/-- **It is least.** -/
theorem junkReflexive_isLeast : junkReflexive.IsLeast labCpo :=
  labR_cont.leastReflexive_isLeast

/-- A junk element: the empty tree, labelled `true` at its root. -/
def junkBot : LabL := (bot, fun p => p.isEmpty)

/-- A second junk element, of shape leaf: the leaf, labelled `true` at its root. -/
def junkLeaf : LabL := (leaf, fun p => p.isEmpty)

theorem junkBot_d : junkReflexive.d junkBot = .bot := by
  rw [junkReflexive_d]
  show labShape _ (d (c .bot)) = .bot
  rw [d_c]; rfl

theorem junkLeaf_d : junkReflexive.d junkLeaf = .leaf := by
  rw [junkReflexive_d]
  show labShape _ (d (c .leaf)) = .leaf
  rw [d_c]; rfl

/-- Neither is built from its shape: their root label is `true`, that of every
built element `false`. -/
theorem junk_not_c (s : Shape LabL) : junkBot ≠ junkReflexive.c s ∧ junkLeaf ≠ junkReflexive.c s := by
  constructor <;> intro h <;> have e := congrArg (fun x : LabL => x.2 []) h <;>
    simp only [junkReflexive_c, labC_snd_nil] at e <;> cases e

/-- **The structure map is not surjective.** -/
theorem junkReflexive_c_not_surjective : ¬ Function.Surjective junkReflexive.c := fun h => by
  obtain ⟨s, hs⟩ := h junkBot
  exact (junk_not_c s).1 hs.symm

/-- **Two distinct elements of shape `⊥`.** -/
theorem junkBot_ne_bot : junkBot ≠ junkReflexive.c .bot ∧ junkReflexive.d junkBot = .bot :=
  ⟨(junk_not_c .bot).1, junkBot_d⟩

/-- The object is not honest (`TreeReflexive.Honest`): `junkLeaf` has a shape
but is not built from it. -/
theorem junkReflexive_not_honest : ¬ junkReflexive.Honest := fun h => by
  have e := h junkLeaf (by rw [junkLeaf_d]; nofun)
  rw [junkLeaf_d] at e
  exact (junk_not_c .leaf).2 e.symm

/-- **Unfolding is not injective**: `junkBot` and `c ⊥` both unfold to `⊥`. -/
theorem junk_unfold_eq :
    unfold junkReflexive.d junkBot = unfold junkReflexive.d (junkReflexive.c .bot) := by
  rw [unfold_eq junkBot, unfold_eq (junkReflexive.c .bot), junkBot_d, junkReflexive.dc]

theorem junk_unfold_not_injective : ¬ Function.Injective (unfold junkReflexive.d) :=
  fun h => (junk_not_c .bot).1 (h junk_unfold_eq)

/-- Junk is not invisible to application: stored as an argument it gives an
element different from the one `c ⊥` gives, with the same unfolding. -/
theorem junk_stem_ne :
    junkReflexive.app (junkReflexive.c .leaf) junkBot ≠
        junkReflexive.app (junkReflexive.c .leaf) (junkReflexive.c .bot) ∧
      unfold junkReflexive.d (junkReflexive.app (junkReflexive.c .leaf) junkBot) =
        unfold junkReflexive.d (junkReflexive.app (junkReflexive.c .leaf) (junkReflexive.c .bot)) := by
  rw [junkReflexive.app_leaf, junkReflexive.app_leaf]
  refine ⟨fun h => (junk_not_c .bot).1 ?_, ?_⟩
  · have := junkReflexive.dc (.stem junkBot)
    rw [h, junkReflexive.dc] at this
    exact (Shape.stem.inj this).symm
  · rw [TreeReflexive.unfold_c, TreeReflexive.unfold_c]
    show Lazy.c (.stem _) = Lazy.c (.stem _)
    rw [junk_unfold_eq]

/-- **Not every element is the supremum of its finite truncations.** -/
theorem junk_not_truncSup : ¬ junkReflexive.TruncSup labCpo := fun h =>
  junk_unfold_not_injective ((junkReflexive_isLeast.unfold_injective_iff).mpr h)

/-- **The least object `junkReflexive` is not isomorphic to the lazy trees**, in
either direction. -/
theorem junk_not_iso :
    ¬ junkReflexive.Iso treeReflexive ∧ ¬ treeReflexive.Iso junkReflexive :=
  ⟨fun h => junk_not_truncSup ((junkReflexive_isLeast.iso_iff).mp h),
    fun h => junk_not_truncSup ((junkReflexive_isLeast.iso_iff').mp h)⟩

/-- **Not even as tree algebras**: no homomorphism of tree algebras from
`junkReflexive` into the lazy trees is injective. Both `c ⊥` and `junkBot` are
outside the three shapes, an injective homomorphism keeps them there, and in
the lazy trees only `⊥` is. -/
theorem junk_no_injective_treeHom (h : TreeHom junkReflexive.Carrier treeReflexive.Carrier) :
    ¬ Function.Injective h.fn := by
  intro hinj
  have hbot : ∀ x : junkReflexive.Carrier, junkReflexive.dC x = .bot →
      h.fn x = treeReflexive.cC .bot := fun x hx =>
    treeReflexive.eq_bot_of_surjective c_surjective
      (fun hf => junkReflexive.not_factorable_of_dC_bot hx
        (TreeAlgebra.factorable_of_injective h hinj hf))
  apply (junk_not_c .bot).1
  apply hinj
  rw [hbot junkBot junkBot_d]
  exact (hbot (junkReflexive.cC .bot) (junkReflexive.dcC .bot)).symm

/-- **Its closed theory is nevertheless lazy-tree equality** (by
`Tm.least_closed_iff`). -/
theorem junk_closed_iff (t s : Tm Empty) :
    Tm.Holds junkReflexive.Carrier t s ↔ Tm.BTeq t s :=
  Tm.least_closed_iff junkReflexive_isLeast t s

/-- **Not every least tree-reflexive object is isomorphic to the lazy trees.**
There is one, least for an ω-cpo on its carrier, whose unfolding is not
injective, which is isomorphic to the lazy trees in neither direction, and
whose closed theory is nevertheless lazy-tree equality. -/
theorem exists_least_not_iso : ∃ (U : Type) (R : TreeReflexive U) (O : OmegaCPO U),
    R.IsLeast O ∧ ¬ Function.Injective (unfold R.d) ∧ ¬ R.Iso treeReflexive ∧
      ¬ treeReflexive.Iso R ∧ ∀ t s : Tm Empty, Tm.Holds R.Carrier t s ↔ Tm.BTeq t s :=
  ⟨LabL, junkReflexive, labCpo, junkReflexive_isLeast, junk_unfold_not_injective,
    junk_not_iso.1, junk_not_iso.2, junk_closed_iff⟩

end Lazy

/-- The lazy trees satisfy the condition. -/
theorem Lazy.treeReflexive_truncSup : Lazy.treeReflexive.TruncSup Lazy.cpo := fun I =>
  (Lazy.eq_sup_trunc I).symm

end TreeCalculus
