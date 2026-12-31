/-
# Lax tree-reflexive objects: strictness is the only obstruction to completeness

A tree-reflexive object (`TreeReflexive`, in `TreeCalculus.Meaning`) asks that
application satisfy every clause of the evaluator, including three strictness
clauses: an element of shape `⊥` applies to `c ⊥`, a fork whose head has shape
`⊥` applies to `c ⊥`, and a triage meeting an argument of shape `⊥` gives
`c ⊥`. `TreeCalculus.Theories` shows that these clauses force `Ω a = Ω b`,
which is not convertible, so convertibility is not the theory of any
tree-reflexive object (`Tm.tr_incomplete`).

This module drops the three strictness clauses and keeps the others: the
application equation is required only where every shape it inspects is a leaf,
a stem or a fork. Such a lax object is still a tree algebra, and the
divergent element `fix swap` still has shape `⊥` in it; only its absorption is
lost. With strictness gone the obstruction disappears completely. Every
nontrivial tree algebra carries an honest lax structure with its own leaf and
application: the shape of an element is its leaf, stem or fork decomposition
when it has one and `⊥` otherwise, and `c ⊥` is any element outside the three
shapes. Applied to the term model of a theory, this shows that the theories of
lax tree-reflexive objects are exactly the consistent invariant theories, on
any type of variables, and in particular that lax tree-reflexive objects are
complete for convertibility.

The strict objects are exactly the lax objects satisfying the three clauses,
and on the canonical lax structure the clauses hold exactly when the chosen
`c ⊥` is a bottom in the sense of `TreeAlgebra.IsBottom`. Every honest lax
structure on an algebra with its own leaf and application is the canonical one
for its own `c ⊥`. So on closed terms the theories of honest tree-reflexive
objects are the consistent theories whose canonical lax structure becomes
strict for some choice of `c ⊥`; for convertibility no choice works.

* `LaxTreeReflexive`, `LaxTreeReflexive.Strict`   the lax structure and the three clauses
* `TreeReflexive.toLax`, `TreeReflexive.toLax_strict`, `LaxTreeReflexive.toStrict`
* **`LaxTreeReflexive.strict_iff`**     strict objects are the lax objects satisfying the clauses
* `LaxTreeReflexive.toTreeAlgebra`      every lax object is a tree algebra (no strictness used)
* `LaxTreeReflexive.d_fix_swap`         `fix swap` still has shape `⊥`
* `LaxTreeReflexive.ofNontrivial`, `LaxTreeReflexive.ofNontrivial_interp`
                                        the canonical honest lax structure on a nontrivial algebra
* **`LaxTreeReflexive.eq_ofNontrivial`**   every honest lax structure with the algebra's own
                                        leaf and application is canonical
* **`LaxTreeReflexive.ofNontrivial_strict_iff`**   the canonical structure is strict iff `c ⊥`
                                        is a bottom
* **`Tm.Theory.lax_complete`**          a consistent invariant theory is the theory of the lax
                                        structure on its own term model
* **`Tm.lax_theory_iff`**               the theories of lax objects are exactly the consistent
                                        invariant ones
* **`Tm.conv_iff_lax`**, **`Tm.conv_sharp`**   lax objects are complete for convertibility;
                                        strict ones are not, and no choice of `c ⊥` makes the
                                        free algebra's lax structure strict
* `Tm.lax_omega_app`                    the lax object of the closed term model separates
                                        `Ω △` and `Ω (△ △)`: strictness cannot be dropped from
                                        `Tm.holds_omega_app`
* `Tm.bt_open_not_lax`                  the invariance hypothesis cannot be dropped
* **`Tm.closed_honest_iff_lax`**, `Tm.honest_of_lax_strict`   honest strict theories through
                                        the canonical lax structure
* `Tm.bt_closed_lax_strict`             for the closed lazy-tree theory a strict choice exists

Not proved here: a characterization of the theories of all (possibly
dishonest) strict tree-reflexive objects. On closed terms I only recover the
honest ones (`Tm.closed_honest_iff`), and whether every strict object has the
closed theory of an honest one remains open, as in `TreeCalculus.Theories`. On
open terms I show only that a bottom in the term model of an invariant theory
gives an honest strict object with that theory (`Tm.honest_of_lax_strict`),
not the converse. Nothing here is about least fixed points: the lax structure
is a structure on an algebra, not a solution of a domain equation.
-/
import TreeCalculus.Theories

namespace TreeCalculus

universe u v w

/-- A lax tree-reflexive object: `Shape U` is a retract of `U`, and
application satisfies the evaluator's equation in every case in which every
shape the evaluator inspects is a leaf, a stem or a fork. The three cases that
return `c ⊥` (`TreeReflexive.app_eq`) are not required. -/
structure LaxTreeReflexive (U : Type u) where
  c : Shape U → U
  d : U → Shape U
  dc : ∀ s, d (c s) = s
  app : U → U → U
  app_leaf : ∀ a z, d a = .leaf → app a z = c (.stem z)
  app_stem : ∀ a u z, d a = .stem u → app a z = c (.fork u z)
  app_K : ∀ a p y z, d a = .fork p y → d p = .leaf → app a z = y
  app_S : ∀ a p y x z, d a = .fork p y → d p = .stem x →
    app a z = app (app x z) (app y z)
  app_triage_leaf : ∀ a p y w x z, d a = .fork p y → d p = .fork w x → d z = .leaf →
    app a z = w
  app_triage_stem : ∀ a p y w x z u, d a = .fork p y → d p = .fork w x → d z = .stem u →
    app a z = app x u
  app_triage_fork : ∀ a p y w x z u v, d a = .fork p y → d p = .fork w x →
    d z = .fork u v → app a z = app (app y u) v

namespace LaxTreeReflexive

/-- The three strictness clauses of `TreeReflexive.app_eq`. -/
structure Strict {U : Type u} (R : LaxTreeReflexive U) : Prop where
  app_bot : ∀ a z, R.d a = .bot → R.app a z = R.c .bot
  fork_bot : ∀ a p y z, R.d a = .fork p y → R.d p = .bot → R.app a z = R.c .bot
  triage_bot : ∀ a p y w x z, R.d a = .fork p y → R.d p = .fork w x → R.d z = .bot →
    R.app a z = R.c .bot

/-- A lax object is honest when every element whose shape is not `⊥` is the
element built from that shape (compare `TreeReflexive.Honest`). -/
def Honest {U : Type u} (R : LaxTreeReflexive U) : Prop :=
  ∀ x : U, R.d x ≠ .bot → R.c (R.d x) = x

end LaxTreeReflexive

/-! ## Strict objects are the lax objects satisfying the strictness clauses -/

namespace TreeReflexive
variable {U : Type u} (T : TreeReflexive U)

/-- Every tree-reflexive object is a lax one, with the same data. -/
def toLax : LaxTreeReflexive U where
  c := T.c
  d := T.d
  dc := T.dc
  app := T.app
  app_leaf a z h := by rw [T.app_eq, h]
  app_stem a u z h := by rw [T.app_eq, h]
  app_K a p y z h hp := by rw [T.app_eq, h]; simp only [hp]
  app_S a p y x z h hp := by rw [T.app_eq, h]; simp only [hp]
  app_triage_leaf a p y w x z h hp hz := by rw [T.app_eq, h]; simp only [hp, hz]
  app_triage_stem a p y w x z u h hp hz := by rw [T.app_eq, h]; simp only [hp, hz]
  app_triage_fork a p y w x z u v h hp hz := by rw [T.app_eq, h]; simp only [hp, hz]

/-- The lax object of a tree-reflexive object is strict. -/
theorem toLax_strict : T.toLax.Strict where
  app_bot a z h := by
    show T.app a z = T.c .bot
    rw [T.app_eq]; simp only [show T.d a = .bot from h]
  fork_bot a p y z h hp := by
    show T.app a z = T.c .bot
    rw [T.app_eq, show T.d a = .fork p y from h]; simp only [show T.d p = .bot from hp]
  triage_bot a p y w x z h hp hz := by
    show T.app a z = T.c .bot
    rw [T.app_eq, show T.d a = .fork p y from h]
    simp only [show T.d p = .fork w x from hp, show T.d z = .bot from hz]

end TreeReflexive

namespace LaxTreeReflexive
variable {U : Type u} (R : LaxTreeReflexive U)

/-- A lax object satisfying the strictness clauses is a tree-reflexive object,
with the same data. -/
def toStrict (h : R.Strict) : TreeReflexive U where
  c := R.c
  d := R.d
  dc := R.dc
  app := R.app
  app_eq := by
    intro a z
    rcases hda : R.d a with _ | _ | u | ⟨p, y⟩
    · exact h.app_bot a z hda
    · exact R.app_leaf a z hda
    · exact R.app_stem a u z hda
    · dsimp only
      rcases hdp : R.d p with _ | _ | x | ⟨w, x⟩
      · exact h.fork_bot a p y z hda hdp
      · exact R.app_K a p y z hda hdp
      · exact R.app_S a p y x z hda hdp
      · dsimp only
        rcases hdz : R.d z with _ | _ | u | ⟨u, v⟩
        · exact h.triage_bot a p y w x z hda hdp hdz
        · exact R.app_triage_leaf a p y w x z hda hdp hdz
        · exact R.app_triage_stem a p y w x z u hda hdp hdz
        · exact R.app_triage_fork a p y w x z u v hda hdp hdz

/-- **The strict objects are exactly the lax objects satisfying the strictness
clauses.** -/
theorem strict_iff :
    R.Strict ↔ ∃ S : TreeReflexive U, S.c = R.c ∧ S.d = R.d ∧ S.app = R.app := by
  constructor
  · intro h
    exact ⟨R.toStrict h, rfl, rfl, rfl⟩
  · rintro ⟨S, hc, hd, ha⟩
    have hS := S.toLax_strict
    refine ⟨?_, ?_, ?_⟩
    · intro a z h
      have := hS.app_bot a z (by show S.d a = _; rw [hd]; exact h)
      exact (congrFun (congrFun ha a) z).symm.trans (this.trans (congrFun hc _))
    · intro a p y z h hp
      have := hS.fork_bot a p y z (by show S.d a = _; rw [hd]; exact h)
        (by show S.d p = _; rw [hd]; exact hp)
      exact (congrFun (congrFun ha a) z).symm.trans (this.trans (congrFun hc _))
    · intro a p y w x z h hp hz
      have := hS.triage_bot a p y w x z (by show S.d a = _; rw [hd]; exact h)
        (by show S.d p = _; rw [hd]; exact hp) (by show S.d z = _; rw [hd]; exact hz)
      exact (congrFun (congrFun ha a) z).symm.trans (this.trans (congrFun hc _))

/-! ## Every lax object is a tree algebra -/

theorem app_c_leaf (z : U) : R.app (R.c .leaf) z = R.c (.stem z) :=
  R.app_leaf _ _ (R.dc _)

theorem app_c_stem (u z : U) : R.app (R.c (.stem u)) z = R.c (.fork u z) :=
  R.app_stem _ _ _ (R.dc _)

theorem app_c_K (y z : U) : R.app (R.c (.fork (R.c .leaf) y)) z = y :=
  R.app_K _ _ _ _ (R.dc _) (R.dc _)

theorem app_c_S (x y z : U) :
    R.app (R.c (.fork (R.c (.stem x)) y)) z = R.app (R.app x z) (R.app y z) :=
  R.app_S _ _ _ _ _ (R.dc _) (R.dc _)

theorem app_c_triage_leaf (w x y : U) :
    R.app (R.c (.fork (R.c (.fork w x)) y)) (R.c .leaf) = w :=
  R.app_triage_leaf _ _ _ _ _ _ (R.dc _) (R.dc _) (R.dc _)

theorem app_c_triage_stem (w x y u : U) :
    R.app (R.c (.fork (R.c (.fork w x)) y)) (R.c (.stem u)) = R.app x u :=
  R.app_triage_stem _ _ _ _ _ _ _ (R.dc _) (R.dc _) (R.dc _)

theorem app_c_triage_fork (w x y u v : U) :
    R.app (R.c (.fork (R.c (.fork w x)) y)) (R.c (.fork u v)) = R.app (R.app y u) v :=
  R.app_triage_fork _ _ _ _ _ _ _ _ (R.dc _) (R.dc _) (R.dc _)

/-- **Every lax tree-reflexive object is a tree algebra.** The proof is that of
`TreeReflexive.toTreeAlgebra`, which never inspects an element of shape `⊥`. -/
@[instance_reducible] def toTreeAlgebra : TreeAlgebra U where
  node := R.c .leaf
  app := R.app
  ruleK := by
    intro y z
    rw [R.app_c_leaf, R.app_c_stem, R.app_c_K]
  ruleS := by
    intro x y z
    rw [R.app_c_leaf x, R.app_c_leaf, R.app_c_stem, R.app_c_S]
  ruleLeaf := by
    intro w x y
    rw [R.app_c_leaf w, R.app_c_stem, R.app_c_leaf, R.app_c_stem, R.app_c_triage_leaf]
  ruleStem := by
    intro w x y u
    rw [R.app_c_leaf w, R.app_c_stem, R.app_c_leaf (R.c (.fork w x)), R.app_c_stem,
      R.app_c_leaf u, R.app_c_triage_stem]
  ruleFork := by
    intro w x y u v
    rw [R.app_c_leaf w, R.app_c_stem, R.app_c_leaf (R.c (.fork w x)), R.app_c_stem,
      R.app_c_leaf u, R.app_c_stem u v, R.app_c_triage_fork]

/-- The carrier of a lax object, as a tree algebra. -/
def Carrier (_R : LaxTreeReflexive U) : Type u := U

instance (R : LaxTreeReflexive U) : TreeAlgebra R.Carrier := R.toTreeAlgebra

open TreeAlgebra

/-- The structure maps, typed at the carrier. -/
def cC (s : Shape R.Carrier) : R.Carrier := R.c s
def dC (x : R.Carrier) : Shape R.Carrier := R.d x

theorem dcC (s : Shape R.Carrier) : R.dC (R.cC s) = s := R.dc s

theorem node_eq : (△ : R.Carrier) = R.cC .leaf := rfl

theorem stem_eq (u : R.Carrier) : (△ ⬝ u : R.Carrier) = R.cC (.stem u) := R.app_c_leaf u

theorem fork_eq (u v : R.Carrier) : (△ ⬝ u ⬝ v : R.Carrier) = R.cC (.fork u v) := by
  rw [stem_eq]; exact R.app_c_stem u v

theorem triage_eq (w x y : R.Carrier) :
    (triage w x y : R.Carrier) = R.cC (.fork (R.cC (.fork w x)) y) := by
  show △ ⬝ (△ ⬝ w ⬝ x) ⬝ y = _
  rw [fork_eq, fork_eq]

theorem cC_injective {s s' : Shape R.Carrier} (h : R.cC s = R.cC s') : s = s' := by
  have e := congrArg R.dC h
  rwa [R.dcC, R.dcC] at e

/-- The divergent element `fix swap` has shape `⊥` in every lax object, as in
every strict one (`TreeReflexive.d_fix_swap`). Only the three non-`⊥` triage
clauses are used. -/
theorem d_fix_swap : R.dC (fix swap) = .bot := by
  have hx : (swap : R.Carrier) ⬝ fix swap = fix swap := fix_eq swap
  generalize (fix swap : R.Carrier) = x at hx ⊢
  have hsw : (swap : R.Carrier) = R.cC (.fork (R.cC (.fork (△ ⬝ △) (K ⬝ △))) (K ⬝ (K ⬝ △))) :=
    triage_eq R _ _ _
  rw [hsw] at hx
  cases hd : R.dC x with
  | bot => rfl
  | leaf =>
    have e : R.app (R.cC (.fork (R.cC (.fork (△ ⬝ △) (K ⬝ △))) (K ⬝ (K ⬝ △)))) x = (△ ⬝ △ : R.Carrier) :=
      R.app_triage_leaf _ _ _ _ _ _ (R.dc _) (R.dc _) hd
    have hx' : (△ ⬝ △ : R.Carrier) = x := e.symm.trans hx
    rw [← hx', stem_eq, R.dcC] at hd
    cases hd
  | stem u =>
    have e : R.app (R.cC (.fork (R.cC (.fork (△ ⬝ △) (K ⬝ △))) (K ⬝ (K ⬝ △)))) x
        = (K ⬝ △ : R.Carrier) ⬝ u :=
      R.app_triage_stem _ _ _ _ _ _ _ (R.dc _) (R.dc _) hd
    have hx' : (△ : R.Carrier) = x := (K_app (△ : R.Carrier) u).symm.trans (e.symm.trans hx)
    rw [← hx', node_eq, R.dcC] at hd
    cases hd
  | fork u v =>
    have e : R.app (R.cC (.fork (R.cC (.fork (△ ⬝ △) (K ⬝ △))) (K ⬝ (K ⬝ △)))) x
        = (K ⬝ (K ⬝ △) : R.Carrier) ⬝ u ⬝ v :=
      R.app_triage_fork _ _ _ _ _ _ _ _ (R.dc _) (R.dc _) hd
    have hx' : (△ : R.Carrier) = x := by
      have h2 : (K ⬝ (K ⬝ △) : R.Carrier) ⬝ u ⬝ v = x := e.symm.trans hx
      rwa [K_app, K_app] at h2
    rw [← hx', node_eq, R.dcC] at hd
    cases hd

/-- The theory of a lax object is consistent. -/
theorem consistent {α : Type w} : ¬ Tm.Holds R.Carrier (Tm.L : Tm α) (Tm.A Tm.L Tm.L) := by
  intro h
  have e : R.cC .leaf = R.cC (.stem (R.cC .leaf)) :=
    (h (fun _ => R.cC .leaf)).trans (R.stem_eq _)
  cases R.cC_injective e

end LaxTreeReflexive

/-- The lax object of a tree-reflexive object has the same theory. -/
theorem TreeReflexive.toLax_holds {U : Type u} (T : TreeReflexive U) {α : Type w}
    (t s : Tm α) : Tm.Holds T.toLax.Carrier t s ↔ Tm.Holds T.Carrier t s :=
  Iff.rfl

/-! ## The canonical lax structure on a nontrivial tree algebra -/

namespace LaxTreeReflexive
open TreeAlgebra TreeReflexive

section
variable {A : Type v} [TreeAlgebra A]

/-- An element outside the three shapes has shape `⊥`. -/
theorem shapeOf_eq_bot_of {x : A} (hx : ¬ Factorable x) : shapeOf x = .bot := by
  rcases shapeOf_spec x x with ⟨h, _⟩ | ⟨h, e⟩
  · exact h
  · exfalso; apply hx
    revert e h
    cases shapeOf x with
    | bot => intro h; exact absurd rfl h
    | leaf => intro _ e; exact .inl e.symm
    | stem u => intro _ e; exact .inr (.inl ⟨u, e.symm⟩)
    | fork u v => intro _ e; exact .inr (.inr ⟨u, v, e.symm⟩)

theorem factorable_shapeC (b : A) {s : Shape A} (hs : s ≠ .bot) : Factorable (shapeC b s) := by
  cases s with
  | bot => exact absurd rfl hs
  | leaf => exact .inl rfl
  | stem u => exact .inr (.inl ⟨u, rfl⟩)
  | fork u v => exact .inr (.inr ⟨u, v, rfl⟩)

/-- Rigidity: with `b` outside the three shapes, `shapeOf` is a left inverse of
`shapeC b`. This is `TreeReflexive.shapeOf_shapeC` with the bottom hypothesis
weakened to non-factorability. -/
theorem shapeOf_shapeC_of {b : A} (hb : ¬ Factorable b) (s : Shape A) :
    shapeOf (shapeC b s) = s := by
  have hA : IsNontrivial A := ⟨b, △, fun h => hb (.inl h)⟩
  have hinj : ∀ s s' : Shape A, s ≠ .bot → shapeC b s = shapeC b s' → s = s' := by
    intro s s' hs h
    cases s with
    | bot => exact absurd rfl hs
    | leaf =>
      cases s' with
      | bot => exact absurd (.inl h.symm) hb
      | leaf => rfl
      | stem u' => exact absurd h (leaf_ne_stem hA u')
      | fork u' v' => exact absurd h (leaf_ne_fork hA u' v')
    | stem u =>
      cases s' with
      | bot => exact absurd (.inr (.inl ⟨u, h.symm⟩)) hb
      | leaf => exact absurd h.symm (leaf_ne_stem hA u)
      | stem u' => rw [stem_inj h]
      | fork u' v' => exact absurd h (stem_ne_fork hA u u' v')
    | fork u v =>
      cases s' with
      | bot => exact absurd (.inr (.inr ⟨u, v, h.symm⟩)) hb
      | leaf => exact absurd h.symm (leaf_ne_fork hA u v)
      | stem u' => exact absurd h.symm (stem_ne_fork hA u' u v)
      | fork u' v' => obtain ⟨e1, e2⟩ := fork_inj h; rw [e1, e2]
  cases hs : shapeOf (shapeC b s) with
  | bot =>
    have := shapeOf_bot hs
    cases s with
    | bot => rfl
    | leaf => exact absurd (.inl rfl) this
    | stem u => exact absurd (.inr (.inl ⟨u, rfl⟩)) this
    | fork u v => exact absurd (.inr (.inr ⟨u, v, rfl⟩)) this
  | leaf =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e
  | stem u =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e
  | fork u v =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e

/-- **The canonical lax structure.** On a tree algebra with an element `b`
outside the three shapes (hence on every nontrivial one, by
`TreeAlgebra.exists_not_factorable`): the shape of an element is its leaf, stem
or fork decomposition, or `⊥` if it has none; `c ⊥ = b`; application is the
algebra's. -/
noncomputable def ofNontrivial (b : A) (hb : ¬ Factorable b) : LaxTreeReflexive A where
  c := shapeC b
  d := shapeOf
  dc := shapeOf_shapeC_of hb
  app := TreeAlgebra.app
  app_leaf a z h := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    rfl
  app_stem a u z h := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    rfl
  app_K a p y z h hp := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    obtain rfl := shapeOf_ne (b := b) hp nofun
    exact ruleK y z
  app_S a p y x z h hp := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    obtain rfl := shapeOf_ne (b := b) hp nofun
    exact ruleS x y z
  app_triage_leaf a p y w x z h hp hz := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    obtain rfl := shapeOf_ne (b := b) hp nofun
    obtain rfl := shapeOf_ne (b := b) hz nofun
    exact ruleLeaf w x y
  app_triage_stem a p y w x z u h hp hz := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    obtain rfl := shapeOf_ne (b := b) hp nofun
    obtain rfl := shapeOf_ne (b := b) hz nofun
    exact ruleStem w x y u
  app_triage_fork a p y w x z u v h hp hz := by
    obtain rfl := shapeOf_ne (b := b) h nofun
    obtain rfl := shapeOf_ne (b := b) hp nofun
    obtain rfl := shapeOf_ne (b := b) hz nofun
    exact ruleFork w x y u v

theorem ofNontrivial_c_leaf (b : A) (hb : ¬ Factorable b) :
    (ofNontrivial b hb).c .leaf = △ := rfl

theorem ofNontrivial_c_bot (b : A) (hb : ¬ Factorable b) :
    (ofNontrivial b hb).c .bot = b := rfl

theorem ofNontrivial_app (b : A) (hb : ¬ Factorable b) (x y : A) :
    (ofNontrivial b hb).app x y = x ⬝ y := rfl

theorem ofNontrivial_honest (b : A) (hb : ¬ Factorable b) : (ofNontrivial b hb).Honest :=
  fun _ h => shapeOf_eq h

/-- The tree-algebra structure of `ofNontrivial b hb` is that of `A`. -/
theorem ofNontrivial_interp {α : Type w} (b : A) (hb : ¬ Factorable b)
    (ρ : α → (ofNontrivial b hb).Carrier) :
    ∀ t : Tm α, Tm.interp ρ t = Tm.interp (A := A) ρ t
  | .L => rfl
  | .V _ => rfl
  | .A f a => by
    have e1 := ofNontrivial_interp b hb ρ f
    have e2 := ofNontrivial_interp b hb ρ a
    show TreeAlgebra.app (A := A) (Tm.interp ρ f) (Tm.interp ρ a) = _
    exact e1 ▸ e2 ▸ rfl

theorem holds_ofNontrivial_iff {α : Type w} (b : A) (hb : ¬ Factorable b) (t s : Tm α) :
    Tm.Holds (ofNontrivial b hb).Carrier t s ↔ Tm.Holds A t s := by
  constructor
  · intro h ρ
    exact (ofNontrivial_interp b hb ρ t).symm.trans ((h ρ).trans (ofNontrivial_interp b hb ρ s))
  · intro h ρ
    exact (ofNontrivial_interp b hb ρ t).trans ((h ρ).trans (ofNontrivial_interp b hb ρ s).symm)

/-- **Every honest lax structure on `A` with `A`'s own leaf and application is
the canonical one**, for `b = c ⊥`. So such structures correspond to the
elements of `A` outside the three shapes. -/
theorem eq_ofNontrivial (R : LaxTreeReflexive A) (hl : R.c .leaf = △)
    (ha : ∀ x y, R.app x y = x ⬝ y) (hR : R.Honest) :
    ∃ hb : ¬ Factorable (R.c .bot),
      R.c = (ofNontrivial (R.c .bot) hb).c ∧ R.d = (ofNontrivial (R.c .bot) hb).d ∧
        R.app = (ofNontrivial (R.c .bot) hb).app := by
  have hc : ∀ s, R.c s = shapeC (R.c .bot) s := by
    intro s
    cases s with
    | bot => rfl
    | leaf => exact hl
    | stem u =>
      show R.c (.stem u) = △ ⬝ u
      rw [← R.app_c_leaf u, ha, hl]
    | fork u v =>
      show R.c (.fork u v) = △ ⬝ u ⬝ v
      rw [← R.app_c_stem u v, ha, ← R.app_c_leaf u, ha, hl]
  have hb : ¬ Factorable (R.c .bot) := by
    intro h
    have h' : Factorable (R.c .bot) := h
    rcases h' with e | ⟨u, e⟩ | ⟨u, v, e⟩
    · have := congrArg R.d (e.trans (hc .leaf).symm)
      rw [R.dc, R.dc] at this; cases this
    · have := congrArg R.d (e.trans (hc (.stem u)).symm)
      rw [R.dc, R.dc] at this; cases this
    · have := congrArg R.d (e.trans (hc (.fork u v)).symm)
      rw [R.dc, R.dc] at this; cases this
  refine ⟨hb, funext hc, ?_, funext fun x => funext fun y => ha x y⟩
  funext x
  show R.d x = shapeOf x
  by_cases hx : Factorable x
  · have key : ∀ s : Shape A, s ≠ .bot → x = shapeC (R.c .bot) s → R.d x = shapeOf x := by
      intro s _ e
      rw [e, ← hc, R.dc, hc, shapeOf_shapeC_of hb]
    rcases hx with e | ⟨u, e⟩ | ⟨u, v, e⟩
    · exact key .leaf nofun e
    · exact key (.stem u) nofun e
    · exact key (.fork u v) nofun e
  · rw [shapeOf_eq_bot_of hx]
    apply Classical.byContradiction
    intro hd
    apply hx
    rw [← hR x hd, hc]
    exact factorable_shapeC _ hd

/-- **The canonical lax structure is strict exactly when `c ⊥` is a bottom.** -/
theorem ofNontrivial_strict_iff (b : A) (hb : ¬ Factorable b) :
    (ofNontrivial b hb).Strict ↔ IsBottom b := by
  constructor
  · intro h
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro x hx z
      exact h.app_bot x z (shapeOf_eq_bot_of hx)
    · intro x hx y z
      exact h.fork_bot (△ ⬝ x ⬝ y) x y z ((ofNontrivial b hb).dc (.fork x y))
        (shapeOf_eq_bot_of hx)
    · intro w x y z hz
      exact h.triage_bot (triage w x y) (△ ⬝ w ⬝ x) y w x z
        ((ofNontrivial b hb).dc (.fork (△ ⬝ w ⬝ x) y)) ((ofNontrivial b hb).dc (.fork w x))
        (shapeOf_eq_bot_of hz)
  · intro hB
    refine ⟨?_, ?_, ?_⟩
    · intro a z h
      exact hB.app a (shapeOf_bot h) z
    · intro a p y z h hp
      obtain rfl := shapeOf_ne (b := b) h nofun
      exact hB.fork p (shapeOf_bot hp) y z
    · intro a p y w x z h hp hz
      obtain rfl := shapeOf_ne (b := b) h nofun
      obtain rfl := shapeOf_ne (b := b) hp nofun
      exact hB.triage w x y z (shapeOf_bot hz)

end

end LaxTreeReflexive

/-! ## Completeness: the theories of lax objects -/

namespace Tm
open TreeAlgebra
variable {α : Type u}

theorem Theory.nontrivial_of_consistent (T : Theory α) (hc : ¬ T.rel L (L ∙ L)) :
    IsNontrivial T.Model :=
  ⟨T.cls L, T.cls (L ∙ L), fun e => hc (T.cls_eq.mp e)⟩

/-- The class of `Ω` lies outside the three shapes in the model of a consistent
theory. -/
theorem Theory.omega_not_factorable (T : Theory α) (hc : ¬ T.rel L (L ∙ L)) :
    ¬ Factorable (fix swap : T.Model) :=
  fixedPoint_swap_not_factorable (T.nontrivial_of_consistent hc) (fix_eq swap)

/-- The lax structure on the model of a consistent theory, with `c ⊥` the class
of `Ω`. -/
noncomputable def Theory.laxModel (T : Theory α) (hc : ¬ T.rel L (L ∙ L)) :
    LaxTreeReflexive T.Model :=
  LaxTreeReflexive.ofNontrivial (fix swap) (T.omega_not_factorable hc)

theorem Theory.laxModel_c_bot (T : Theory α) (hc : ¬ T.rel L (L ∙ L)) :
    (T.laxModel hc).c .bot = T.cls omega := rfl

/-- **Completeness.** A consistent invariant theory is the theory of the lax
structure on its own term model, whose leaf and application are those of the
term model. -/
theorem Theory.lax_complete (T : Theory α) (hT : T.Invariant) (hc : ¬ T.rel L (L ∙ L)) :
    (T.laxModel hc).c .leaf = △ ∧ (∀ a b, (T.laxModel hc).app a b = a ⬝ b) ∧
      ∀ t s, T.rel t s ↔ Holds (T.laxModel hc).Carrier t s :=
  ⟨rfl, fun _ _ => rfl, fun t s =>
    (T.holds_model_iff hT).symm.trans (LaxTreeReflexive.holds_ofNontrivial_iff _ _ t s).symm⟩

/-- **The theories of lax tree-reflexive objects are exactly the consistent
invariant theories**, on any type of variables. -/
theorem lax_theory_iff (T : Theory α) :
    (∃ (U : Type u) (R : LaxTreeReflexive U), ∀ t s, T.rel t s ↔ Holds R.Carrier t s)
      ↔ T.Invariant ∧ ¬ T.rel L (L ∙ L) := by
  constructor
  · rintro ⟨U, R, h⟩
    refine ⟨fun σ t s hts => (h _ _).mpr (thy_invariant R.Carrier σ ((h t s).mp hts)), ?_⟩
    exact fun e => R.consistent ((h L (L ∙ L)).mp e)
  · rintro ⟨hT, hc⟩
    exact ⟨T.Model, T.laxModel hc, (T.lax_complete hT hc).2.2⟩

theorem conv_invariant : (convTheory α).Invariant :=
  fun σ _ _ h => Conv.subst σ h

/-- Convertibility is the theory of a lax tree-reflexive object, on any type of
variables. -/
theorem conv_lax :
    ∃ (U : Type u) (R : LaxTreeReflexive U), ∀ t s : Tm α, Conv t s ↔ Holds R.Carrier t s :=
  (lax_theory_iff (convTheory α)).mpr ⟨conv_invariant, consistent⟩

/-- **Lax tree-reflexive objects are complete for convertibility**; compare
`Tm.tr_incomplete`. -/
theorem conv_iff_lax {t s : Tm α} :
    Conv t s ↔ ∀ (U : Type u) (R : LaxTreeReflexive U), Holds R.Carrier t s := by
  constructor
  · intro h U R ρ
    exact h.interp_eq ρ
  · intro h
    obtain ⟨U, R, hR⟩ := conv_lax (α := α)
    exact (hR t s).mpr (h U R)

/-- The canonical lax structure on the free algebra is strict for no choice of
`c ⊥`: the free algebra has no bottom. -/
theorem termModel_not_bottom (b : TermModel α) : ¬ IsBottom b := by
  intro hb
  exact termModel_not_tr ⟨TreeReflexive.ofBottom b hb, rfl, fun _ _ => rfl⟩

/-- **The sharp statement for convertibility.** It is the theory of a lax
tree-reflexive object, it is the theory of no tree-reflexive object, and the
canonical lax structure on its term model is not strict for any choice of
`c ⊥`. -/
theorem conv_sharp :
    (∃ (U : Type u) (R : LaxTreeReflexive U), ∀ t s : Tm α, Conv t s ↔ Holds R.Carrier t s)
    ∧ (∀ (U : Type v) (R : TreeReflexive U),
        ¬ ∀ t s : Tm α, Conv t s ↔ Holds R.Carrier t s)
    ∧ (∀ (b : TermModel α) (hb : ¬ Factorable b),
        ¬ (LaxTreeReflexive.ofNontrivial b hb).Strict) := by
  refine ⟨conv_lax, ?_, ?_⟩
  · intro U R h
    exact not_conv_omega_app ((h _ _).mpr (holds_omega_app R L (L ∙ L)))
  · intro b hb h
    exact termModel_not_bottom b ((LaxTreeReflexive.ofNontrivial_strict_iff b hb).mp h)

/-- Strictness cannot be dropped from `Tm.holds_omega_app`: the lax object of
the closed term model separates `Ω △` and `Ω (△ △)`, although `Ω` has shape `⊥`
there. -/
theorem lax_omega_app :
    ((convTheory Empty).laxModel consistent).dC (fix swap) = .bot ∧
      ¬ Holds ((convTheory Empty).laxModel consistent).Carrier
        (omega ∙ L : Tm Empty) (omega ∙ (L ∙ L)) :=
  ⟨LaxTreeReflexive.d_fix_swap _, fun h => not_conv_omega_app
    ((((convTheory Empty).lax_complete conv_invariant consistent).2.2 _ _).mpr h)⟩

/-- The invariance hypothesis cannot be dropped: the lazy-tree theory on open
terms is a consistent theory that is not the theory of any lax object. -/
theorem bt_open_not_lax (x : α) :
    ¬ ∃ (U : Type u) (R : LaxTreeReflexive U), ∀ t s, (btTheory α).rel t s ↔ Holds R.Carrier t s :=
  fun h => bt_not_invariant x ((lax_theory_iff _).mp h).1

/-! ## Strict theories through the canonical lax structure -/

/-- A bottom in the term model of an invariant theory gives an honest
tree-reflexive object with that theory, on any type of variables (the closed
case is `Tm.holds_ofBottom_iff`). -/
theorem honest_of_bottom (T : Theory α) (hT : T.Invariant) (b : T.Model) (hb : IsBottom b) :
    ∀ t s, T.rel t s ↔ Holds (TreeReflexive.ofBottom b hb).Carrier t s := by
  intro t s
  rw [← T.holds_model_iff hT]
  constructor
  · intro h ρ
    exact (TreeReflexive.ofBottom_interp b hb ρ t).trans
      ((h ρ).trans (TreeReflexive.ofBottom_interp b hb ρ s).symm)
  · intro h ρ
    exact (TreeReflexive.ofBottom_interp b hb ρ t).symm.trans
      ((h ρ).trans (TreeReflexive.ofBottom_interp b hb ρ s))

/-- If the canonical lax structure on the model of an invariant theory is
strict for some choice of `c ⊥`, the theory is the theory of an honest
tree-reflexive object. -/
theorem honest_of_lax_strict (T : Theory α) (hT : T.Invariant)
    (h : ∃ (b : T.Model) (hb : ¬ Factorable b), (LaxTreeReflexive.ofNontrivial b hb).Strict) :
    ∃ (U : Type u) (R : TreeReflexive U), R.Honest ∧ ∀ t s, T.rel t s ↔ Holds R.Carrier t s := by
  obtain ⟨b, hb, hs⟩ := h
  have hB := (LaxTreeReflexive.ofNontrivial_strict_iff b hb).mp hs
  exact ⟨T.Model, TreeReflexive.ofBottom b hB, TreeReflexive.ofBottom_honest b hB,
    honest_of_bottom T hT b hB⟩

/-- **Closed theories of honest tree-reflexive objects, through the lax
structure.** A theory of closed terms is the theory of an honest
tree-reflexive object exactly when the canonical lax structure on its term
model is strict for some choice of `c ⊥`; by `LaxTreeReflexive.eq_ofNontrivial`
these are all the honest lax structures on the term model with its own leaf
and application. -/
theorem closed_honest_iff_lax (T : Theory Empty) :
    (∃ (U : Type) (R : TreeReflexive U), R.Honest ∧ ∀ t s, T.rel t s ↔ Holds R.Carrier t s)
      ↔ ∃ (b : T.Model) (hb : ¬ Factorable b), (LaxTreeReflexive.ofNontrivial b hb).Strict := by
  refine (closed_honest_iff T).trans ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, hb.not_factorable, (LaxTreeReflexive.ofNontrivial_strict_iff b _).mpr hb⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, (LaxTreeReflexive.ofNontrivial_strict_iff b hb).mp h⟩

/-- For the closed lazy-tree theory a strict choice of `c ⊥` exists. -/
theorem bt_closed_lax_strict :
    ∃ (b : (btTheory Empty).Model) (hb : ¬ Factorable b),
      (LaxTreeReflexive.ofNontrivial b hb).Strict := by
  obtain ⟨b, hb, _⟩ := bt_closed_bottom
  exact ⟨b, hb.not_factorable, (LaxTreeReflexive.ofNontrivial_strict_iff b _).mpr hb⟩

end Tm

end TreeCalculus
