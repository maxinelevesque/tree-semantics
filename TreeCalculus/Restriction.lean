/-
# Restriction categories, Turing objects, and first-order programs

Strict tree-reflexive objects are incomplete because `⊥` absorbs application
(`TreeCalculus.Lax`). In a semantics of partial maps strictness is automatic,
since an undefined argument makes an application undefined, and the natural
equality is Kleene equality. Restriction categories (Cockett and Lack,
*Restriction categories I*) axiomatize categories of partial maps, and Turing
categories (Cockett and Hofstra, *Introduction to Turing categories*; Hofstra
2006) are the categorical setting for partial combinatory algebras. Mathlib has
no restriction categories, so the definitions are given here, in the minimal
form needed, as I remember them from those papers; I have not checked them
against the papers page by page. Composition is written in diagrammatic order.

The module then fixes the class of structures in which the first-order programs
of `Tree.FO` are interpreted: a cartesian restriction category with a tree
object, an object `D` with total constructors `lf`, `st`, `fk` such that, for
every `X`, `D × X` is the coproduct `X + D × X + D × (D × X)` through them
(`TreeCat`). An expression with `k` variables becomes a map `Env k ⇀ D`; `case`
is the coproduct structure, and `call f` composes with a map `φ f : D ⇀ D`. The
functions of a program must solve its recursion equations (`IsSol`). Every
solution is sound for `Tree.Run`; solutions are not unique, but least ones in
the restriction order are. The iteration axiom asks for least solutions.

* `RCat`, `RCat.Total`, `RCat.Le`         restriction categories (R1–R4), total maps, the order
* `RCat.rst_comp_rst`, `RCat.Le.antisymm` the standard consequences used below
* `CartRCat`, `CartRCat.comp_pair`        restriction products and a restriction terminal object
* `IsTuringObject`, `IsTuringCat`         Turing objects and Turing categories
* `TreeCat`                               a tree object, distributive over `× X`
* `TreeCat.Env`, `TreeCat.interp`         **the interpretation of first-order expressions**
* `TreeCat.IsSol`, `TreeCat.IsLeastSol`, `TreeCat.HasLeastSolutions`
                                          recursion equations, least solutions, the iteration axiom
* **`TreeCat.interp_sound`**              every solution is sound for `Tree.Run`, at points
* **`TreeCat.IsLeastSol.unique`**         least solutions are unique
* `TreeCat.loopProg_sol`                  every family solves `f x = f x`: leastness is needed

Not proved here. `HasLeastSolutions` is the iteration axiom in syntactic form,
quantified over programs; I do not derive it from a categorical axiom such as
joins of compatible families with continuity, or Elgot iteration in an extensive
restriction category. The recognition theorem for Turing categories (a single
universal `A × A ⇀ A` suffices) is not proved. No syntactic category is
constructed, so the interpretation is not shown to be a functor out of one, and
nothing here says that anything is initial; `TreeCalculus.RestrictionNonstd`
shows that the tree model is not, and `TreeCalculus.RestrictionInduction`
adds induction axioms for `D` and says exactly when it is, for concrete
models.
-/
import TreeCalculus.Eager

namespace TreeCalculus
namespace Restriction

universe u v

/-! ## Restriction categories -/

/-- A restriction category (Cockett–Lack), with composition written in
diagrammatic order: `comp f g` is "first `f`, then `g`". The restriction `rst f`
of `f : X ⟶ Y` is an endomap of `X`, to be read as the partial identity on the
domain of definition of `f`. -/
class RCat (C : Type u) where
  Hom : C → C → Type v
  ide : (X : C) → Hom X X
  /-- Composition in diagrammatic order. -/
  comp : {X Y Z : C} → Hom X Y → Hom Y Z → Hom X Z
  rst : {X Y : C} → Hom X Y → Hom X X
  id_comp : ∀ {X Y : C} (f : Hom X Y), comp (ide X) f = f
  comp_id : ∀ {X Y : C} (f : Hom X Y), comp f (ide Y) = f
  assoc : ∀ {W X Y Z : C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  /-- (R1) `f̄ ; f = f`. -/
  r1 : ∀ {X Y : C} (f : Hom X Y), comp (rst f) f = f
  /-- (R2) restrictions on a common domain commute. -/
  r2 : ∀ {X Y Z : C} (f : Hom X Y) (g : Hom X Z), comp (rst f) (rst g) = comp (rst g) (rst f)
  /-- (R3) `(f̄ ; g)‾ = f̄ ; ḡ`. -/
  r3 : ∀ {X Y Z : C} (f : Hom X Y) (g : Hom X Z), rst (comp (rst f) g) = comp (rst f) (rst g)
  /-- (R4) `f ; ḡ = (f ; g)‾ ; f`. -/
  r4 : ∀ {X Y Z : C} (f : Hom X Y) (g : Hom Y Z), comp f (rst g) = comp (rst (comp f g)) f

@[inherit_doc] scoped infixr:80 " ≫ " => RCat.comp

namespace RCat

variable {C : Type u} [RCat.{u, v} C] {W X Y Z : C}

/-- A total map: its restriction is the identity. -/
def Total (f : Hom X Y) : Prop := rst f = ide X

/-- The restriction order: `f ≤ g` when `g` restricted to the domain of `f` is `f`. -/
def Le (f g : Hom X Y) : Prop := rst f ≫ g = f

theorem rst_ide : rst (ide X) = ide X := by
  have h := r1 (ide X)
  rwa [comp_id] at h

theorem rst_idem (f : Hom X Y) : rst f ≫ rst f = rst f := by
  have h := r3 f f
  rw [r1] at h
  exact h.symm

theorem rst_rst (f : Hom X Y) : rst (rst f) = rst f := by
  have h := r3 f (ide X)
  rwa [comp_id, rst_ide, comp_id] at h

/-- `(f ; ḡ)‾ = (f ; g)‾`. -/
theorem rst_comp_rst (f : Hom X Y) (g : Hom Y Z) : rst (f ≫ rst g) = rst (f ≫ g) := by
  rw [r4, r3, r2, ← r3, ← assoc, r1]

theorem rst_comp_total {f : Hom X Y} {g : Hom Y Z} (hg : Total g) : rst (f ≫ g) = rst f := by
  rw [← rst_comp_rst, hg, comp_id]

theorem total_ide : Total (ide X) := rst_ide

theorem Total.comp {f : Hom X Y} {g : Hom Y Z} (hf : Total f) (hg : Total g) :
    Total (f ≫ g) := by
  unfold Total
  rw [rst_comp_total hg, hf]

theorem Le.refl (f : Hom X Y) : Le f f := r1 f

theorem le_rst_eq {f g : Hom X Y} (h : Le f g) : rst f = rst f ≫ rst g := by
  have e := r3 f g
  rw [h] at e
  exact e

theorem Le.trans {f g h : Hom X Y} (hfg : Le f g) (hgh : Le g h) : Le f h := by
  unfold Le at *
  calc rst f ≫ h = (rst f ≫ rst g) ≫ h := by rw [← le_rst_eq hfg]
    _ = rst f ≫ g := by rw [assoc, hgh]
    _ = f := hfg

/-- **The restriction order is antisymmetric.** -/
theorem Le.antisymm {f g : Hom X Y} (hfg : Le f g) (hgf : Le g f) : f = g := by
  have e : rst f = rst g := by rw [le_rst_eq hfg, r2, ← le_rst_eq hgf]
  calc f = rst f ≫ g := hfg.symm
    _ = rst g ≫ g := by rw [e]
    _ = g := r1 g

end RCat

open RCat

/-! ## Cartesian restriction categories -/

/-- Restriction products and a restriction terminal object, in the form I
remember from Cockett and Lack (*Restriction categories III*): projections
and maps to `one` are total, every map into `one` is the restriction of its
domain followed by `bang`, and `pair f g` is the unique map whose projections
are `ḡ ; f` and `f̄ ; g`. -/
class CartRCat (C : Type u) [RCat.{u, v} C] where
  one : C
  bang : (X : C) → Hom X one
  bang_total : ∀ X : C, Total (bang X)
  bang_uniq : ∀ {X : C} (f : Hom X one), f = rst f ≫ bang X
  prod : C → C → C
  fst : {X Y : C} → Hom (prod X Y) X
  snd : {X Y : C} → Hom (prod X Y) Y
  fst_total : ∀ {X Y : C}, Total (fst : Hom (prod X Y) X)
  snd_total : ∀ {X Y : C}, Total (snd : Hom (prod X Y) Y)
  pair : {X Y Z : C} → Hom Z X → Hom Z Y → Hom Z (prod X Y)
  pair_fst : ∀ {X Y Z : C} (f : Hom Z X) (g : Hom Z Y), pair f g ≫ fst = rst g ≫ f
  pair_snd : ∀ {X Y Z : C} (f : Hom Z X) (g : Hom Z Y), pair f g ≫ snd = rst f ≫ g
  pair_uniq : ∀ {X Y Z : C} (f : Hom Z X) (g : Hom Z Y) (h : Hom Z (prod X Y)),
    h ≫ fst = rst g ≫ f → h ≫ snd = rst f ≫ g → h = pair f g

namespace CartRCat

variable {C : Type u} [RCat.{u, v} C] [CartRCat C] {W X Y Z : C}

theorem comp_pair (f : Hom W Z) (g : Hom Z X) (h : Hom Z Y) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h) := by
  apply pair_uniq
  · rw [assoc, pair_fst, ← assoc, r4, assoc]
  · rw [assoc, pair_snd, ← assoc, r4, assoc]

theorem pair_fst_total (f : Hom Z X) {g : Hom Z Y} (hg : Total g) : pair f g ≫ fst = f := by
  rw [pair_fst, hg, id_comp]

theorem pair_snd_total {f : Hom Z X} (g : Hom Z Y) (hf : Total f) : pair f g ≫ snd = g := by
  rw [pair_snd, hf, id_comp]

theorem pair_fst_total' (f : Hom Z X) {g : Hom Z Y} (hg : Total g) (k : Hom X W) :
    pair f g ≫ fst ≫ k = f ≫ k := by
  rw [← assoc, pair_fst_total f hg]

theorem pair_snd_total' {f : Hom Z X} (g : Hom Z Y) (hf : Total f) (k : Hom Y W) :
    pair f g ≫ snd ≫ k = g ≫ k := by
  rw [← assoc, pair_snd_total g hf]

theorem rst_pair (f : Hom Z X) (g : Hom Z Y) : rst (pair f g) = rst f ≫ rst g := by
  rw [← rst_comp_total (f := pair f g) fst_total, pair_fst, r3, r2]

theorem _root_.TreeCalculus.Restriction.RCat.Total.pair {f : Hom Z X} {g : Hom Z Y}
    (hf : Total f) (hg : Total g) : Total (pair f g) := by
  unfold Total
  rw [rst_pair, hf, hg, id_comp]

theorem pair_fst_snd : pair (fst : Hom (prod X Y) X) snd = ide (prod X Y) := by
  symm
  apply pair_uniq
  · rw [id_comp, snd_total, id_comp]
  · rw [id_comp, fst_total, id_comp]

/-- A total map into `one` is `bang`. -/
theorem eq_bang {f : Hom X one} (hf : Total f) : f = bang X := by
  rw [bang_uniq f, hf, id_comp]

theorem bang_one : bang one = ide (one : C) := (eq_bang total_ide).symm

theorem total_comp_bang {q : Hom one X} (hq : Total q) : q ≫ bang X = ide one := by
  rw [eq_bang (hq.comp (bang_total X)), bang_one]

end CartRCat

open CartRCat

/-! ## Turing objects -/

/-- A Turing object (Cockett–Hofstra, *Introduction to Turing categories*,
as I remember the definition): every object is a retract of `A`, and for
all `X`, `Y` there is an application `τ : A × X ⇀ Y` through which every map
`Z × X ⇀ Y` factors as `(h × 1) ; τ` with `h` total. -/
def IsTuringObject {C : Type u} [RCat.{u, v} C] [CartRCat C] (A : C) : Prop :=
  (∀ X : C, ∃ (s : Hom X A) (r : Hom A X), s ≫ r = ide X)
  ∧ ∀ X Y : C, ∃ τ : Hom (prod A X) Y, ∀ (Z : C) (f : Hom (prod Z X) Y),
      ∃ h : Hom Z A, Total h ∧ f = pair (fst ≫ h) snd ≫ τ

/-- A Turing category: a cartesian restriction category with a Turing object. -/
def IsTuringCat (C : Type u) [RCat.{u, v} C] [CartRCat C] : Prop := ∃ A : C, IsTuringObject A

/-! ## Tree objects -/

/-- A tree object in a cartesian restriction category: an object `D` with
total constructors `lf : 1 → D`, `st : D → D`, `fk : D × D → D`, such that for
every `X` the three maps
`X → D × X`, `D × X → D × X`, `D × (D × X) → D × X`,
`x ↦ (lf, x)`, `(u, x) ↦ (st u, x)`, `(v, (u, x)) ↦ (fk (u, v), x)`
exhibit `D × X` as a coproduct `X + D × X + D × (D × X)`. With `X = 1` this is
`D ≅ 1 + D + D × D` up to `D × 1 ≅ D`; the parameter `X` is the
distributivity needed to case on a value inside an environment. The order
`(v, (u, x))` is the order of environments of `Tree.Run`. -/
class TreeCat (C : Type u) [RCat.{u, v} C] [CartRCat C] where
  D : C
  lf : Hom one D
  st : Hom D D
  fk : Hom (prod D D) D
  lf_total : Total lf
  st_total : Total st
  fk_total : Total fk
  tcase : {X Y : C} → Hom X Y → Hom (prod D X) Y → Hom (prod D (prod D X)) Y →
    Hom (prod D X) Y
  tcase_lf : ∀ {X Y : C} (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y),
    pair (bang X ≫ lf) (ide X) ≫ tcase b0 b1 b2 = b0
  tcase_st : ∀ {X Y : C} (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y),
    pair (fst ≫ st) snd ≫ tcase b0 b1 b2 = b1
  tcase_fk : ∀ {X Y : C} (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y),
    pair (pair (snd ≫ fst) fst ≫ fk) (snd ≫ snd) ≫ tcase b0 b1 b2 = b2
  tcase_uniq : ∀ {X Y : C} (b0 : Hom X Y) (b1 : Hom (prod D X) Y)
    (b2 : Hom (prod D (prod D X)) Y) (h : Hom (prod D X) Y),
    pair (bang X ≫ lf) (ide X) ≫ h = b0 → pair (fst ≫ st) snd ≫ h = b1 →
    pair (pair (snd ≫ fst) fst ≫ fk) (snd ≫ snd) ≫ h = b2 → h = tcase b0 b1 b2

namespace TreeCat

open Tree

variable {C : Type u} [RCat.{u, v} C] [CartRCat C] [TreeCat C]

/-! ## Interpreting first-order programs -/

/-- The object of environments of length `k`: `D × (D × ⋯ × 1)`. -/
@[reducible] def Env : Nat → C
  | 0 => one
  | k + 1 => prod D (Env k)

/-- The `i`-th variable of an environment of length `k`. Out of scope it is
the constant `lf`; well-formed programs never use that case. -/
def proj : (k i : Nat) → Hom (Env (C := C) k) D
  | 0, _ => bang _ ≫ lf
  | _ + 1, 0 => fst
  | k + 1, i + 1 => snd ≫ proj k i

/-- **The interpretation of a first-order expression** with `k` variables, given
interpretations `φ f : D ⇀ D` of the function names. `case` is interpreted by
the coproduct structure of the tree object, `call` by composition. -/
def interp (φ : Nat → Hom (D : C) D) : FO → (k : Nat) → Hom (Env (C := C) k) D
  | .var i, k => proj k i
  | .leaf, _ => bang _ ≫ lf
  | .stem e, k => interp φ e k ≫ st
  | .fork a b, k => pair (interp φ a k) (interp φ b k) ≫ fk
  | .case e e0 e1 e2, k =>
    pair (interp φ e k) (ide _) ≫ tcase (interp φ e0 k) (interp φ e1 (k + 1)) (interp φ e2 (k + 2))
  | .call f e, k => interp φ e k ≫ φ f

/-- The map `D → Env 1` that makes an argument into an environment. -/
def arg : Hom (D : C) (Env 1) := pair (ide D) (bang D)

/-- `φ` solves the recursion equations of the program `P`: each function is
its body, read in an environment holding its argument. -/
def IsSol (P : List FO) (φ : Nat → Hom (D : C) D) : Prop :=
  ∀ f body, P[f]? = some body → φ f = arg ≫ interp φ body 1

/-- `φ` is the least solution in the restriction order. -/
def IsLeastSol (P : List FO) (φ : Nat → Hom (D : C) D) : Prop :=
  IsSol P φ ∧ ∀ ψ, IsSol P ψ → ∀ f, Le (φ f) (ψ f)

/-- **Uniqueness of the interpretation.** A program has at most one least
solution: the restriction order is antisymmetric. -/
theorem IsLeastSol.unique {P : List FO} {φ ψ : Nat → Hom (D : C) D}
    (hφ : IsLeastSol P φ) (hψ : IsLeastSol P ψ) : φ = ψ :=
  funext fun f => Le.antisymm (hφ.2 ψ hψ.1 f) (hψ.2 φ hφ.1 f)

/-- The iteration axiom, in the syntactic form used here: every well-formed
program has a least solution. -/
def HasLeastSolutions (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C] : Prop :=
  ∀ P : List FO, WFP P → ∃ φ : Nat → Hom (D : C) D, IsLeastSol P φ

/-- The program `f x = f x`. -/
def loopProg : List FO := [.call 0 (.var 0)]

theorem loopProg_wf : WFP loopProg := by
  intro f body h
  match f, h with
  | 0, h => cases h; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- **Without leastness the interpretation is not determined.** Every family of
maps solves the equations of `f x = f x`, in every structure. -/
theorem loopProg_sol (φ : Nat → Hom (D : C) D) : IsSol loopProg φ := by
  intro f body h
  match f, h with
  | 0, h =>
    cases h
    show φ 0 = arg ≫ (fst ≫ φ 0)
    rw [arg, pair_fst_total' _ (bang_total D), id_comp]

/-! ## Soundness for the evaluation relation -/

/-- A tree as a point of `D`. -/
def pt : Tree → Hom (one : C) D
  | .leaf => lf
  | .stem t => pt t ≫ st
  | .fork t s => pair (pt t) (pt s) ≫ fk

/-- An environment as a point of `Env`. -/
def ptE : (env : List Tree) → Hom (one : C) (Env env.length)
  | [] => ide one
  | v :: vs => pair (pt v) (ptE vs)

theorem pt_total : ∀ t : Tree, Total (pt (C := C) t)
  | .leaf => lf_total
  | .stem t => (pt_total t).comp st_total
  | .fork t s => ((pt_total t).pair (pt_total s)).comp fk_total

theorem ptE_total : ∀ env : List Tree, Total (ptE (C := C) env)
  | [] => total_ide
  | v :: vs => (pt_total v).pair (ptE_total vs)

theorem ptE_proj : ∀ (env : List Tree) (i : Nat) (t : Tree), env[i]? = some t →
    ptE (C := C) env ≫ proj env.length i = pt t
  | [], _, _, h => by cases h
  | v :: vs, 0, t, h => by
    cases h
    exact pair_fst_total _ (ptE_total vs)
  | v :: vs, i + 1, t, h => by
    show pair (pt v) (ptE vs) ≫ snd ≫ proj vs.length i = pt t
    rw [pair_snd_total' _ (pt_total v)]
    exact ptE_proj vs i t h

theorem pt_leaf_eq {X : C} {q : Hom one X} (hq : Total q) : q ≫ (bang X ≫ lf) = lf := by
  rw [← assoc, total_comp_bang hq, id_comp]

/-- The three injections, at points. -/
theorem case_leaf_pt {X Y : C} {q : Hom one X} (hq : Total q) (b0 : Hom X Y)
    (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair lf q ≫ tcase b0 b1 b2 = q ≫ b0 := by
  have e : q ≫ pair (bang X ≫ lf) (ide X) = pair lf q := by
    rw [comp_pair, pt_leaf_eq hq, comp_id]
  rw [← e, assoc, tcase_lf]

theorem case_stem_pt {X Y : C} {q : Hom one X} (hq : Total q) {p : Hom one D} (hp : Total p)
    (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair (p ≫ st) q ≫ tcase b0 b1 b2 = pair p q ≫ b1 := by
  have e : pair p q ≫ pair (fst ≫ st) snd = pair (p ≫ st) q := by
    rw [comp_pair, pair_fst_total' _ hq, pair_snd_total _ hp]
  rw [← e, assoc, tcase_st]

theorem case_fork_pt {X Y : C} {q : Hom one X} (hq : Total q) {p p' : Hom one D}
    (hp : Total p) (hp' : Total p')
    (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair (pair p p' ≫ fk) q ≫ tcase b0 b1 b2 = pair p' (pair p q) ≫ b2 := by
  have hpq : Total (pair p q) := hp.pair hq
  have e : pair p' (pair p q) ≫ pair (pair (snd ≫ fst) fst ≫ fk) (snd ≫ snd)
      = pair (pair p p' ≫ fk) q := by
    rw [comp_pair, ← assoc, comp_pair, pair_snd_total' _ hp', pair_fst_total _ hpq,
      pair_fst_total _ hq, pair_snd_total' _ hp', pair_snd_total _ hp]
  rw [← e, assoc, tcase_fk]

/-- **Soundness.** If a program run evaluates `e` in `env` to `r`, then in every
structure, for every solution of the program's equations, the interpretation of
`e` sends the point `env` to the point `r`. -/
theorem interp_sound {P : List FO} {φ : Nat → Hom (D : C) D} (hφ : IsSol P φ)
    {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    ptE env ≫ interp φ e env.length = pt r := by
  induction h with
  | var hv => exact ptE_proj _ _ _ hv
  | leaf => exact pt_leaf_eq (ptE_total _)
  | stem _ ih => show _ ≫ (_ ≫ st) = pt _ ≫ st; rw [← assoc, ih]
  | fork _ _ ih1 ih2 =>
    show _ ≫ (pair _ _ ≫ fk) = pair (pt _) (pt _) ≫ fk
    rw [← assoc, comp_pair, ih1, ih2]
  | caseLeaf _ _ ih ih0 =>
    show _ ≫ (pair _ (ide _) ≫ _) = _
    rw [← assoc, comp_pair, ih, comp_id]
    exact (case_leaf_pt (ptE_total _) _ _ _).trans ih0
  | @caseStem env e e0 e1 e2 u r _ _ ih ih1 =>
    show _ ≫ (pair _ (ide _) ≫ _) = _
    rw [← assoc, comp_pair, ih, comp_id]
    exact (case_stem_pt (ptE_total _) (pt_total u) _ _ _).trans ih1
  | @caseFork env e e0 e1 e2 u v r _ _ ih ih2 =>
    show _ ≫ (pair _ (ide _) ≫ _) = _
    rw [← assoc, comp_pair, ih, comp_id]
    exact (case_fork_pt (ptE_total _) (pt_total u) (pt_total v) _ _ _).trans ih2
  | @call env f e a body r _ hP _ ih ihb =>
    show _ ≫ (_ ≫ φ f) = _
    rw [← assoc, ih, hφ f body hP, arg, ← assoc, comp_pair, comp_id,
      total_comp_bang (pt_total a)]
    exact ihb

end TreeCat

end Restriction
end TreeCalculus
