/-
# Generalized algebraic theories: fibred realized models, transports, soundness

`GatRealSound` reads a dependent sort PER-style: `E S as x y a` relates two
values of the one sort `S as`, and a realized equality of the arguments
`as = as'` moves the *realizer* `a` but keeps the values, so the sorts `S as`
and `S as'` must have the same elements. This module gives the fibred reading,
in which an equality of arguments moves the *elements*.

**Fibred realized models** (`GprModel`). Values are trees, so that a
transport can be a program that computes a new element. There are two layers.
* The judgemental layer is a model with partial equivalence relations, the
  `Model` of `GatModel` (`base`): values, operations, and for each sort at
  argument values a relation `rel`. It reads the theory's equations, and in it
  a conversion along a derivable sort equation keeps the values.
* The path layer is proof relevant and fibred. `Ar S as bs q`: the tree `q`
  realizes a path from the arguments `as` to the arguments `bs` of the sort
  symbol `S`. `Pa S as bs q x y p`: the tree `p` realizes a path from the
  element `x` of `S as` to the element `y` of `S bs`, lying over `q`. Paths
  between *different* fibres are the point: `x` and `y` may be different values
  in different sorts. A path is the pair `w = fork q p` (`HP`).

The model's realizer data are trees chosen once and for all:
* `liftR S`, the **transport**: applied to `fork q x` with `q` a path of
  arguments `as ⇝ bs` and `x` in `S as`, it computes `fork y p` with `y` in
  `S bs` and `p` a path from `x` to `y` over `q`;
* `symR S`, `transR S`: inverse and composite of paths, between any fibres;
  they act on the whole path `fork q p`, so they may depend on the path of the
  arguments (on the sort's arguments via programs), not only on the element path;
* `argR S`: turns a path of environments of the argument context of `S` into a
  path of its arguments;
* `declR k`: for an operation, a tree turning a path of argument environments
  `η ⇝ η'` into a path from `op η` to `op η'` (over the paths of the result
  sort); for an axiom `Δ ⊢ l = r : A`, a tree turning a path `η ⇝ η'` into a
  path from `⟦l⟧η` to `⟦r⟧η'`; for a sort axiom, a pair of conversions of
  paths between the two sorts.

Environments are realized entrywise by nested pairs (`envP`), heterogeneously:
the `i`-th entry is a path from the `i`-th entry of `ρ` in the `i`-th sort at
`ρ` to the `i`-th entry of `ρ'` in that sort at `ρ'`.

`IsFModel P M` asks: the judgemental layer is a model of `P`; paths start and
end at elements (`mem`); `symR`, `transR` realize inverses and composites; and
every declaration's condition (`DeclF`): for a sort symbol, `argR`, the
transport `liftR`, and that paths do not depend on the representatives of
judgementally equal arguments (`resp`).

**What is realized** (`RHolds`), for a tree `e`, along every path `r` of
environments `ρ ⇝ ρ'` of the context:
* `Γ ⊢ A`: `e r` is a path of the arguments of `A` from `ρ` to `ρ'`;
* `Γ ⊢ t : A`: `e r` is a path from `⟦t⟧ρ` in `A ρ` to `⟦t⟧ρ'` in `A ρ'`;
* `Γ ⊢ t = u : A`: `e r` is a path from `⟦t⟧ρ` in `A ρ` to `⟦u⟧ρ'` in `A ρ'`;
* `Γ ⊢ A = B`: `e = fork fwd bwd`, two conversions of paths, applied to
  `fork r w`;
* `args`, `argsEq`: as for terms, entrywise.

* `GprModel`, `GprModel.base`, `GprModel.HP`, `GprModel.envP`, `GprModel.DeclF`,
  **`GprModel.IsFModel`**, `GprModel.RHolds`
* `GprModel.envP_subst`, `GprModel.sP_subst`   substitution, realizers unchanged
* `GprModel.invT`, `GprModel.envP_inv`; `GprModel.loopT`, `GprModel.envP_loop`
                                  inverting a path of environments, and the loop
                                  `ρ ⇝ ρ' ⇝ ρ` at its start, entrywise
* `GprModel.envP_rel`             paths of environments start and end at environments of
                                  the judgemental layer
* `GprModel.HP_intro`             building a path from its two components
* **`GprModel.realize`**           the realizer of a derivation, by structural recursion on
                                  derivation trees, following `check`
* **`GprModel.realize_sound`**     **if `check P J d = true` then `realize P J d` realizes `J`**,
                                  for scoped `P`
* **`GprModel.realize_tmEq`**      the equational case spelled out: one tree sends every
                                  path `ρ ⇝ ρ'` to a path from `⟦t⟧ρ` to `⟦u⟧ρ'`
* `GprModel.rsound`               every derivable judgement is realized
* **`GprModel.realize_transport`** a derivable sort transports elements along every path
                                  of environments, by the tree `liftR` applied to the
                                  path its realizer computes
* **`GprModel.lift_unique`**, **`GprModel.lift_comp`**   transport is unique and composes
                                  up to realized paths (in the weak sense below; no
                                  composition law on argument paths is specified): two transports of `x` along paths
                                  with the same ends are joined by a realized loop path,
                                  and transporting twice is a transport along the
                                  composite

Not proved here. The construction is close to the setoid and groupoid models
of type theory (Hofmann; Hofmann and Streicher), with realizers in place of
functions and with judgemental equality kept strict (extensional, PER) as
there; it is not one of them. The path of the arguments in `RHolds` and in `envP` is part
of the realizer: a term's realizer exhibits *some* path of its sort's
arguments, not one determined by the realizers of the argument terms. Pinning
it (the path action of a sort as a functor, as in the groupoid model of type
theory) would make the conversion rule need paths between paths (coherence),
and is not attempted; so in a model whose sorts have many paths between the
same arguments (a universe whose equality includes automorphisms) the reading
is weak, and the instance in `GatFibFam` keeps one transport per pair of
codes up to extensional equality. Higher coherences (paths between paths,
associativity of composition of paths up to higher paths) are absent: paths
are proof relevant only at one level. The judgemental layer is extensional
(PER), so conversion keeps values; nothing like univalence is claimed. Realizers of contexts are not
tracked, `realize` is a Lean function and not a tree, as in `GatRealSound`.
-/
import TreeCalculus.GatRealSound

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Fibred realized models -/

/-- **A fibred realized model, whose values are trees.** `rel`, `op`: the
judgemental layer, a `Model`. `Ar S as bs q`: `q` realizes a path of the
arguments of `S` from `as` to `bs`. `Pa S as bs q x y p`: `p` realizes a path
from `x` in `S as` to `y` in `S bs` over `q`. The trees `liftR` (transport),
`symR`, `transR` (inverse and composite), `argR` (paths of argument
environments to paths of arguments) and `declR` (declarations) are realizer
data. -/
structure GprModel where
  rel : Nat → List Tree → Tree → Tree → Prop
  op : Nat → List Tree → Tree
  Ar : Nat → List Tree → List Tree → Tree → Prop
  Pa : Nat → List Tree → List Tree → Tree → Tree → Tree → Tree → Prop
  liftR : Nat → Tree
  symR : Nat → Tree
  transR : Nat → Tree
  argR : Nat → Tree
  declR : Nat → Tree

namespace GprModel

/-- The judgemental layer: a model with partial equivalence relations. -/
def base (M : GprModel) : Model Tree where
  rel := M.rel
  op := M.op

@[simp] theorem base_rel (M : GprModel) : M.base.rel = M.rel := rfl
@[simp] theorem base_op (M : GprModel) : M.base.op = M.op := rfl

variable (M : GprModel)

/-- **A path between fibres**: `w = fork q p` with `q` a path of the arguments
`as ⇝ bs` of `S` and `p` a path from `x` in `S as` to `y` in `S bs` over `q`. -/
def HP (S : Nat) (as bs : List Tree) (x y : Tree) (w : Tree) : Prop :=
  ∃ q p, w = .fork q p ∧ M.Ar S as bs q ∧ M.Pa S as bs q x y p

theorem HP_intro {S : Nat} {as bs : List Tree} {q p : Tree} {x y : Tree}
    (hq : M.Ar S as bs q) (hp : M.Pa S as bs q x y p) : M.HP S as bs x y (.fork q p) := by
  unfold HP
  exact ⟨q, p, rfl, hq, hp⟩

/-- A path in a sort expression, between its fibres at two environments. -/
abbrev sP (A : Srt) (ρ ρ' : List Tree) (x y : Tree) (w : Tree) : Prop :=
  M.HP A.sym (M.base.evL ρ A.args) (M.base.evL ρ' A.args) x y w

/-- **Paths of argument lists.** `envP Δ η η' xs ys r`: `r` is a nested pair
`fork a₀ (fork a₁ …)` whose `i`-th entry is a path from the `i`-th entry of
`xs`, in the `i`-th sort of `Δ` evaluated at `η`, to the `i`-th entry of `ys`,
in that sort evaluated at `η'`. A path of environments `ρ ⇝ ρ'` of a context
`Γ` is one of `envP Γ ρ ρ' ρ ρ'`. -/
def envP : Ctx → List Tree → List Tree → List Tree → List Tree → Tree → Prop
  | [], _, _, [], [], _ => True
  | A :: Δ, η, η', x :: xs, y :: ys, r =>
      ∃ a r', r = .fork a r' ∧ M.sP A η η' x y a ∧ envP Δ η η' xs ys r'
  | _, _, _, _, _, _ => False

@[simp] theorem envP_nil (η η' xs ys : List Tree) (r : Tree) :
    M.envP [] η η' xs ys r ↔ xs = [] ∧ ys = [] := by
  cases xs <;> cases ys <;> simp [envP]

theorem envP_cons (A : Srt) (Δ : Ctx) (η η' xs ys : List Tree) (r : Tree) :
    M.envP (A :: Δ) η η' xs ys r ↔ ∃ x xs' y ys' a r', xs = x :: xs' ∧ ys = y :: ys' ∧
      r = .fork a r' ∧ M.sP A η η' x y a ∧ M.envP Δ η η' xs' ys' r' := by
  cases xs with
  | nil => cases ys <;> simp [envP]
  | cons x xs =>
    cases ys with
    | nil => simp [envP]
    | cons y ys =>
      simp only [envP]
      constructor
      · rintro ⟨a, r', h1, h2, h3⟩
        exact ⟨x, xs, y, ys, a, r', rfl, rfl, h1, h2, h3⟩
      · rintro ⟨x', xs', y', ys', a, r', h1, h2, h3, h4, h5⟩
        cases h1; cases h2
        exact ⟨a, r', h3, h4, h5⟩

theorem envP_cons_cons (A : Srt) (Δ : Ctx) (η η' : List Tree) (x y : Tree) (xs ys : List Tree)
    (a r : Tree) :
    M.envP (A :: Δ) η η' (x :: xs) (y :: ys) (.fork a r) ↔
      M.sP A η η' x y a ∧ M.envP Δ η η' xs ys r := by
  rw [envP_cons]
  constructor
  · rintro ⟨x', xs', y', ys', a', r', h1, h2, h3, h4, h5⟩
    cases h1; cases h2; cases h3
    exact ⟨h4, h5⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, h1, h2⟩

theorem envP_length {η η' : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    M.envP Δ η η' xs ys r → xs.length = Δ.length ∧ ys.length = Δ.length
  | [], _, _, _, h => by
    rw [envP_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _ :: _, _, _, _, h => by
    rw [envP_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, _, h⟩ := h
    have := envP_length h
    simp [this.1, this.2]

/-- A path in a substituted sort is a path in the sort, at the values of the
substitution. -/
theorem sP_subst (ρ ρ' : List Tree) (σ : List Tm) (A : Srt) (h : A.scoped σ.length = true)
    (x y : Tree) (w : Tree) :
    M.sP (A.subst σ) ρ ρ' x y w = M.sP A (M.base.evL ρ σ) (M.base.evL ρ' σ) x y w := by
  simp only [sP, Srt.subst]
  rw [Model.evL_substL M.base ρ σ A.args h, Model.evL_substL M.base ρ' σ A.args h]

theorem envP_subst (ρ ρ' : List Tree) (σ : List Tm) : ∀ (Δ : Ctx) (xs ys : List Tree) (r : Tree),
    Ctx.scoped σ.length Δ = true →
    (M.envP (Δ.map (Srt.subst σ)) ρ ρ' xs ys r ↔
      M.envP Δ (M.base.evL ρ σ) (M.base.evL ρ' σ) xs ys r)
  | [], xs, ys, r, _ => by simp
  | A :: Δ, xs, ys, r, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    have ih : ∀ xs ys r, M.envP (Δ.map (Srt.subst σ)) ρ ρ' xs ys r ↔
        M.envP Δ (M.base.evL ρ σ) (M.base.evL ρ' σ) xs ys r :=
      fun xs ys r => envP_subst ρ ρ' σ Δ xs ys r h.2
    simp only [List.map_cons, envP_cons, ih, M.sP_subst ρ ρ' σ A h.1]

/-- From the realizer of a substitution `σ` into `Δ` (the premise of the
symbol, operation and axiom rules): `σ` has the length of `Δ`, and the
realizer is a path of argument environments of `Δ`. -/
theorem envP_of_subst {Δ : Ctx} {σ : List Tm} {ρ ρ' ys : List Tree} {r : Tree}
    (hD : Ctx.scoped Δ.length Δ = true)
    (h : M.envP (Δ.map (Srt.subst σ)) ρ ρ' (M.base.evL ρ σ) ys r) :
    M.envP Δ (M.base.evL ρ σ) (M.base.evL ρ' σ) (M.base.evL ρ σ) ys r ∧
      σ.length = Δ.length := by
  have hl := (M.envP_length h).1
  simp only [Model.evL_length, List.length_map] at hl
  rw [← hl] at hD
  exact ⟨(M.envP_subst ρ ρ' σ Δ _ _ _ hD).1 h, hl⟩

/-- Projection of the `i`-th entry of a path of environments. -/
theorem envP_get {η η' : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree} {i : Nat} {A : Srt},
    M.envP Δ η η' xs ys r → Δ[i]? = some A →
    ∃ b, Eval (grProjT i) r b ∧ M.sP A η η' (xs.getD i default) (ys.getD i default) b
  | [], _, _, _, _, _, _, hA => by simp at hA
  | _ :: _, _, _, _, 0, _, h, hA => by
    simp at hA
    subst hA
    rw [envP_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, ha, _⟩ := h
    exact ⟨a, fstT_eval _ _, by simpa using ha⟩
  | _ :: _, _, _, _, i + 1, _, h, hA => by
    simp at hA
    rw [envP_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, _, h⟩ := h
    obtain ⟨b, hb, hB⟩ := envP_get h hA
    exact ⟨b, compT_eval (sndT_eval _ _) hb, by simpa using hB⟩

/-! ## Model conditions -/

/-- What the `k`-th declaration `D` asks of the model:
* a sort symbol `S` (`k = S`) with arguments `Δ`: `argR k` turns a path of
  environments of `Δ` into a path of arguments; `liftR k` transports along a
  path of arguments (applied to `fork q x`, it returns `fork y p`, a new element
  and a path to it over `q`); and paths do not depend on the representatives
  of judgementally equal arguments;
* an operation `Δ ⊢ op : B`: `declR k` turns a path of argument environments
  into a path between the results. The right-hand values `ζ` may be any
  judgementally equal representatives of the right-hand environment `η'` (this
  is what a congruence `σ = τ` provides);
* an axiom `Δ ⊢ l = r : A`: `declR k` turns a path `η ⇝ η'` into a path from
  `⟦l⟧η` to `⟦r⟧η'`;
* a sort axiom `Δ ⊢ A = B`: `declR k = fork fwd bwd`, conversions of paths
  between the two sorts, given a path of environments. -/
def DeclF (k : Nat) : Decl → Prop
  | .sort Δ =>
    (∀ η η' r, M.envP Δ η η' η η' r → ∃ q, Eval (M.argR k) r q ∧ M.Ar k η η' q) ∧
    (∀ as bs q x, M.Ar k as bs q → M.rel k as x x →
      ∃ y p, Eval (M.liftR k) (.fork q x) (.fork y p) ∧ M.Pa k as bs q x y p) ∧
    (∀ as as' bs bs', M.base.argsRel Δ as as as' → M.base.argsRel Δ bs bs bs' →
      ∀ x y w, M.HP k as bs x y w ↔ M.HP k as' bs' x y w)
  | .op Δ B => ∀ η η' ζ r, M.base.argsRel Δ η' η' ζ → M.envP Δ η η' η ζ r →
      ∃ w, Eval (M.declR k) r w ∧ M.sP B η η' (M.op k η) (M.op k ζ) w
  | .ax Δ l r A => ∀ η η' e, M.envP Δ η η' η η' e →
      ∃ w, Eval (M.declR k) e w ∧ M.sP A η η' (M.base.ev η l) (M.base.ev η' r) w
  | .sortAx Δ A B =>
    (∀ η η' e, M.envP Δ η η' η η' e → ∀ x y w, M.sP A η η' x y w →
      ∃ w', Eval (grFst (M.declR k)) (.fork e w) w' ∧ M.sP B η η' x y w') ∧
    (∀ η η' e, M.envP Δ η η' η η' e → ∀ x y w, M.sP B η η' x y w →
      ∃ w', Eval (grSnd (M.declR k)) (.fork e w) w' ∧ M.sP A η η' x y w')

/-- **`M` is a fibred realized model of `P`**: its judgemental layer is a
model of `P`, paths join elements, `symR` and `transR` realize inverses and
composites of paths between any fibres, and every declaration's condition
holds. -/
structure IsFModel (P : Pres) (M : GprModel) : Prop where
  base : M.base.IsModel P
  mem : ∀ S as bs q x y p, M.Pa S as bs q x y p → M.rel S as x x ∧ M.rel S bs y y
  symm : ∀ S as bs x y w, M.HP S as bs x y w → ∃ w', Eval (M.symR S) w w' ∧ M.HP S bs as y x w'
  trans : ∀ S as bs cs x y z w w', M.HP S as bs x y w → M.HP S bs cs y z w' →
    ∃ w'', Eval (M.transR S) (.fork w w') w'' ∧ M.HP S as cs x z w''
  decl : ∀ k D, P[k]? = some D → M.DeclF k D

/-- **What a tree realizes**, for each judgement form (see the module
docstring), along every path `r` of environments `ρ ⇝ ρ'`. -/
def RHolds : Judgement → Tree → Prop
  | .tele _ _, _ => True
  | .sort Γ A, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      ∃ q, Eval e r q ∧ M.Ar A.sym (M.base.evL ρ A.args) (M.base.evL ρ' A.args) q
  | .tm Γ t A, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      ∃ w, Eval e r w ∧ M.sP A ρ ρ' (M.base.ev ρ t) (M.base.ev ρ' t) w
  | .tmEq Γ t u A, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      ∃ w, Eval e r w ∧ M.sP A ρ ρ' (M.base.ev ρ t) (M.base.ev ρ' u) w
  | .sortEq Γ A B, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      (∀ x y w, M.sP A ρ ρ' x y w → ∃ w', Eval (grFst e) (.fork r w) w' ∧ M.sP B ρ ρ' x y w') ∧
      (∀ x y w, M.sP B ρ ρ' x y w → ∃ w', Eval (grSnd e) (.fork r w) w' ∧ M.sP A ρ ρ' x y w')
  | .args Γ σ ts Δ, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      ∃ b, Eval e r b ∧
        M.envP (Δ.map (Srt.subst σ)) ρ ρ' (M.base.evL ρ ts) (M.base.evL ρ' ts) b
  | .argsEq Γ σ ss ts Δ, e => ∀ ρ ρ' r, M.envP Γ ρ ρ' ρ ρ' r →
      ∃ b, Eval e r b ∧
        M.envP (Δ.map (Srt.subst σ)) ρ ρ' (M.base.evL ρ ss) (M.base.evL ρ' ts) b

/-! ## Inverting and looping paths of environments -/

/-- Inverting a path of environments, entrywise by `symR`. -/
def invT : Ctx → Tree
  | [] => idT
  | A :: Δ => pairT (compT (M.symR A.sym) fstT) (compT (invT Δ) sndT)

/-- The loop `ρ ⇝ ρ' ⇝ ρ` of a path of environments, entrywise: a path and
its inverse, composed by `transR`. -/
def loopT : Ctx → Tree
  | [] => idT
  | A :: Δ => pairT (compT (M.transR A.sym) (pairT fstT (compT (M.symR A.sym) fstT)))
      (compT (loopT Δ) sndT)

/-- **The realizer of a derivation**, by structural recursion on the derivation
tree, following `check`. -/
def realize (P : Pres) (J : Judgement) : Deriv → Tree
  | .teleNil => .leaf
  | .teleCons _ _ => .leaf
  | .sortSym dσ => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => compT (M.argR S) (realize P (.args Γ σ σ Δ) dσ)
      | _ => .leaf
    | _ => .leaf
  | .var _ => match J with
    | .tm _ (.var i) _ => grProjT i
    | _ => .leaf
  | .op dσ => match J with
    | .tm Γ (.op f σ) _ => match P[f]? with
      | some (.op Δ _) => compT (M.declR f) (realize P (.args Γ σ σ Δ) dσ)
      | _ => .leaf
    | _ => .leaf
  | .conv A dt dAB => match J with
    | .tm Γ t B => compT (grFst (realize P (.sortEq Γ A B) dAB))
        (pairT idT (realize P (.tm Γ t A) dt))
    | _ => .leaf
  | .refl dt => match J with
    | .tmEq Γ t _ A => realize P (.tm Γ t A) dt
    | _ => .leaf
  | .symm d => match J with
    | .tmEq Γ t u A => compT (M.symR A.sym) (compT (realize P (.tmEq Γ u t A) d) (M.invT Γ))
    | _ => .leaf
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A => compT (M.transR A.sym)
        (pairT (compT (realize P (.tmEq Γ t u A) d1) (M.loopT Γ)) (realize P (.tmEq Γ u v A) d2))
    | _ => .leaf
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B => compT (grFst (realize P (.sortEq Γ A B) dAB))
        (pairT idT (realize P (.tmEq Γ t u A) d))
    | _ => .leaf
  | .opCong d => match J with
    | .tmEq Γ (.op f σ) (.op _ τ) _ => match P[f]? with
      | some (.op Δ _) => compT (M.declR f) (realize P (.argsEq Γ σ σ τ Δ) d)
      | _ => .leaf
    | _ => .leaf
  | .ax k σ dσ => match J with
    | .tmEq Γ _ _ _ => match P[k]? with
      | some (.ax Δ _ _ _) => compT (M.declR k) (realize P (.args Γ σ σ Δ) dσ)
      | _ => .leaf
    | _ => .leaf
  | .sortRefl _ => .fork sndT sndT
  | .sortSymm d => match J with
    | .sortEq Γ A B =>
      let e := realize P (.sortEq Γ B A) d
      .fork (grSnd e) (grFst e)
    | _ => .leaf
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C =>
      let e1 := realize P (.sortEq Γ A B) d1
      let e2 := realize P (.sortEq Γ B C) d2
      .fork (compT (grFst e2) (pairT fstT (grFst e1))) (compT (grSnd e1) (pairT fstT (grSnd e2)))
    | _ => .leaf
  | .sortCong _ => .fork sndT sndT
  | .sortAx k σ dσ => match J with
    | .sortEq Γ _ _ => match P[k]? with
      | some (.sortAx Δ _ _) =>
        let e := realize P (.args Γ σ σ Δ) dσ
        .fork (compT (grFst (M.declR k)) (pairT (compT e fstT) sndT))
          (compT (grSnd (M.declR k)) (pairT (compT e fstT) sndT))
      | _ => .leaf
    | _ => .leaf
  | .argsNil _ => idT
  | .argsCons d ds => match J with
    | .args Γ σ (t :: ts) (A :: Δ) =>
      pairT (realize P (.tm Γ t (A.subst σ)) d) (realize P (.args Γ σ ts Δ) ds)
    | _ => .leaf
  | .argsEqNil _ => idT
  | .argsEqCons d ds => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      pairT (realize P (.tmEq Γ s t (A.subst σ)) d) (realize P (.argsEq Γ σ ss ts Δ) ds)
    | _ => .leaf

variable {M}

/-- Paths of environments start and end at environments of the judgemental
layer. -/
theorem envP_rel {P : Pres} (hM : M.IsFModel P) {η η' : List Tree} :
    ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    M.envP Δ η η' xs ys r → M.base.argsRel Δ η xs xs ∧ M.base.argsRel Δ η' ys ys
  | [], xs, ys, r, h => by
    rw [envP_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | A :: Δ, _, _, _, h => by
    rw [envP_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    obtain ⟨q, p, -, -, hp⟩ := ha
    have hm := hM.mem _ _ _ _ _ _ _ hp
    have ih := envP_rel hM h
    rw [Model.argsRel_cons_cons, Model.argsRel_cons_cons]
    exact ⟨⟨hm.1, ih.1⟩, ⟨hm.2, ih.2⟩⟩

/-- Inverting a path of environments. -/
theorem envP_inv {P : Pres} (hM : M.IsFModel P) {η η' : List Tree} :
    ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    M.envP Δ η η' xs ys r → ∃ r', Eval (M.invT Δ) r r' ∧ M.envP Δ η' η ys xs r'
  | [], xs, ys, r, h => by
    rw [envP_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, idT_eval r, by simp⟩
  | A :: Δ, _, _, _, h => by
    rw [envP_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    obtain ⟨b, hb, hyx⟩ := hM.symm _ _ _ _ _ _ ha
    obtain ⟨r', hr', h'⟩ := envP_inv hM h
    refine ⟨.fork b r', ?_, (M.envP_cons_cons _ _ _ _ _ _ _ _ _ _).2 ⟨hyx, h'⟩⟩
    exact pairT_eval (compT_eval (fstT_eval _ _) hb) (compT_eval (sndT_eval _ _) hr')

/-- The loop at the start of a path of environments. -/
theorem envP_loop {P : Pres} (hM : M.IsFModel P) {η η' : List Tree} :
    ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    M.envP Δ η η' xs ys r → ∃ r', Eval (M.loopT Δ) r r' ∧ M.envP Δ η η xs xs r'
  | [], xs, ys, r, h => by
    rw [envP_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, idT_eval r, by simp⟩
  | A :: Δ, _, _, _, h => by
    rw [envP_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    obtain ⟨b, hb, hyx⟩ := hM.symm _ _ _ _ _ _ ha
    obtain ⟨c, hc, hxx⟩ := hM.trans _ _ _ _ _ _ _ _ _ ha hyx
    obtain ⟨r', hr', h'⟩ := envP_loop hM h
    refine ⟨.fork c r', ?_, (M.envP_cons_cons _ _ _ _ _ _ _ _ _ _).2 ⟨hxx, h'⟩⟩
    exact pairT_eval (compT_eval (pairT_eval (fstT_eval _ _) (compT_eval (fstT_eval _ _) hb)) hc)
      (compT_eval (sndT_eval _ _) hr')

/-! ## Soundness with realizers -/

/-- **Soundness, fibred.** In a scoped presentation, for a fibred realized
model, if the checker accepts `d` as a derivation of `J` then the tree
`realize P J d` realizes `J`: it sends every path of environments to a path
in the sense of `J`. -/
theorem realize_sound {P : Pres} (hP : P.scoped = true) (hM : M.IsFModel P) :
    ∀ (d : Deriv) {J : Judgement}, check P J d = true → M.RHolds J (M.realize P J d) := by
  intro d
  induction d with
  | teleNil =>
    intro J h
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact trivial
  | teleCons dA dΔ ihA ihΔ =>
    intro J h
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact trivial
  | sortSym dσ ih =>
    intro J h
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ hS =>
      have h' := ih h
      simp only [RHolds] at h'
      simp only [realize, hS, RHolds]
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have hdecl := hM.decl S _ hS
      simp only [DeclF] at hdecl
      intro ρ ρ' r hr
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
      obtain ⟨hargs, -⟩ := M.envP_of_subst hD hargs
      obtain ⟨q, hq, hA⟩ := hdecl.1 _ _ b hargs
      exact ⟨q, compT_eval hb hq, hA⟩
    · simp at h
  | var dΓ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | _, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    obtain ⟨h1, -⟩ := h
    split at h1
    · next B hB =>
      simp at h1
      subst h1
      simp only [realize, RHolds]
      intro ρ ρ' r hr
      obtain ⟨b, hb, hE⟩ := M.envP_get hr hB
      exact ⟨b, hb, by simpa using hE⟩
    · simp at h1
  | op dσ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have h' := ih h
      simp only [RHolds] at h'
      simp only [realize, hf, RHolds]
      have hD := Pres.scoped_get hP hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ ρ' r hr
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
      obtain ⟨hargs, hlen⟩ := M.envP_of_subst hD.1 hargs
      have hrel := (envP_rel hM hargs).2
      obtain ⟨c, hc, hE⟩ := hM.decl f _ hf _ _ _ b hrel hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [← hlen] at hD
      rw [M.sP_subst ρ ρ' σ B hD.2]
      simpa using hE
    · simp at h
  | conv A dt dAB iht ihAB =>
    intro J h
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [check] at h
    have ht := iht h.1
    have hAB := ihAB h.2
    simp only [RHolds] at ht hAB
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨b, hb, hE⟩ := ht ρ ρ' r hr
    obtain ⟨c, hc, hE'⟩ := (hAB ρ ρ' r hr).1 _ _ b hE
    exact ⟨c, compT_eval (pairT_eval (idT_eval r) hb) hc, hE'⟩
  | refl dt ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have ht := ih h
    simp only [RHolds] at ht
    simp only [realize, RHolds]
    exact ht
  | symm d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    have h' := ih h
    simp only [RHolds] at h'
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨r', hr', hinv⟩ := envP_inv hM hr
    obtain ⟨b, hb, hE⟩ := h' ρ' ρ r' hinv
    obtain ⟨c, hc, hE'⟩ := hM.symm _ _ _ _ _ _ hE
    exact ⟨c, compT_eval (compT_eval hr' hb) hc, hE'⟩
  | trans u d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1
    have h2 := ih2 h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨r', hr', hl⟩ := envP_loop hM hr
    obtain ⟨b1, hb1, hE1⟩ := h1 ρ ρ r' hl
    obtain ⟨b2, hb2, hE2⟩ := h2 ρ ρ' r hr
    obtain ⟨c, hc, hE⟩ := hM.trans _ _ _ _ _ _ _ _ _ hE1 hE2
    exact ⟨c, compT_eval (pairT_eval (compT_eval hr' hb1) hb2) hc, hE⟩
  | convEq A d dAB ih ihAB =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    have hd := ih h.1
    have hAB := ihAB h.2
    simp only [RHolds] at hd hAB
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨b, hb, hE⟩ := hd ρ ρ' r hr
    obtain ⟨c, hc, hE'⟩ := (hAB ρ ρ' r hr).1 _ _ b hE
    exact ⟨c, compT_eval (pairT_eval (idT_eval r) hb) hc, hE'⟩
  | opCong d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have h' := ih h
      have h0 := Model.sound hP hM.base (check_sound d h)
      simp only [Model.Holds] at h0
      simp only [RHolds] at h'
      simp only [realize, hf, RHolds]
      have hD := Pres.scoped_get hP hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ ρ' r hr
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
      obtain ⟨hargs, hlen⟩ := M.envP_of_subst hD.1 hargs
      have a2 := h0 ρ' (envP_rel hM hr).2
      rw [← hlen] at hD
      rw [Model.argsRel_subst M.base ρ' σ Δ _ _ hD.1] at a2
      obtain ⟨c, hc, hE⟩ := hM.decl f _ hf _ _ _ b a2 hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [M.sP_subst ρ ρ' σ B hD.2]
      simpa using hE
    · simp at h
  | ax k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      have h' := ih h
      simp only [RHolds] at h'
      simp only [realize, hk, RHolds]
      have hD := Pres.scoped_get hP hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ ρ' e he
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ' e he
      obtain ⟨hargs, hlen⟩ := M.envP_of_subst hD.1.1.1 hargs
      obtain ⟨c, hc, hE⟩ := hM.decl k _ hk _ _ b hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [← hlen] at hD
      rw [M.sP_subst ρ ρ' σ B hD.2, Model.ev_subst M.base ρ σ l hD.1.1.2,
        Model.ev_subst M.base ρ' σ r hD.1.2]
      exact hE
    · simp at h
  | sortRefl d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, -⟩ := h
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    intro ρ ρ' r _
    exact ⟨fun _ _ w hw => ⟨w, sndT_eval r w, hw⟩, fun _ _ w hw => ⟨w, sndT_eval r w, hw⟩⟩
  | sortSymm d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    have h' := ih h
    simp only [RHolds] at h'
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    intro ρ ρ' r hr
    exact ⟨(h' ρ ρ' r hr).2, (h' ρ ρ' r hr).1⟩
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1
    have h2 := ih2 h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    intro ρ ρ' r hr
    constructor
    · intro x y w hw
      obtain ⟨b, hb, hB⟩ := (h1 ρ ρ' r hr).1 x y w hw
      obtain ⟨c, hc, hC⟩ := (h2 ρ ρ' r hr).1 x y b hB
      exact ⟨c, compT_eval (pairT_eval (fstT_eval _ _) hb) hc, hC⟩
    · intro x y w hw
      obtain ⟨b, hb, hB⟩ := (h2 ρ ρ' r hr).2 x y w hw
      obtain ⟨c, hc, hC⟩ := (h1 ρ ρ' r hr).2 x y b hB
      exact ⟨c, compT_eval (pairT_eval (fstT_eval _ _) hb) hc, hC⟩
  | sortCong d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS =>
      have h0 := Model.sound hP hM.base (check_sound d h)
      simp only [Model.Holds] at h0
      simp only [realize, RHolds, grFst_fork, grSnd_fork]
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have hdecl := hM.decl S _ hS
      simp only [DeclF] at hdecl
      intro ρ ρ' r hr
      have a1 := h0 ρ (envP_rel hM hr).1
      have a2 := h0 ρ' (envP_rel hM hr).2
      have hlen := Model.len_of_argsRel a1 (M.base.evL_length ρ σ)
      rw [← hlen] at hD
      rw [Model.argsRel_subst M.base ρ σ Δ _ _ hD] at a1
      rw [Model.argsRel_subst M.base ρ' σ Δ _ _ hD] at a2
      constructor
      · intro x y w hw
        exact ⟨w, sndT_eval _ _, (hdecl.2.2 _ _ _ _ a1 a2 x y w).1 hw⟩
      · intro x y w hw
        exact ⟨w, sndT_eval _ _, (hdecl.2.2 _ _ _ _ a1 a2 x y w).2 hw⟩
    · simp at h
  | sortAx k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    split at h
    · next Δ A' B' hk =>
      simp at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      have h' := ih h
      simp only [RHolds] at h'
      simp only [realize, hk, RHolds, grFst_fork, grSnd_fork]
      have hD := Pres.scoped_get hP hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have hdecl := hM.decl k _ hk
      simp only [DeclF] at hdecl
      intro ρ ρ' r hr
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
      obtain ⟨hargs, hlen⟩ := M.envP_of_subst hD.1.1 hargs
      rw [← hlen] at hD
      constructor
      · intro x y w hw
        rw [M.sP_subst ρ ρ' σ A' hD.1.2] at hw
        obtain ⟨c, hc, hE⟩ := hdecl.1 _ _ b hargs x y w hw
        refine ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, ?_⟩
        rw [M.sP_subst ρ ρ' σ B' hD.2]
        exact hE
      · intro x y w hw
        rw [M.sP_subst ρ ρ' σ B' hD.2] at hw
        obtain ⟨c, hc, hE⟩ := hdecl.2 _ _ b hargs x y w hw
        refine ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, ?_⟩
        rw [M.sP_subst ρ ρ' σ A' hD.1.2]
        exact hE
    · simp at h
  | argsNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;> simp [check] at h
    simp only [realize, RHolds]
    intro ρ ρ' r _
    exact ⟨r, idT_eval r, by simp⟩
  | argsCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [check] at h
    have h1 := ih h.1
    have h2 := ihs h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨b, hb, hE⟩ := h1 ρ ρ' r hr
    obtain ⟨c, hc, hs⟩ := h2 ρ ρ' r hr
    refine ⟨.fork b c, pairT_eval hb hc, ?_⟩
    simp only [List.map_cons, Model.evL_cons]
    exact (M.envP_cons_cons _ _ _ _ _ _ _ _ _ _).2 ⟨hE, hs⟩
  | argsEqNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    simp only [realize, RHolds]
    intro ρ ρ' r _
    exact ⟨r, idT_eval r, by simp⟩
  | argsEqCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    have h1 := ih h.1
    have h2 := ihs h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds]
    intro ρ ρ' r hr
    obtain ⟨b, hb, hE⟩ := h1 ρ ρ' r hr
    obtain ⟨c, hc, hs⟩ := h2 ρ ρ' r hr
    refine ⟨.fork b c, pairT_eval hb hc, ?_⟩
    simp only [List.map_cons, Model.evL_cons]
    exact (M.envP_cons_cons _ _ _ _ _ _ _ _ _ _).2 ⟨hE, hs⟩

/-- **Soundness, fibred, for equations.** If the checker accepts `d` as a
derivation of `Γ ⊢ t = u : A`, the one tree `realize P (Γ ⊢ t = u : A) d`
sends every path `r` of environments `ρ ⇝ ρ'` of `Γ` to a path from `⟦t⟧ρ` in
`A ρ` to `⟦u⟧ρ'` in `A ρ'`. -/
theorem realize_tmEq {P : Pres} (hP : P.scoped = true) (hM : M.IsFModel P) {Γ : Ctx}
    {t u : Tm} {A : Srt} {d : Deriv} (h : check P (.tmEq Γ t u A) d = true)
    (ρ ρ' : List Tree) (r : Tree) (hr : M.envP Γ ρ ρ' ρ ρ' r) :
    ∃ w, Eval (M.realize P (.tmEq Γ t u A) d) r w ∧
      M.HP A.sym (M.base.evL ρ A.args) (M.base.evL ρ' A.args) (M.base.ev ρ t) (M.base.ev ρ' u) w :=
  realize_sound hP hM d h ρ ρ' r hr

/-- Every derivable judgement is realized. -/
theorem rsound {P : Pres} (hP : P.scoped = true) (hM : M.IsFModel P) {J : Judgement}
    (h : Derivable P J) : ∃ e, M.RHolds J e := by
  obtain ⟨d, hd⟩ := check_complete h
  exact ⟨_, realize_sound hP hM d hd⟩

/-! ## Transport along paths of environments -/

/-- **A derivable sort transports.** If the checker accepts `d` as a
derivation of `Γ ⊢ A`, then along every path `r` of environments `ρ ⇝ ρ'` and
for every element `x` of `A ρ`, the realizer of `d` computes a path `q` of the
arguments of `A`, and the transport `liftR` of `A`'s symbol moves `x` to an
element `y` of `A ρ'`, with a path `p` from `x` to `y` over `q`. -/
theorem realize_transport {P : Pres} (hP : P.scoped = true) (hM : M.IsFModel P) {Γ : Ctx}
    {A : Srt} {Δ : Ctx} (hS : P[A.sym]? = some (.sort Δ)) {d : Deriv}
    (h : check P (.sort Γ A) d = true) (ρ ρ' : List Tree) (r : Tree)
    (hr : M.envP Γ ρ ρ' ρ ρ' r) (x : Tree) (hx : M.rel A.sym (M.base.evL ρ A.args) x x) :
    ∃ q y p, Eval (M.realize P (.sort Γ A) d) r q ∧
      Eval (M.liftR A.sym) (.fork q x) (.fork y p) ∧
      M.Pa A.sym (M.base.evL ρ A.args) (M.base.evL ρ' A.args) q x y p ∧
      M.rel A.sym (M.base.evL ρ' A.args) y y := by
  obtain ⟨q, hq, hA⟩ := realize_sound hP hM d h ρ ρ' r hr
  have hdecl := hM.decl _ _ hS
  simp only [DeclF] at hdecl
  obtain ⟨y, p, hl, hp⟩ := hdecl.2.1 _ _ q x hA hx
  exact ⟨q, y, p, hq, hl, hp, (hM.mem _ _ _ _ _ _ _ hp).2⟩

/-- **Transport is unique up to a realized path**, in a weak sense: connected
over some loop of arguments, not unique over an identity path. Two transports `y`, `y'` of
one element `x` along paths `q`, `q'` of arguments with the same ends are
joined by a path computed by the realizers: the inverse of the first, then the
second. -/
theorem lift_unique {P : Pres} (hM : M.IsFModel P) {S : Nat} {as bs : List Tree}
    {q q' p p' : Tree} {x y y' : Tree}
    (hq : M.Ar S as bs q) (hp : M.Pa S as bs q x y p)
    (hq' : M.Ar S as bs q') (hp' : M.Pa S as bs q' x y' p') :
    ∃ v w, Eval (M.symR S) (.fork q p) v ∧ Eval (M.transR S) (.fork v (.fork q' p')) w ∧
      M.HP S bs bs y y' w := by
  obtain ⟨v, hv, hV⟩ := hM.symm S as bs x y _ (M.HP_intro hq hp)
  obtain ⟨w, hw, hW⟩ := hM.trans S bs as bs y x y' v _ hV (M.HP_intro hq' hp')
  exact ⟨v, w, hv, hw, hW⟩

/-- **Transport composes up to a realized path** (not functoriality: there is
no specified composition or identity on argument paths). Transporting `x` along
`q₁ : as ⇝ bs` and then along `q₂ : bs ⇝ cs` gives an element `z` joined to `x`
by the composite path `w` (a transport along a composite path of arguments);
and any transport `z'` of `x` along any path `q₃ : as ⇝ cs` is joined to `z`
by a realized path. -/
theorem lift_comp {P : Pres} (hM : M.IsFModel P) {S : Nat} {Δ : Ctx}
    (hS : P[S]? = some (.sort Δ)) {as bs cs : List Tree} {q₁ q₂ q₃ : Tree} {x : Tree}
    (h₁ : M.Ar S as bs q₁) (h₂ : M.Ar S bs cs q₂) (h₃ : M.Ar S as cs q₃)
    (hx : M.rel S as x x) :
    ∃ y p z p' w, Eval (M.liftR S) (.fork q₁ x) (.fork y p) ∧
      Eval (M.liftR S) (.fork q₂ y) (.fork z p') ∧
      Eval (M.transR S) (.fork (.fork q₁ p) (.fork q₂ p')) w ∧ M.HP S as cs x z w ∧
      ∀ z' p'', Eval (M.liftR S) (.fork q₃ x) (.fork z' p'') →
        ∃ w', M.HP S cs cs z z' w' := by
  have hdecl := hM.decl _ _ hS
  simp only [DeclF] at hdecl
  obtain ⟨y, p, hl1, hp1⟩ := hdecl.2.1 _ _ q₁ x h₁ hx
  have hy := (hM.mem _ _ _ _ _ _ _ hp1).2
  obtain ⟨z, p', hl2, hp2⟩ := hdecl.2.1 _ _ q₂ y h₂ hy
  obtain ⟨w, hw, hW⟩ := hM.trans S as bs cs x y z _ _ (M.HP_intro h₁ hp1) (M.HP_intro h₂ hp2)
  refine ⟨y, p, z, p', w, hl1, hl2, hw, hW, ?_⟩
  intro z' p'' hl3
  obtain ⟨z'', p''', hl3', hp3⟩ := hdecl.2.1 _ _ q₃ x h₃ hx
  have e := Eval.det hl3 hl3'
  injection e with ez ep
  subst ez
  obtain ⟨v, -, hV⟩ := hM.symm S as cs x z w hW
  obtain ⟨w', -, hW'⟩ := hM.trans S cs as cs z x _ v _ hV (M.HP_intro h₃ hp3)
  exact ⟨w', hW'⟩

end GprModel

end Gat
end TreeCalculus
