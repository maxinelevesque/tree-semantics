/-
# Generalized algebraic theories: realized models and soundness with realizers

Phase 2b of internalizing GATs in tree calculus: models whose equality is
proof relevant and realized by trees, in the style of the objects of the
realizability topos (`RObj`: an equality predicate `E x y a` valued in sets of
trees), and soundness *with realizers*: from a checked derivation of a
judgement, a Lean function computes one tree that realizes the judgement
uniformly in the environment.

**Realized models.** A `GrModel V` has, for every sort symbol `S` and list of
argument values `as`, a realized equality `E S as x y a` (`a` realizes
`x = y` in the sort `S as`), and operations `op` on values, as `Model` does.
It also carries realizer *data*, trees chosen once and for all:
* `symR S` and `transR S` realize symmetry and transitivity of `E S`,
  uniformly in the arguments and the elements;
* `declR k` realizes the condition of the `k`-th declaration: for an
  operation, a tree turning a realizer of equality of argument lists into a
  realizer of equality of results; for an axiom, a tree turning a realizer of
  an environment into a realizer of the equation; for a sort symbol or a sort
  axiom, a pair `fork fwd bwd` of transports.

Environments are realized entrywise by nested pairs: `argsE Δ η xs ys r` says
`r = fork a₀ (fork a₁ …)` with `aᵢ` realizing `xsᵢ = ysᵢ` in the `i`-th sort
of `Δ` evaluated at `η`; `argsE Γ ρ ρ ρ' r` is a realizer of `ρ = ρ'` in `Γ`.
`IsRModel P M` asks that the realizer data meet their specifications.

**What is realized** (`RHolds`). For a tree `e`:
* `Γ ⊢ t : A`: `e` maps every realizer `r` of `ρ = ρ'` in `Γ` to a realizer
  of `⟦t⟧ρ = ⟦t⟧ρ'` in `⟦A⟧ρ`;
* `Γ ⊢ t = u : A`: `e` maps every realizer `r` of `ρ = ρ` in `Γ` to a
  realizer of `⟦t⟧ρ = ⟦u⟧ρ` in `⟦A⟧ρ`;
* `Γ ⊢ A = B` and `Γ ⊢ A`: `e = fork fwd bwd`, two transports, applied to
  `fork r a`;
* `args`, `argsEq`: as for terms, entrywise, with a nested pair as result.

* `GrModel`, `GrModel.argsE`, **`GrModel.IsRModel`**, `GrModel.DeclR`, `GrModel.RHolds`
* `GrModel.argsE_subst`, `GrModel.sE_subst`   substitution, with realizers unchanged
* `grProjT`, `GrModel.argsE_get`; `GrModel.leftT`, `GrModel.argsE_left`
                                  projections from realized environments; a realizer of
                                  `ρ = ρ'` gives one of `ρ = ρ` (symmetry, then transitivity,
                                  entrywise)
* **`GrModel.realize`**           the realizer of a derivation: a structural recursion on
                                  derivation trees, mirroring the checker `check`
* **`GrModel.realize_sound`**     **if `check P J d = true` then `realize P J d` realizes `J`**
* **`GrModel.realize_tmEq`**      the equational case spelled out
* `GrModel.rsound`               every derivable judgement is realized
* `GrModel.toModel`, **`GrModel.toModel_isModel`**   forgetting realizers gives a PER model
* `Model.grToR`, **`Model.grToR_isRModel`**   every PER model is a realized model with
                                  trivial realizers; so realized models generalize `Model`

Not proved here. The realizer is computed by a Lean function on derivation
trees (`realize`), not by a tree: compiling `realize` to a tree via `fo_exact`
needs codes of presentations, judgements and derivations as trees and the
realizer data of the model as trees, and is not done. Realizers of contexts
(`⊢ Γ`, telescopes) are not tracked: only their judgements' consequences are.
Realized equality on the *arguments* of a dependent sort is not part of the
interpretation: `E S as` depends on the Lean values `as`, and sort symbols
transport along realized equality of argument lists (`declR` for `sort`).
This is the PER-style reading of dependent sorts; the fibred reading (a sort
as an object over the object of its arguments in the topos) is not given.
-/
import TreeCalculus.GatModel
import TreeCalculus.ToposCore

namespace TreeCalculus
namespace Gat

open Tree

universe u

/-- Trees are inhabited by the leaf; it is the value of a variable outside the
environment. -/
instance grInhabitedTree : Inhabited Tree := ⟨Tree.leaf⟩

/-- The first component of a pair of trees (a leaf otherwise). -/
def grFst : Tree → Tree
  | .fork a _ => a
  | _ => .leaf

/-- The second component of a pair of trees (a leaf otherwise). -/
def grSnd : Tree → Tree
  | .fork _ b => b
  | _ => .leaf

@[simp] theorem grFst_fork (a b : Tree) : grFst (.fork a b) = a := rfl
@[simp] theorem grSnd_fork (a b : Tree) : grSnd (.fork a b) = b := rfl

/-- The `i`-th entry of a nested pair `fork a₀ (fork a₁ …)`. -/
def grProjT : Nat → Tree
  | 0 => fstT
  | i + 1 => compT (grProjT i) sndT

/-! ## Realized models -/

/-- **A realized model over a universe `V`.** `E S as x y a`: the tree `a`
realizes the equality of `x` and `y` in the sort symbol `S` at the argument
values `as`. `op` interprets operation symbols. The remaining fields are
realizer data: `symR S`, `transR S` for symmetry and transitivity of `E S`, and
`declR k` for the condition of the `k`-th declaration (see `DeclR`). -/
structure GrModel (V : Type u) where
  E : Nat → List V → V → V → Tree → Prop
  op : Nat → List V → V
  symR : Nat → Tree
  transR : Nat → Tree
  declR : Nat → Tree

namespace GrModel

variable {V : Type u}

/-- **Left environments.** `leftT Δ` turns a realizer of `xs = ys` (entrywise
in `Δ`) into a realizer of `xs = xs`: on each entry, symmetry and then
transitivity. -/
def leftT (M : GrModel V) : Ctx → Tree
  | [] => idT
  | A :: Δ => pairT (compT (M.transR A.sym) (pairT fstT (compT (M.symR A.sym) fstT)))
      (compT (leftT M Δ) sndT)

/-- **The realizer of a derivation.** A structural recursion on the derivation
tree, following `check`: each rule combines the realizers of its premises,
the realizer data of the model, projections and pairing. -/
def realize (M : GrModel V) (P : Pres) (J : Judgement) : Deriv → Tree
  | .teleNil => .leaf
  | .teleCons _ _ => .leaf
  | .sortSym dσ => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) =>
        let e := realize M P (.args Γ σ σ Δ) dσ
        .fork (compT (grFst (M.declR S)) (pairT (compT e fstT) sndT))
          (compT (grSnd (M.declR S)) (pairT (compT e fstT) sndT))
      | _ => .leaf
    | _ => .leaf
  | .var _ => match J with
    | .tm _ (.var i) _ => grProjT i
    | _ => .leaf
  | .op dσ => match J with
    | .tm Γ (.op f σ) _ => match P[f]? with
      | some (.op Δ _) => compT (M.declR f) (realize M P (.args Γ σ σ Δ) dσ)
      | _ => .leaf
    | _ => .leaf
  | .conv A dt dAB => match J with
    | .tm Γ t B => compT (grFst (realize M P (.sortEq Γ A B) dAB))
        (pairT (M.leftT Γ) (realize M P (.tm Γ t A) dt))
    | _ => .leaf
  | .refl dt => match J with
    | .tmEq Γ t _ A => realize M P (.tm Γ t A) dt
    | _ => .leaf
  | .symm d => match J with
    | .tmEq Γ t u A => compT (M.symR A.sym) (realize M P (.tmEq Γ u t A) d)
    | _ => .leaf
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A => compT (M.transR A.sym)
        (pairT (realize M P (.tmEq Γ t u A) d1) (realize M P (.tmEq Γ u v A) d2))
    | _ => .leaf
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B => compT (grFst (realize M P (.sortEq Γ A B) dAB))
        (pairT idT (realize M P (.tmEq Γ t u A) d))
    | _ => .leaf
  | .opCong d => match J with
    | .tmEq Γ (.op f σ) (.op _ τ) _ => match P[f]? with
      | some (.op Δ _) => compT (M.declR f) (realize M P (.argsEq Γ σ σ τ Δ) d)
      | _ => .leaf
    | _ => .leaf
  | .ax k σ dσ => match J with
    | .tmEq Γ _ _ _ => match P[k]? with
      | some (.ax Δ _ _ _) => compT (M.declR k) (realize M P (.args Γ σ σ Δ) dσ)
      | _ => .leaf
    | _ => .leaf
  | .sortRefl _ => .fork sndT sndT
  | .sortSymm d => match J with
    | .sortEq Γ A B =>
      let e := realize M P (.sortEq Γ B A) d
      .fork (grSnd e) (grFst e)
    | _ => .leaf
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C =>
      let e1 := realize M P (.sortEq Γ A B) d1
      let e2 := realize M P (.sortEq Γ B C) d2
      .fork (compT (grFst e2) (pairT fstT (grFst e1))) (compT (grSnd e1) (pairT fstT (grSnd e2)))
    | _ => .leaf
  | .sortCong d => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨_, τ⟩ => match P[S]? with
      | some (.sort Δ) =>
        let e := realize M P (.argsEq Γ σ σ τ Δ) d
        .fork (compT (grFst (M.declR S)) (pairT (compT e fstT) sndT))
          (compT (grSnd (M.declR S)) (pairT (compT e fstT) sndT))
      | _ => .leaf
    | _ => .leaf
  | .sortAx k σ dσ => match J with
    | .sortEq Γ _ _ => match P[k]? with
      | some (.sortAx Δ _ _) =>
        let e := realize M P (.args Γ σ σ Δ) dσ
        .fork (compT (grFst (M.declR k)) (pairT (compT e fstT) sndT))
          (compT (grSnd (M.declR k)) (pairT (compT e fstT) sndT))
      | _ => .leaf
    | _ => .leaf
  | .argsNil _ => idT
  | .argsCons d ds => match J with
    | .args Γ σ (t :: ts) (A :: Δ) =>
      pairT (realize M P (.tm Γ t (A.subst σ)) d) (realize M P (.args Γ σ ts Δ) ds)
    | _ => .leaf
  | .argsEqNil _ => idT
  | .argsEqCons d ds => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      pairT (realize M P (.tmEq Γ s t (A.subst σ)) d) (realize M P (.argsEq Γ σ ss ts Δ) ds)
    | _ => .leaf

/-- The PER model underneath: two values are related when some tree realizes
their equality. Terms are evaluated in it (`M.toModel.ev`). -/
def toModel (M : GrModel V) : Model V where
  rel S as x y := ∃ a, M.E S as x y a
  op := M.op

@[simp] theorem toModel_op (M : GrModel V) : M.toModel.op = M.op := rfl

variable [Inhabited V] (M : GrModel V)

/-- Realized equality in a sort expression, at an environment. -/
abbrev sE (A : Srt) (ρ : List V) (x y : V) (a : Tree) : Prop :=
  M.E A.sym (M.toModel.evL ρ A.args) x y a

/-- **Realized equality of argument lists.** `argsE Δ η xs ys r`: `r` is a
nested pair `fork a₀ (fork a₁ …)` whose `i`-th entry realizes the equality of
the `i`-th entries of `xs` and `ys` in the `i`-th sort of `Δ` evaluated at
`η`. A realizer of `ρ = ρ'` in a context `Γ` is one of `argsE Γ ρ ρ ρ'`. -/
def argsE : Ctx → List V → List V → List V → Tree → Prop
  | [], _, [], [], _ => True
  | A :: Δ, η, x :: xs, y :: ys, r =>
      ∃ a r', r = .fork a r' ∧ M.sE A η x y a ∧ argsE Δ η xs ys r'
  | _, _, _, _, _ => False

@[simp] theorem argsE_nil (η xs ys : List V) (r : Tree) :
    M.argsE [] η xs ys r ↔ xs = [] ∧ ys = [] := by
  cases xs <;> cases ys <;> simp [argsE]

theorem argsE_cons (A : Srt) (Δ : Ctx) (η xs ys : List V) (r : Tree) :
    M.argsE (A :: Δ) η xs ys r ↔ ∃ x xs' y ys' a r', xs = x :: xs' ∧ ys = y :: ys' ∧
      r = .fork a r' ∧ M.sE A η x y a ∧ M.argsE Δ η xs' ys' r' := by
  cases xs with
  | nil => cases ys <;> simp [argsE]
  | cons x xs =>
    cases ys with
    | nil => simp [argsE]
    | cons y ys =>
      simp only [argsE]
      constructor
      · rintro ⟨a, r', h1, h2, h3⟩
        exact ⟨x, xs, y, ys, a, r', rfl, rfl, h1, h2, h3⟩
      · rintro ⟨x', xs', y', ys', a, r', h1, h2, h3, h4, h5⟩
        cases h1; cases h2
        exact ⟨a, r', h3, h4, h5⟩

theorem argsE_cons_cons (A : Srt) (Δ : Ctx) (η : List V) (x y : V) (xs ys : List V) (a r : Tree) :
    M.argsE (A :: Δ) η (x :: xs) (y :: ys) (.fork a r) ↔ M.sE A η x y a ∧ M.argsE Δ η xs ys r := by
  rw [argsE_cons]
  constructor
  · rintro ⟨x', xs', y', ys', a', r', h1, h2, h3, h4, h5⟩
    cases h1; cases h2; cases h3
    exact ⟨h4, h5⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, h1, h2⟩

theorem argsE_length {η : List V} : ∀ {Δ : Ctx} {xs ys : List V} {r : Tree},
    M.argsE Δ η xs ys r → xs.length = Δ.length ∧ ys.length = Δ.length
  | [], _, _, _, h => by
    rw [argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _ :: _, _, _, _, h => by
    rw [argsE_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, _, h⟩ := h
    have := argsE_length h
    simp [this.1, this.2]

/-- Realized equality in a substituted sort is realized equality in the sort,
at the values of the substitution. -/
theorem sE_subst (ρ : List V) (σ : List Tm) (A : Srt) (h : A.scoped σ.length = true)
    (x y : V) (a : Tree) :
    M.sE (A.subst σ) ρ x y a = M.sE A (M.toModel.evL ρ σ) x y a := by
  simp only [sE, Srt.subst]
  rw [Model.evL_substL M.toModel ρ σ A.args h]

theorem argsE_subst (ρ : List V) (σ : List Tm) : ∀ (Δ : Ctx) (xs ys : List V) (r : Tree),
    Ctx.scoped σ.length Δ = true →
    (M.argsE (Δ.map (Srt.subst σ)) ρ xs ys r ↔ M.argsE Δ (M.toModel.evL ρ σ) xs ys r)
  | [], xs, ys, r, _ => by simp
  | A :: Δ, xs, ys, r, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    have ih : ∀ xs ys r, M.argsE (Δ.map (Srt.subst σ)) ρ xs ys r ↔
        M.argsE Δ (M.toModel.evL ρ σ) xs ys r := fun xs ys r => argsE_subst ρ σ Δ xs ys r h.2
    simp only [List.map_cons, argsE_cons, ih, M.sE_subst ρ σ A h.1]

/-- From the realizer of a substitution `σ` into `Δ` (the premise of the
symbol, operation and axiom rules): `σ` has the length of `Δ`, and the
realizer is one of an environment of `Δ`. -/
theorem argsE_of_subst {Δ : Ctx} {σ : List Tm} {ρ ys : List V} {r : Tree}
    (hD : Ctx.scoped Δ.length Δ = true)
    (h : M.argsE (Δ.map (Srt.subst σ)) ρ (M.toModel.evL ρ σ) ys r) :
    M.argsE Δ (M.toModel.evL ρ σ) (M.toModel.evL ρ σ) ys r ∧ σ.length = Δ.length := by
  have hl := (M.argsE_length h).1
  simp only [Model.evL_length, List.length_map] at hl
  rw [← hl] at hD
  exact ⟨(M.argsE_subst ρ σ Δ _ _ _ hD).1 h, hl⟩

/-- Projection of the `i`-th entry of a realized environment. -/
theorem argsE_get {η : List V} : ∀ {Δ : Ctx} {xs ys : List V} {r : Tree} {i : Nat} {A : Srt},
    M.argsE Δ η xs ys r → Δ[i]? = some A →
    ∃ b, Eval (grProjT i) r b ∧ M.sE A η (xs.getD i default) (ys.getD i default) b
  | [], _, _, _, _, _, _, hA => by simp at hA
  | _ :: _, _, _, _, 0, _, h, hA => by
    simp at hA
    subst hA
    rw [argsE_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, ha, _⟩ := h
    exact ⟨a, fstT_eval _ _, by simpa using ha⟩
  | _ :: _, _, _, _, i + 1, _, h, hA => by
    simp at hA
    rw [argsE_cons] at h
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, _, h⟩ := h
    obtain ⟨b, hb, hB⟩ := argsE_get h hA
    exact ⟨b, compT_eval (sndT_eval _ _) hb, by simpa using hB⟩

/-! ## Model conditions and what a judgement realizes -/

/-- What the realizer `declR k` of the `k`-th declaration `D` must do:
* a sort symbol `S` (`k = S`) with arguments `Δ`: `declR k = fork fwd bwd`, and
  given a realizer `r` of `η = η'` in `Δ`, `fwd` turns `fork r a` with `a` a
  realizer of `x = y` in `S η` into one in `S η'`, and `bwd` goes back;
* an operation: `declR k` turns a realizer of `η = η'` in `Δ` into one of
  `op k η = op k η'` in the result sort;
* an axiom `Δ ⊢ l = r : A`: `declR k` turns a realizer of `η = η` in `Δ` into
  one of `⟦l⟧η = ⟦r⟧η` in `⟦A⟧η`;
* a sort axiom `Δ ⊢ A = B`: `declR k = fork fwd bwd`, transports between
  `⟦A⟧η` and `⟦B⟧η` given a realizer of `η = η` in `Δ`. -/
def DeclR (k : Nat) : Decl → Prop
  | .sort Δ =>
    (∀ η η' r, M.argsE Δ η η η' r → ∀ x y a, M.E k η x y a →
      ∃ b, Eval (grFst (M.declR k)) (.fork r a) b ∧ M.E k η' x y b) ∧
    (∀ η η' r, M.argsE Δ η η η' r → ∀ x y a, M.E k η' x y a →
      ∃ b, Eval (grSnd (M.declR k)) (.fork r a) b ∧ M.E k η x y b)
  | .op Δ B => ∀ η η' r, M.argsE Δ η η η' r →
      ∃ b, Eval (M.declR k) r b ∧ M.sE B η (M.op k η) (M.op k η') b
  | .ax Δ l r A => ∀ η e, M.argsE Δ η η η e →
      ∃ b, Eval (M.declR k) e b ∧ M.sE A η (M.toModel.ev η l) (M.toModel.ev η r) b
  | .sortAx Δ A B =>
    (∀ η e, M.argsE Δ η η η e → ∀ x y a, M.sE A η x y a →
      ∃ b, Eval (grFst (M.declR k)) (.fork e a) b ∧ M.sE B η x y b) ∧
    (∀ η e, M.argsE Δ η η η e → ∀ x y a, M.sE B η x y a →
      ∃ b, Eval (grSnd (M.declR k)) (.fork e a) b ∧ M.sE A η x y b)

/-- **`M` is a realized model of `P`**: its realizer data realize symmetry and
transitivity of every sort, uniformly, and the condition of every
declaration. -/
structure IsRModel (P : Pres) (M : GrModel V) : Prop where
  symm : ∀ S as x y a, M.E S as x y a → ∃ b, Eval (M.symR S) a b ∧ M.E S as y x b
  trans : ∀ S as x y z a b, M.E S as x y a → M.E S as y z b →
    ∃ c, Eval (M.transR S) (.fork a b) c ∧ M.E S as x z c
  decl : ∀ k D, P[k]? = some D → M.DeclR k D

/-- **What a tree realizes**, for each judgement form (see the module
docstring). Realizers of environments are nested pairs (`argsE`); sort
judgements and sort equations are realized by pairs `fork fwd bwd`. -/
def RHolds : Judgement → Tree → Prop
  | .tele _ _, _ => True
  | .sort Γ A, e =>
    (∀ ρ ρ' r, M.argsE Γ ρ ρ ρ' r → ∀ x y a, M.sE A ρ x y a →
      ∃ b, Eval (grFst e) (.fork r a) b ∧ M.sE A ρ' x y b) ∧
    (∀ ρ ρ' r, M.argsE Γ ρ ρ ρ' r → ∀ x y a, M.sE A ρ' x y a →
      ∃ b, Eval (grSnd e) (.fork r a) b ∧ M.sE A ρ x y b)
  | .tm Γ t A, e => ∀ ρ ρ' r, M.argsE Γ ρ ρ ρ' r →
      ∃ b, Eval e r b ∧ M.sE A ρ (M.toModel.ev ρ t) (M.toModel.ev ρ' t) b
  | .tmEq Γ t u A, e => ∀ ρ r, M.argsE Γ ρ ρ ρ r →
      ∃ b, Eval e r b ∧ M.sE A ρ (M.toModel.ev ρ t) (M.toModel.ev ρ u) b
  | .sortEq Γ A B, e =>
    (∀ ρ r, M.argsE Γ ρ ρ ρ r → ∀ x y a, M.sE A ρ x y a →
      ∃ b, Eval (grFst e) (.fork r a) b ∧ M.sE B ρ x y b) ∧
    (∀ ρ r, M.argsE Γ ρ ρ ρ r → ∀ x y a, M.sE B ρ x y a →
      ∃ b, Eval (grSnd e) (.fork r a) b ∧ M.sE A ρ x y b)
  | .args Γ σ ts Δ, e => ∀ ρ ρ' r, M.argsE Γ ρ ρ ρ' r →
      ∃ b, Eval e r b ∧ M.argsE (Δ.map (Srt.subst σ)) ρ (M.toModel.evL ρ ts) (M.toModel.evL ρ' ts) b
  | .argsEq Γ σ ss ts Δ, e => ∀ ρ r, M.argsE Γ ρ ρ ρ r →
      ∃ b, Eval e r b ∧ M.argsE (Δ.map (Srt.subst σ)) ρ (M.toModel.evL ρ ss) (M.toModel.evL ρ ts) b

variable {M}

/-- A realizer of `xs = ys` gives one of `xs = xs`, by `leftT`. -/
theorem argsE_left {P : Pres} (hM : M.IsRModel P) {η : List V} :
    ∀ {Δ : Ctx} {xs ys : List V} {r : Tree},
    M.argsE Δ η xs ys r → ∃ r', Eval (M.leftT Δ) r r' ∧ M.argsE Δ η xs xs r'
  | [], xs, ys, r, h => by
    rw [argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, idT_eval r, by simp⟩
  | A :: Δ, _, _, _, h => by
    rw [argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    obtain ⟨b, hb, hyx⟩ := hM.symm _ _ _ _ _ ha
    obtain ⟨c, hc, hxx⟩ := hM.trans _ _ _ _ _ _ _ ha hyx
    obtain ⟨r', hr', h'⟩ := argsE_left hM h
    refine ⟨.fork c r', ?_, (M.argsE_cons_cons _ _ _ _ _ _ _ _ _).2 ⟨hxx, h'⟩⟩
    exact pairT_eval (compT_eval (pairT_eval (fstT_eval _ _) (compT_eval (fstT_eval _ _) hb)) hc)
      (compT_eval (sndT_eval _ _) hr')

/-! ## Soundness with realizers -/

/-- **Soundness with realizers.** In a scoped presentation, for a realized
model, if the checker accepts `d` as a derivation of `J` then the tree
`realize P J d` realizes `J`. -/
theorem realize_sound {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) :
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
      simp only [realize, hS, RHolds, grFst_fork, grSnd_fork]
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have hdecl := hM.decl S _ hS
      simp only [DeclR] at hdecl
      constructor
      · intro ρ ρ' r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
        obtain ⟨hargs, -⟩ := M.argsE_of_subst hD hargs
        obtain ⟨c, hc, hE⟩ := hdecl.1 _ _ b hargs x y a ha
        exact ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, hE⟩
      · intro ρ ρ' r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ ρ' r hr
        obtain ⟨hargs, -⟩ := M.argsE_of_subst hD hargs
        obtain ⟨c, hc, hE⟩ := hdecl.2 _ _ b hargs x y a ha
        exact ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, hE⟩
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
      obtain ⟨b, hb, hE⟩ := M.argsE_get hr hB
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
      obtain ⟨hargs, hlen⟩ := M.argsE_of_subst hD.1 hargs
      obtain ⟨c, hc, hE⟩ := hM.decl f _ hf _ _ b hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [← hlen] at hD
      rw [M.sE_subst ρ σ B hD.2]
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
    obtain ⟨r', hr', hl⟩ := argsE_left hM hr
    obtain ⟨b, hb, hE⟩ := ht ρ ρ' r hr
    obtain ⟨c, hc, hE'⟩ := hAB.1 ρ r' hl _ _ b hE
    exact ⟨c, compT_eval (pairT_eval hr' hb) hc, hE'⟩
  | refl dt ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have ht := ih h
    simp only [RHolds] at ht
    simp only [realize, RHolds]
    intro ρ r hr
    exact ht ρ ρ r hr
  | symm d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    have h' := ih h
    simp only [RHolds] at h'
    simp only [realize, RHolds]
    intro ρ r hr
    obtain ⟨b, hb, hE⟩ := h' ρ r hr
    obtain ⟨c, hc, hE'⟩ := hM.symm _ _ _ _ _ hE
    exact ⟨c, compT_eval hb hc, hE'⟩
  | trans u d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1
    have h2 := ih2 h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds]
    intro ρ r hr
    obtain ⟨b1, hb1, hE1⟩ := h1 ρ r hr
    obtain ⟨b2, hb2, hE2⟩ := h2 ρ r hr
    obtain ⟨c, hc, hE⟩ := hM.trans _ _ _ _ _ _ _ hE1 hE2
    exact ⟨c, compT_eval (pairT_eval hb1 hb2) hc, hE⟩
  | convEq A d dAB ih ihAB =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    have hd := ih h.1
    have hAB := ihAB h.2
    simp only [RHolds] at hd hAB
    simp only [realize, RHolds]
    intro ρ r hr
    obtain ⟨b, hb, hE⟩ := hd ρ r hr
    obtain ⟨c, hc, hE'⟩ := hAB.1 ρ r hr _ _ b hE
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
      simp only [RHolds] at h'
      simp only [realize, hf, RHolds]
      have hD := Pres.scoped_get hP hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ r hr
      obtain ⟨b, hb, hargs⟩ := h' ρ r hr
      obtain ⟨hargs, hlen⟩ := M.argsE_of_subst hD.1 hargs
      obtain ⟨c, hc, hE⟩ := hM.decl f _ hf _ _ b hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [← hlen] at hD
      rw [M.sE_subst ρ σ B hD.2]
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
      intro ρ e he
      obtain ⟨b, hb, hargs⟩ := h' ρ ρ e he
      obtain ⟨hargs, hlen⟩ := M.argsE_of_subst hD.1.1.1 hargs
      obtain ⟨c, hc, hE⟩ := hM.decl k _ hk _ b hargs
      refine ⟨c, compT_eval hb hc, ?_⟩
      rw [← hlen] at hD
      rw [M.sE_subst ρ σ B hD.2, Model.ev_subst M.toModel ρ σ l hD.1.1.2,
        Model.ev_subst M.toModel ρ σ r hD.1.2]
      exact hE
    · simp at h
  | sortRefl d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, -⟩ := h
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    exact ⟨fun _ r _ _ _ a ha => ⟨a, sndT_eval r a, ha⟩,
      fun _ r _ _ _ a ha => ⟨a, sndT_eval r a, ha⟩⟩
  | sortSymm d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    have h' := ih h
    simp only [RHolds] at h'
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    exact ⟨h'.2, h'.1⟩
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1
    have h2 := ih2 h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds, grFst_fork, grSnd_fork]
    constructor
    · intro ρ r hr x y a ha
      obtain ⟨b, hb, hB⟩ := h1.1 ρ r hr x y a ha
      obtain ⟨c, hc, hC⟩ := h2.1 ρ r hr x y b hB
      exact ⟨c, compT_eval (pairT_eval (fstT_eval _ _) hb) hc, hC⟩
    · intro ρ r hr x y a ha
      obtain ⟨b, hb, hB⟩ := h2.2 ρ r hr x y a ha
      obtain ⟨c, hc, hC⟩ := h1.2 ρ r hr x y b hB
      exact ⟨c, compT_eval (pairT_eval (fstT_eval _ _) hb) hc, hC⟩
  | sortCong d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS =>
      have h' := ih h
      simp only [RHolds] at h'
      simp only [realize, hS, RHolds, grFst_fork, grSnd_fork]
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have hdecl := hM.decl S _ hS
      simp only [DeclR] at hdecl
      constructor
      · intro ρ r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ r hr
        obtain ⟨hargs, -⟩ := M.argsE_of_subst hD hargs
        obtain ⟨c, hc, hE⟩ := hdecl.1 _ _ b hargs x y a ha
        exact ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, hE⟩
      · intro ρ r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ r hr
        obtain ⟨hargs, -⟩ := M.argsE_of_subst hD hargs
        obtain ⟨c, hc, hE⟩ := hdecl.2 _ _ b hargs x y a ha
        exact ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, hE⟩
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
      simp only [DeclR] at hdecl
      constructor
      · intro ρ r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ ρ r hr
        obtain ⟨hargs, hlen⟩ := M.argsE_of_subst hD.1.1 hargs
        rw [← hlen] at hD
        rw [M.sE_subst ρ σ A' hD.1.2] at ha
        obtain ⟨c, hc, hE⟩ := hdecl.1 _ b hargs x y a ha
        refine ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, ?_⟩
        rw [M.sE_subst ρ σ B' hD.2]
        exact hE
      · intro ρ r hr x y a ha
        obtain ⟨b, hb, hargs⟩ := h' ρ ρ r hr
        obtain ⟨hargs, hlen⟩ := M.argsE_of_subst hD.1.1 hargs
        rw [← hlen] at hD
        rw [M.sE_subst ρ σ B' hD.2] at ha
        obtain ⟨c, hc, hE⟩ := hdecl.2 _ b hargs x y a ha
        refine ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hb) (sndT_eval _ _)) hc, ?_⟩
        rw [M.sE_subst ρ σ A' hD.1.2]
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
    exact (M.argsE_cons_cons _ _ _ _ _ _ _ _ _).2 ⟨hE, hs⟩
  | argsEqNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    simp only [realize, RHolds]
    intro ρ r _
    exact ⟨r, idT_eval r, by simp⟩
  | argsEqCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    have h1 := ih h.1
    have h2 := ihs h.2
    simp only [RHolds] at h1 h2
    simp only [realize, RHolds]
    intro ρ r hr
    obtain ⟨b, hb, hE⟩ := h1 ρ r hr
    obtain ⟨c, hc, hs⟩ := h2 ρ r hr
    refine ⟨.fork b c, pairT_eval hb hc, ?_⟩
    simp only [List.map_cons, Model.evL_cons]
    exact (M.argsE_cons_cons _ _ _ _ _ _ _ _ _).2 ⟨hE, hs⟩

/-- **Soundness with realizers, for equations.** If the checker accepts `d` as
a derivation of `Γ ⊢ t = u : A`, then the one tree `realize P (Γ ⊢ t = u : A) d`
maps every realizer of an environment `ρ` of `Γ` (a realizer of `ρ = ρ`) to a
realizer of `⟦t⟧ρ = ⟦u⟧ρ` in `⟦A⟧ρ`. -/
theorem realize_tmEq {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) {Γ : Ctx}
    {t u : Tm} {A : Srt} {d : Deriv} (h : check P (.tmEq Γ t u A) d = true)
    (ρ : List V) (r : Tree) (hr : M.argsE Γ ρ ρ ρ r) :
    ∃ b, Eval (M.realize P (.tmEq Γ t u A) d) r b ∧
      M.E A.sym (M.toModel.evL ρ A.args) (M.toModel.ev ρ t) (M.toModel.ev ρ u) b :=
  realize_sound hP hM d h ρ r hr

/-- Every derivable judgement is realized (by `realize`, at an accepted
derivation, which exists by `check_complete`). -/
theorem rsound {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) {J : Judgement}
    (h : Derivable P J) : ∃ e, M.RHolds J e := by
  obtain ⟨d, hd⟩ := check_complete h
  exact ⟨_, realize_sound hP hM d hd⟩

/-! ## Realized models and PER models -/

theorem argsRel_iff (η : List V) : ∀ (Δ : Ctx) (xs ys : List V),
    M.toModel.argsRel Δ η xs ys ↔ ∃ r, M.argsE Δ η xs ys r
  | [], xs, ys => by
    cases xs <;> cases ys <;> simp [Model.argsRel]
  | A :: Δ, xs, ys => by
    cases xs with
    | nil => cases ys <;> simp [Model.argsRel, argsE]
    | cons x xs =>
      cases ys with
      | nil => simp [Model.argsRel, argsE]
      | cons y ys =>
        rw [Model.argsRel_cons_cons, argsRel_iff η Δ xs ys]
        constructor
        · rintro ⟨⟨a, ha⟩, r, hr⟩
          exact ⟨.fork a r, (M.argsE_cons_cons _ _ _ _ _ _ _ _ _).2 ⟨ha, hr⟩⟩
        · rintro ⟨r, hr⟩
          rw [argsE_cons] at hr
          obtain ⟨x', xs', y', ys', a, r', h1, h2, -, ha, hr⟩ := hr
          cases h1; cases h2
          exact ⟨⟨a, ha⟩, r', hr⟩

/-- **Forgetting realizers.** A realized model is a model with partial
equivalence relations: two values are related when some tree realizes their
equality. -/
theorem toModel_isModel {P : Pres} (hM : M.IsRModel P) : M.toModel.IsModel P where
  symm := by
    rintro S as x y ⟨a, ha⟩
    obtain ⟨b, -, hb⟩ := hM.symm _ _ _ _ _ ha
    exact ⟨b, hb⟩
  trans := by
    rintro S as x y z ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, -, hc⟩ := hM.trans _ _ _ _ _ _ _ ha hb
    exact ⟨c, hc⟩
  decl := by
    intro k D hk
    have h := hM.decl k D hk
    cases D with
    | sort Δ =>
      intro ρ ρ' hρ x y
      obtain ⟨r, hr⟩ := (argsRel_iff ρ Δ ρ ρ').1 hρ
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, -, hb⟩ := h.1 ρ ρ' r hr x y a ha
        exact ⟨b, hb⟩
      · rintro ⟨a, ha⟩
        obtain ⟨b, -, hb⟩ := h.2 ρ ρ' r hr x y a ha
        exact ⟨b, hb⟩
    | op Δ B =>
      intro ρ ρ' hρ
      obtain ⟨r, hr⟩ := (argsRel_iff ρ Δ ρ ρ').1 hρ
      obtain ⟨b, -, hb⟩ := h ρ ρ' r hr
      exact ⟨b, hb⟩
    | ax Δ l r A =>
      intro ρ hρ
      obtain ⟨e, he⟩ := (argsRel_iff ρ Δ ρ ρ).1 hρ
      obtain ⟨b, -, hb⟩ := h ρ e he
      exact ⟨b, hb⟩
    | sortAx Δ A B =>
      intro ρ hρ x y
      obtain ⟨e, he⟩ := (argsRel_iff ρ Δ ρ ρ).1 hρ
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, -, hb⟩ := h.1 ρ e he x y a ha
        exact ⟨b, hb⟩
      · rintro ⟨a, ha⟩
        obtain ⟨b, -, hb⟩ := h.2 ρ e he x y a ha
        exact ⟨b, hb⟩

end GrModel

/-! ## PER models as realized models with trivial realizers -/

/-- A tree that has a value at every argument, and whose two components are
the constant `leaf`: `△ (△ △ △) (△ △ △)`. -/
def grAnyT : Tree := .fork (.fork .leaf .leaf) (.fork .leaf .leaf)

theorem grAnyT_total (r : Tree) : ∃ b, Eval grAnyT r b := by
  cases r with
  | leaf => exact ⟨_, Eval.tleaf _ _ _⟩
  | stem u => exact ⟨_, Eval.tstem (Eval.leaf u)⟩
  | fork u v => exact ⟨_, Eval.tfork (Eval.k _ u) (Eval.leaf v)⟩

namespace Model

variable {V : Type u} [Inhabited V]

mutual
/-- Evaluation depends only on the operations. -/
theorem grEv_congr {M N : Model V} (h : M.op = N.op) (ρ : List V) : ∀ t : Tm, M.ev ρ t = N.ev ρ t
  | .var i => by simp
  | .op f ts => by
    simp only [ev_op]
    rw [h, grEvL_congr h ρ ts]
theorem grEvL_congr {M N : Model V} (h : M.op = N.op) (ρ : List V) :
    ∀ ts : List Tm, M.evL ρ ts = N.evL ρ ts
  | [] => by simp
  | t :: ts => by
    simp only [evL_cons]
    rw [grEv_congr h ρ t, grEvL_congr h ρ ts]
end

/-- A PER model as a realized model whose realizers carry no information: any
tree realizes an equality that holds, symmetry is the identity, transitivity
the first projection, and every declaration is realized by `grAnyT`. -/
def grToR (M : Model V) : GrModel V where
  E S as x y _ := M.rel S as x y
  op := M.op
  symR _ := idT
  transR _ := fstT
  declR _ := grAnyT

theorem grToR_ev (M : Model V) (ρ : List V) (t : Tm) : M.grToR.toModel.ev ρ t = M.ev ρ t :=
  grEv_congr (M := M.grToR.toModel) (N := M) rfl ρ t

theorem grToR_evL (M : Model V) (ρ : List V) (ts : List Tm) :
    M.grToR.toModel.evL ρ ts = M.evL ρ ts :=
  grEvL_congr (M := M.grToR.toModel) (N := M) rfl ρ ts

theorem grToR_argsE (M : Model V) (η : List V) : ∀ (Δ : Ctx) (xs ys : List V) (r : Tree),
    M.grToR.argsE Δ η xs ys r → M.argsRel Δ η xs ys
  | [], xs, ys, r, h => by
    rw [GrModel.argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | A :: Δ, _, _, _, h => by
    rw [GrModel.argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    rw [argsRel_cons_cons]
    refine ⟨?_, grToR_argsE M η Δ xs ys r h⟩
    simp only [GrModel.sE, grToR_evL] at ha
    exact ha

/-- **Every PER model is a realized model**, with trivial realizers. -/
theorem grToR_isRModel {P : Pres} {M : Model V} (hM : M.IsModel P) : M.grToR.IsRModel P where
  symm := fun S as x y a h => ⟨a, idT_eval a, hM.symm S as x y h⟩
  trans := fun S as x y z a b h1 h2 => ⟨a, fstT_eval a b, hM.trans S as x y z h1 h2⟩
  decl := by
    intro k D hk
    have h := hM.decl k D hk
    cases D with
    | sort Δ =>
      refine ⟨fun η η' r hr x y a ha => ?_, fun η η' r hr x y a ha => ?_⟩
      · exact ⟨.leaf, Eval.k _ _, (h η η' (grToR_argsE M η Δ η η' r hr) x y).1 ha⟩
      · exact ⟨.leaf, Eval.k _ _, (h η η' (grToR_argsE M η Δ η η' r hr) x y).2 ha⟩
    | op Δ B =>
      intro η η' r hr
      obtain ⟨b, hb⟩ := grAnyT_total r
      refine ⟨b, hb, ?_⟩
      have := h η η' (grToR_argsE M η Δ η η' r hr)
      simp only [GrModel.sE, grToR_evL]
      exact this
    | ax Δ l r A =>
      intro η e he
      obtain ⟨b, hb⟩ := grAnyT_total e
      refine ⟨b, hb, ?_⟩
      have := h η (grToR_argsE M η Δ η η e he)
      simp only [GrModel.sE, grToR_evL, grToR_ev]
      exact this
    | sortAx Δ A B =>
      refine ⟨fun η e he x y a ha => ?_, fun η e he x y a ha => ?_⟩
      · simp only [GrModel.sE, grToR_evL] at ha ⊢
        exact ⟨.leaf, Eval.k _ _, (h η (grToR_argsE M η Δ η η e he) x y).1 ha⟩
      · simp only [GrModel.sE, grToR_evL] at ha ⊢
        exact ⟨.leaf, Eval.k _ _, (h η (grToR_argsE M η Δ η η e he) x y).2 ha⟩

end Model

end Gat
end TreeCalculus
