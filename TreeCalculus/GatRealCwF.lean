/-
# Generalized algebraic theories: a CwF of dependent types over trees

A model over trees (`Model Tree`) of the CwF fragment `Examples.CwF.pres` in
which types genuinely depend on their context, and in which every element is
a tree:

* a **context** is a tree read as a telescope: `△` is the empty context, and
  `fork Γ A` is `Γ` extended by the type `A`; its environments form the PER
  `grCtxEl Γ`: the unit for `△`, and for `fork Γ A` the dependent sum
  `grSigma (grCtxEl Γ) A` of pairs `fork x y` with `x` an environment of `Γ`
  and `y` an element of the type coded by the value of `A` at `x`; any other
  tree is a context with no environments. Two contexts are equal when they
  have the same environments (`grConRel`);
* a **type** in context `Γ` is a program `A` sending each environment of `Γ`
  to the code of a type of `Tree.Ty` (`grEl`); `A = A'` when related
  environments give the same tree and that tree is a code (`grTyRel`,
  `grIsCode`). So types depend on the environment, through a program; a
  program that returns a tree coding no type is not a type of the model;
* a **substitution** `Γ → Δ` is a program from environments of `Γ` to those of
  `Δ`, compared extensionally (`PER.arrow`);
* a **term** of type `A` in `Γ` is a program `t` sending each environment `x` to
  an element of the type coded by `A x`, compared extensionally (`grTmRel`);
* substitution in types and terms is composition (`compT A σ`, `compT t σ`),
  `Γ.A` is `fork Γ A`, `p = fstT`, `q = sndT`, `⟨σ, t⟩ = pairT σ t`.

Equality of contexts cannot be identity of codes: `fork Γ A` must not depend
on which program codes the type `A`, and no tree picks canonical codes for
behaviours (`Tree.no_canonical_code`).

* `grSigma`, `grCtxEl`, `grConRel`, `grIsCode`, `grTyRel`, `grTmRel`   the interpretation
* `grTyRel_comp`, `grTmRel_sub`, `grSigma_pair`, `grSigma_snd`, …   the operations respect
                                  equality, and the laws hold up to it
* `grDCwF`, **`grDCwF_isModel`**   **dependent types over trees form a model of the CwF
                                  fragment**: all twenty declarations, including functoriality
                                  of substitution in types and both β-laws of comprehension
* `grIfTy_dependent`              `if b then ℕ else Bool` is a type in context `b : Bool`
                                  whose code depends on `b`
* `grDCwF_realized`               the same model as a realized model (trivial realizers)

Not proved here. The axioms that the fragment leaves out (terminal object,
the η-law of comprehension, functoriality of substitution in terms under
composition). Type formers (Π, Σ, identity types) as further declarations.
Types are families of the *simple* types of `Tree.Ty`; families of
dependent types (a universe closed under dependent sums) are not coded.
-/
import TreeCalculus.GatReal

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Contexts, types and terms -/

/-- The unit type: only the leaf, the empty environment. -/
def grUnit : PER where
  rel x y := x = .leaf ∧ y = .leaf
  symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
  trans := fun ⟨h1, _⟩ ⟨_, h2⟩ => ⟨h1, h2⟩

/-- **Dependent sum** of the family of types computed by the program `a` over
`R`: pairs `fork x y` with `x` in `R` and `y` in the type coded by `a x`. -/
def grSigma (R : PER) (a : Tree) : PER where
  rel p q := ∃ x y x' y', p = .fork x y ∧ q = .fork x' y' ∧ R.rel x x' ∧
    ∃ c, Eval a x c ∧ Eval a x' c ∧ (grEl c).rel y y'
  symm := by
    rintro p q ⟨x, y, x', y', rfl, rfl, hx, c, h1, h2, hy⟩
    exact ⟨x', y', x, y, rfl, rfl, R.symm hx, c, h2, h1, (grEl c).symm hy⟩
  trans := by
    rintro p q r ⟨x, y, x', y', rfl, rfl, hx, c, h1, h2, hy⟩
      ⟨x2, y2, x'', y'', e, rfl, hx', c', h1', h2', hy'⟩
    injection e with e1 e2
    subst e1 e2
    obtain rfl := h2.det h1'
    exact ⟨x, y, x'', y'', rfl, rfl, R.trans hx hx', c, h1, h2', (grEl c).trans hy hy'⟩

/-- **Environments of a context**, by structural recursion on the tree. -/
def grCtxEl : Tree → PER
  | .leaf => grUnit
  | .stem _ => grEmpty
  | .fork g a => grSigma (grCtxEl g) a

/-- Equality of contexts: the same environments. -/
def grConRel (g g' : Tree) : Prop := ∀ p q, (grCtxEl g).rel p q ↔ (grCtxEl g').rel p q

/-- `c` is the code of a type of `Tree.Ty`. -/
def grIsCode (c : Tree) : Prop := ∃ T : Tree.Ty, c = grCode T

/-- Equality of types over `R`: related environments give the same tree, and
that tree is the code of a type (`grIsCode`). A program returning a tree that
codes no type is not a type, rather than an extra empty one. -/
def grTyRel (R : PER) (a a' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ c, Eval a x c ∧ Eval a' x' c ∧ grIsCode c

/-- Equality of terms of type `a` over `R`: at related environments the type
has one code `c`, and the two terms give related elements of it. -/
def grTmRel (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ c u u', Eval a x c ∧ Eval a x' c ∧ Eval t x u ∧ Eval t' x' u' ∧
    (grEl c).rel u u'

theorem grPER_eq {R S : PER} (h : ∀ p q, R.rel p q ↔ S.rel p q) : R = S := by
  cases R with
  | mk r _ _ =>
    cases S with
    | mk s _ _ =>
      have : r = s := funext fun p => funext fun q => propext (h p q)
      subst this
      rfl

theorem grCtxEl_congr {g g' : Tree} (h : grConRel g g') : grCtxEl g = grCtxEl g' := grPER_eq h

theorem grCompT_inv {g f a c : Tree} (h : Eval (compT g f) a c) : ∃ b, Eval f a b ∧ Eval g b c := by
  have h' := Expr.lam_spec_conv h
  cases h' with
  | app h1 h2 h3 =>
    cases h1
    cases h2 with
    | app k1 k2 k3 =>
      cases k1
      cases k2
      exact ⟨_, k3, h3⟩

theorem grRel_left {R : PER} {x x' : Tree} (h : R.rel x x') : R.rel x x := R.trans h (R.symm h)
theorem grRel_right {R : PER} {x x' : Tree} (h : R.rel x x') : R.rel x' x' := R.trans (R.symm h) h

/-! ### Types and terms are partial equivalence relations -/

theorem grTyRel_symm {R : PER} {a a' : Tree} (h : grTyRel R a a') : grTyRel R a' a := by
  intro x x' hx
  obtain ⟨c, h1, h2, hc⟩ := h x' x (R.symm hx)
  exact ⟨c, h2, h1, hc⟩

theorem grTyRel_trans {R : PER} {a a' a'' : Tree} (h1 : grTyRel R a a') (h2 : grTyRel R a' a'') :
    grTyRel R a a'' := by
  intro x x' hx
  obtain ⟨c, e1, e2, hc⟩ := h1 x x' hx
  obtain ⟨c', e3, e4, -⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := e2.det e3
  exact ⟨c, e1, e4, hc⟩

theorem grTyRel_left {R : PER} {a a' : Tree} (h : grTyRel R a a') : grTyRel R a a :=
  grTyRel_trans h (grTyRel_symm h)

theorem grTmRel_symm {R : PER} {a t t' : Tree} (h : grTmRel R a t t') : grTmRel R a t' t := by
  intro x x' hx
  obtain ⟨c, u, u', e1, e2, e3, e4, hu⟩ := h x' x (R.symm hx)
  exact ⟨c, u', u, e2, e1, e4, e3, (grEl c).symm hu⟩

theorem grTmRel_trans {R : PER} {a t t' t'' : Tree} (h1 : grTmRel R a t t')
    (h2 : grTmRel R a t' t'') : grTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨c, u, u', e1, e2, e3, e4, hu⟩ := h1 x x' hx
  obtain ⟨c', v, v', f1, f2, f3, f4, hv⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := e2.det f1
  obtain rfl := e4.det f3
  exact ⟨c, u, v', e1, e2, e3, f4, (grEl c).trans hu hv⟩

/-- Terms of equal types are the same. -/
theorem grTmRel_congr {R : PER} {a a' t t' : Tree} (ha : grTyRel R a a') :
    grTmRel R a t t' ↔ grTmRel R a' t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨c, u, u', e1, e2, e3, e4, hu⟩ := h x x' hx
    obtain ⟨c1, f1, f2, -⟩ := ha x x' hx
    obtain ⟨c2, g1, g2, -⟩ := ha x x (grRel_left hx)
    obtain rfl := e1.det f1
    obtain rfl := e1.det g1
    exact ⟨_, u, u', g2, f2, e3, e4, hu⟩
  · intro h x x' hx
    obtain ⟨c, u, u', e1, e2, e3, e4, hu⟩ := h x x' hx
    obtain ⟨c1, f1, f2, -⟩ := ha x x' hx
    obtain ⟨c2, g1, g2, -⟩ := ha x' x' (grRel_right hx)
    obtain rfl := e2.det f2
    obtain rfl := e2.det g2
    exact ⟨_, u, u', f1, g1, e3, e4, hu⟩

/-- Dependent sums over equal families are the same. -/
theorem grSigma_congr {R : PER} {a a' : Tree} (ha : grTyRel R a a') (p q : Tree) :
    (grSigma R a).rel p q ↔ (grSigma R a').rel p q := by
  constructor
  · rintro ⟨x, y, x', y', rfl, rfl, hx, c, e1, e2, hy⟩
    obtain ⟨c1, f1, f2, -⟩ := ha x x (grRel_left hx)
    obtain ⟨c2, g1, g2, -⟩ := ha x' x' (grRel_right hx)
    obtain rfl := e1.det f1
    obtain rfl := e2.det g1
    exact ⟨x, y, x', y', rfl, rfl, hx, _, f2, g2, hy⟩
  · rintro ⟨x, y, x', y', rfl, rfl, hx, c, e1, e2, hy⟩
    obtain ⟨c1, f1, f2, -⟩ := ha x x (grRel_left hx)
    obtain ⟨c2, g1, g2, -⟩ := ha x' x' (grRel_right hx)
    obtain rfl := e1.det f2
    obtain rfl := e2.det g2
    exact ⟨x, y, x', y', rfl, rfl, hx, _, f1, g1, hy⟩

/-- Context extension respects equality of contexts and of types. -/
theorem grConRel_ext {g g' a a' : Tree} (hg : grConRel g g') (ha : grTyRel (grCtxEl g) a a') :
    grConRel (.fork g a) (.fork g' a') := by
  intro p q
  show (grSigma (grCtxEl g) a).rel p q ↔ (grSigma (grCtxEl g') a').rel p q
  rw [← grCtxEl_congr hg]
  exact grSigma_congr ha p q

/-! ### Substitution and comprehension -/

theorem grTyRel_comp {R S : PER} {s s' a a' : Tree} (hs : (R.arrow S).rel s s')
    (ha : grTyRel S a a') : grTyRel R (compT a s) (compT a' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨c, f1, f2, hc⟩ := ha y y' hy
  exact ⟨c, compT_eval e1 f1, compT_eval e2 f2, hc⟩

theorem grTyRel_comp_id {R : PER} {a : Tree} (ha : grTyRel R a a) :
    grTyRel R (compT a idT) a := by
  intro x x' hx
  obtain ⟨c, f1, f2, hc⟩ := ha x x' hx
  exact ⟨c, compT_eval (idT_eval x) f1, f2, hc⟩

theorem grTyRel_assoc {R S T : PER} {s t a : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow T).rel t t) (ha : grTyRel T a a) :
    grTyRel R (compT a (compT t s)) (compT (compT a t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨c, g1, g2, hc⟩ := ha z z' hz
  exact ⟨c, compT_eval (compT_eval e1 f1) g1, compT_eval e2 (compT_eval f2 g2), hc⟩

theorem grTmRel_sub {R S : PER} {s s' a t t' : Tree} (hs : (R.arrow S).rel s s')
    (ht : grTmRel S a t t') : grTmRel R (compT a s) (compT t s) (compT t' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨c, u, u', f1, f2, f3, f4, hu⟩ := ht y y' hy
  obtain ⟨w, w', g1, g2, hw⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e2.det g2
  obtain ⟨c2, -, -, k1, k2, -, -, -⟩ := ht w y' hw
  obtain rfl := f2.det k2
  exact ⟨_, u, u', compT_eval e1 f1, compT_eval g1 k1, compT_eval e1 f3, compT_eval e2 f4, hu⟩

theorem grTmRel_comp_id {R : PER} {a t t' : Tree} (ht : grTmRel R a t t') :
    grTmRel R a (compT t idT) t' := by
  intro x x' hx
  obtain ⟨c, u, u', f1, f2, f3, f4, hu⟩ := ht x x' hx
  exact ⟨c, u, u', f1, f2, compT_eval (idT_eval x) f3, f4, hu⟩

theorem grSigma_fst (R : PER) (a : Tree) : ((grSigma R a).arrow R).rel fstT fstT := by
  rintro p q ⟨x, y, x', y', rfl, rfl, hx, -⟩
  exact ⟨x, x', fstT_eval _ _, fstT_eval _ _, hx⟩

theorem grSigma_snd (R : PER) (a : Tree) : grTmRel (grSigma R a) (compT a fstT) sndT sndT := by
  rintro p q ⟨x, y, x', y', rfl, rfl, hx, c, e1, e2, hy⟩
  exact ⟨c, y, y', compT_eval (fstT_eval _ _) e1, compT_eval (fstT_eval _ _) e2,
    sndT_eval _ _, sndT_eval _ _, hy⟩

theorem grSigma_pair {R S : PER} {a s s' t t' : Tree} (hs : (R.arrow S).rel s s')
    (ha : grTyRel S a a) (ht : grTmRel R (compT a s) t t') :
    (R.arrow (grSigma S a)).rel (pairT s t) (pairT s' t') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨c, u, u', f1, f2, f3, f4, hu⟩ := ht x x' hx
  obtain ⟨b, hb1, hb2⟩ := grCompT_inv f1
  obtain rfl := e1.det hb1
  obtain ⟨c', g1, g2, -⟩ := ha y y' hy
  obtain rfl := hb2.det g1
  exact ⟨_, _, pairT_eval e1 f3, pairT_eval e2 f4, y, u, y', u', rfl, rfl, hy, _, hb2, g2, hu⟩

theorem grArrow_fst_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : grTmRel R (compT a s) t t) : (R.arrow S).rel (compT fstT (pairT s t)) s := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨c, u, u', -, -, f3, -, -⟩ := ht x x (grRel_left hx)
  exact ⟨y, y', compT_eval (pairT_eval e1 f3) (fstT_eval _ _), e2, hy⟩

theorem grTm_snd_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : grTmRel R (compT a s) t t) : grTmRel R (compT a s) (compT sndT (pairT s t)) t := by
  intro x x' hx
  obtain ⟨c, u, u', f1, f2, f3, f4, hu⟩ := ht x x' hx
  obtain ⟨y, -, e1, -, -⟩ := hs x x (grRel_left hx)
  exact ⟨c, u, u', f1, f2, compT_eval (pairT_eval e1 f3) (sndT_eval _ _), f4, hu⟩

/-! ## The model -/

/-- Relations: contexts (`0`), substitutions (`1`), types (`2`), terms (`3`). -/
def grDCwFRel : Nat → List Tree → Tree → Tree → Prop
  | 0, _, g, g' => grConRel g g'
  | 1, as, f, f' => ((grCtxEl (as.getD 0 .leaf)).arrow (grCtxEl (as.getD 1 .leaf))).rel f f'
  | 2, as, a, a' => grTyRel (grCtxEl (as.getD 0 .leaf)) a a'
  | 3, as, t, t' => grTmRel (grCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t'
  | _ + 4, _, _, _ => False

/-- Operations (arguments as in `Examples.CwF.pres`). -/
def grDCwFOp : Nat → List Tree → Tree
  | 4, _ => idT
  | 5, as => compT (as.getD 4 .leaf) (as.getD 3 .leaf)
  | 9, as => compT (as.getD 2 .leaf) (as.getD 3 .leaf)
  | 12, as => compT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 14, as => .fork (as.getD 0 .leaf) (as.getD 1 .leaf)
  | 15, _ => fstT
  | 16, _ => sndT
  | 17, as => pairT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | _, _ => .leaf

/-- **The CwF of dependent types over trees.** -/
def grDCwF : Model Tree := ⟨grDCwFRel, grDCwFOp⟩

@[simp] theorem grDCwF_rel0 (as : List Tree) (g g' : Tree) :
    grDCwF.rel 0 as g g' ↔ grConRel g g' := Iff.rfl
@[simp] theorem grDCwF_rel1 (as : List Tree) (f f' : Tree) :
    grDCwF.rel 1 as f f' ↔
      ((grCtxEl (as.getD 0 .leaf)).arrow (grCtxEl (as.getD 1 .leaf))).rel f f' := Iff.rfl
@[simp] theorem grDCwF_rel2 (as : List Tree) (a a' : Tree) :
    grDCwF.rel 2 as a a' ↔ grTyRel (grCtxEl (as.getD 0 .leaf)) a a' := Iff.rfl
@[simp] theorem grDCwF_rel3 (as : List Tree) (t t' : Tree) :
    grDCwF.rel 3 as t t' ↔ grTmRel (grCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t' := Iff.rfl
@[simp] theorem grDCwF_op4 (as : List Tree) : grDCwF.op 4 as = idT := rfl
@[simp] theorem grDCwF_op5 (as : List Tree) :
    grDCwF.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
@[simp] theorem grDCwF_op9 (as : List Tree) :
    grDCwF.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
@[simp] theorem grDCwF_op12 (as : List Tree) :
    grDCwF.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
@[simp] theorem grDCwF_op14 (as : List Tree) :
    grDCwF.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
@[simp] theorem grDCwF_op15 (as : List Tree) : grDCwF.op 15 as = fstT := rfl
@[simp] theorem grDCwF_op16 (as : List Tree) : grDCwF.op 16 as = sndT := rfl
@[simp] theorem grDCwF_op17 (as : List Tree) :
    grDCwF.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl

theorem grDCwFRel_symm : ∀ {S : Nat} {as : List Tree} {x y : Tree},
    grDCwFRel S as x y → grDCwFRel S as y x
  | 0, _, _, _, h => fun p q => (h p q).symm
  | 1, _, _, _, h => PER.symm _ h
  | 2, _, _, _, h => grTyRel_symm h
  | 3, _, _, _, h => grTmRel_symm h
  | _ + 4, _, _, _, h => absurd h (by simp [grDCwFRel])

theorem grDCwFRel_trans : ∀ {S : Nat} {as : List Tree} {x y z : Tree},
    grDCwFRel S as x y → grDCwFRel S as y z → grDCwFRel S as x z
  | 0, _, _, _, _, h1, h2 => fun p q => (h1 p q).trans (h2 p q)
  | 1, _, _, _, _, h1, h2 => PER.trans _ h1 h2
  | 2, _, _, _, _, h1, h2 => grTyRel_trans h1 h2
  | 3, _, _, _, _, h1, h2 => grTmRel_trans h1 h2
  | _ + 4, _, _, _, _, h, _ => absurd h (by simp [grDCwFRel])

/-- Unfold the CwF syntax and the model. -/
macro "gr_dcwf_simp" : tactic => `(tactic| simp [Model.srel, Examples.CwF.Con, Examples.CwF.Sub,
  Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS, Examples.CwF.tySub,
  Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS,
  Examples.CwF.pair] at *)

/-- **Dependent types over trees form a model of the CwF fragment.** -/
theorem grDCwF_isModel : grDCwF.IsModel Examples.CwF.pres where
  symm := fun _ _ _ _ h => grDCwFRel_symm h
  trans := fun _ _ _ _ _ h1 h2 => grDCwFRel_trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      <;> simp [Examples.CwF.pres] at hk <;> subst hk
    · -- 0 `Con`
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- 1 `Sub Γ Δ`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      rw [grCtxEl_congr hg, grCtxEl_congr hd]
    · -- 2 `Ty Γ`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      rw [grCtxEl_congr hg]
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      rw [← grCtxEl_congr hg]
      exact grTmRel_congr ha
    · -- 4 `id`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gr_dcwf_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gr_dcwf_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      gr_dcwf_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTyRel_comp hs ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTyRel_comp_id ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTyRel_assoc hs ht ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTmRel_sub hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTmRel_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grConRel_ext hg ha
    · -- 15 `p`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grSigma_fst _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grSigma_snd _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gr_dcwf_simp
      exact grSigma_pair hs (grTyRel_left ha) ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gr_dcwf_simp
      exact grArrow_fst_pairT hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gr_dcwf_simp
      exact grTm_snd_pairT hs ht

/-! ## A type that depends on its context -/

/-- The context `b : Bool`: the empty context extended by the constant type
`Bool` (the program `K ⌜Bool⌝`). -/
def grBoolCtx : Tree := .fork .leaf (.fork .leaf (grCode .bool))

/-- The type `if b then ℕ else Bool` in context `b : Bool`: the program that
reads `b` off the environment and branches on it by triage. -/
def grIfTy : Tree := compT (.fork (.fork (grCode .bool) (.fork .leaf (grCode .nat))) .leaf) sndT

/-- **`if b then ℕ else Bool` is a type in context `b : Bool`, and it depends
on `b`**: its code is `⌜ℕ⌝` at `b = tt` and `⌜Bool⌝` at `b = ff`. -/
theorem grIfTy_dependent :
    grDCwF.rel 2 [grBoolCtx] grIfTy grIfTy ∧
      Eval grIfTy (.fork .leaf tt) (grCode .nat) ∧ Eval grIfTy (.fork .leaf ff) (grCode .bool) := by
  have htt : Eval grIfTy (.fork .leaf tt) (grCode .nat) :=
    compT_eval (sndT_eval _ _) (Eval.tstem (Eval.k _ _))
  have hff : Eval grIfTy (.fork .leaf ff) (grCode .bool) :=
    compT_eval (sndT_eval _ _) (Eval.tleaf _ _ _)
  refine ⟨?_, htt, hff⟩
  show grTyRel (grSigma grUnit (.fork .leaf (grCode .bool))) grIfTy grIfTy
  rintro p q ⟨x, y, x', y', rfl, rfl, ⟨rfl, rfl⟩, c, e1, -, hy⟩
  cases e1
  rw [grEl_code] at hy
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, htt, htt, .nat, rfl⟩
  · exact ⟨_, hff, hff, .bool, rfl⟩

/-- The CwF of dependent types over trees, as a realized model (trivial
realizers). -/
theorem grDCwF_realized : (Model.grToR grDCwF).IsRModel Examples.CwF.pres :=
  Model.grToR_isRModel grDCwF_isModel

end Gat
end TreeCalculus
