/-
# Type codes with graded modalities, and their partial equivalence relations

The code universe of `GatPerCore` (`GpDec`), extended by one constructor for
**modal codes**, so that graded boxes can be *types* of the program model of
the type theory (`GatBoxModel`), not new sorts beside it as in `GatGrade`. A
modal code is the tree `fork (stem (stem k)) (fork n a)`: the tag `k` (a
numeral `stemᵏ △`, read by `gdGrade`) says which modality, the grade `n` (also
a numeral) is the cost bound, and `a` is the code of the type under the
modality. What it denotes is `gbMod k n A`, built from the cost-graded PERs of
`GatGradeModel` on the meaning `A` of `a`:

* tag 0, **the partial box** `gdPBox n A`: thunks `c` such that *if* `c △`
  finishes within `n` steps of `EvalC`, its result is in `A`;
* tag 1, **guarded steps** `gdStepP n A`: programs sending every thunk correct
  up to `j` steps to one correct up to `j + 1`, for every `j < n`;
* tag 2, **the total box** `gdTBox n A`: thunks that *do* finish within `n`
  steps with an element of `A`, equal when their results are;
* tag 3, **total steps** `gdStepTP n A`, the same for the total box.

A modal code over a small code is small, so the universe `gbU` contains boxes
of its codes. Everything else is `GatPerCore` verbatim, with `gp` renamed to
`gb` in the names that depend on the codes (the PERs `gpPi`, `gpSg` and the
programs `gpPiP`, `gpSgP`, `gpLiftP`, `gpIfP`, which do not, are reused): the
copy is needed because every later notion (`gbAt`, contexts, equality of
types and terms) is defined through the inductive `GbDec`, and Lean
inductives cannot be extended after the fact. The only proofs that change are
the two inductions on codes (`gbDec_det`, `gbDec_lift`); the modal case of
determinacy uses that equal code trees have equal tags, grades and inner
codes.

* `gbMod`                         the meanings of the four modal tags
* **`GbDec`**, **`gbDec_det`**    codes with the modal constructor `md`; a code denotes at most
                                  one PER
* `gbDec_lift`, `gbU`, `gbL`, `gbUp`   small codes are large; the universe as a PER
* `gbAt`, `gbExt`, `gbCtxEl`, `gbConRel`, `gbTyU`, `gbTyRel`, `gbTmRel`, …   as in
                                  `GatPerCore`: programs denoting PERs, contexts, equality of
                                  types and of terms
* `gbPiP_at`, `gbPiP_rel`, `gbLam_rel`, `gbApp_rel`, `gbIf_rel`, `gbTmU_iff`, …   Π, Σ,
                                  booleans and the universe, as in `GatPerCore`

Not proved here. Anything about the modal codes beyond determinacy and
lifting: the programs computing them and the laws of the box operations are
in `GatBoxSem`. The relations are Lean propositions, as in `GatPerCore`, and
the meanings of codes are compared as Lean PERs, which no tree decides.
-/
import TreeCalculus.GatGradeModel

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## The modalities -/

/-- **What a modal code denotes**, by its tag: the partial box (0), guarded
steps (1), the total box (2), total steps (3), at grade `n` over `S`; other
tags denote nothing (the constructor `GbDec.md` excludes them). -/
def gbMod : Nat → Nat → PER → PER
  | 0, n, S => gdPBox n S
  | 1, n, S => gdStepP n S
  | 2, n, S => gdTBox n S
  | 3, n, S => gdStepTP n S
  | _, _, _ => grEmpty

/-! ## Codes and what they denote -/

/-- **Codes of types and their meanings.** `GbDec u c S`: the tree `c` is a
code denoting the PER `S`.
* `△` codes the booleans;
* `stem △` codes the universe, whose meaning is `P` when `u = some P` (no
  meaning when `u = none`: small codes do not contain the universe);
* `fork △ (fork a f)` codes the dependent product of `A` (the meaning of `a`)
  and of the family whose fibre at `x` is the meaning of the code that the
  program `f` computes at `x`; the family must respect `A`;
* `fork (stem △) (fork a f)` codes the dependent sum, likewise;
* `fork (stem (stem k)) (fork n a)` codes the **modality** `gbMod` with tag
  `gdGrade k < 4` at grade `gdGrade n` over the meaning of `a`: the partial
  box (tag 0), guarded steps (1), the total box (2), total steps (3). It is
  small when `a` is. -/
inductive GbDec (uP : Option PER) : Tree → PER → Prop where
  | bool : GbDec uP .leaf boolPER
  | univ {P : PER} : uP = some P → GbDec uP (.stem .leaf) P
  | pi {a f : Tree} {A : PER} {B : Tree → PER} : GbDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GbDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GbDec uP (.fork .leaf (.fork a f)) (gpPi A B)
  | sg {a f : Tree} {A : PER} {B : Tree → PER} : GbDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GbDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GbDec uP (.fork (.stem .leaf) (.fork a f)) (gpSg A B)
  | md {k n a : Tree} {A : PER} : gdGrade k < 4 → GbDec uP a A →
      GbDec uP (.fork (.stem (.stem k)) (.fork n a)) (gbMod (gdGrade k) (gdGrade n) A)

/-- **A code denotes at most one PER**, at two levels whose universes agree. -/
theorem gbDec_det {u1 u2 : Option PER} (hu : ∀ P P', u1 = some P → u2 = some P' → P = P')
    {c : Tree} {S S' : PER} (h1 : GbDec u1 c S) (h2 : GbDec u2 c S') : S = S' := by
  induction h1 generalizing S' with
  | bool => cases h2; rfl
  | univ h =>
    cases h2 with
    | univ h' => exact hu _ _ h h'
  | pi ha hf hB hr iha ihB =>
    cases h2 with
    | pi ha' hf' hB' hr' =>
      obtain rfl := iha ha'
      apply gpPi_congr
      intro x hx
      obtain ⟨c, hc⟩ := hf x hx
      exact ihB x c hx hc (hB' x c hx hc)
  | sg ha hf hB hr iha ihB =>
    cases h2 with
    | sg ha' hf' hB' hr' =>
      obtain rfl := iha ha'
      apply gpSg_congr
      intro x hx
      obtain ⟨c, hc⟩ := hf x hx
      exact ihB x c hx hc (hB' x c hx hc)
  | md hk ha iha =>
    cases h2 with
    | md hk' ha' => obtain rfl := iha ha'; rfl

theorem gbSame_hu (u : Option PER) : ∀ P P', u = some P → u = some P' → P = P' := by
  intro P P' h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

/-- Small codes are codes at every level, with the same meaning. -/
theorem gbDec_lift {u : Option PER} {c : Tree} {S : PER} (h : GbDec none c S) : GbDec u c S := by
  induction h with
  | bool => exact .bool
  | univ h => cases h
  | pi ha hf hB hr iha ihB => exact .pi iha hf ihB hr
  | sg ha hf hB hr iha ihB => exact .sg iha hf ihB hr
  | md hk ha iha => exact .md hk iha

/-- **The universe**: small codes, equal when they denote the same PER. -/
def gbU : PER where
  rel c c' := ∃ S, GbDec none c S ∧ GbDec none c' S
  symm := by
    intro c c' h
    obtain ⟨S, h1, h2⟩ := h
    exact ⟨S, h2, h1⟩
  trans := by
    intro c c' c'' h1 h2
    obtain ⟨S, d1, d2⟩ := h1
    obtain ⟨S', d2', d3⟩ := h2
    obtain rfl := gbDec_det (gbSame_hu none) d2 d2'
    exact ⟨_, d1, d3⟩

/-- The large level: the code `stem △` denotes the universe. -/
abbrev gbL : Option PER := some gbU

/-- The levels whose codes are large codes: `none` and `gbL`. -/
def gbUp (u : Option PER) : Prop := ∀ c S, GbDec u c S → GbDec gbL c S

theorem gbUp_L : gbUp gbL := fun _ _ d => d
theorem gbUp_none : gbUp none := fun _ _ d => gbDec_lift d

/-! ## Programs denoting PERs -/

/-- The program `t` at the input `x` computes a code denoting `S`. -/
def gbAt (u : Option PER) (t x : Tree) (S : PER) : Prop := ∃ c, Eval t x c ∧ GbDec u c S

theorem gbAt_det {u : Option PER} {t x : Tree} {S S' : PER} (h : gbAt u t x S)
    (h' : gbAt u t x S') : S = S' := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨c', e', d'⟩ := h'
  obtain rfl := e.det e'
  exact gbDec_det (gbSame_hu u) d d'

theorem gbAt_up {u : Option PER} {t x : Tree} {S : PER} (hl : gbUp u) (h : gbAt u t x S) :
    gbAt gbL t x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, e, hl _ _ d⟩

theorem gbAt_comp {u : Option PER} {a s x y : Tree} {S : PER} (hs : Eval s x y)
    (h : gbAt u a y S) : gbAt u (compT a s) x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, compT_eval hs e, d⟩

theorem gbAt_comp_inv {u : Option PER} {a s x y : Tree} {S : PER} (h : gbAt u (compT a s) x S)
    (hs : Eval s x y) : gbAt u a y S := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨b, h1, h2⟩ := grCompT_inv e
  obtain rfl := hs.det h1
  exact ⟨c, h2, d⟩

theorem gbAt_curry (u : Option PER) (b x z : Tree) (T : PER) :
    gbAt u (curryAt b x) z T ↔ gbAt u b (.fork x z) T := by
  constructor
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).1 e, d⟩
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).2 e, d⟩

theorem gbK_at {u : Option PER} {c x : Tree} {S : PER} (d : GbDec u c S) :
    gbAt u (.fork .leaf c) x S :=
  ⟨c, Eval.k _ _, d⟩

/-- The PER denoted by `t` at `x` (empty when there is none). Chosen
classically: it is used in proofs only, never computed. -/
noncomputable def gbDen (u : Option PER) (t x : Tree) : PER :=
  open Classical in if h : ∃ S, gbAt u t x S then h.choose else grEmpty

theorem gbDen_spec {u : Option PER} {t x : Tree} {S : PER} (h : gbAt u t x S) :
    gbDen u t x = S := by
  have hex : ∃ S, gbAt u t x S := ⟨S, h⟩
  unfold gbDen
  split
  · next h' => exact gbAt_det h'.choose_spec h
  · next h' => exact absurd hex h'

/-- The fibre at `z` of the family that `b` computes over the environment `x`. -/
noncomputable def gbFib (u : Option PER) (b x z : Tree) : PER := gbDen u b (.fork x z)

/-! ## Contexts -/

/-- **Context extension**: pairs `fork x y` with `x` an environment of `R` and
`y` an element of the type that the program `a` computes at `x`. -/
def gbExt (R : PER) (a : Tree) : PER where
  rel p q := ∃ x y x' y' S, p = .fork x y ∧ q = .fork x' y' ∧ R.rel x x' ∧
    gbAt gbL a x S ∧ gbAt gbL a x' S ∧ S.rel y y'
  symm := by
    intro p q h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    exact ⟨x', y', x, y, S, rfl, rfl, R.symm hx, h2, h1, S.symm hy⟩
  trans := by
    intro p q r h h'
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨x2, y2, x'', y'', S', e, rfl, hx', h1', h2', hy'⟩ := h'
    injection e with e1 e2
    subst e1 e2
    obtain rfl := gbAt_det h2 h1'
    exact ⟨x, y, x'', y'', _, rfl, rfl, R.trans hx hx', h1, h2', PER.trans _ hy hy'⟩

theorem gbExt_mk {R A : PER} {a x x' z z' : Tree} (hx : R.rel x x') (h1 : gbAt gbL a x A)
    (h2 : gbAt gbL a x' A) (hz : A.rel z z') : (gbExt R a).rel (.fork x z) (.fork x' z') :=
  ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩

/-- **Environments of a context**, by structural recursion on the tree: `△`
is the empty context, `fork Γ A` extends `Γ` by `A`; any other tree is a
context with no environments. -/
def gbCtxEl : Tree → PER
  | .leaf => grUnit
  | .stem _ => grEmpty
  | .fork g a => gbExt (gbCtxEl g) a

@[simp] theorem gbCtxEl_leaf : gbCtxEl .leaf = grUnit := rfl
@[simp] theorem gbCtxEl_fork (g a : Tree) : gbCtxEl (.fork g a) = gbExt (gbCtxEl g) a := rfl

/-- Equality of contexts: the same environments. -/
def gbConRel (g g' : Tree) : Prop := ∀ p q, (gbCtxEl g).rel p q ↔ (gbCtxEl g').rel p q

theorem gbCtxEl_congr {g g' : Tree} (h : gbConRel g g') : gbCtxEl g = gbCtxEl g' := grPER_eq h

/-! ## Types and terms -/

/-- **Equality of types over `R`** at level `u`: at related environments the
two programs compute codes denoting the same PER. -/
def gbTyU (u : Option PER) (R : PER) (a a' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S, gbAt u a x S ∧ gbAt u a' x' S

/-- Equality of types of the model (large codes). -/
abbrev gbTyRel (R : PER) (a a' : Tree) : Prop := gbTyU gbL R a a'

/-- **Equality of terms of type `a` over `R`**: at related environments the
type denotes one PER at both, and the two programs compute elements related
by it. -/
def gbTmRel (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gbAt gbL a x S ∧ gbAt gbL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ S.rel y y'

theorem gbTyU_symm {u : Option PER} {R : PER} {a a' : Tree} (h : gbTyU u R a a') :
    gbTyU u R a' a := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x' x (R.symm hx)
  exact ⟨S, h2, h1⟩

theorem gbTyU_trans {u : Option PER} {R : PER} {a a' a'' : Tree} (h1 : gbTyU u R a a')
    (h2 : gbTyU u R a' a'') : gbTyU u R a a'' := by
  intro x x' hx
  obtain ⟨S, e1, e2⟩ := h1 x x' hx
  obtain ⟨S', f1, f2⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gbAt_det e2 f1
  exact ⟨_, e1, f2⟩

theorem gbTyU_left {u : Option PER} {R : PER} {a a' : Tree} (h : gbTyU u R a a') :
    gbTyU u R a a :=
  gbTyU_trans h (gbTyU_symm h)

theorem gbTyU_right {u : Option PER} {R : PER} {a a' : Tree} (h : gbTyU u R a a') :
    gbTyU u R a' a' :=
  gbTyU_trans (gbTyU_symm h) h

theorem gbTyU_up {u : Option PER} {R : PER} {a a' : Tree} (hl : gbUp u) (h : gbTyU u R a a') :
    gbTyRel R a a' := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x x' hx
  exact ⟨S, gbAt_up hl h1, gbAt_up hl h2⟩

/-- Equal types denote one PER at both of two related environments. -/
theorem gbTyU_pt {u : Option PER} {R : PER} {a a' x x' : Tree} (h : gbTyU u R a a')
    (hx : R.rel x x') :
    ∃ S, gbAt u a x S ∧ gbAt u a x' S ∧ gbAt u a' x S ∧ gbAt u a' x' S := by
  obtain ⟨S, e1, e2⟩ := h x x' hx
  obtain ⟨S2, f1, f2⟩ := h x' x' (grRel_right hx)
  obtain ⟨S3, g1, g2⟩ := h x x (grRel_left hx)
  obtain rfl := gbAt_det e2 f2
  obtain rfl := gbAt_det e1 g1
  exact ⟨_, e1, f1, g2, e2⟩

theorem gbTmRel_symm {R : PER} {a t t' : Tree} (h : gbTmRel R a t t') : gbTmRel R a t' t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x' x (R.symm hx)
  exact ⟨S, y', y, h2, h1, e2, e1, S.symm hy⟩

theorem gbTmRel_trans {R : PER} {a t t' t'' : Tree} (h1 : gbTmRel R a t t')
    (h2 : gbTmRel R a t' t'') : gbTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h1 x x' hx
  obtain ⟨S', z, z', b1, b2, f1, f2, hz⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gbAt_det a2 b1
  obtain rfl := e2.det f1
  exact ⟨_, _, _, a1, a2, e1, f2, PER.trans _ hy hz⟩

/-- A term may be replaced, on the right, by a program with the same results
on the environments. -/
theorem gbTmRel_ext {R : PER} {a t t' t'' : Tree} (h : gbTmRel R a t t')
    (he : ∀ x, R.rel x x → ∃ r, Eval t' x r ∧ Eval t'' x r) : gbTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x x' hx
  obtain ⟨r, f1, f2⟩ := he x' (grRel_right hx)
  obtain rfl := e2.det f1
  exact ⟨S, y, _, h1, h2, e1, f2, hy⟩

/-- Terms of equal types are the same. -/
theorem gbTmRel_congr {R : PER} {a a' t t' : Tree} (ha : gbTyRel R a a') :
    gbTmRel R a t t' ↔ gbTmRel R a' t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, -, k3, k4⟩ := gbTyU_pt ha hx
    obtain rfl := gbAt_det a1 k1
    exact ⟨_, y, y', k3, k4, e1, e2, hy⟩
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, k2, k3, -⟩ := gbTyU_pt ha hx
    obtain rfl := gbAt_det a1 k3
    exact ⟨_, y, y', k1, k2, e1, e2, hy⟩

/-- Extensions by equal types are the same. -/
theorem gbExt_congr {R : PER} {a a' : Tree} (ha : gbTyRel R a a') (p q : Tree) :
    (gbExt R a).rel p q ↔ (gbExt R a').rel p q := by
  constructor
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, -, k3, k4⟩ := gbTyU_pt ha hx
    obtain rfl := gbAt_det h1 k1
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k3, k4, hy⟩
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, k2, k3, -⟩ := gbTyU_pt ha hx
    obtain rfl := gbAt_det h1 k3
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k1, k2, hy⟩

theorem gbExt_eq {R : PER} {a a' : Tree} (ha : gbTyRel R a a') : gbExt R a = gbExt R a' :=
  grPER_eq (gbExt_congr ha)

theorem gbConRel_ext {g g' a a' : Tree} (hg : gbConRel g g') (ha : gbTyRel (gbCtxEl g) a a') :
    gbConRel (.fork g a) (.fork g' a') := by
  intro p q
  show (gbExt (gbCtxEl g) a).rel p q ↔ (gbExt (gbCtxEl g') a').rel p q
  rw [← gbCtxEl_congr hg]
  exact gbExt_congr ha p q

/-! ## The CwF structure -/

theorem gbTyU_comp {u : Option PER} {R S : PER} {s s' a a' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gbTyU u S a a') : gbTyU u R (compT a s) (compT a' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, h1, h2⟩ := ha y y' hy
  exact ⟨T, gbAt_comp e1 h1, gbAt_comp e2 h2⟩

theorem gbTyU_comp_id {u : Option PER} {R : PER} {a : Tree} (ha : gbTyU u R a a) :
    gbTyU u R (compT a idT) a := by
  intro x x' hx
  obtain ⟨T, h1, h2⟩ := ha x x' hx
  exact ⟨T, gbAt_comp (idT_eval x) h1, h2⟩

theorem gbTyU_assoc {u : Option PER} {R S Q : PER} {s t a : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (ha : gbTyU u Q a a) :
    gbTyU u R (compT a (compT t s)) (compT (compT a t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, g1, g2⟩ := ha z z' hz
  exact ⟨P, gbAt_comp (compT_eval e1 f1) g1, gbAt_comp e2 (gbAt_comp f2 g2)⟩

theorem gbTmRel_sub {R S : PER} {s s' a t t' : Tree} (hs : (R.arrow S).rel s s')
    (ht : gbTmRel S a t t') : gbTmRel R (compT a s) (compT t s) (compT t' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, k2, f1, f2, hu⟩ := ht y y' hy
  obtain ⟨w, w', g1, g2, hw⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e2.det g2
  obtain ⟨T2, -, -, l1, l2, -, -, -⟩ := ht _ _ hw
  obtain rfl := gbAt_det k2 l2
  exact ⟨_, u, u', gbAt_comp e1 k1, gbAt_comp g1 l1, compT_eval e1 f1, compT_eval e2 f2, hu⟩

theorem gbTmRel_comp_id {R : PER} {a t t' : Tree} (ht : gbTmRel R a t t') :
    gbTmRel R a (compT t idT) t' := by
  intro x x' hx
  obtain ⟨S, u, u', k1, k2, f1, f2, hu⟩ := ht x x' hx
  exact ⟨S, u, u', k1, k2, compT_eval (idT_eval x) f1, f2, hu⟩

theorem gbTmRel_assoc {R S Q : PER} {s t a u : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (hu : gbTmRel Q a u u) :
    gbTmRel R (compT a (compT t s)) (compT u (compT t s)) (compT (compT u t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, w, w', g1, g2, g3, g4, hw⟩ := hu z z' hz
  exact ⟨P, w, w', gbAt_comp (compT_eval e1 f1) g1, gbAt_comp (compT_eval e2 f2) g2,
    compT_eval (compT_eval e1 f1) g3, compT_eval e2 (compT_eval f2 g4), hw⟩

theorem gbExt_fst (R : PER) (a : Tree) : ((gbExt R a).arrow R).rel fstT fstT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, -⟩ := h
  exact ⟨x, x', fstT_eval _ _, fstT_eval _ _, hx⟩

theorem gbExt_snd (R : PER) (a : Tree) : gbTmRel (gbExt R a) (compT a fstT) sndT sndT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
  exact ⟨S, y, y', gbAt_comp (fstT_eval _ _) h1, gbAt_comp (fstT_eval _ _) h2,
    sndT_eval _ _, sndT_eval _ _, hy⟩

theorem gbExt_pair {R S : PER} {a s s' t t' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gbTyRel S a a) (ht : gbTmRel R (compT a s) t t') :
    (R.arrow (gbExt S a)).rel (pairT s t) (pairT s' t') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, -, f1, f2, hu⟩ := ht x x' hx
  obtain ⟨T', l1, l2, -, -⟩ := gbTyU_pt ha hy
  obtain rfl := gbAt_det (gbAt_comp_inv k1 e1) l1
  exact ⟨_, _, pairT_eval e1 f1, pairT_eval e2 f2, gbExt_mk hy l1 l2 hu⟩

theorem gbArrow_fst_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gbTmRel R (compT a s) t t) : (R.arrow S).rel (compT fstT (pairT s t)) s := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨_, u, _, _, _, f3, _, _⟩ := ht x x (grRel_left hx)
  exact ⟨y, y', compT_eval (pairT_eval e1 f3) (fstT_eval _ _), e2, hy⟩

theorem gbTm_snd_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gbTmRel R (compT a s) t t) : gbTmRel R (compT a s) (compT sndT (pairT s t)) t := by
  intro x x' hx
  obtain ⟨S', u, u', k1, k2, f3, f4, hu⟩ := ht x x' hx
  obtain ⟨y, _, e1, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S', u, u', k1, k2, compT_eval (pairT_eval e1 f3) (sndT_eval _ _), f4, hu⟩

/-- `ε = K △` is a substitution into `◇`. -/
theorem gbEps_arrow (R : PER) : (R.arrow grUnit).rel (.fork .leaf .leaf) (.fork .leaf .leaf) :=
  fun _ _ _ => ⟨.leaf, .leaf, Eval.k _ _, Eval.k _ _, rfl, rfl⟩

/-- Every substitution into `◇` is `ε`. -/
theorem gbEps_unique {R : PER} {s : Tree} (hs : (R.arrow grUnit).rel s s) :
    (R.arrow grUnit).rel s (.fork .leaf .leaf) := by
  intro x x' hx
  obtain ⟨c, d, e1, -, hc, -⟩ := hs x x' hx
  exact ⟨c, .leaf, e1, Eval.k _ _, hc, rfl⟩

/-- `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`. -/
theorem gbPairComp {R S Q : PER} {a s t τ : Tree} (hτ : (R.arrow S).rel τ τ)
    (hs : (S.arrow Q).rel s s) (ha : gbTyRel Q a a) (ht : gbTmRel S (compT a s) t t) :
    (R.arrow (gbExt Q a)).rel (compT (pairT s t) τ) (pairT (compT s τ) (compT t τ)) := by
  have hp := gbExt_pair hs ha ht
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hτ x x' hx
  obtain ⟨p, p', f1, f2, hpp⟩ := hp y y' hy
  obtain ⟨b, _, g1, _, _⟩ := hs y' y' (grRel_right hy)
  obtain ⟨_, u, _, _, _, g3, _, _⟩ := ht y' y' (grRel_right hy)
  obtain rfl := f2.det (pairT_eval g1 g3)
  exact ⟨p, _, compT_eval e1 f1, pairT_eval (compT_eval e2 g1) (compT_eval e2 g3), hpp⟩

/-- `⟨p, q⟩ = id`. -/
theorem gbPairEta (R : PER) (a : Tree) :
    ((gbExt R a).arrow (gbExt R a)).rel (pairT fstT sndT) idT := by
  intro p q hpq
  obtain ⟨x, y, x', y', _, rfl, rfl, -⟩ := id hpq
  exact ⟨_, _, pairT_eval (fstT_eval x y) (sndT_eval x y), idT_eval _, hpq⟩

/-- The single substitution `⟨u⟩ = ⟨id, u⟩ = pairT idT u`. -/
theorem gbSgl_rel {R : PER} {a u u' : Tree} (ha : gbTyRel R a a) (hu : gbTmRel R a u u') :
    (R.arrow (gbExt R a)).rel (pairT idT u) (pairT idT u') :=
  gbExt_pair (id_typed R) ha ((gbTmRel_congr (gbTyU_symm (gbTyU_comp_id ha))).1 hu)

/-! ## Π and Σ: formation -/

/-- The lifting `σ↑ : Sub (Γ.A[σ]) (Δ.A)`. -/
theorem gbLift_rel {R S : PER} {a s s' : Tree} (ha : gbTyRel S a a)
    (hs : (R.arrow S).rel s s') :
    ((gbExt R (compT a s)).arrow (gbExt S a)).rel (gpLiftP s) (gpLiftP s') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, k1, k2, -, -⟩ := gbTyU_pt ha hy
  obtain rfl := gbAt_det (gbAt_comp_inv h1 e1) k1
  exact ⟨_, _, gpLift_eval e1, gpLift_eval e2, gbExt_mk hy k1 k2 hz⟩

theorem gbDec_piB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GbDec u c A)
    (hB : ∀ z, A.rel z z → gbAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GbDec u (.fork .leaf (.fork c f)) (gpPi A B) := by
  refine .pi hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

theorem gbDec_sgB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GbDec u c A)
    (hB : ∀ z, A.rel z z → gbAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GbDec u (.fork (.stem .leaf) (.fork c f)) (gpSg A B) := by
  refine .sg hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

/-- The fibres of a family over two related environments. -/
theorem gbFib_spec {u : Option PER} {R A : PER} {a b b' x x' z z' : Tree} (hl : gbUp u)
    (hb : gbTyU u (gbExt R a) b b') (hx : R.rel x x') (h1 : gbAt u a x A) (h2 : gbAt u a x' A)
    (hz : A.rel z z') :
    gbAt u b (.fork x z) (gbFib u b x z) ∧ gbAt u b' (.fork x' z') (gbFib u b x z) := by
  obtain ⟨T, k1, k2⟩ := hb _ _ (gbExt_mk hx (gbAt_up hl h1) (gbAt_up hl h2) hz)
  have e : gbFib u b x z = T := gbDen_spec k1
  rw [e]
  exact ⟨k1, k2⟩

theorem gbFib_resp {u : Option PER} {R A : PER} {a b x : Tree} (hl : gbUp u)
    (hb : gbTyU u (gbExt R a) b b) (hx : R.rel x x) (h1 : gbAt u a x A) :
    ∀ z z', A.rel z z' → gbFib u b x z = gbFib u b x z' := by
  intro z z' hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gbExt_mk hx (gbAt_up hl h1) (gbAt_up hl h1) hz)
  exact (gbDen_spec k1).trans (gbDen_spec k2).symm

theorem gbFib_eq {u : Option PER} {R A : PER} {a b b' x x' : Tree} (hl : gbUp u)
    (hb : gbTyU u (gbExt R a) b b') (hx : R.rel x x') (h1 : gbAt u a x A) (h2 : gbAt u a x' A) :
    ∀ z, A.rel z z → gbFib u b x z = gbFib u b' x' z := by
  intro z hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gbExt_mk hx (gbAt_up hl h1) (gbAt_up hl h2) hz)
  exact (gbDen_spec k1).trans (gbDen_spec k2).symm

/-- What `Π A B` denotes at an environment `x`. -/
theorem gbPiP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gbUp u) (hx : R.rel x x)
    (ha : gbAt u a x A) (hb : gbTyU u (gbExt R a) b b) :
    gbAt u (gpPiP a b) x (gpPi A (gbFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpPiP_eval e, gbDec_piB d (fun z hz => ?_) (gbFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gbAt_curry _ _ _ _ _).2 (gbFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- What `Σ A B` denotes at an environment `x`. -/
theorem gbSgP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gbUp u) (hx : R.rel x x)
    (ha : gbAt u a x A) (hb : gbTyU u (gbExt R a) b b) :
    gbAt u (gpSgP a b) x (gpSg A (gbFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpSgP_eval e, gbDec_sgB d (fun z hz => ?_) (gbFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gbAt_curry _ _ _ _ _).2 (gbFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- **Π-formation respects equality**, at either level. -/
theorem gbPiP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gbUp u)
    (ha : gbTyU u R a a') (hb : gbTyU u (gbExt R a) b b') :
    gbTyU u R (gpPiP a b) (gpPiP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gbTyU_pt ha hx
  have hb' : gbTyU u (gbExt R a') b' b' := by
    rw [← gbExt_eq (gbTyU_up hl ha)]
    exact gbTyU_right hb
  refine ⟨_, gbPiP_at hl (grRel_left hx) h1 (gbTyU_left hb), ?_⟩
  rw [gpPi_congr (gbFib_eq hl hb hx h1 h2)]
  exact gbPiP_at hl (grRel_right hx) h4 hb'

/-- **Σ-formation respects equality**, at either level. -/
theorem gbSgP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gbUp u)
    (ha : gbTyU u R a a') (hb : gbTyU u (gbExt R a) b b') :
    gbTyU u R (gpSgP a b) (gpSgP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gbTyU_pt ha hx
  have hb' : gbTyU u (gbExt R a') b' b' := by
    rw [← gbExt_eq (gbTyU_up hl ha)]
    exact gbTyU_right hb
  refine ⟨_, gbSgP_at hl (grRel_left hx) h1 (gbTyU_left hb), ?_⟩
  rw [gpSg_congr (gbFib_eq hl hb hx h1 h2)]
  exact gbSgP_at hl (grRel_right hx) h4 hb'

/-- `(Π A B)[σ] = Π A[σ] B[σ↑]`, at either level. -/
theorem gbPiP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gbUp u)
    (hs : (R.arrow S).rel s s) (ha : gbTyU u S a a) (hb : gbTyU u (gbExt S a) b b) :
    gbTyU u R (compT (gpPiP a b) s) (gpPiP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hy
  refine ⟨_, gbAt_comp e1 (gbPiP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpPiP_eval (compT_eval e2 ec),
    gbDec_piB dc (fun z hz => ?_) (gbFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gbFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gbAt_curry _ _ _ _ _).2 (gbAt_comp (gpLift_eval e2) k.2)

/-- `(Σ A B)[σ] = Σ A[σ] B[σ↑]`, at either level. -/
theorem gbSgP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gbUp u)
    (hs : (R.arrow S).rel s s) (ha : gbTyU u S a a) (hb : gbTyU u (gbExt S a) b b) :
    gbTyU u R (compT (gpSgP a b) s) (gpSgP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hy
  refine ⟨_, gbAt_comp e1 (gbSgP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpSgP_eval (compT_eval e2 ec),
    gbDec_sgB dc (fun z hz => ?_) (gbFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gbFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gbAt_curry _ _ _ _ _).2 (gbAt_comp (gpLift_eval e2) k.2)

/-! ## Π: abstraction and application -/

/-- **`λ = curryT`** sends terms of `B` over `Γ.A` to terms of `Π A B`. -/
theorem gbLam_rel {R : PER} {a b t t' : Tree} (ha : gbTyRel R a a)
    (hb : gbTyRel (gbExt R a) b b) (ht : gbTmRel (gbExt R a) b t t') :
    gbTmRel R (gpPiP a b) (curryT t) (curryT t') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hx
  have P1 := gbPiP_at gbUp_L (grRel_left hx) h1 hb
  have P2 := gbPiP_at gbUp_L (grRel_right hx) h2 hb
  rw [← gpPi_congr (gbFib_eq gbUp_L hb hx h1 h2)] at P2
  refine ⟨_, _, _, P1, P2, curry_eval t x, curry_eval t' x',
    gbFib_resp gbUp_L hb (grRel_left hx) h1, fun z z' hz => ?_⟩
  obtain ⟨T, w, w', k1, k2, f1, f2, hw⟩ := ht _ _ (gbExt_mk hx h1 h2 hz)
  refine ⟨w, w', (curry_beta _ _ _ _).2 f1, (curry_beta _ _ _ _).2 f2, ?_⟩
  have e : gbFib gbL b x z = T := gbDen_spec k1
  rw [e]
  exact hw

/-- **`app = uncurryT`** sends terms of `Π A B` to terms of `B` over `Γ.A`. -/
theorem gbApp_rel {R : PER} {a b t t' : Tree}
    (hb : gbTyRel (gbExt R a) b b) (ht : gbTmRel R (gpPiP a b) t t') :
    gbTmRel (gbExt R a) b (uncurryT t) (uncurryT t') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨P, g, g', k1, -, f1, f2, hg⟩ := ht x x' hx
  obtain rfl := gbAt_det k1 (gbPiP_at gbUp_L (grRel_left hx) h1 hb)
  obtain ⟨-, hm⟩ := hg
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  obtain ⟨T, l1, l2⟩ := hb _ _ (gbExt_mk hx h1 h2 hz)
  refine ⟨T, w, w', l1, l2, gpUncurry_eval f1 m1, gpUncurry_eval f2 m2, ?_⟩
  have e : gbFib gbL b x z = T := gbDen_spec l1
  rw [← e]
  exact hw

/-- β: `app (λ t) = t`. -/
theorem gbBeta {R : PER} {a b t : Tree} (ht : gbTmRel (gbExt R a) b t t) :
    gbTmRel (gbExt R a) b (uncurryT (curryT t)) t := by
  refine gbTmRel_symm (gbTmRel_ext ht ?_)
  intro p hp
  obtain ⟨S, w, w', -, -, e1, -, -⟩ := ht p p hp
  obtain ⟨x, z, _, _, _, rfl, _⟩ := hp
  exact ⟨w, e1, gpUncurry_eval (curry_eval t x) ((curry_beta _ _ _ _).2 e1)⟩

/-- η: `λ (app t) = t`. -/
theorem gbEta {R : PER} {a b t : Tree} (ha : gbTyRel R a a) (hb : gbTyRel (gbExt R a) b b)
    (ht : gbTmRel R (gpPiP a b) t t) : gbTmRel R (gpPiP a b) (curryT (uncurryT t)) t := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := ht x x' hx
  obtain ⟨A, h1, -, -, -⟩ := gbTyU_pt ha hx
  obtain rfl := gbAt_det k1 (gbPiP_at gbUp_L (grRel_left hx) h1 hb)
  obtain ⟨hr, hm⟩ := hg
  refine ⟨_, _, _, k1, k2, curry_eval _ x, f2, hr, fun z z' hz => ?_⟩
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  exact ⟨w, w', (curry_beta _ _ _ _).2 (gpUncurry_eval f1 m1), m2, hw⟩

/-- `(λ t)[σ] = λ (t[σ↑])`. -/
theorem gbLamSub {R S : PER} {a b t s : Tree} (hs : (R.arrow S).rel s s) (ha : gbTyRel S a a)
    (hb : gbTyRel (gbExt S a) b b) (ht : gbTmRel (gbExt S a) b t t) :
    gbTmRel R (compT (gpPiP a b) s) (compT (curryT t) s) (curryT (compT t (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := gbTmRel_sub hs (gbLam_rel ha hb ht) x x' hx
  obtain ⟨v, e1, e2⟩ := grCompT_inv f2
  obtain rfl := e2.det (curry_eval t v)
  obtain ⟨v1, v2, d1, -, hv⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e1.det d1
  obtain ⟨A, h1, -, -, -⟩ := gbTyU_pt ha (grRel_left hv)
  obtain rfl := gbAt_det (gbAt_comp_inv k2 e1) (gbPiP_at gbUp_L (grRel_left hv) h1 hb)
  refine ⟨_, g, _, k1, k2, f1, curry_eval _ x', gpPi_beh hg ?_⟩
  intro z r hr
  exact (curry_beta _ _ _ _).2 (compT_eval (gpLift_eval e1) ((curry_beta _ _ _ _).1 hr))

/-! ## Σ: pairs and projections -/

theorem gbPair_rel {R : PER} {a b x x' y y' : Tree} (ha : gbTyRel R a a)
    (hb : gbTyRel (gbExt R a) b b) (hx : gbTmRel R a x x')
    (hy : gbTmRel R (compT b (pairT idT x)) y y') :
    gbTmRel R (gpSgP a b) (pairT x y) (pairT x' y') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hr
  have P1 := gbSgP_at gbUp_L (grRel_left hr) h1 hb
  have P2 := gbSgP_at gbUp_L (grRel_right hr) h2 hb
  rw [← gpSg_congr (gbFib_eq gbUp_L hb hr h1 h2)] at P2
  obtain ⟨A2, u, u', k1, -, f1, f2, hu⟩ := hx r r' hr
  obtain rfl := gbAt_det k1 h1
  obtain ⟨T, w, w', l1, -, g1, g2, hw⟩ := hy r r' hr
  have l1' := gbAt_comp_inv l1 (pairT_eval (idT_eval r) f1)
  refine ⟨_, _, _, P1, P2, pairT_eval f1 g1, pairT_eval f2 g2,
    gbFib_resp gbUp_L hb (grRel_left hr) h1, u, w, u', w', rfl, rfl, hu, ?_⟩
  have e : gbFib gbL b r u = T := gbDen_spec l1'
  rw [e]
  exact hw

theorem gbFst_rel {R : PER} {a b t t' : Tree} (ha : gbTyRel R a a)
    (hb : gbTyRel (gbExt R a) b b) (ht : gbTmRel R (gpSgP a b) t t') :
    gbTmRel R a (compT fstT t) (compT fstT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gbAt_det k1 (gbSgP_at gbUp_L (grRel_left hr) h1 hb)
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, -⟩ := hp
  exact ⟨A, u, u', h1, h2, compT_eval f1 (fstT_eval _ _), compT_eval f2 (fstT_eval _ _), hu⟩

theorem gbSnd_rel {R : PER} {a b t t' : Tree} (ha : gbTyRel R a a)
    (hb : gbTyRel (gbExt R a) b b) (ht : gbTmRel R (gpSgP a b) t t') :
    gbTmRel R (compT b (pairT idT (compT fstT t))) (compT sndT t) (compT sndT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gbTyU_pt ha hr
  obtain ⟨P, p, p', k1, k2, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gbAt_det k1 (gbSgP_at gbUp_L (grRel_left hr) h1 hb)
  obtain ⟨P2, q, q', m1, -, g1, g2, hq⟩ := ht r' r' (grRel_right hr)
  obtain rfl := gbAt_det m1 k2
  obtain rfl := g2.det f2
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, hw⟩ := hp
  obtain ⟨-, v, z, v', z', rfl, he, hv, -⟩ := hq
  injection he with e1 e2
  have hv' : A.rel v u' := by rw [e1]; exact hv
  have huv : A.rel u v := A.trans hu (A.symm hv')
  obtain ⟨T, l1, l2⟩ := hb _ _ (gbExt_mk hr h1 h2 huv)
  refine ⟨T, w, w', gbAt_comp (pairT_eval (idT_eval r) (compT_eval f1 (fstT_eval u w))) l1,
    gbAt_comp (pairT_eval (idT_eval r') (compT_eval g1 (fstT_eval v z))) l2,
    compT_eval f1 (sndT_eval _ _), compT_eval f2 (sndT_eval _ _), ?_⟩
  have e : gbFib gbL b r u = T := gbDen_spec l1
  rw [← e]
  exact hw

/-- `fst (x, y) = x`. -/
theorem gbFstPair {R : PER} {a b x y : Tree} (hx : gbTmRel R a x x)
    (hy : gbTmRel R (compT b (pairT idT x)) y y) :
    gbTmRel R a (compT fstT (pairT x y)) x := by
  refine gbTmRel_symm (gbTmRel_ext hx ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨u, f1, compT_eval (pairT_eval f1 g1) (fstT_eval _ _)⟩

/-- `snd (x, y) = y`. -/
theorem gbSndPair {R : PER} {a b x y : Tree} (hx : gbTmRel R a x x)
    (hy : gbTmRel R (compT b (pairT idT x)) y y) :
    gbTmRel R (compT b (pairT idT x)) (compT sndT (pairT x y)) y := by
  refine gbTmRel_symm (gbTmRel_ext hy ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨w, g1, compT_eval (pairT_eval f1 g1) (sndT_eval _ _)⟩

/-- `(fst t, snd t) = t`. -/
theorem gbSgEta {R : PER} {a b t : Tree} (ha : gbTyRel R a a) (hb : gbTyRel (gbExt R a) b b)
    (ht : gbTmRel R (gpSgP a b) t t) :
    gbTmRel R (gpSgP a b) (pairT (compT fstT t) (compT sndT t)) t := by
  refine gbTmRel_symm (gbTmRel_ext ht ?_)
  intro r hr
  obtain ⟨A, h1, -, -, -⟩ := gbTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, -, hp⟩ := ht r r hr
  obtain rfl := gbAt_det k1 (gbSgP_at gbUp_L hr h1 hb)
  obtain ⟨-, u, w, u', w', rfl, -⟩ := hp
  exact ⟨_, f1, pairT_eval (compT_eval f1 (fstT_eval _ _)) (compT_eval f1 (sndT_eval _ _))⟩

/-- `(a, b)[σ] = (a[σ], b[σ])`. -/
theorem gbPairSub {R S : PER} {a b x y s : Tree} (hs : (R.arrow S).rel s s)
    (ha : gbTyRel S a a) (hb : gbTyRel (gbExt S a) b b) (hx : gbTmRel S a x x)
    (hy : gbTmRel S (compT b (pairT idT x)) y y) :
    gbTmRel R (compT (gpSgP a b) s) (compT (pairT x y) s) (pairT (compT x s) (compT y s)) := by
  refine gbTmRel_ext (gbTmRel_sub hs (gbPair_rel ha hb hx hy)) ?_
  intro r hr
  obtain ⟨v, _, e, _, hv⟩ := hs r r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx v v (grRel_left hv)
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy v v (grRel_left hv)
  exact ⟨_, compT_eval e (pairT_eval f1 g1), pairT_eval (compT_eval e f1) (compT_eval e g1)⟩

/-! ## Constants: the booleans, the universe -/

theorem gbKTy {u : Option PER} {c : Tree} {S : PER} (d : GbDec u c S) (R : PER) :
    gbTyU u R (.fork .leaf c) (.fork .leaf c) :=
  fun _ _ _ => ⟨S, gbK_at d, gbK_at d⟩

theorem gbKTy_sub {u : Option PER} {c s : Tree} {S R Q : PER} (d : GbDec u c S)
    (hs : (R.arrow Q).rel s s) : gbTyU u R (compT (.fork .leaf c) s) (.fork .leaf c) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, ⟨c, compT_eval e (Eval.k _ _), d⟩, gbK_at d⟩

theorem gbKTm {c v : Tree} {S : PER} (d : GbDec gbL c S) (hv : S.rel v v) (R : PER) :
    gbTmRel R (.fork .leaf c) (.fork .leaf v) (.fork .leaf v) :=
  fun _ _ _ => ⟨S, v, v, gbK_at d, gbK_at d, Eval.k _ _, Eval.k _ _, hv⟩

theorem gbKTm_sub {c v s : Tree} {S R Q : PER} (d : GbDec gbL c S) (hv : S.rel v v)
    (hs : (R.arrow Q).rel s s) :
    gbTmRel R (.fork .leaf c) (compT (.fork .leaf v) s) (.fork .leaf v) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, v, v, gbK_at d, gbK_at d, compT_eval e (Eval.k _ _), Eval.k _ _, hv⟩

/-- A boolean term takes one value, `tt` or `ff`, at two related environments. -/
theorem gbBoolTm {R : PER} {b b' x x' : Tree} (hb : gbTmRel R (.fork .leaf .leaf) b b')
    (hx : R.rel x x') : ∃ v, Eval b x v ∧ Eval b' x' v ∧ Eval b x' v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨S, v, v', k1, -, e1, e2, hv⟩ := hb x x' hx
  obtain ⟨S2, w, w', k3, -, g1, g2, hw⟩ := hb x' x' (grRel_right hx)
  obtain rfl := gbAt_det k1 (gbK_at .bool)
  obtain rfl := gbAt_det k3 (gbK_at .bool)
  obtain rfl := e2.det g2
  have hvv : v = v' ∧ (v = tt ∨ v = ff) := by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans h2.symm, .inl h1⟩
    · exact ⟨h1.trans h2.symm, .inr h1⟩
  have hww : w = v' := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
  refine ⟨v, e1, ?_, ?_, hvv.2⟩
  · rw [hvv.1]; exact e2
  · rw [hvv.1, ← hww]; exact g1

/-- **`if` respects equality** and has the dependent type `C[⟨b⟩]`. -/
theorem gbIf_rel {R : PER} {c ct ct' cf cf' b b' : Tree}
    (hct : gbTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct')
    (hcf : gbTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf')
    (hb : gbTmRel R (.fork .leaf .leaf) b b') :
    gbTmRel R (compT c (pairT idT b)) (gpIfP ct cf b) (gpIfP ct' cf' b') := by
  intro x x' hx
  obtain ⟨v, e1, e2, e3, hv⟩ := gbBoolTm hb hx
  rcases hv with rfl | rfl
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hct x x' hx
    exact ⟨T, u, u',
      gbAt_comp (pairT_eval (idT_eval x) e1)
        (gbAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gbAt_comp (pairT_eval (idT_eval x') e3)
        (gbAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_tt e1 f1, gpIf_tt e2 f2, hu⟩
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hcf x x' hx
    exact ⟨T, u, u',
      gbAt_comp (pairT_eval (idT_eval x) e1)
        (gbAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gbAt_comp (pairT_eval (idT_eval x') e3)
        (gbAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_ff e1 f1, gpIf_ff e2 f2, hu⟩

/-- `if C ct cf true = ct`. -/
theorem gbIfTrue {R : PER} {c ct cf : Tree}
    (hct : gbTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct) :
    gbTmRel R (compT c (pairT idT (.fork .leaf tt))) (gpIfP ct cf (.fork .leaf tt)) ct := by
  refine gbTmRel_symm (gbTmRel_ext hct ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct x x hx
  exact ⟨u, f1, gpIf_tt (Eval.k _ _) f1⟩

/-- `if C ct cf false = cf`. -/
theorem gbIfFalse {R : PER} {c ct cf : Tree}
    (hcf : gbTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf) :
    gbTmRel R (compT c (pairT idT (.fork .leaf ff))) (gpIfP ct cf (.fork .leaf ff)) cf := by
  refine gbTmRel_symm (gbTmRel_ext hcf ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf x x hx
  exact ⟨u, f1, gpIf_ff (Eval.k _ _) f1⟩

/-- `(if C ct cf b)[σ] = if C[σ↑] ct[σ] cf[σ] b[σ]`. -/
theorem gbIfSub {R S : PER} {c ct cf b s : Tree} (hs : (R.arrow S).rel s s)
    (hct : gbTmRel S (compT c (pairT idT (.fork .leaf tt))) ct ct)
    (hcf : gbTmRel S (compT c (pairT idT (.fork .leaf ff))) cf cf)
    (hb : gbTmRel S (.fork .leaf .leaf) b b) :
    gbTmRel R (compT (compT c (pairT idT b)) s) (compT (gpIfP ct cf b) s)
      (gpIfP (compT ct s) (compT cf s) (compT b s)) := by
  refine gbTmRel_ext (gbTmRel_sub hs (gbIf_rel hct hcf hb)) ?_
  intro x hx
  obtain ⟨y, _, e, _, hy⟩ := hs x x hx
  obtain ⟨v, e1, -, -, hv⟩ := gbBoolTm hb (grRel_left hy)
  rcases hv with rfl | rfl
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_tt e1 f1), gpIf_tt (compT_eval e e1) (compT_eval e f1)⟩
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_ff e1 f1), gpIf_ff (compT_eval e e1) (compT_eval e f1)⟩

/-- **Terms of the universe are programs computing small codes**, compared by
what the codes denote. -/
theorem gbTmU_iff {R : PER} {t t' : Tree} :
    gbTmRel R (.fork .leaf (.stem .leaf)) t t' ↔ gbTyU none R t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain rfl := gbAt_det k1 (gbK_at (.univ rfl))
    obtain ⟨P, d1, d2⟩ := hy
    exact ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩
  · intro h x x' hx
    obtain ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩ := h x x' hx
    exact ⟨gbU, y, y', gbK_at (.univ rfl), gbK_at (.univ rfl), e1, e2, P, d1, d2⟩

/-- `El` is the identity on programs: a term of the universe is a type. -/
theorem gbEl_rel {R : PER} {a a' : Tree} (ha : gbTmRel R (.fork .leaf (.stem .leaf)) a a') :
    gbTyRel R a a' :=
  gbTyU_up gbUp_none (gbTmU_iff.1 ha)

/-- The code `π a b` respects equality. -/
theorem gbPiC_rel {R : PER} {a a' b b' : Tree} (ha : gbTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gbTmRel (gbExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gbTmRel R (.fork .leaf (.stem .leaf)) (gpPiP a b) (gpPiP a' b') :=
  gbTmU_iff.2 (gbPiP_rel gbUp_none (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))

/-- The code `σ a b` respects equality. -/
theorem gbSgC_rel {R : PER} {a a' b b' : Tree} (ha : gbTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gbTmRel (gbExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gbTmRel R (.fork .leaf (.stem .leaf)) (gpSgP a b) (gpSgP a' b') :=
  gbTmU_iff.2 (gbSgP_rel gbUp_none (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))

end Gat
end TreeCalculus
