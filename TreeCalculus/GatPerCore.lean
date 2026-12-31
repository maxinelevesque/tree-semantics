/-
# A universe of dependent type codes over trees, and its partial equivalence relations

The semantic layer of the program model of the whole type theory `TT.pres`
(`GatPerModel`). Types there are programs computing *codes*, and a code is a
tree that contains the programs computing its families; what a code means is
a partial equivalence relation (PER) on trees, its elements and their
equality. This module defines the codes, their meaning, and the
constructions on PERs that the model uses, with the laws they satisfy up to
the PERs' equality.

**Codes and their meaning.** `GpDec u c S` says that the tree `c` is a code
denoting the PER `S`. It is an inductive relation, since a code's meaning is
not a structural recursion on trees: the code `π a f` = `fork △ (fork a f)`
denotes the dependent product `gpPi A B` of `A` (what `a` denotes) and of the
family `B x` that the program `f` computes at each element `x` of `A`, and
`f x` is not a subtree of the code. Likewise `σ a f` = `fork (stem △)
(fork a f)` denotes the dependent sum `gpSg A B`, and `△` denotes the
booleans `boolPER`. The parameter `u` is the meaning of the code `stem △` of
the universe: `none` for small codes (booleans, `π`, `σ`), and `gpL = some
gpU` for large ones, where `gpU` is the PER of small codes, two codes being
equal when they denote the same PER. So the universe is the PER of trees
that are small codes, it is itself a type (the large code `stem △`), and
there is no size problem: codes are trees, not types.

* `gpPi`, `gpSg`, `gpPi_congr`, `gpSg_congr`   dependent products and sums of PERs; they
                                  depend on the family only on the domain
* **`GpDec`**, **`gpDec_det`**    codes and their meaning, which is a partial function:
                                  a code denotes at most one PER (at either level)
* `gpDec_lift`, `gpU`, `gpL`     small codes are large codes; the universe as a PER
* `gpAt`, `gpAt_det`, `gpDen`, `gpDen_spec`   a program `t` at an input `x` denotes `S`,
                                  and the PER it denotes (chosen classically, for proofs only)
* `gpExt`, `gpCtxEl`, `gpConRel`  environments of contexts: `fork Γ A` is `Γ` extended by
                                  the type `A`, a dependent sum over the environments of `Γ`
* `gpTyU`, `gpTyRel`, `gpTmRel`   equality of types (programs computing codes, compared by
                                  the PERs they denote) and of terms (compared extensionally)
* `gpTyU_comp`, `gpTmRel_sub`, `gpExt_pair`, `gpSgl_rel`, `gpLift_rel`, …   the CwF
                                  structure: substitution is composition of programs,
                                  `p = fstT`, `q = sndT`, `⟨σ, t⟩ = pairT σ t`, `ε = K △`,
                                  `⟨u⟩ = pairT idT u`, `σ↑ = pairT (σ ∘ fstT) sndT`
* **`gpPiP_rel`**, **`gpSgP_rel`**, `gpPiP_sub`, `gpSgP_sub`   Π and Σ: the program
                                  `gpPiP a b` computes the code `π (a x) (curryAt b x)`, at
                                  either level, and respects substitution
* **`gpLam_rel`**, **`gpApp_rel`**, `gpBeta`, `gpEta`, `gpLamSub`   `λ = curryT`,
                                  `app = uncurryT`, with β and η up to equality
* `gpPair_rel`, `gpFst_rel`, `gpSnd_rel`, `gpFstPair`, `gpSndPair`, `gpSgEta`, `gpPairSub`
                                  pairs are `pairT`, projections `fstT`, `sndT`
* `gpIfP`, **`gpIf_rel`**, `gpIfTrue`, `gpIfFalse`, `gpIfSub`   dependent elimination of
                                  the booleans by triage on `tt = stem △` and `ff = △`
* **`gpTmU_iff`**, `gpEl_rel`, `gpPiC_rel`, `gpSgC_rel`   terms of the universe are
                                  programs computing small codes; `El` is the identity

Not proved here. Anything about the type theory itself: the model and its
soundness are in `GatPerModel`. The universe has only the booleans and the
small codes closed under `π` and `σ` (no natural numbers, no identity types, no
universe inside the universe). The PERs are compared as Lean structures, so
equality of codes in the universe is equality of their meanings, a proposition
of Lean that no tree here checks; `gpDen` picks a code's meaning by classical
choice, inside proofs only.
-/
import TreeCalculus.GatRealCwF

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Dependent products and sums of PERs -/

/-- **Dependent product** of a family `B` of PERs over `A`: programs sending
related inputs `x`, `x'` to outputs related in `B x`. The first conjunct asks
the family to respect `A`; when it does not, the product is empty. -/
def gpPi (A : PER) (B : Tree → PER) : PER where
  rel g g' := (∀ x x', A.rel x x' → B x = B x') ∧
    ∀ x x', A.rel x x' → ∃ y y', Eval g x y ∧ Eval g' x' y' ∧ (B x).rel y y'
  symm := by
    intro g g' h
    obtain ⟨hr, hm⟩ := h
    refine ⟨hr, fun x x' hx => ?_⟩
    obtain ⟨y, y', e1, e2, hy⟩ := hm x' x (A.symm hx)
    refine ⟨y', y, e2, e1, ?_⟩
    rw [hr x x' hx]
    exact (B x').symm hy
  trans := by
    intro g g' g'' h1 h2
    obtain ⟨hr, hm1⟩ := h1
    obtain ⟨-, hm2⟩ := h2
    refine ⟨hr, fun x x' hx => ?_⟩
    obtain ⟨y, y', e1, e2, hy⟩ := hm1 x x' hx
    obtain ⟨z, z', f1, f2, hz⟩ := hm2 x' x' (A.trans (A.symm hx) hx)
    obtain rfl := e2.det f1
    refine ⟨y, z', e1, f2, (B x).trans hy ?_⟩
    rw [hr x x' hx]
    exact hz

/-- **Dependent sum** of a family `B` of PERs over `A`: pairs `fork x y` with
`x` in `A` and `y` in `B x`. -/
def gpSg (A : PER) (B : Tree → PER) : PER where
  rel p q := (∀ x x', A.rel x x' → B x = B x') ∧
    ∃ x y x' y', p = .fork x y ∧ q = .fork x' y' ∧ A.rel x x' ∧ (B x).rel y y'
  symm := by
    intro p q h
    obtain ⟨hr, x, y, x', y', rfl, rfl, hx, hy⟩ := h
    refine ⟨hr, x', y', x, y, rfl, rfl, A.symm hx, ?_⟩
    rw [← hr x x' hx]
    exact (B x).symm hy
  trans := by
    intro p q r h1 h2
    obtain ⟨hr, x, y, x', y', rfl, rfl, hx, hy⟩ := h1
    obtain ⟨-, x2, y2, x'', y'', e, rfl, hx', hy'⟩ := h2
    injection e with e1 e2
    subst e1 e2
    refine ⟨hr, x, y, x'', y'', rfl, rfl, A.trans hx hx', (B x).trans hy ?_⟩
    rw [hr x _ hx]
    exact hy'

theorem gpPi_congr {A : PER} {B B' : Tree → PER} (h : ∀ x, A.rel x x → B x = B' x) :
    gpPi A B = gpPi A B' := by
  apply grPER_eq
  intro g g'
  constructor
  · intro hg
    obtain ⟨hr, hm⟩ := hg
    refine ⟨fun x x' hx => ?_, fun x x' hx => ?_⟩
    · rw [← h x (grRel_left hx), ← h x' (grRel_right hx)]
      exact hr x x' hx
    · obtain ⟨y, y', e1, e2, hy⟩ := hm x x' hx
      refine ⟨y, y', e1, e2, ?_⟩
      rw [← h x (grRel_left hx)]
      exact hy
  · intro hg
    obtain ⟨hr, hm⟩ := hg
    refine ⟨fun x x' hx => ?_, fun x x' hx => ?_⟩
    · rw [h x (grRel_left hx), h x' (grRel_right hx)]
      exact hr x x' hx
    · obtain ⟨y, y', e1, e2, hy⟩ := hm x x' hx
      refine ⟨y, y', e1, e2, ?_⟩
      rw [h x (grRel_left hx)]
      exact hy

theorem gpSg_congr {A : PER} {B B' : Tree → PER} (h : ∀ x, A.rel x x → B x = B' x) :
    gpSg A B = gpSg A B' := by
  apply grPER_eq
  intro p q
  constructor
  · intro hp
    obtain ⟨hr, x, y, x', y', rfl, rfl, hx, hy⟩ := hp
    refine ⟨fun z z' hz => ?_, x, y, x', y', rfl, rfl, hx, ?_⟩
    · rw [← h z (grRel_left hz), ← h z' (grRel_right hz)]
      exact hr z z' hz
    · rw [← h x (grRel_left hx)]
      exact hy
  · intro hp
    obtain ⟨hr, x, y, x', y', rfl, rfl, hx, hy⟩ := hp
    refine ⟨fun z z' hz => ?_, x, y, x', y', rfl, rfl, hx, ?_⟩
    · rw [h z (grRel_left hz), h z' (grRel_right hz)]
      exact hr z z' hz
    · rw [h x (grRel_left hx)]
      exact hy

/-- Elements of a dependent product may be replaced by programs with the same
results. -/
theorem gpPi_beh {A : PER} {B : Tree → PER} {g g' h : Tree} (hg : (gpPi A B).rel g g')
    (hh : ∀ z r, Eval g' z r → Eval h z r) : (gpPi A B).rel g h := by
  obtain ⟨hr, hm⟩ := hg
  refine ⟨hr, fun z z' hz => ?_⟩
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  exact ⟨w, w', m1, hh _ _ m2, hw⟩

/-! ## Codes and what they denote -/

/-- **Codes of types and their meanings.** `GpDec u c S`: the tree `c` is a
code denoting the PER `S`.
* `△` codes the booleans;
* `stem △` codes the universe, whose meaning is `P` when `u = some P` (no
  meaning when `u = none`: small codes do not contain the universe);
* `fork △ (fork a f)` codes the dependent product of `A` (the meaning of `a`)
  and of the family whose fibre at `x` is the meaning of the code that the
  program `f` computes at `x`; the family must respect `A`;
* `fork (stem △) (fork a f)` codes the dependent sum, likewise. -/
inductive GpDec (uP : Option PER) : Tree → PER → Prop where
  | bool : GpDec uP .leaf boolPER
  | univ {P : PER} : uP = some P → GpDec uP (.stem .leaf) P
  | pi {a f : Tree} {A : PER} {B : Tree → PER} : GpDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GpDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GpDec uP (.fork .leaf (.fork a f)) (gpPi A B)
  | sg {a f : Tree} {A : PER} {B : Tree → PER} : GpDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GpDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GpDec uP (.fork (.stem .leaf) (.fork a f)) (gpSg A B)

/-- **A code denotes at most one PER**, at two levels whose universes agree. -/
theorem gpDec_det {u1 u2 : Option PER} (hu : ∀ P P', u1 = some P → u2 = some P' → P = P')
    {c : Tree} {S S' : PER} (h1 : GpDec u1 c S) (h2 : GpDec u2 c S') : S = S' := by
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

theorem gpSame_hu (u : Option PER) : ∀ P P', u = some P → u = some P' → P = P' := by
  intro P P' h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

/-- Small codes are codes at every level, with the same meaning. -/
theorem gpDec_lift {u : Option PER} {c : Tree} {S : PER} (h : GpDec none c S) : GpDec u c S := by
  induction h with
  | bool => exact .bool
  | univ h => cases h
  | pi ha hf hB hr iha ihB => exact .pi iha hf ihB hr
  | sg ha hf hB hr iha ihB => exact .sg iha hf ihB hr

/-- **The universe**: small codes, equal when they denote the same PER. -/
def gpU : PER where
  rel c c' := ∃ S, GpDec none c S ∧ GpDec none c' S
  symm := by
    intro c c' h
    obtain ⟨S, h1, h2⟩ := h
    exact ⟨S, h2, h1⟩
  trans := by
    intro c c' c'' h1 h2
    obtain ⟨S, d1, d2⟩ := h1
    obtain ⟨S', d2', d3⟩ := h2
    obtain rfl := gpDec_det (gpSame_hu none) d2 d2'
    exact ⟨_, d1, d3⟩

/-- The large level: the code `stem △` denotes the universe. -/
abbrev gpL : Option PER := some gpU

/-- The levels whose codes are large codes: `none` and `gpL`. -/
def gpUp (u : Option PER) : Prop := ∀ c S, GpDec u c S → GpDec gpL c S

theorem gpUp_L : gpUp gpL := fun _ _ d => d
theorem gpUp_none : gpUp none := fun _ _ d => gpDec_lift d

/-! ## Programs denoting PERs -/

/-- The program `t` at the input `x` computes a code denoting `S`. -/
def gpAt (u : Option PER) (t x : Tree) (S : PER) : Prop := ∃ c, Eval t x c ∧ GpDec u c S

theorem gpAt_det {u : Option PER} {t x : Tree} {S S' : PER} (h : gpAt u t x S)
    (h' : gpAt u t x S') : S = S' := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨c', e', d'⟩ := h'
  obtain rfl := e.det e'
  exact gpDec_det (gpSame_hu u) d d'

theorem gpAt_up {u : Option PER} {t x : Tree} {S : PER} (hl : gpUp u) (h : gpAt u t x S) :
    gpAt gpL t x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, e, hl _ _ d⟩

theorem gpAt_comp {u : Option PER} {a s x y : Tree} {S : PER} (hs : Eval s x y)
    (h : gpAt u a y S) : gpAt u (compT a s) x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, compT_eval hs e, d⟩

theorem gpAt_comp_inv {u : Option PER} {a s x y : Tree} {S : PER} (h : gpAt u (compT a s) x S)
    (hs : Eval s x y) : gpAt u a y S := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨b, h1, h2⟩ := grCompT_inv e
  obtain rfl := hs.det h1
  exact ⟨c, h2, d⟩

theorem gpAt_curry (u : Option PER) (b x z : Tree) (T : PER) :
    gpAt u (curryAt b x) z T ↔ gpAt u b (.fork x z) T := by
  constructor
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).1 e, d⟩
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).2 e, d⟩

theorem gpK_at {u : Option PER} {c x : Tree} {S : PER} (d : GpDec u c S) :
    gpAt u (.fork .leaf c) x S :=
  ⟨c, Eval.k _ _, d⟩

/-- The PER denoted by `t` at `x` (empty when there is none). Chosen
classically: it is used in proofs only, never computed. -/
noncomputable def gpDen (u : Option PER) (t x : Tree) : PER :=
  open Classical in if h : ∃ S, gpAt u t x S then h.choose else grEmpty

theorem gpDen_spec {u : Option PER} {t x : Tree} {S : PER} (h : gpAt u t x S) :
    gpDen u t x = S := by
  have hex : ∃ S, gpAt u t x S := ⟨S, h⟩
  unfold gpDen
  split
  · next h' => exact gpAt_det h'.choose_spec h
  · next h' => exact absurd hex h'

/-- The fibre at `z` of the family that `b` computes over the environment `x`. -/
noncomputable def gpFib (u : Option PER) (b x z : Tree) : PER := gpDen u b (.fork x z)

/-! ## Contexts -/

/-- **Context extension**: pairs `fork x y` with `x` an environment of `R` and
`y` an element of the type that the program `a` computes at `x`. -/
def gpExt (R : PER) (a : Tree) : PER where
  rel p q := ∃ x y x' y' S, p = .fork x y ∧ q = .fork x' y' ∧ R.rel x x' ∧
    gpAt gpL a x S ∧ gpAt gpL a x' S ∧ S.rel y y'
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
    obtain rfl := gpAt_det h2 h1'
    exact ⟨x, y, x'', y'', _, rfl, rfl, R.trans hx hx', h1, h2', PER.trans _ hy hy'⟩

theorem gpExt_mk {R A : PER} {a x x' z z' : Tree} (hx : R.rel x x') (h1 : gpAt gpL a x A)
    (h2 : gpAt gpL a x' A) (hz : A.rel z z') : (gpExt R a).rel (.fork x z) (.fork x' z') :=
  ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩

/-- **Environments of a context**, by structural recursion on the tree: `△`
is the empty context, `fork Γ A` extends `Γ` by `A`; any other tree is a
context with no environments. -/
def gpCtxEl : Tree → PER
  | .leaf => grUnit
  | .stem _ => grEmpty
  | .fork g a => gpExt (gpCtxEl g) a

@[simp] theorem gpCtxEl_leaf : gpCtxEl .leaf = grUnit := rfl
@[simp] theorem gpCtxEl_fork (g a : Tree) : gpCtxEl (.fork g a) = gpExt (gpCtxEl g) a := rfl

/-- Equality of contexts: the same environments. -/
def gpConRel (g g' : Tree) : Prop := ∀ p q, (gpCtxEl g).rel p q ↔ (gpCtxEl g').rel p q

theorem gpCtxEl_congr {g g' : Tree} (h : gpConRel g g') : gpCtxEl g = gpCtxEl g' := grPER_eq h

/-! ## Types and terms -/

/-- **Equality of types over `R`** at level `u`: at related environments the
two programs compute codes denoting the same PER. -/
def gpTyU (u : Option PER) (R : PER) (a a' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S, gpAt u a x S ∧ gpAt u a' x' S

/-- Equality of types of the model (large codes). -/
abbrev gpTyRel (R : PER) (a a' : Tree) : Prop := gpTyU gpL R a a'

/-- **Equality of terms of type `a` over `R`**: at related environments the
type denotes one PER at both, and the two programs compute elements related
by it. -/
def gpTmRel (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gpAt gpL a x S ∧ gpAt gpL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ S.rel y y'

theorem gpTyU_symm {u : Option PER} {R : PER} {a a' : Tree} (h : gpTyU u R a a') :
    gpTyU u R a' a := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x' x (R.symm hx)
  exact ⟨S, h2, h1⟩

theorem gpTyU_trans {u : Option PER} {R : PER} {a a' a'' : Tree} (h1 : gpTyU u R a a')
    (h2 : gpTyU u R a' a'') : gpTyU u R a a'' := by
  intro x x' hx
  obtain ⟨S, e1, e2⟩ := h1 x x' hx
  obtain ⟨S', f1, f2⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gpAt_det e2 f1
  exact ⟨_, e1, f2⟩

theorem gpTyU_left {u : Option PER} {R : PER} {a a' : Tree} (h : gpTyU u R a a') :
    gpTyU u R a a :=
  gpTyU_trans h (gpTyU_symm h)

theorem gpTyU_right {u : Option PER} {R : PER} {a a' : Tree} (h : gpTyU u R a a') :
    gpTyU u R a' a' :=
  gpTyU_trans (gpTyU_symm h) h

theorem gpTyU_up {u : Option PER} {R : PER} {a a' : Tree} (hl : gpUp u) (h : gpTyU u R a a') :
    gpTyRel R a a' := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x x' hx
  exact ⟨S, gpAt_up hl h1, gpAt_up hl h2⟩

/-- Equal types denote one PER at both of two related environments. -/
theorem gpTyU_pt {u : Option PER} {R : PER} {a a' x x' : Tree} (h : gpTyU u R a a')
    (hx : R.rel x x') :
    ∃ S, gpAt u a x S ∧ gpAt u a x' S ∧ gpAt u a' x S ∧ gpAt u a' x' S := by
  obtain ⟨S, e1, e2⟩ := h x x' hx
  obtain ⟨S2, f1, f2⟩ := h x' x' (grRel_right hx)
  obtain ⟨S3, g1, g2⟩ := h x x (grRel_left hx)
  obtain rfl := gpAt_det e2 f2
  obtain rfl := gpAt_det e1 g1
  exact ⟨_, e1, f1, g2, e2⟩

theorem gpTmRel_symm {R : PER} {a t t' : Tree} (h : gpTmRel R a t t') : gpTmRel R a t' t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x' x (R.symm hx)
  exact ⟨S, y', y, h2, h1, e2, e1, S.symm hy⟩

theorem gpTmRel_trans {R : PER} {a t t' t'' : Tree} (h1 : gpTmRel R a t t')
    (h2 : gpTmRel R a t' t'') : gpTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h1 x x' hx
  obtain ⟨S', z, z', b1, b2, f1, f2, hz⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gpAt_det a2 b1
  obtain rfl := e2.det f1
  exact ⟨_, _, _, a1, a2, e1, f2, PER.trans _ hy hz⟩

/-- A term may be replaced, on the right, by a program with the same results
on the environments. -/
theorem gpTmRel_ext {R : PER} {a t t' t'' : Tree} (h : gpTmRel R a t t')
    (he : ∀ x, R.rel x x → ∃ r, Eval t' x r ∧ Eval t'' x r) : gpTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x x' hx
  obtain ⟨r, f1, f2⟩ := he x' (grRel_right hx)
  obtain rfl := e2.det f1
  exact ⟨S, y, _, h1, h2, e1, f2, hy⟩

/-- Terms of equal types are the same. -/
theorem gpTmRel_congr {R : PER} {a a' t t' : Tree} (ha : gpTyRel R a a') :
    gpTmRel R a t t' ↔ gpTmRel R a' t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, -, k3, k4⟩ := gpTyU_pt ha hx
    obtain rfl := gpAt_det a1 k1
    exact ⟨_, y, y', k3, k4, e1, e2, hy⟩
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, k2, k3, -⟩ := gpTyU_pt ha hx
    obtain rfl := gpAt_det a1 k3
    exact ⟨_, y, y', k1, k2, e1, e2, hy⟩

/-- Extensions by equal types are the same. -/
theorem gpExt_congr {R : PER} {a a' : Tree} (ha : gpTyRel R a a') (p q : Tree) :
    (gpExt R a).rel p q ↔ (gpExt R a').rel p q := by
  constructor
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, -, k3, k4⟩ := gpTyU_pt ha hx
    obtain rfl := gpAt_det h1 k1
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k3, k4, hy⟩
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, k2, k3, -⟩ := gpTyU_pt ha hx
    obtain rfl := gpAt_det h1 k3
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k1, k2, hy⟩

theorem gpExt_eq {R : PER} {a a' : Tree} (ha : gpTyRel R a a') : gpExt R a = gpExt R a' :=
  grPER_eq (gpExt_congr ha)

theorem gpConRel_ext {g g' a a' : Tree} (hg : gpConRel g g') (ha : gpTyRel (gpCtxEl g) a a') :
    gpConRel (.fork g a) (.fork g' a') := by
  intro p q
  show (gpExt (gpCtxEl g) a).rel p q ↔ (gpExt (gpCtxEl g') a').rel p q
  rw [← gpCtxEl_congr hg]
  exact gpExt_congr ha p q

/-! ## The CwF structure -/

theorem gpTyU_comp {u : Option PER} {R S : PER} {s s' a a' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gpTyU u S a a') : gpTyU u R (compT a s) (compT a' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, h1, h2⟩ := ha y y' hy
  exact ⟨T, gpAt_comp e1 h1, gpAt_comp e2 h2⟩

theorem gpTyU_comp_id {u : Option PER} {R : PER} {a : Tree} (ha : gpTyU u R a a) :
    gpTyU u R (compT a idT) a := by
  intro x x' hx
  obtain ⟨T, h1, h2⟩ := ha x x' hx
  exact ⟨T, gpAt_comp (idT_eval x) h1, h2⟩

theorem gpTyU_assoc {u : Option PER} {R S Q : PER} {s t a : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (ha : gpTyU u Q a a) :
    gpTyU u R (compT a (compT t s)) (compT (compT a t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, g1, g2⟩ := ha z z' hz
  exact ⟨P, gpAt_comp (compT_eval e1 f1) g1, gpAt_comp e2 (gpAt_comp f2 g2)⟩

theorem gpTmRel_sub {R S : PER} {s s' a t t' : Tree} (hs : (R.arrow S).rel s s')
    (ht : gpTmRel S a t t') : gpTmRel R (compT a s) (compT t s) (compT t' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, k2, f1, f2, hu⟩ := ht y y' hy
  obtain ⟨w, w', g1, g2, hw⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e2.det g2
  obtain ⟨T2, -, -, l1, l2, -, -, -⟩ := ht _ _ hw
  obtain rfl := gpAt_det k2 l2
  exact ⟨_, u, u', gpAt_comp e1 k1, gpAt_comp g1 l1, compT_eval e1 f1, compT_eval e2 f2, hu⟩

theorem gpTmRel_comp_id {R : PER} {a t t' : Tree} (ht : gpTmRel R a t t') :
    gpTmRel R a (compT t idT) t' := by
  intro x x' hx
  obtain ⟨S, u, u', k1, k2, f1, f2, hu⟩ := ht x x' hx
  exact ⟨S, u, u', k1, k2, compT_eval (idT_eval x) f1, f2, hu⟩

theorem gpTmRel_assoc {R S Q : PER} {s t a u : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (hu : gpTmRel Q a u u) :
    gpTmRel R (compT a (compT t s)) (compT u (compT t s)) (compT (compT u t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, w, w', g1, g2, g3, g4, hw⟩ := hu z z' hz
  exact ⟨P, w, w', gpAt_comp (compT_eval e1 f1) g1, gpAt_comp (compT_eval e2 f2) g2,
    compT_eval (compT_eval e1 f1) g3, compT_eval e2 (compT_eval f2 g4), hw⟩

theorem gpExt_fst (R : PER) (a : Tree) : ((gpExt R a).arrow R).rel fstT fstT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, -⟩ := h
  exact ⟨x, x', fstT_eval _ _, fstT_eval _ _, hx⟩

theorem gpExt_snd (R : PER) (a : Tree) : gpTmRel (gpExt R a) (compT a fstT) sndT sndT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
  exact ⟨S, y, y', gpAt_comp (fstT_eval _ _) h1, gpAt_comp (fstT_eval _ _) h2,
    sndT_eval _ _, sndT_eval _ _, hy⟩

theorem gpExt_pair {R S : PER} {a s s' t t' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gpTyRel S a a) (ht : gpTmRel R (compT a s) t t') :
    (R.arrow (gpExt S a)).rel (pairT s t) (pairT s' t') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, -, f1, f2, hu⟩ := ht x x' hx
  obtain ⟨T', l1, l2, -, -⟩ := gpTyU_pt ha hy
  obtain rfl := gpAt_det (gpAt_comp_inv k1 e1) l1
  exact ⟨_, _, pairT_eval e1 f1, pairT_eval e2 f2, gpExt_mk hy l1 l2 hu⟩

theorem gpArrow_fst_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gpTmRel R (compT a s) t t) : (R.arrow S).rel (compT fstT (pairT s t)) s := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨_, u, _, _, _, f3, _, _⟩ := ht x x (grRel_left hx)
  exact ⟨y, y', compT_eval (pairT_eval e1 f3) (fstT_eval _ _), e2, hy⟩

theorem gpTm_snd_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gpTmRel R (compT a s) t t) : gpTmRel R (compT a s) (compT sndT (pairT s t)) t := by
  intro x x' hx
  obtain ⟨S', u, u', k1, k2, f3, f4, hu⟩ := ht x x' hx
  obtain ⟨y, _, e1, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S', u, u', k1, k2, compT_eval (pairT_eval e1 f3) (sndT_eval _ _), f4, hu⟩

/-- `ε = K △` is a substitution into `◇`. -/
theorem gpEps_arrow (R : PER) : (R.arrow grUnit).rel (.fork .leaf .leaf) (.fork .leaf .leaf) :=
  fun _ _ _ => ⟨.leaf, .leaf, Eval.k _ _, Eval.k _ _, rfl, rfl⟩

/-- Every substitution into `◇` is `ε`. -/
theorem gpEps_unique {R : PER} {s : Tree} (hs : (R.arrow grUnit).rel s s) :
    (R.arrow grUnit).rel s (.fork .leaf .leaf) := by
  intro x x' hx
  obtain ⟨c, d, e1, -, hc, -⟩ := hs x x' hx
  exact ⟨c, .leaf, e1, Eval.k _ _, hc, rfl⟩

/-- `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`. -/
theorem gpPairComp {R S Q : PER} {a s t τ : Tree} (hτ : (R.arrow S).rel τ τ)
    (hs : (S.arrow Q).rel s s) (ha : gpTyRel Q a a) (ht : gpTmRel S (compT a s) t t) :
    (R.arrow (gpExt Q a)).rel (compT (pairT s t) τ) (pairT (compT s τ) (compT t τ)) := by
  have hp := gpExt_pair hs ha ht
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hτ x x' hx
  obtain ⟨p, p', f1, f2, hpp⟩ := hp y y' hy
  obtain ⟨b, _, g1, _, _⟩ := hs y' y' (grRel_right hy)
  obtain ⟨_, u, _, _, _, g3, _, _⟩ := ht y' y' (grRel_right hy)
  obtain rfl := f2.det (pairT_eval g1 g3)
  exact ⟨p, _, compT_eval e1 f1, pairT_eval (compT_eval e2 g1) (compT_eval e2 g3), hpp⟩

/-- `⟨p, q⟩ = id`. -/
theorem gpPairEta (R : PER) (a : Tree) :
    ((gpExt R a).arrow (gpExt R a)).rel (pairT fstT sndT) idT := by
  intro p q hpq
  obtain ⟨x, y, x', y', _, rfl, rfl, -⟩ := id hpq
  exact ⟨_, _, pairT_eval (fstT_eval x y) (sndT_eval x y), idT_eval _, hpq⟩

/-- The single substitution `⟨u⟩ = ⟨id, u⟩ = pairT idT u`. -/
theorem gpSgl_rel {R : PER} {a u u' : Tree} (ha : gpTyRel R a a) (hu : gpTmRel R a u u') :
    (R.arrow (gpExt R a)).rel (pairT idT u) (pairT idT u') :=
  gpExt_pair (id_typed R) ha ((gpTmRel_congr (gpTyU_symm (gpTyU_comp_id ha))).1 hu)

/-! ## Π and Σ: formation -/

/-- The program of `Π A B` (and of the code `π a b`): at `x` it computes the
code `fork △ (fork (A x) (curryAt B x))`. -/
def gpPiP (a b : Tree) : Tree := pairT (.fork .leaf .leaf) (pairT a (curryT b))

/-- The program of `Σ A B` (and of the code `σ a b`). -/
def gpSgP (a b : Tree) : Tree := pairT (.fork .leaf (.stem .leaf)) (pairT a (curryT b))

/-- The lifting `σ↑ = ⟨σ ∘ p, q⟩`. -/
def gpLiftP (s : Tree) : Tree := pairT (compT s fstT) sndT

theorem gpPiP_eval {a b x c : Tree} (h : Eval a x c) :
    Eval (gpPiP a b) x (.fork .leaf (.fork c (curryAt b x))) :=
  pairT_eval (Eval.k _ _) (pairT_eval h (curry_eval b x))

theorem gpSgP_eval {a b x c : Tree} (h : Eval a x c) :
    Eval (gpSgP a b) x (.fork (.stem .leaf) (.fork c (curryAt b x))) :=
  pairT_eval (Eval.k _ _) (pairT_eval h (curry_eval b x))

theorem gpLift_eval {s x y z : Tree} (h : Eval s x y) :
    Eval (gpLiftP s) (.fork x z) (.fork y z) :=
  pairT_eval (compT_eval (fstT_eval x z) h) (sndT_eval x z)

/-- The lifting `σ↑ : Sub (Γ.A[σ]) (Δ.A)`. -/
theorem gpLift_rel {R S : PER} {a s s' : Tree} (ha : gpTyRel S a a)
    (hs : (R.arrow S).rel s s') :
    ((gpExt R (compT a s)).arrow (gpExt S a)).rel (gpLiftP s) (gpLiftP s') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, k1, k2, -, -⟩ := gpTyU_pt ha hy
  obtain rfl := gpAt_det (gpAt_comp_inv h1 e1) k1
  exact ⟨_, _, gpLift_eval e1, gpLift_eval e2, gpExt_mk hy k1 k2 hz⟩

theorem gpUncurry_eval {g a b c r : Tree} (h1 : Eval g a c) (h2 : Eval c b r) :
    Eval (uncurryT g) (.fork a b) r :=
  lam_spec (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) h1)
    (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) h2)

theorem gpDec_piB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GpDec u c A)
    (hB : ∀ z, A.rel z z → gpAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GpDec u (.fork .leaf (.fork c f)) (gpPi A B) := by
  refine .pi hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

theorem gpDec_sgB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GpDec u c A)
    (hB : ∀ z, A.rel z z → gpAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GpDec u (.fork (.stem .leaf) (.fork c f)) (gpSg A B) := by
  refine .sg hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

/-- The fibres of a family over two related environments. -/
theorem gpFib_spec {u : Option PER} {R A : PER} {a b b' x x' z z' : Tree} (hl : gpUp u)
    (hb : gpTyU u (gpExt R a) b b') (hx : R.rel x x') (h1 : gpAt u a x A) (h2 : gpAt u a x' A)
    (hz : A.rel z z') :
    gpAt u b (.fork x z) (gpFib u b x z) ∧ gpAt u b' (.fork x' z') (gpFib u b x z) := by
  obtain ⟨T, k1, k2⟩ := hb _ _ (gpExt_mk hx (gpAt_up hl h1) (gpAt_up hl h2) hz)
  have e : gpFib u b x z = T := gpDen_spec k1
  rw [e]
  exact ⟨k1, k2⟩

theorem gpFib_resp {u : Option PER} {R A : PER} {a b x : Tree} (hl : gpUp u)
    (hb : gpTyU u (gpExt R a) b b) (hx : R.rel x x) (h1 : gpAt u a x A) :
    ∀ z z', A.rel z z' → gpFib u b x z = gpFib u b x z' := by
  intro z z' hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gpExt_mk hx (gpAt_up hl h1) (gpAt_up hl h1) hz)
  exact (gpDen_spec k1).trans (gpDen_spec k2).symm

theorem gpFib_eq {u : Option PER} {R A : PER} {a b b' x x' : Tree} (hl : gpUp u)
    (hb : gpTyU u (gpExt R a) b b') (hx : R.rel x x') (h1 : gpAt u a x A) (h2 : gpAt u a x' A) :
    ∀ z, A.rel z z → gpFib u b x z = gpFib u b' x' z := by
  intro z hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gpExt_mk hx (gpAt_up hl h1) (gpAt_up hl h2) hz)
  exact (gpDen_spec k1).trans (gpDen_spec k2).symm

/-- What `Π A B` denotes at an environment `x`. -/
theorem gpPiP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gpUp u) (hx : R.rel x x)
    (ha : gpAt u a x A) (hb : gpTyU u (gpExt R a) b b) :
    gpAt u (gpPiP a b) x (gpPi A (gpFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpPiP_eval e, gpDec_piB d (fun z hz => ?_) (gpFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gpAt_curry _ _ _ _ _).2 (gpFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- What `Σ A B` denotes at an environment `x`. -/
theorem gpSgP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gpUp u) (hx : R.rel x x)
    (ha : gpAt u a x A) (hb : gpTyU u (gpExt R a) b b) :
    gpAt u (gpSgP a b) x (gpSg A (gpFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpSgP_eval e, gpDec_sgB d (fun z hz => ?_) (gpFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gpAt_curry _ _ _ _ _).2 (gpFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- **Π-formation respects equality**, at either level. -/
theorem gpPiP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gpUp u)
    (ha : gpTyU u R a a') (hb : gpTyU u (gpExt R a) b b') :
    gpTyU u R (gpPiP a b) (gpPiP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gpTyU_pt ha hx
  have hb' : gpTyU u (gpExt R a') b' b' := by
    rw [← gpExt_eq (gpTyU_up hl ha)]
    exact gpTyU_right hb
  refine ⟨_, gpPiP_at hl (grRel_left hx) h1 (gpTyU_left hb), ?_⟩
  rw [gpPi_congr (gpFib_eq hl hb hx h1 h2)]
  exact gpPiP_at hl (grRel_right hx) h4 hb'

/-- **Σ-formation respects equality**, at either level. -/
theorem gpSgP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gpUp u)
    (ha : gpTyU u R a a') (hb : gpTyU u (gpExt R a) b b') :
    gpTyU u R (gpSgP a b) (gpSgP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gpTyU_pt ha hx
  have hb' : gpTyU u (gpExt R a') b' b' := by
    rw [← gpExt_eq (gpTyU_up hl ha)]
    exact gpTyU_right hb
  refine ⟨_, gpSgP_at hl (grRel_left hx) h1 (gpTyU_left hb), ?_⟩
  rw [gpSg_congr (gpFib_eq hl hb hx h1 h2)]
  exact gpSgP_at hl (grRel_right hx) h4 hb'

/-- `(Π A B)[σ] = Π A[σ] B[σ↑]`, at either level. -/
theorem gpPiP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gpUp u)
    (hs : (R.arrow S).rel s s) (ha : gpTyU u S a a) (hb : gpTyU u (gpExt S a) b b) :
    gpTyU u R (compT (gpPiP a b) s) (gpPiP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hy
  refine ⟨_, gpAt_comp e1 (gpPiP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpPiP_eval (compT_eval e2 ec),
    gpDec_piB dc (fun z hz => ?_) (gpFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gpFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gpAt_curry _ _ _ _ _).2 (gpAt_comp (gpLift_eval e2) k.2)

/-- `(Σ A B)[σ] = Σ A[σ] B[σ↑]`, at either level. -/
theorem gpSgP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gpUp u)
    (hs : (R.arrow S).rel s s) (ha : gpTyU u S a a) (hb : gpTyU u (gpExt S a) b b) :
    gpTyU u R (compT (gpSgP a b) s) (gpSgP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hy
  refine ⟨_, gpAt_comp e1 (gpSgP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpSgP_eval (compT_eval e2 ec),
    gpDec_sgB dc (fun z hz => ?_) (gpFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gpFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gpAt_curry _ _ _ _ _).2 (gpAt_comp (gpLift_eval e2) k.2)

/-! ## Π: abstraction and application -/

/-- **`λ = curryT`** sends terms of `B` over `Γ.A` to terms of `Π A B`. -/
theorem gpLam_rel {R : PER} {a b t t' : Tree} (ha : gpTyRel R a a)
    (hb : gpTyRel (gpExt R a) b b) (ht : gpTmRel (gpExt R a) b t t') :
    gpTmRel R (gpPiP a b) (curryT t) (curryT t') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hx
  have P1 := gpPiP_at gpUp_L (grRel_left hx) h1 hb
  have P2 := gpPiP_at gpUp_L (grRel_right hx) h2 hb
  rw [← gpPi_congr (gpFib_eq gpUp_L hb hx h1 h2)] at P2
  refine ⟨_, _, _, P1, P2, curry_eval t x, curry_eval t' x',
    gpFib_resp gpUp_L hb (grRel_left hx) h1, fun z z' hz => ?_⟩
  obtain ⟨T, w, w', k1, k2, f1, f2, hw⟩ := ht _ _ (gpExt_mk hx h1 h2 hz)
  refine ⟨w, w', (curry_beta _ _ _ _).2 f1, (curry_beta _ _ _ _).2 f2, ?_⟩
  have e : gpFib gpL b x z = T := gpDen_spec k1
  rw [e]
  exact hw

/-- **`app = uncurryT`** sends terms of `Π A B` to terms of `B` over `Γ.A`. -/
theorem gpApp_rel {R : PER} {a b t t' : Tree}
    (hb : gpTyRel (gpExt R a) b b) (ht : gpTmRel R (gpPiP a b) t t') :
    gpTmRel (gpExt R a) b (uncurryT t) (uncurryT t') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨P, g, g', k1, -, f1, f2, hg⟩ := ht x x' hx
  obtain rfl := gpAt_det k1 (gpPiP_at gpUp_L (grRel_left hx) h1 hb)
  obtain ⟨-, hm⟩ := hg
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  obtain ⟨T, l1, l2⟩ := hb _ _ (gpExt_mk hx h1 h2 hz)
  refine ⟨T, w, w', l1, l2, gpUncurry_eval f1 m1, gpUncurry_eval f2 m2, ?_⟩
  have e : gpFib gpL b x z = T := gpDen_spec l1
  rw [← e]
  exact hw

/-- β: `app (λ t) = t`. -/
theorem gpBeta {R : PER} {a b t : Tree} (ht : gpTmRel (gpExt R a) b t t) :
    gpTmRel (gpExt R a) b (uncurryT (curryT t)) t := by
  refine gpTmRel_symm (gpTmRel_ext ht ?_)
  intro p hp
  obtain ⟨S, w, w', -, -, e1, -, -⟩ := ht p p hp
  obtain ⟨x, z, _, _, _, rfl, _⟩ := hp
  exact ⟨w, e1, gpUncurry_eval (curry_eval t x) ((curry_beta _ _ _ _).2 e1)⟩

/-- η: `λ (app t) = t`. -/
theorem gpEta {R : PER} {a b t : Tree} (ha : gpTyRel R a a) (hb : gpTyRel (gpExt R a) b b)
    (ht : gpTmRel R (gpPiP a b) t t) : gpTmRel R (gpPiP a b) (curryT (uncurryT t)) t := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := ht x x' hx
  obtain ⟨A, h1, -, -, -⟩ := gpTyU_pt ha hx
  obtain rfl := gpAt_det k1 (gpPiP_at gpUp_L (grRel_left hx) h1 hb)
  obtain ⟨hr, hm⟩ := hg
  refine ⟨_, _, _, k1, k2, curry_eval _ x, f2, hr, fun z z' hz => ?_⟩
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  exact ⟨w, w', (curry_beta _ _ _ _).2 (gpUncurry_eval f1 m1), m2, hw⟩

/-- `(λ t)[σ] = λ (t[σ↑])`. -/
theorem gpLamSub {R S : PER} {a b t s : Tree} (hs : (R.arrow S).rel s s) (ha : gpTyRel S a a)
    (hb : gpTyRel (gpExt S a) b b) (ht : gpTmRel (gpExt S a) b t t) :
    gpTmRel R (compT (gpPiP a b) s) (compT (curryT t) s) (curryT (compT t (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := gpTmRel_sub hs (gpLam_rel ha hb ht) x x' hx
  obtain ⟨v, e1, e2⟩ := grCompT_inv f2
  obtain rfl := e2.det (curry_eval t v)
  obtain ⟨v1, v2, d1, -, hv⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e1.det d1
  obtain ⟨A, h1, -, -, -⟩ := gpTyU_pt ha (grRel_left hv)
  obtain rfl := gpAt_det (gpAt_comp_inv k2 e1) (gpPiP_at gpUp_L (grRel_left hv) h1 hb)
  refine ⟨_, g, _, k1, k2, f1, curry_eval _ x', gpPi_beh hg ?_⟩
  intro z r hr
  exact (curry_beta _ _ _ _).2 (compT_eval (gpLift_eval e1) ((curry_beta _ _ _ _).1 hr))

/-! ## Σ: pairs and projections -/

theorem gpPair_rel {R : PER} {a b x x' y y' : Tree} (ha : gpTyRel R a a)
    (hb : gpTyRel (gpExt R a) b b) (hx : gpTmRel R a x x')
    (hy : gpTmRel R (compT b (pairT idT x)) y y') :
    gpTmRel R (gpSgP a b) (pairT x y) (pairT x' y') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hr
  have P1 := gpSgP_at gpUp_L (grRel_left hr) h1 hb
  have P2 := gpSgP_at gpUp_L (grRel_right hr) h2 hb
  rw [← gpSg_congr (gpFib_eq gpUp_L hb hr h1 h2)] at P2
  obtain ⟨A2, u, u', k1, -, f1, f2, hu⟩ := hx r r' hr
  obtain rfl := gpAt_det k1 h1
  obtain ⟨T, w, w', l1, -, g1, g2, hw⟩ := hy r r' hr
  have l1' := gpAt_comp_inv l1 (pairT_eval (idT_eval r) f1)
  refine ⟨_, _, _, P1, P2, pairT_eval f1 g1, pairT_eval f2 g2,
    gpFib_resp gpUp_L hb (grRel_left hr) h1, u, w, u', w', rfl, rfl, hu, ?_⟩
  have e : gpFib gpL b r u = T := gpDen_spec l1'
  rw [e]
  exact hw

theorem gpFst_rel {R : PER} {a b t t' : Tree} (ha : gpTyRel R a a)
    (hb : gpTyRel (gpExt R a) b b) (ht : gpTmRel R (gpSgP a b) t t') :
    gpTmRel R a (compT fstT t) (compT fstT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gpAt_det k1 (gpSgP_at gpUp_L (grRel_left hr) h1 hb)
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, -⟩ := hp
  exact ⟨A, u, u', h1, h2, compT_eval f1 (fstT_eval _ _), compT_eval f2 (fstT_eval _ _), hu⟩

theorem gpSnd_rel {R : PER} {a b t t' : Tree} (ha : gpTyRel R a a)
    (hb : gpTyRel (gpExt R a) b b) (ht : gpTmRel R (gpSgP a b) t t') :
    gpTmRel R (compT b (pairT idT (compT fstT t))) (compT sndT t) (compT sndT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gpTyU_pt ha hr
  obtain ⟨P, p, p', k1, k2, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gpAt_det k1 (gpSgP_at gpUp_L (grRel_left hr) h1 hb)
  obtain ⟨P2, q, q', m1, -, g1, g2, hq⟩ := ht r' r' (grRel_right hr)
  obtain rfl := gpAt_det m1 k2
  obtain rfl := g2.det f2
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, hw⟩ := hp
  obtain ⟨-, v, z, v', z', rfl, he, hv, -⟩ := hq
  injection he with e1 e2
  have hv' : A.rel v u' := by rw [e1]; exact hv
  have huv : A.rel u v := A.trans hu (A.symm hv')
  obtain ⟨T, l1, l2⟩ := hb _ _ (gpExt_mk hr h1 h2 huv)
  refine ⟨T, w, w', gpAt_comp (pairT_eval (idT_eval r) (compT_eval f1 (fstT_eval u w))) l1,
    gpAt_comp (pairT_eval (idT_eval r') (compT_eval g1 (fstT_eval v z))) l2,
    compT_eval f1 (sndT_eval _ _), compT_eval f2 (sndT_eval _ _), ?_⟩
  have e : gpFib gpL b r u = T := gpDen_spec l1
  rw [← e]
  exact hw

/-- `fst (x, y) = x`. -/
theorem gpFstPair {R : PER} {a b x y : Tree} (hx : gpTmRel R a x x)
    (hy : gpTmRel R (compT b (pairT idT x)) y y) :
    gpTmRel R a (compT fstT (pairT x y)) x := by
  refine gpTmRel_symm (gpTmRel_ext hx ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨u, f1, compT_eval (pairT_eval f1 g1) (fstT_eval _ _)⟩

/-- `snd (x, y) = y`. -/
theorem gpSndPair {R : PER} {a b x y : Tree} (hx : gpTmRel R a x x)
    (hy : gpTmRel R (compT b (pairT idT x)) y y) :
    gpTmRel R (compT b (pairT idT x)) (compT sndT (pairT x y)) y := by
  refine gpTmRel_symm (gpTmRel_ext hy ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨w, g1, compT_eval (pairT_eval f1 g1) (sndT_eval _ _)⟩

/-- `(fst t, snd t) = t`. -/
theorem gpSgEta {R : PER} {a b t : Tree} (ha : gpTyRel R a a) (hb : gpTyRel (gpExt R a) b b)
    (ht : gpTmRel R (gpSgP a b) t t) :
    gpTmRel R (gpSgP a b) (pairT (compT fstT t) (compT sndT t)) t := by
  refine gpTmRel_symm (gpTmRel_ext ht ?_)
  intro r hr
  obtain ⟨A, h1, -, -, -⟩ := gpTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, -, hp⟩ := ht r r hr
  obtain rfl := gpAt_det k1 (gpSgP_at gpUp_L hr h1 hb)
  obtain ⟨-, u, w, u', w', rfl, -⟩ := hp
  exact ⟨_, f1, pairT_eval (compT_eval f1 (fstT_eval _ _)) (compT_eval f1 (sndT_eval _ _))⟩

/-- `(a, b)[σ] = (a[σ], b[σ])`. -/
theorem gpPairSub {R S : PER} {a b x y s : Tree} (hs : (R.arrow S).rel s s)
    (ha : gpTyRel S a a) (hb : gpTyRel (gpExt S a) b b) (hx : gpTmRel S a x x)
    (hy : gpTmRel S (compT b (pairT idT x)) y y) :
    gpTmRel R (compT (gpSgP a b) s) (compT (pairT x y) s) (pairT (compT x s) (compT y s)) := by
  refine gpTmRel_ext (gpTmRel_sub hs (gpPair_rel ha hb hx hy)) ?_
  intro r hr
  obtain ⟨v, _, e, _, hv⟩ := hs r r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx v v (grRel_left hv)
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy v v (grRel_left hv)
  exact ⟨_, compT_eval e (pairT_eval f1 g1), pairT_eval (compT_eval e f1) (compT_eval e g1)⟩

/-! ## Constants: the booleans, the universe -/

theorem gpKTy {u : Option PER} {c : Tree} {S : PER} (d : GpDec u c S) (R : PER) :
    gpTyU u R (.fork .leaf c) (.fork .leaf c) :=
  fun _ _ _ => ⟨S, gpK_at d, gpK_at d⟩

theorem gpKTy_sub {u : Option PER} {c s : Tree} {S R Q : PER} (d : GpDec u c S)
    (hs : (R.arrow Q).rel s s) : gpTyU u R (compT (.fork .leaf c) s) (.fork .leaf c) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, ⟨c, compT_eval e (Eval.k _ _), d⟩, gpK_at d⟩

theorem gpKTm {c v : Tree} {S : PER} (d : GpDec gpL c S) (hv : S.rel v v) (R : PER) :
    gpTmRel R (.fork .leaf c) (.fork .leaf v) (.fork .leaf v) :=
  fun _ _ _ => ⟨S, v, v, gpK_at d, gpK_at d, Eval.k _ _, Eval.k _ _, hv⟩

theorem gpKTm_sub {c v s : Tree} {S R Q : PER} (d : GpDec gpL c S) (hv : S.rel v v)
    (hs : (R.arrow Q).rel s s) :
    gpTmRel R (.fork .leaf c) (compT (.fork .leaf v) s) (.fork .leaf v) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, v, v, gpK_at d, gpK_at d, compT_eval e (Eval.k _ _), Eval.k _ _, hv⟩

theorem gpTt : boolPER.rel tt tt := by
  show (tt = tt ∧ tt = tt) ∨ (tt = ff ∧ tt = ff)
  exact .inl ⟨rfl, rfl⟩
theorem gpFf : boolPER.rel ff ff := by
  show (ff = tt ∧ ff = tt) ∨ (ff = ff ∧ ff = ff)
  exact .inr ⟨rfl, rfl⟩

/-- A boolean term takes one value, `tt` or `ff`, at two related environments. -/
theorem gpBoolTm {R : PER} {b b' x x' : Tree} (hb : gpTmRel R (.fork .leaf .leaf) b b')
    (hx : R.rel x x') : ∃ v, Eval b x v ∧ Eval b' x' v ∧ Eval b x' v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨S, v, v', k1, -, e1, e2, hv⟩ := hb x x' hx
  obtain ⟨S2, w, w', k3, -, g1, g2, hw⟩ := hb x' x' (grRel_right hx)
  obtain rfl := gpAt_det k1 (gpK_at .bool)
  obtain rfl := gpAt_det k3 (gpK_at .bool)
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

/-- Dependent elimination of the booleans: `if ct cf b` runs `ct` when `b`
gives `tt = stem △` and `cf` when it gives `ff = △`, by triage on `b`'s
value. -/
def gpIfP (ct cf b : Tree) : Tree :=
  .fork (.stem (compT (.fork (.fork cf (.fork .leaf ct)) .leaf) b)) idT

theorem gpIf_tt {ct cf b x r : Tree} (hb : Eval b x tt) (h : Eval ct x r) :
    Eval (gpIfP ct cf b) x r :=
  Eval.s (compT_eval hb (Eval.tstem (Eval.k _ _))) (idT_eval x) h

theorem gpIf_ff {ct cf b x r : Tree} (hb : Eval b x ff) (h : Eval cf x r) :
    Eval (gpIfP ct cf b) x r :=
  Eval.s (compT_eval hb (Eval.tleaf _ _ _)) (idT_eval x) h

/-- **`if` respects equality** and has the dependent type `C[⟨b⟩]`. -/
theorem gpIf_rel {R : PER} {c ct ct' cf cf' b b' : Tree}
    (hct : gpTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct')
    (hcf : gpTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf')
    (hb : gpTmRel R (.fork .leaf .leaf) b b') :
    gpTmRel R (compT c (pairT idT b)) (gpIfP ct cf b) (gpIfP ct' cf' b') := by
  intro x x' hx
  obtain ⟨v, e1, e2, e3, hv⟩ := gpBoolTm hb hx
  rcases hv with rfl | rfl
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hct x x' hx
    exact ⟨T, u, u',
      gpAt_comp (pairT_eval (idT_eval x) e1)
        (gpAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gpAt_comp (pairT_eval (idT_eval x') e3)
        (gpAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_tt e1 f1, gpIf_tt e2 f2, hu⟩
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hcf x x' hx
    exact ⟨T, u, u',
      gpAt_comp (pairT_eval (idT_eval x) e1)
        (gpAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gpAt_comp (pairT_eval (idT_eval x') e3)
        (gpAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_ff e1 f1, gpIf_ff e2 f2, hu⟩

/-- `if C ct cf true = ct`. -/
theorem gpIfTrue {R : PER} {c ct cf : Tree}
    (hct : gpTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct) :
    gpTmRel R (compT c (pairT idT (.fork .leaf tt))) (gpIfP ct cf (.fork .leaf tt)) ct := by
  refine gpTmRel_symm (gpTmRel_ext hct ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct x x hx
  exact ⟨u, f1, gpIf_tt (Eval.k _ _) f1⟩

/-- `if C ct cf false = cf`. -/
theorem gpIfFalse {R : PER} {c ct cf : Tree}
    (hcf : gpTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf) :
    gpTmRel R (compT c (pairT idT (.fork .leaf ff))) (gpIfP ct cf (.fork .leaf ff)) cf := by
  refine gpTmRel_symm (gpTmRel_ext hcf ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf x x hx
  exact ⟨u, f1, gpIf_ff (Eval.k _ _) f1⟩

/-- `(if C ct cf b)[σ] = if C[σ↑] ct[σ] cf[σ] b[σ]`. -/
theorem gpIfSub {R S : PER} {c ct cf b s : Tree} (hs : (R.arrow S).rel s s)
    (hct : gpTmRel S (compT c (pairT idT (.fork .leaf tt))) ct ct)
    (hcf : gpTmRel S (compT c (pairT idT (.fork .leaf ff))) cf cf)
    (hb : gpTmRel S (.fork .leaf .leaf) b b) :
    gpTmRel R (compT (compT c (pairT idT b)) s) (compT (gpIfP ct cf b) s)
      (gpIfP (compT ct s) (compT cf s) (compT b s)) := by
  refine gpTmRel_ext (gpTmRel_sub hs (gpIf_rel hct hcf hb)) ?_
  intro x hx
  obtain ⟨y, _, e, _, hy⟩ := hs x x hx
  obtain ⟨v, e1, -, -, hv⟩ := gpBoolTm hb (grRel_left hy)
  rcases hv with rfl | rfl
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_tt e1 f1), gpIf_tt (compT_eval e e1) (compT_eval e f1)⟩
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_ff e1 f1), gpIf_ff (compT_eval e e1) (compT_eval e f1)⟩

/-- **Terms of the universe are programs computing small codes**, compared by
what the codes denote. -/
theorem gpTmU_iff {R : PER} {t t' : Tree} :
    gpTmRel R (.fork .leaf (.stem .leaf)) t t' ↔ gpTyU none R t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain rfl := gpAt_det k1 (gpK_at (.univ rfl))
    obtain ⟨P, d1, d2⟩ := hy
    exact ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩
  · intro h x x' hx
    obtain ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩ := h x x' hx
    exact ⟨gpU, y, y', gpK_at (.univ rfl), gpK_at (.univ rfl), e1, e2, P, d1, d2⟩

/-- `El` is the identity on programs: a term of the universe is a type. -/
theorem gpEl_rel {R : PER} {a a' : Tree} (ha : gpTmRel R (.fork .leaf (.stem .leaf)) a a') :
    gpTyRel R a a' :=
  gpTyU_up gpUp_none (gpTmU_iff.1 ha)

/-- The code `π a b` respects equality. -/
theorem gpPiC_rel {R : PER} {a a' b b' : Tree} (ha : gpTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gpTmRel (gpExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gpTmRel R (.fork .leaf (.stem .leaf)) (gpPiP a b) (gpPiP a' b') :=
  gpTmU_iff.2 (gpPiP_rel gpUp_none (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))

/-- The code `σ a b` respects equality. -/
theorem gpSgC_rel {R : PER} {a a' b b' : Tree} (ha : gpTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gpTmRel (gpExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gpTmRel R (.fork .leaf (.stem .leaf)) (gpSgP a b) (gpSgP a' b') :=
  gpTmU_iff.2 (gpSgP_rel gpUp_none (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))

end Gat
end TreeCalculus
