/-
# Graded boxes as types of the program model: the programs and their laws

The semantic layer of the model `gbModel` (`GatBoxModel`) of the type theory
with graded box *types* (`GatBox`). A box type is a program computing, at
each environment `x`, the modal code `fork (stem (stem k)) (fork n (a x))` of
`GatBoxCore`; its terms are programs computing, at `x`, an element of what
the code denotes there. This module gives the programs of the type formers
and of the operations, and proves that they respect the model's equality of
types and terms (`gbTyU`, `gbTmRel`).

**What is counted.** As in `GatGradeModel`: an element of a box at `x` is a
**thunk** `c`, and the grade bounds the `EvalC` steps of `c △`. Computing
the thunk from the environment is not counted; whatever the thunk does when
it is run (evaluating `f x`, running an inner thunk, applying a function) is.

* `gbModP k n a`                  the type former: at `x` the code with tag `k`, grade `n` and
                                  inner code `a x`; `gbModP_at`, `gbModP_rel`, **`gbModP_sub`**
                                  (it commutes with substitution, on the nose)
* `gbModRel`, **`gbTm_mod`**      a term of a modal type is, at related environments, a pair of
                                  elements of `gbMod k n S`, `S` the meaning of the inner type
* `gbArr_at`, **`gbArr_tm`**      the non-dependent function type `Π A B[p]` denotes
                                  `gpPi Sa (fun _ => Sb)`
* `gbNext_rel`                    `next t`: the thunk `K (t x)`, one step
* `gbMapP`, `gbMapAt_run`, `gbMap_PB`, **`gbMap_rel`**   the **graded** functor action: for
                                  `f : Π A B[p]`, `map f : □ₙ A → □ₙ₊₁ B`, by the thunk
                                  `λ_. (f x) ((c x) △)`, whose run contains a strictly cheaper run
                                  of the thunk `c x`
* `gbLmapP`, `gbLmapThunk_run`, `gbLmap_step`, `gbLmap_rel`   guarded steps from functions
                                  `f : Π A A[p]`: the step `c ↦ λ_. (f x) (c △)`
* `gbLk_rel`                      constant steps
* **`gbLob_tm`**                  **Löb as a term**: the constant program `K fixT` is a term of
                                  `Π (Gd A n) (□ₙ A)[p]`: at every environment it returns the
                                  fixed-point combinator `fixT` of `Guarded`, which sends every
                                  guarded step `s` to `fixOf s`, in `□ₙ A` by `gdLob`
* `gbTNext_rel`, `gbRun_rel`, `gbRunNext_rel`   the total box: `tnext`, `run`,
                                  `run (tnext t) = t`
* `gbTmMod_sub`, `gbNextSub`, `gbTNextSub`, `gbRunSub`, **`gbLobSub`**   substitution laws of
                                  `next`, `tnext`, `run` and `löb`

Not proved here. The model itself and its soundness (`GatBoxModel`). The
equality of the partial box and of the guarded steps is that of
`GatGradeModel`: all elements at an environment are equal (`gdPBox`,
`gdStepP`), so equations between terms of these types say nothing; only the
total box `gdTBox` compares results. The functions given to `map` and `lmap`
are terms, compared extensionally, so their cost is not under control; that
is why the partial box cannot compare finishing times, and why `map` raises
the grade by one but no more is known about its cost.
-/
import TreeCalculus.GatBoxCore

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Modal type formers -/

/-- The tags of the four modalities (`gbMod`): the numerals `0` to `3`. -/
def gbTag0 : Tree := .leaf
def gbTag1 : Tree := .stem .leaf
def gbTag2 : Tree := .stem (.stem .leaf)
def gbTag3 : Tree := .stem (.stem (.stem .leaf))

theorem gbTag0_lt : gdGrade gbTag0 < 4 := by decide
theorem gbTag1_lt : gdGrade gbTag1 < 4 := by decide
theorem gbTag2_lt : gdGrade gbTag2 < 4 := by decide
theorem gbTag3_lt : gdGrade gbTag3 < 4 := by decide

/-- **The program of a modal type**: at `x`, the code
`fork (stem (stem k)) (fork n (a x))`. -/
def gbModP (k n a : Tree) : Tree := pairT (.fork .leaf (.stem (.stem k))) (pairT (.fork .leaf n) a)

theorem gbModP_eval {k n a x c : Tree} (h : Eval a x c) :
    Eval (gbModP k n a) x (.fork (.stem (.stem k)) (.fork n c)) :=
  pairT_eval (Eval.k _ _) (pairT_eval (Eval.k _ _) h)

theorem gbModP_at {u : Option PER} {k n a x : Tree} {S : PER} (hk : gdGrade k < 4)
    (h : gbAt u a x S) : gbAt u (gbModP k n a) x (gbMod (gdGrade k) (gdGrade n) S) := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨_, gbModP_eval e, .md hk d⟩

/-- Modal type formers respect equality of types, at either level. -/
theorem gbModP_rel {u : Option PER} {R : PER} {k n a a' : Tree} (hk : gdGrade k < 4)
    (ha : gbTyU u R a a') : gbTyU u R (gbModP k n a) (gbModP k n a') := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := ha x x' hx
  exact ⟨_, gbModP_at hk h1, gbModP_at hk h2⟩

/-- **Substitution into a modal type**: `(□ₙ A)[σ] = □ₙ (A[σ])`; both compute
the same code. -/
theorem gbModP_sub {u : Option PER} {R Q : PER} {k n a s : Tree} (hk : gdGrade k < 4)
    (hs : (R.arrow Q).rel s s) (ha : gbTyU u Q a a) :
    gbTyU u R (compT (gbModP k n a) s) (gbModP k n (compT a s)) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨S, h1, h2⟩ := ha y y' hy
  exact ⟨_, gbAt_comp e1 (gbModP_at hk h1), gbModP_at hk (gbAt_comp e2 h2)⟩

/-- At related environments of `R`, the type `a` denotes one PER `S`, and the
two programs compute elements related by `Φ S`. -/
def gbModRel (Φ : PER → PER) (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gbAt gbL a x S ∧ gbAt gbL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ (Φ S).rel y y'

theorem gbModRel_mono {Φ Ψ : PER → PER} {R : PER} {a t t' : Tree}
    (hΦ : ∀ S c c', (Φ S).rel c c' → (Ψ S).rel c c') (h : gbModRel Φ R a t t') :
    gbModRel Ψ R a t t' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
  exact ⟨S, y, y', a1, a2, e1, e2, hΦ S y y' hy⟩

/-- **Terms of a modal type**: elements of the modality over the meaning of
the inner type. -/
theorem gbTm_mod {R : PER} {k n a t t' : Tree} (hk : gdGrade k < 4) (ha : gbTyRel R a a) :
    gbTmRel R (gbModP k n a) t t' ↔ gbModRel (gbMod (gdGrade k) (gdGrade n)) R a t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨T, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain ⟨S, a1, a2⟩ := ha x x' hx
    obtain rfl := gbAt_det k1 (gbModP_at hk a1)
    exact ⟨S, y, y', a1, a2, e1, e2, hy⟩
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    exact ⟨_, y, y', gbModP_at hk a1, gbModP_at hk a2, e1, e2, hy⟩

/-- A term of a modal type over a substituted context, from its elements. -/
theorem gbTmMod_sub {R Q : PER} {k n a s t t' : Tree} (hk : gdGrade k < 4)
    (hs : (R.arrow Q).rel s s) (ha : gbTyRel Q a a)
    (h : gbModRel (gbMod (gdGrade k) (gdGrade n)) R (compT a s) t t') :
    gbTmRel R (compT (gbModP k n a) s) t t' := by
  rw [gbTmRel_congr (gbModP_sub hk hs ha)]
  exact (gbTm_mod hk (gbTyU_comp hs ha)).2 h

/-! ## Non-dependent function types -/

/-- `Π A B[p]` denotes the PER of programs sending `Sa` to `Sb`. -/
theorem gbArr_at {R : PER} {a b x : Tree} {Sa Sb : PER} (hx : R.rel x x)
    (hb : gbTyRel R b b) (hax : gbAt gbL a x Sa) (hbx : gbAt gbL b x Sb) :
    gbAt gbL (gpPiP a (compT b fstT)) x (gpPi Sa (fun _ => Sb)) := by
  have hbp : gbTyRel (gbExt R a) (compT b fstT) (compT b fstT) := gbTyU_comp (gbExt_fst R a) hb
  have P := gbPiP_at gbUp_L hx hax hbp
  rwa [gpPi_congr (B := gbFib gbL (compT b fstT) x) (B' := fun _ => Sb)
    (fun z _ => gbDen_spec (gbAt_comp (fstT_eval x z) hbx))] at P

/-- **Terms of `Π A B[p]`**: at related environments, programs related in
`gpPi Sa (fun _ => Sb)`. -/
theorem gbArr_tm {R : PER} {a b f f' : Tree} (ha : gbTyRel R a a) (hb : gbTyRel R b b) :
    gbTmRel R (gpPiP a (compT b fstT)) f f' ↔ ∀ x x', R.rel x x' → ∃ Sa Sb g g',
      gbAt gbL a x Sa ∧ gbAt gbL a x' Sa ∧ gbAt gbL b x Sb ∧ gbAt gbL b x' Sb ∧
      Eval f x g ∧ Eval f' x' g' ∧ (gpPi Sa (fun _ => Sb)).rel g g' := by
  constructor
  · intro h x x' hx
    obtain ⟨P, g, g', k1, -, e1, e2, hg⟩ := h x x' hx
    obtain ⟨Sa, a1, a2, -, -⟩ := gbTyU_pt ha hx
    obtain ⟨Sb, b1, b2, -, -⟩ := gbTyU_pt hb hx
    obtain rfl := gbAt_det k1 (gbArr_at (grRel_left hx) hb a1 b1)
    exact ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩
  · intro h x x' hx
    obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := h x x' hx
    exact ⟨_, g, g', gbArr_at (grRel_left hx) hb a1 b1, gbArr_at (grRel_right hx) hb a2 b2,
      e1, e2, hg⟩

/-! ## The partial box -/

/-- `next t`: the thunk `K (t x)`, which returns `t x` in one step. -/
theorem gbNext_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gbTmRel R a t t') :
    gbModRel (gdPBox n) R a (compT (.stem .leaf) t) (compT (.stem .leaf) t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, compT_eval e1 (Eval.stem _ _), compT_eval e2 (Eval.stem _ _),
    gdPB_K (grRel_left hy), gdPB_K (grRel_right hy)⟩

/-- The body of the thunk of `map f c` at `x`: `(f x) ((c x) △)`; the variable
`some none` is `x`, `none` the thunk's argument. -/
def gbMapBody (f c : Tree) : Expr (Option (Option Empty)) :=
  .app (.app (.const f) (.var (some none)))
    (.app (.app (.const c) (.var (some none))) (.var none))

/-- `map f c`: at `x`, the thunk `gbMapAt f c x`. -/
def gbMapP (f c : Tree) : Tree := lam ρ0 (Expr.abs (gbMapBody f c))
/-- The thunk of `map f c` at `x`. -/
def gbMapAt (f c x : Tree) : Tree := lam (Expr.ext ρ0 x) (gbMapBody f c)

theorem gbMapP_eval (f c x : Tree) : Eval (gbMapP f c) x (gbMapAt f c x) :=
  lam_spec (lam_ev (Expr.ext ρ0 x) _)

/-- **A run of the thunk of `map f c` contains a strictly cheaper run of the
thunk of `c`.** -/
theorem gbMapAt_run {f c x r : Tree} {m : Nat} (h : EvalC (gbMapAt f c x) .leaf r m) :
    ∃ g c0 r1 m1, Eval f x g ∧ Eval c x c0 ∧ EvalC c0 .leaf r1 m1 ∧ m1 < m ∧ Eval g r1 r := by
  obtain ⟨m0, hev, hm0⟩ := lam_cost_conv h
  obtain ⟨a1, b1, n1, n2, n3, h1, h2, h3, rfl⟩ := gdEvC_app hev
  obtain ⟨a4, b4, k1, k2, k3, h4, h5, h6, rfl⟩ := gdEvC_app h1
  obtain ⟨rfl, rfl⟩ := gdEvC_const h4
  obtain ⟨rfl, rfl⟩ := gdEvC_var h5
  obtain ⟨a7, b7, j1, j2, j3, h7, h8, h9, rfl⟩ := gdEvC_app h2
  obtain ⟨a10, b10, i1, i2, i3, h10, h11, h12, rfl⟩ := gdEvC_app h7
  obtain ⟨rfl, rfl⟩ := gdEvC_const h10
  obtain ⟨rfl, rfl⟩ := gdEvC_var h11
  obtain ⟨rfl, rfl⟩ := gdEvC_var h8
  exact ⟨_, _, _, _, h6.eval, h12.eval, h9, by omega, h3.eval⟩

/-- The thunk of `map f c` at `x` is correct up to one step more than the
thunk of `c` is. -/
theorem gbMap_PB {Sa Sb : PER} {n : Nat} {f c x g c0 : Tree} (hf : Eval f x g)
    (hg : ∀ r, Sa.rel r r → ∃ w, Eval g r w ∧ Sb.rel w w) (hc : Eval c x c0)
    (hc0 : gdPB Sa n c0) : gdPB Sb (n + 1) (gbMapAt f c x) := by
  intro r m h hm
  obtain ⟨g', c1, r1, m1, ef, ec, hrun, hm1, hgr⟩ := gbMapAt_run h
  obtain rfl := hf.det ef
  obtain rfl := hc.det ec
  obtain ⟨w, ew, hw⟩ := hg r1 (hc0 r1 m1 hrun (by omega))
  obtain rfl := ew.det hgr
  exact hw

/-- **The graded functor action** `map : Tm Γ (Π A B[p]) → □ₙ A → □ₙ₊₁ B`. -/
theorem gbMap_rel {R : PER} {a b f f' c c' : Tree} {n : Nat} (ha : gbTyRel R a a)
    (hb : gbTyRel R b b) (hf : gbTmRel R (gpPiP a (compT b fstT)) f f')
    (hc : gbModRel (gdPBox n) R a c c') :
    gbModRel (gdPBox (n + 1)) R b (gbMapP f c) (gbMapP f' c') := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := (gbArr_tm ha hb).1 hf x x' hx
  obtain ⟨Sa', cx, cx', k1, -, f1, f2, hP, hP'⟩ := hc x x' hx
  have e := gbAt_det a1 k1
  subst e
  obtain ⟨-, hm⟩ := hg
  refine ⟨Sb, _, _, b1, b2, gbMapP_eval f c x, gbMapP_eval f' c' x', gbMap_PB e1 ?_ f1 hP,
    gbMap_PB e2 ?_ f2 hP'⟩
  · intro r hr
    obtain ⟨w, w', m1, -, hw⟩ := hm r r hr
    exact ⟨w, m1, grRel_left hw⟩
  · intro r hr
    obtain ⟨w, w', -, m2, hw⟩ := hm r r hr
    exact ⟨w', m2, grRel_right hw⟩

/-! ## Guarded steps -/

/-- The body of the thunk the step of `lmap f` at `x` makes from `c`:
`(f x) (c △)`. -/
def gbLmapBody (f : Tree) : Expr (Option (Option (Option Empty))) :=
  .app (.app (.const f) (.var (some (some none)))) (.app (.var (some none)) (.var none))

/-- `lmap f`: at `x`, the step `gbLmapAt f x`. -/
def gbLmapP (f : Tree) : Tree := lam ρ0 (Expr.abs (Expr.abs (gbLmapBody f)))
/-- The step of `lmap f` at `x`. -/
def gbLmapAt (f x : Tree) : Tree := lam (Expr.ext ρ0 x) (Expr.abs (gbLmapBody f))
/-- The thunk the step of `lmap f` at `x` makes from `c`. -/
def gbLmapThunk (f x c : Tree) : Tree := lam (Expr.ext (Expr.ext ρ0 x) c) (gbLmapBody f)

theorem gbLmapP_eval (f x : Tree) : Eval (gbLmapP f) x (gbLmapAt f x) :=
  lam_spec (lam_ev (Expr.ext ρ0 x) _)

theorem gbLmapAt_eval (f x c : Tree) : Eval (gbLmapAt f x) c (gbLmapThunk f x c) :=
  lam_spec (lam_ev _ _)

/-- A run of the thunk made by the step of `lmap f` contains a strictly cheaper
run of the thunk it was given. -/
theorem gbLmapThunk_run {f x c r : Tree} {m : Nat} (h : EvalC (gbLmapThunk f x c) .leaf r m) :
    ∃ g r1 m1, Eval f x g ∧ EvalC c .leaf r1 m1 ∧ m1 < m ∧ Eval g r1 r := by
  obtain ⟨m0, hev, hm0⟩ := lam_cost_conv h
  obtain ⟨a1, b1, n1, n2, n3, h1, h2, h3, rfl⟩ := gdEvC_app hev
  obtain ⟨a4, b4, k1, k2, k3, h4, h5, h6, rfl⟩ := gdEvC_app h1
  obtain ⟨rfl, rfl⟩ := gdEvC_const h4
  obtain ⟨rfl, rfl⟩ := gdEvC_var h5
  obtain ⟨a7, b7, j1, j2, j3, h7, h8, h9, rfl⟩ := gdEvC_app h2
  obtain ⟨rfl, rfl⟩ := gdEvC_var h7
  obtain ⟨rfl, rfl⟩ := gdEvC_var h8
  exact ⟨_, _, _, h6.eval, h9, by omega, h3.eval⟩

/-- The step of `lmap f` at `x` is guarded at every grade. -/
theorem gbLmap_step {S : PER} {n : Nat} {f x g : Tree} (hf : Eval f x g)
    (hg : ∀ r, S.rel r r → ∃ w, Eval g r w ∧ S.rel w w) : gdStep S n (gbLmapAt f x) := by
  intro j _ c hc
  refine ⟨gbLmapThunk f x c, gbLmapAt_eval f x c, ?_⟩
  intro r m h hm
  obtain ⟨g', r1, m1, ef, hrun, hm1, hgr⟩ := gbLmapThunk_run h
  obtain rfl := hf.det ef
  obtain ⟨w, ew, hw⟩ := hg r1 (hc r1 m1 hrun (by omega))
  obtain rfl := ew.det hgr
  exact hw

/-- `lmap : Tm Γ (Π A A[p]) → Tm Γ (Gd A n)`. -/
theorem gbLmap_rel {R : PER} {a f f' : Tree} {n : Nat} (ha : gbTyRel R a a)
    (hf : gbTmRel R (gpPiP a (compT a fstT)) f f') :
    gbModRel (gdStepP n) R a (gbLmapP f) (gbLmapP f') := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, -, e1, e2, hg⟩ := (gbArr_tm ha ha).1 hf x x' hx
  have e := gbAt_det b1 a1
  subst e
  obtain ⟨-, hm⟩ := hg
  refine ⟨_, _, _, a1, a2, gbLmapP_eval f x, gbLmapP_eval f' x', gbLmap_step e1 ?_,
    gbLmap_step e2 ?_⟩
  · intro r hr
    obtain ⟨w, w', m1, -, hw⟩ := hm r r hr
    exact ⟨w, m1, grRel_left hw⟩
  · intro r hr
    obtain ⟨w, w', -, m2, hw⟩ := hm r r hr
    exact ⟨w', m2, grRel_right hw⟩

/-- `lk : Tm Γ (□ₙ A) → Tm Γ (Gd A n)`, the constant step. -/
theorem gbLk_rel {R : PER} {a d d' : Tree} {n : Nat} (hd : gbModRel (gdPBox n) R a d d') :
    gbModRel (gdStepP n) R a (gdLkP d) (gdLkP d') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy, hy'⟩ := hd x x' hx
  exact ⟨S, _, _, h1, h2, gdLkP_eval d x, gdLkP_eval d' x', gdLk_step e1 hy, gdLk_step e2 hy'⟩

/-! ## Löb as a term -/

/-- The program of `Π (Gd A n) (□ₙ A)[p]`, the type of `löb`. -/
def gbLobTyP (n a : Tree) : Tree := gpPiP (gbModP gbTag1 n a) (compT (gbModP gbTag0 n a) fstT)

/-- **Löb's rule as a term, interpreted by the fixed-point combinator.** The
constant program `K fixT` is a term of `Π (Gd A n) (□ₙ A)[p]`: at every
environment it returns `fixT`, which sends a guarded step `s` to its fixed
point `fixOf s` (`fixT_eval`), correct up to `n` steps (`gdLob`). -/
theorem gbLob_tm {R : PER} {n a : Tree} (ha : gbTyRel R a a) :
    gbTmRel R (gbLobTyP n a) (.fork .leaf fixT) (.fork .leaf fixT) := by
  unfold gbLobTyP
  rw [gbArr_tm (gbModP_rel gbTag1_lt ha) (gbModP_rel gbTag0_lt ha)]
  intro x x' hx
  obtain ⟨S, h1, h2, -, -⟩ := gbTyU_pt ha hx
  refine ⟨_, _, fixT, fixT, gbModP_at gbTag1_lt h1, gbModP_at gbTag1_lt h2,
    gbModP_at gbTag0_lt h1, gbModP_at gbTag0_lt h2, Eval.k _ _, Eval.k _ _,
    fun _ _ _ => rfl, fun s s' hs => ?_⟩
  have hs' : (gdStepP (gdGrade n) S).rel s s' := hs
  show ∃ y y', Eval fixT s y ∧ Eval fixT s' y' ∧ (gdPBox (gdGrade n) S).rel y y'
  exact ⟨_, _, fixT_eval s, fixT_eval s', gdLob hs'.1, gdLob hs'.2⟩

/-- `löb[σ] = löb`. -/
theorem gbLobSub {R Q : PER} {n a s : Tree} (hs : (R.arrow Q).rel s s) (ha : gbTyRel Q a a) :
    gbTmRel R (compT (gbLobTyP n a) s) (compT (.fork .leaf fixT) s) (.fork .leaf fixT) := by
  refine gbTmRel_ext (gbTmRel_sub hs (gbLob_tm ha)) ?_
  intro x hx
  obtain ⟨y, _, e, _, _⟩ := hs x x hx
  exact ⟨fixT, compT_eval e (Eval.k _ _), Eval.k _ _⟩

/-! ## The total box -/

/-- `tnext t`: the thunk `K (t x)` finishes in one step. -/
theorem gbTNext_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gbTmRel R a t t') :
    gbModRel (gdTBox (n + 1)) R a (compT (.stem .leaf) t) (compT (.stem .leaf) t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, compT_eval e1 (Eval.stem _ _), compT_eval e2 (Eval.stem _ _),
    y, y', 1, 1, EvalC.k _ _, by omega, EvalC.k _ _, by omega, hy⟩

/-- `run : Tm Γ (■ₙ A) → Tm Γ A` runs the thunk. -/
theorem gbRun_rel {R : PER} {a b b' : Tree} {n : Nat} (hb : gbModRel (gdTBox n) R a b b') :
    gbTmRel R a (gdRunP b) (gdRunP b') := by
  intro x x' hx
  obtain ⟨S, c, c', h1, h2, e1, e2, r, r', m, m', f1, -, f2, -, hr⟩ := hb x x' hx
  exact ⟨S, r, r', h1, h2, gdRunP_eval e1 f1.eval, gdRunP_eval e2 f2.eval, hr⟩

/-- `run (tnext t) = t`. -/
theorem gbRunNext_rel {R : PER} {a t : Tree} (ht : gbTmRel R a t t) :
    gbTmRel R a (gdRunP (compT (.stem .leaf) t)) t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, y, y', h1, h2, gdRunP_eval (compT_eval e1 (Eval.stem _ _)) (Eval.k _ _), e2, hy⟩

/-! ## Substitution laws of the operations -/

/-- `(next t)[σ] = next (t[σ])`. -/
theorem gbNextSub {R Q : PER} {a s t : Tree} {n : Nat} (hs : (R.arrow Q).rel s s)
    (ht : gbTmRel Q a t t) :
    gbModRel (gdPBox n) R (compT a s) (compT (compT (.stem .leaf) t) s)
      (compT (.stem .leaf) (compT t s)) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨S, v, v', h1, h2, f1, f2, hv⟩ := ht y y' hy
  exact ⟨S, _, _, gbAt_comp e1 h1, gbAt_comp e2 h2,
    compT_eval e1 (compT_eval f1 (Eval.stem _ _)), compT_eval (compT_eval e2 f2) (Eval.stem _ _),
    gdPB_K (grRel_left hv), gdPB_K (grRel_right hv)⟩

/-- `(tnext t)[σ] = tnext (t[σ])`. -/
theorem gbTNextSub {R Q : PER} {a s t : Tree} {n : Nat} (hs : (R.arrow Q).rel s s)
    (ht : gbTmRel Q a t t) :
    gbModRel (gdTBox (n + 1)) R (compT a s) (compT (compT (.stem .leaf) t) s)
      (compT (.stem .leaf) (compT t s)) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨S, v, v', h1, h2, f1, f2, hv⟩ := ht y y' hy
  exact ⟨S, _, _, gbAt_comp e1 h1, gbAt_comp e2 h2,
    compT_eval e1 (compT_eval f1 (Eval.stem _ _)), compT_eval (compT_eval e2 f2) (Eval.stem _ _),
    v, v', 1, 1, EvalC.k _ _, by omega, EvalC.k _ _, by omega, hv⟩

/-- `(run b)[σ] = run (b[σ])`. -/
theorem gbRunSub {R Q : PER} {a s b : Tree} {n : Nat} (hs : (R.arrow Q).rel s s)
    (hb : gbModRel (gdTBox n) Q a b b) :
    gbTmRel R (compT a s) (compT (gdRunP b) s) (gdRunP (compT b s)) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨S, c, c', h1, h2, f1, f2, r, r', m, m', g1, -, g2, -, hr⟩ := hb y y' hy
  exact ⟨S, r, r', gbAt_comp e1 h1, gbAt_comp e2 h2, compT_eval e1 (gdRunP_eval f1 g1.eval),
    gdRunP_eval (compT_eval e2 f2) g2.eval, hr⟩

end Gat
end TreeCalculus
