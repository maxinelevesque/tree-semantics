/-
# Stage-indexed box types: the programs and their laws

The semantic layer of the model `gblModel` (`GatBoxFixModel`) of the type
theory with stage-indexed boxes (`GatBoxFix`). A box type is a program
computing, at each environment `x`, a modal code of `GatBoxFixCore`; a term of
a box type computes, at `x`, a **stage program**: a tree that, applied to the
numeral of a stage `k`, answers `△` (not finished at stage `k`) or `stem r`
(finished, with `r`). Elements of `□ₙA` are equal when they agree at the
first `n` stages (`gblAg`). This module gives the programs of the operations
and proves that they respect that equality, and that the equations of
`GatBoxFix` hold.

**The programs.** At an environment `x`:
* `now t`: the stage program `K (stem (t x))`, finished at every stage;
* `later c`: the triage `fork (fork △ (c x)) △`: `△` at stage `0`, and at stage
  `k + 1` what `c x` answers at stage `k`;
* `map f c`: the stage program `gblMapV (f x) (c x)`, which runs `c x` at the
  stage and applies `f x` to a result; it does not raise the grade, since
  stages are not `EvalC` steps and the cost of `f x` is not counted;
* `delay m c`: `later` iterated `m` times (`gblLaterN`), where `m` is a grade;
* the guarded step `lmap f`: `c ↦ later (map f c)`, and the constant step
  `lk d`: `c ↦ d x`; `ap s c` applies the step `s x` to `c x`;
* **`löb` is the constant program `K fixT`**, as in `GatBoxModel`: `löb · s`
  computes the fixed point `fixOf (s x)`, a stage program that runs as
  `s x` applied to itself (`fixT_fold`);
* `done? c`, for `c : □ₙ₊₁A`: whether `c x` has finished at stage `n`, as a
  boolean.

* `gblNowEl`, `gblLaterEl`, `gblLaterN`, `gblMapV`   stage programs; their observations
                                  (`gblLaterEl_zero`, `gblLaterEl_succ`, `gblLaterN_low`,
                                  `gblLaterN_high`, `gblMapV_leaf`, `gblMapV_stem`)
* `gblNowP`, `gblLaterP`, `gblDelayP`, `gblMapP`, `gblLmapP`, `gblApP`, `gblDoneP`,
  `gblLobApp`, `gblPlus`             the programs of the operations, and of grade addition
* **`gblFix_ag`**                 **guarded fixed points**: a contractive step's fixed point
                                  is in the box at grade `n + 1`, and equal steps have equal
                                  fixed points
* **`gblFix_unique`**             any element `c` with `c = s c` at `n + 1` stages is equal to
                                  the fixed point: the unfolding equation determines `löb · s`
* `gblNow_rel`, `gblLater_rel`, `gblDown_rel`, `gblMap_rel`, `gblDelay_rel`, `gblLmap_rel`,
  `gblLk_rel`, `gblAp_rel`, `gblLob_tm`, `gblDone_rel`, `gblTNow_rel`, `gblForget_rel`,
  `gblTid_rel`                    the operations respect equality
* `gblMapNow_rel`, `gblMapLaterN_el`, `gblMapDelay_rel`, `gblApLmap_rel`, `gblApLk_rel`,
  **`gblUnfold_rel`**, `gblDoneNow_rel`, `gblDoneLater_rel`, `gblDoneLater0_rel`,
  `gblTriv_rel`                   the equations hold, among them **Löb's unfolding equation**
                                  `löb · s = ap s (down (löb · s))`

Not proved here. The model itself and its soundness (`GatBoxFixModel`).
Stages are counted by the programs (`later` adds one), not by `EvalC`: the
model says nothing about running time. The functions given to `map` and
`lmap` are terms, compared extensionally on the meaning of their domain.
-/
import TreeCalculus.GatBoxFixCore

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Modal type formers -/

/-- The tags of the four modalities (`gblMod`): the numerals `0` to `3`. -/
def gblTag0 : Tree := .leaf
def gblTag1 : Tree := .stem .leaf
def gblTag2 : Tree := .stem (.stem .leaf)
def gblTag3 : Tree := .stem (.stem (.stem .leaf))

theorem gblTag0_lt : gdGrade gblTag0 < 4 := by decide
theorem gblTag1_lt : gdGrade gblTag1 < 4 := by decide
theorem gblTag2_lt : gdGrade gblTag2 < 4 := by decide
theorem gblTag3_lt : gdGrade gblTag3 < 4 := by decide

/-- **The program of a modal type**: at `x`, the code
`fork (stem (stem k)) (fork n (a x))`. -/
def gblModP (k n a : Tree) : Tree := pairT (.fork .leaf (.stem (.stem k))) (pairT (.fork .leaf n) a)

theorem gblModP_eval {k n a x c : Tree} (h : Eval a x c) :
    Eval (gblModP k n a) x (.fork (.stem (.stem k)) (.fork n c)) :=
  pairT_eval (Eval.k _ _) (pairT_eval (Eval.k _ _) h)

theorem gblModP_at {u : Option PER} {k n a x : Tree} {S : PER} (hk : gdGrade k < 4)
    (h : gblAt u a x S) : gblAt u (gblModP k n a) x (gblMod (gdGrade k) (gdGrade n) S) := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨_, gblModP_eval e, .md hk d⟩

/-- Modal type formers respect equality of types, at either level. -/
theorem gblModP_rel {u : Option PER} {R : PER} {k n a a' : Tree} (hk : gdGrade k < 4)
    (ha : gblTyU u R a a') : gblTyU u R (gblModP k n a) (gblModP k n a') := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := ha x x' hx
  exact ⟨_, gblModP_at hk h1, gblModP_at hk h2⟩

/-- **Substitution into a modal type**: `(□ₙ A)[σ] = □ₙ (A[σ])`; both compute
the same code. -/
theorem gblModP_sub {u : Option PER} {R Q : PER} {k n a s : Tree} (hk : gdGrade k < 4)
    (hs : (R.arrow Q).rel s s) (ha : gblTyU u Q a a) :
    gblTyU u R (compT (gblModP k n a) s) (gblModP k n (compT a s)) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨S, h1, h2⟩ := ha y y' hy
  exact ⟨_, gblAt_comp e1 (gblModP_at hk h1), gblModP_at hk (gblAt_comp e2 h2)⟩

/-- At related environments of `R`, the type `a` denotes one PER `S`, and the
two programs compute elements related by `Φ S`. -/
def gblModRel (Φ : PER → PER) (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gblAt gblL a x S ∧ gblAt gblL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ (Φ S).rel y y'

theorem gblModRel_mono {Φ Ψ : PER → PER} {R : PER} {a t t' : Tree}
    (hΦ : ∀ S c c', (Φ S).rel c c' → (Ψ S).rel c c') (h : gblModRel Φ R a t t') :
    gblModRel Ψ R a t t' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
  exact ⟨S, y, y', a1, a2, e1, e2, hΦ S y y' hy⟩

/-- **Terms of a modal type**: elements of the modality over the meaning of
the inner type. -/
theorem gblTm_mod {R : PER} {k n a t t' : Tree} (hk : gdGrade k < 4) (ha : gblTyRel R a a) :
    gblTmRel R (gblModP k n a) t t' ↔ gblModRel (gblMod (gdGrade k) (gdGrade n)) R a t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨T, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain ⟨S, a1, a2⟩ := ha x x' hx
    obtain rfl := gblAt_det k1 (gblModP_at hk a1)
    exact ⟨S, y, y', a1, a2, e1, e2, hy⟩
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    exact ⟨_, y, y', gblModP_at hk a1, gblModP_at hk a2, e1, e2, hy⟩

/-- A term of a modal type over a substituted context, from its elements. -/
theorem gblTmMod_sub {R Q : PER} {k n a s t t' : Tree} (hk : gdGrade k < 4)
    (hs : (R.arrow Q).rel s s) (ha : gblTyRel Q a a)
    (h : gblModRel (gblMod (gdGrade k) (gdGrade n)) R (compT a s) t t') :
    gblTmRel R (compT (gblModP k n a) s) t t' := by
  rw [gblTmRel_congr (gblModP_sub hk hs ha)]
  exact (gblTm_mod hk (gblTyU_comp hs ha)).2 h

/-! ## Non-dependent function types -/

/-- `Π A B[p]` denotes the PER of programs sending `Sa` to `Sb`. -/
theorem gblArr_at {R : PER} {a b x : Tree} {Sa Sb : PER} (hx : R.rel x x)
    (hb : gblTyRel R b b) (hax : gblAt gblL a x Sa) (hbx : gblAt gblL b x Sb) :
    gblAt gblL (gpPiP a (compT b fstT)) x (gpPi Sa (fun _ => Sb)) := by
  have hbp : gblTyRel (gblExt R a) (compT b fstT) (compT b fstT) := gblTyU_comp (gblExt_fst R a) hb
  have P := gblPiP_at gblUp_L hx hax hbp
  rwa [gpPi_congr (B := gblFib gblL (compT b fstT) x) (B' := fun _ => Sb)
    (fun z _ => gblDen_spec (gblAt_comp (fstT_eval x z) hbx))] at P

/-- **Terms of `Π A B[p]`**: at related environments, programs related in
`gpPi Sa (fun _ => Sb)`. -/
theorem gblArr_tm {R : PER} {a b f f' : Tree} (ha : gblTyRel R a a) (hb : gblTyRel R b b) :
    gblTmRel R (gpPiP a (compT b fstT)) f f' ↔ ∀ x x', R.rel x x' → ∃ Sa Sb g g',
      gblAt gblL a x Sa ∧ gblAt gblL a x' Sa ∧ gblAt gblL b x Sb ∧ gblAt gblL b x' Sb ∧
      Eval f x g ∧ Eval f' x' g' ∧ (gpPi Sa (fun _ => Sb)).rel g g' := by
  constructor
  · intro h x x' hx
    obtain ⟨P, g, g', k1, -, e1, e2, hg⟩ := h x x' hx
    obtain ⟨Sa, a1, a2, -, -⟩ := gblTyU_pt ha hx
    obtain ⟨Sb, b1, b2, -, -⟩ := gblTyU_pt hb hx
    obtain rfl := gblAt_det k1 (gblArr_at (grRel_left hx) hb a1 b1)
    exact ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩
  · intro h x x' hx
    obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := h x x' hx
    exact ⟨_, g, g', gblArr_at (grRel_left hx) hb a1 b1, gblArr_at (grRel_right hx) hb a2 b2,
      e1, e2, hg⟩


/-! ## Stage programs -/

/-- `now y`: the stage program `K (stem y)`, finished with `y` at every stage. -/
def gblNowEl (y : Tree) : Tree := .fork .leaf (.stem y)

theorem gblNowEl_obs (y k : Tree) : Eval (gblNowEl y) k (.stem y) := Eval.k _ _

/-- `later g`: `△` at stage `0`, and at stage `k + 1` what `g` answers at `k`. -/
def gblLaterEl (g : Tree) : Tree := .fork (.fork .leaf g) .leaf

theorem gblLaterEl_zero (g : Tree) : Eval (gblLaterEl g) (gdNat 0) .leaf := Eval.tleaf _ _ _

theorem gblLaterEl_succ {g o : Tree} {k : Nat} (h : Eval g (gdNat k) o) :
    Eval (gblLaterEl g) (gdNat (k + 1)) o := Eval.tstem h

theorem gblLaterEl_ag {S : PER} {n : Nat} {g g' : Tree} (h : gblAg S n g g') :
    gblAg S (n + 1) (gblLaterEl g) (gblLaterEl g') := by
  intro k hk
  cases k with
  | zero => exact ⟨_, _, gblLaterEl_zero g, gblLaterEl_zero g', .inl ⟨rfl, rfl⟩⟩
  | succ k =>
    obtain ⟨o, o', e1, e2, ho⟩ := h k (by omega)
    exact ⟨o, o', gblLaterEl_succ e1, gblLaterEl_succ e2, ho⟩

/-- `later` iterated `m` times. -/
def gblLaterN : Nat → Tree → Tree
  | 0, g => g
  | m + 1, g => gblLaterEl (gblLaterN m g)

theorem gblLaterN_low (g : Tree) : ∀ (m k : Nat), k < m → Eval (gblLaterN m g) (gdNat k) .leaf
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => gblLaterEl_zero _
  | m + 1, k + 1, h => gblLaterEl_succ (gblLaterN_low g m k (by omega))

theorem gblLaterN_high {g o : Tree} {k : Nat} (h : Eval g (gdNat k) o) :
    ∀ m, Eval (gblLaterN m g) (gdNat (k + m)) o
  | 0 => h
  | m + 1 => gblLaterEl_succ (gblLaterN_high h m)

theorem gblLaterN_ag {S : PER} {n : Nat} {g g' : Tree} (h : gblAg S n g g') (m : Nat) :
    gblAg S (n + m) (gblLaterN m g) (gblLaterN m g') := by
  intro k hk
  by_cases hkm : k < m
  · exact ⟨_, _, gblLaterN_low _ _ _ hkm, gblLaterN_low _ _ _ hkm, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
    obtain ⟨o, o', e1, e2, ho⟩ := h j (by omega)
    exact ⟨o, o', gblLaterN_high e1 m, gblLaterN_high e2 m, ho⟩

/-- The body of the stage program of `map`: under the binders `h`, `g` and the
stage `k`, the triage of `g k` that keeps `△` and sends `stem r` to
`stem (h r)`. -/
def gblMapBody : Expr (Option (Option (Option Empty))) :=
  .app (Expr.tri (.const .leaf)
      (Expr.abs (.app (.const .leaf) (.app (.var (some (some (some none)))) (.var none))))
      (.const .leaf))
    (.app (.var (some none)) (.var none))

/-- **The stage program of `map`**, for a function `h` and a stage program `g`. -/
def gblMapV (h g : Tree) : Tree := lam (Expr.ext (Expr.ext ρ0 h) g) gblMapBody

/-- The closed program `h ↦ g ↦ gblMapV h g`. -/
def gblMapC : Tree := lam ρ0 (Expr.abs (Expr.abs gblMapBody))

theorem gblMapC_eval1 (h : Tree) :
    Eval gblMapC h (lam (Expr.ext ρ0 h) (Expr.abs gblMapBody)) := lam_spec (lam_ev _ _)

theorem gblMapC_eval2 (h g : Tree) :
    Eval (lam (Expr.ext ρ0 h) (Expr.abs gblMapBody)) g (gblMapV h g) := lam_spec (lam_ev _ _)

theorem gblMapV_leaf {h g k : Tree} (hg : Eval g k .leaf) : Eval (gblMapV h g) k .leaf :=
  lam_spec (.app (Expr.tri_ev (.const _) (lam_ev _ _) (.const _)) (.app (.var _) (.var _) hg)
    (Eval.tleaf _ _ _))

theorem gblMapV_stem {h g k r w : Tree} (hg : Eval g k (.stem r)) (hw : Eval h r w) :
    Eval (gblMapV h g) k (.stem w) :=
  lam_spec (.app (Expr.tri_ev (.const _) (lam_ev _ _) (.const _)) (.app (.var _) (.var _) hg)
    (Eval.tstem (lam_spec (.app (.const _) (.app (.var _) (.var _) hw) (Eval.leaf _)))))

/-- `map` on stage programs respects agreement, for functions sending related
inputs to related outputs. -/
theorem gblMap_el {Sa Sb : PER} {n : Nat} {h h' g g' : Tree}
    (hh : ∀ r r', Sa.rel r r' → ∃ w w', Eval h r w ∧ Eval h' r' w' ∧ Sb.rel w w')
    (hg : gblAg Sa n g g') : gblAg Sb n (gblMapV h g) (gblMapV h' g') := by
  intro k hk
  obtain ⟨o, o', e1, e2, ho⟩ := hg k hk
  rcases ho with ⟨rfl, rfl⟩ | ⟨r, r', rfl, rfl, hr⟩
  · exact ⟨_, _, gblMapV_leaf e1, gblMapV_leaf e2, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨w, w', f1, f2, hw⟩ := hh r r' hr
    exact ⟨_, _, gblMapV_stem e1 f1, gblMapV_stem e2 f2, .inr ⟨w, w', rfl, rfl, hw⟩⟩

/-- **`map` commutes with `later`, iterated**: running `map` on `m` delays is
`m` delays of `map`. -/
theorem gblMapLaterN_el {Sa Sb : PER} {n : Nat} {h h' g g' : Tree}
    (hh : ∀ r r', Sa.rel r r' → ∃ w w', Eval h r w ∧ Eval h' r' w' ∧ Sb.rel w w')
    (hg : gblAg Sa n g g') (m : Nat) :
    gblAg Sb (n + m) (gblMapV h (gblLaterN m g)) (gblLaterN m (gblMapV h' g')) := by
  intro k hk
  by_cases hkm : k < m
  · exact ⟨_, _, gblMapV_leaf (gblLaterN_low _ _ _ hkm), gblLaterN_low _ _ _ hkm,
      .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
    obtain ⟨o, o', e1, e2, ho⟩ := hg j (by omega)
    rcases ho with ⟨rfl, rfl⟩ | ⟨r, r', rfl, rfl, hr⟩
    · exact ⟨_, _, gblMapV_leaf (gblLaterN_high e1 m), gblLaterN_high (gblMapV_leaf e2) m,
        .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨w, w', f1, f2, hw⟩ := hh r r' hr
      exact ⟨_, _, gblMapV_stem (gblLaterN_high e1 m) f1,
        gblLaterN_high (gblMapV_stem e2 f2) m, .inr ⟨w, w', rfl, rfl, hw⟩⟩

/-! ## Guarded fixed points -/

/-- **Guarded fixed points.** The fixed point of a step contractive up to `n`
agrees with that of an equal step at `n + 1` stages: by induction on the
stages, since `fixOf s` answers as `s (fixOf s)` does (`fixT_fold`). In
particular `fixOf s` is in the box at grade `n + 1`. -/
theorem gblFix_ag {S : PER} {n : Nat} {s s' : Tree} (hs : gblStepRel S n s s') :
    gblAg S (n + 1) (fixOf s) (fixOf s') := by
  suffices H : ∀ j, j ≤ n + 1 → gblAg S j (fixOf s) (fixOf s') from H (n + 1) (Nat.le_refl _)
  intro j
  induction j with
  | zero => intro _; exact gblAg_zero _ _ _
  | succ j ih =>
    intro hj
    obtain ⟨q, q', e1, e2, hq⟩ := hs j (by omega) _ _ (ih (by omega))
    refine gblAg_ext (gblAg_symm (gblAg_ext (gblAg_symm hq) ?_)) ?_
    · intro k o _ h
      exact fixT_fold e1 h
    · intro k o _ h
      exact fixT_fold e2 h

/-- **The unfolding equation determines the fixed point**: an element `c` of
the box at grade `n + 1` that agrees with `s c` there agrees with `fixOf s`. -/
theorem gblFix_unique {S : PER} {n : Nat} {s c q : Tree} (hs : gblStepRel S n s s)
    (hq : Eval s c q) (hcq : gblAg S (n + 1) c q) :
    gblAg S (n + 1) c (fixOf s) := by
  suffices H : ∀ j, j ≤ n + 1 → gblAg S j c (fixOf s) from H (n + 1) (Nat.le_refl _)
  intro j
  induction j with
  | zero => intro _; exact gblAg_zero _ _ _
  | succ j ih =>
    intro hj
    obtain ⟨q1, q2, e1, e2, h12⟩ := hs j (by omega) _ _ (ih (by omega))
    obtain rfl := hq.det e1
    refine gblAg_trans (gblAg_mono hj hcq) (gblAg_ext h12 ?_)
    intro k o _ h
    exact fixT_fold e2 h

/-! ## The programs of the operations -/

/-- `now t`: at `x`, the stage program `K (stem (t x))`. -/
def gblNowP (t : Tree) : Tree := compT (.stem .leaf) (compT .leaf t)

theorem gblNowP_eval {t x y : Tree} (h : Eval t x y) : Eval (gblNowP t) x (gblNowEl y) :=
  compT_eval (compT_eval h (Eval.leaf _)) (Eval.stem _ _)

/-- `later c`: at `x`, the stage program `fork (fork △ (c x)) △`. -/
def gblLaterP (c : Tree) : Tree := pairT (pairT (.fork .leaf .leaf) c) (.fork .leaf .leaf)

theorem gblLaterP_eval {c x g : Tree} (h : Eval c x g) : Eval (gblLaterP c) x (gblLaterEl g) :=
  pairT_eval (pairT_eval (Eval.k _ _) h) (Eval.k _ _)

/-- `delay m c`: `later` applied `m` times, `m` a numeral. -/
def gblDelayP : Tree → Tree → Tree
  | .leaf, c => c
  | .stem m, c => gblLaterP (gblDelayP m c)
  | .fork _ _, c => c

theorem gblDelayP_eval {c x g : Tree} (h : Eval c x g) :
    ∀ m, Eval (gblDelayP m c) x (gblLaterN (gdGrade m) g)
  | .leaf => h
  | .stem m => gblLaterP_eval (gblDelayP_eval h m)
  | .fork _ _ => h

/-- **Addition of grades**, on numerals: by recursion on the second. -/
def gblPlus : Tree → Tree → Tree
  | n, .leaf => n
  | n, .stem m => .stem (gblPlus n m)
  | n, .fork _ _ => n

theorem gblPlus_grade (n : Tree) : ∀ m, gdGrade (gblPlus n m) = gdGrade n + gdGrade m
  | .leaf => rfl
  | .stem m => by
    show gdGrade (gblPlus n m) + 1 = gdGrade n + (gdGrade m + 1)
    rw [gblPlus_grade n m, Nat.add_assoc]
  | .fork _ _ => rfl

theorem gblPlus_nat (a : Nat) : ∀ b, gblPlus (gdNat a) (gdNat b) = gdNat (a + b)
  | 0 => rfl
  | b + 1 => by
    show Tree.stem (gblPlus (gdNat a) (gdNat b)) = gdNat (a + b + 1)
    rw [gblPlus_nat a b]
    rfl

/-- `map f c`: at `x`, the stage program `gblMapV (f x) (c x)`. -/
def gblMapP (f c : Tree) : Tree :=
  lam ρ0 (.app (.app (.const gblMapC) (.app (.const f) (.var none))) (.app (.const c) (.var none)))

theorem gblMapP_eval {f c x h g : Tree} (hf : Eval f x h) (hc : Eval c x g) :
    Eval (gblMapP f c) x (gblMapV h g) :=
  lam_spec (.app (.app (.const _) (.app (.const _) (.var _) hf) (gblMapC_eval1 h))
    (.app (.const _) (.var _) hc) (gblMapC_eval2 h g))

/-- The expression `fork (fork △ e) △`, built at run time. -/
def gblMkLater {V : Type} (e : Expr V) : Expr V :=
  .app (.app (.const .leaf) (.app (.app (.const .leaf) (.const .leaf)) e)) (.const .leaf)

theorem gblMkLater_ev {V : Type} {ρ : V → Tree} {e : Expr V} {m : Tree} (h : Ev ρ e m) :
    Ev ρ (gblMkLater e) (gblLaterEl m) :=
  .app (.app (.const _) (.app (.app (.const _) (.const _) (Eval.leaf _)) h (Eval.stem _ _))
    (Eval.leaf _)) (.const _) (Eval.stem _ _)

/-- The body of the step of `lmap f`: under `x` and the input `c`,
`later (map (f x) c)`. -/
def gblLmapBody (f : Tree) : Expr (Option (Option Empty)) :=
  gblMkLater (.app (.app (.const gblMapC) (.app (.const f) (.var (some none)))) (.var none))

/-- `lmap f`: at `x`, the step `c ↦ later (map (f x) c)`. -/
def gblLmapP (f : Tree) : Tree := lam ρ0 (Expr.abs (gblLmapBody f))
/-- The step of `lmap f` at `x`. -/
def gblLmapAt (f x : Tree) : Tree := lam (Expr.ext ρ0 x) (gblLmapBody f)

theorem gblLmapP_eval (f x : Tree) : Eval (gblLmapP f) x (gblLmapAt f x) := lam_spec (lam_ev _ _)

theorem gblLmapAt_eval {f x h : Tree} (hf : Eval f x h) (c : Tree) :
    Eval (gblLmapAt f x) c (gblLaterEl (gblMapV h c)) :=
  lam_spec (gblMkLater_ev (.app (.app (.const _) (.app (.const _) (.var _) hf) (gblMapC_eval1 h))
    (.var _) (gblMapC_eval2 h c)))

/-- `ap s c`: at `x`, the step `s x` applied to `c x`. -/
def gblApP (s c : Tree) : Tree :=
  lam ρ0 (.app (.app (.const s) (.var none)) (.app (.const c) (.var none)))

theorem gblApP_eval {s c x s0 c0 q : Tree} (hs : Eval s x s0) (hc : Eval c x c0)
    (h : Eval s0 c0 q) : Eval (gblApP s c) x q :=
  lam_spec (.app (.app (.const _) (.var _) hs) (.app (.const _) (.var _) hc) h)

/-- The program of `löb · s`, the application of `TT.pres` (`t · u`, at `t =
K fixT`). -/
def gblLobApp (s : Tree) : Tree := compT (uncurryT (.fork .leaf fixT)) (pairT idT s)

theorem gblLobApp_eval {s x s0 : Tree} (h : Eval s x s0) : Eval (gblLobApp s) x (fixOf s0) :=
  compT_eval (pairT_eval (idT_eval _) h) (gpUncurry_eval (Eval.k _ _) (fixT_eval s0))

/-- The triage sending `△` to `ff` and `stem r` to `tt`. -/
def gblPost2 : Tree := .fork (.fork ff (.fork .leaf tt)) .leaf

theorem gblPost2_leaf : Eval gblPost2 .leaf ff := Eval.tleaf _ _ _
theorem gblPost2_stem (r : Tree) : Eval gblPost2 (.stem r) tt := Eval.tstem (Eval.k _ _)

/-- `done? c` at grade `n`: at `x`, whether `c x` has finished at stage `n`. -/
def gblDoneP (n c : Tree) : Tree :=
  lam ρ0 (.app (.const gblPost2) (.app (.app (.const c) (.var none)) (.const n)))

theorem gblDoneP_eval {n c x g o b : Tree} (hc : Eval c x g) (hg : Eval g n o)
    (hp : Eval gblPost2 o b) : Eval (gblDoneP n c) x b :=
  lam_spec (.app (.const _) (.app (.app (.const _) (.var _) hc) (.const _) hg) hp)

/-! ## The operations respect equality -/

theorem gblPi_fun {Sa Sb : PER} {g g' : Tree} (hg : (gpPi Sa (fun _ => Sb)).rel g g') :
    ∀ r r', Sa.rel r r' → ∃ w w', Eval g r w ∧ Eval g' r' w' ∧ Sb.rel w w' :=
  fun r r' hr => hg.2 r r' hr

/-- `now : Tm Γ A → Tm Γ (□ₙ A)`. -/
theorem gblNow_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gblTmRel R a t t') :
    gblModRel (gblBox n) R a (gblNowP t) (gblNowP t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, gblNowP_eval e1, gblNowP_eval e2,
    fun k _ => ⟨_, _, gblNowEl_obs _ _, gblNowEl_obs _ _, .inr ⟨y, y', rfl, rfl, hy⟩⟩⟩

/-- `tnow : Tm Γ A → Tm Γ (■ₙ₊₁ A)`: finished at stage `0`. -/
theorem gblTNow_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gblTmRel R a t t') :
    gblModRel (gblTBox (n + 1)) R a (gblNowP t) (gblNowP t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, gblNowP_eval e1, gblNowP_eval e2,
    fun k _ => ⟨_, _, gblNowEl_obs _ _, gblNowEl_obs _ _, .inr ⟨y, y', rfl, rfl, hy⟩⟩,
    0, by omega, y, gblNowEl_obs _ _⟩

/-- `forget : Tm Γ (■ₙ A) → Tm Γ (□ₙ A)`, the identity. -/
theorem gblForget_rel {R : PER} {a b b' : Tree} {n : Nat} (hb : gblModRel (gblTBox n) R a b b') :
    gblModRel (gblBox n) R a b b' :=
  gblModRel_mono (fun S c c' (h : (gblTBox n S).rel c c') => h.1) hb

/-- `later : Tm Γ (□ₙ A) → Tm Γ (□ₙ₊₁ A)`. -/
theorem gblLater_rel {R : PER} {a c c' : Tree} {n : Nat} (hc : gblModRel (gblBox n) R a c c') :
    gblModRel (gblBox (n + 1)) R a (gblLaterP c) (gblLaterP c') := by
  intro x x' hx
  obtain ⟨S, g, g', h1, h2, e1, e2, hg⟩ := hc x x' hx
  exact ⟨S, _, _, h1, h2, gblLaterP_eval e1, gblLaterP_eval e2, gblLaterEl_ag hg⟩

/-- `down : Tm Γ (□ₙ₊₁ A) → Tm Γ (□ₙ A)`, the identity. -/
theorem gblDown_rel {R : PER} {a c c' : Tree} {n : Nat}
    (hc : gblModRel (gblBox (n + 1)) R a c c') : gblModRel (gblBox n) R a c c' :=
  gblModRel_mono (fun _ _ _ h => gblAg_mono (Nat.le_succ n) h) hc

/-- `delay m : Tm Γ (□ₙ A) → Tm Γ (□ₙ₊ₘ A)`. -/
theorem gblDelay_rel {R : PER} {a c c' : Tree} {n : Nat} (hc : gblModRel (gblBox n) R a c c')
    (m : Tree) : gblModRel (gblBox (n + gdGrade m)) R a (gblDelayP m c) (gblDelayP m c') := by
  intro x x' hx
  obtain ⟨S, g, g', h1, h2, e1, e2, hg⟩ := hc x x' hx
  exact ⟨S, _, _, h1, h2, gblDelayP_eval e1 m, gblDelayP_eval e2 m, gblLaterN_ag hg _⟩

/-- `map : Tm Γ (Π A B[p]) → Tm Γ (□ₙ A) → Tm Γ (□ₙ B)`. -/
theorem gblMap_rel {R : PER} {a b f f' c c' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hb : gblTyRel R b b) (hf : gblTmRel R (gpPiP a (compT b fstT)) f f')
    (hc : gblModRel (gblBox n) R a c c') :
    gblModRel (gblBox n) R b (gblMapP f c) (gblMapP f' c') := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := (gblArr_tm ha hb).1 hf x x' hx
  obtain ⟨Sa', cx, cx', k1, -, f1, f2, hcx⟩ := hc x x' hx
  obtain rfl := gblAt_det a1 k1
  exact ⟨Sb, _, _, b1, b2, gblMapP_eval e1 f1, gblMapP_eval e2 f2,
    gblMap_el (gblPi_fun hg) hcx⟩

/-- `map f (now t) = now (f · t)`. -/
theorem gblMapNow_rel {R : PER} {a b f f' t t' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hb : gblTyRel R b b) (hf : gblTmRel R (gpPiP a (compT b fstT)) f f')
    (ht : gblTmRel R a t t') :
    gblModRel (gblBox n) R b (gblMapP f (gblNowP t))
      (gblNowP (compT (uncurryT f') (pairT idT t'))) := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := (gblArr_tm ha hb).1 hf x x' hx
  obtain ⟨Sa', y, y', k1, -, f1, f2, hy⟩ := ht x x' hx
  obtain rfl := gblAt_det a1 k1
  obtain ⟨w, w', m1, m2, hw⟩ := gblPi_fun hg y y' hy
  refine ⟨Sb, _, _, b1, b2, gblMapP_eval e1 (gblNowP_eval f1),
    gblNowP_eval (compT_eval (pairT_eval (idT_eval x') f2) (gpUncurry_eval e2 m2)), ?_⟩
  intro k _
  exact ⟨_, _, gblMapV_stem (gblNowEl_obs y _) m1, gblNowEl_obs _ _,
    .inr ⟨w, w', rfl, rfl, hw⟩⟩

/-- **`map f (delay m c) = delay m (map f c)`**, the law across sums of grades
(and, at `m = 1`, `map f (later c) = later (map f c)`). -/
theorem gblMapDelay_rel {R : PER} {a b f f' c c' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hb : gblTyRel R b b) (hf : gblTmRel R (gpPiP a (compT b fstT)) f f')
    (hc : gblModRel (gblBox n) R a c c') (m : Tree) :
    gblModRel (gblBox (n + gdGrade m)) R b (gblMapP f (gblDelayP m c))
      (gblDelayP m (gblMapP f' c')) := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, b2, e1, e2, hg⟩ := (gblArr_tm ha hb).1 hf x x' hx
  obtain ⟨Sa', cx, cx', k1, -, f1, f2, hcx⟩ := hc x x' hx
  obtain rfl := gblAt_det a1 k1
  exact ⟨Sb, _, _, b1, b2, gblMapP_eval e1 (gblDelayP_eval f1 m),
    gblDelayP_eval (gblMapP_eval e2 f2) m, gblMapLaterN_el (gblPi_fun hg) hcx _⟩

/-- `map f (later c) = later (map f c)`. -/
theorem gblMapLater_rel {R : PER} {a b f f' c c' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hb : gblTyRel R b b) (hf : gblTmRel R (gpPiP a (compT b fstT)) f f')
    (hc : gblModRel (gblBox n) R a c c') :
    gblModRel (gblBox (n + 1)) R b (gblMapP f (gblLaterP c)) (gblLaterP (gblMapP f' c')) :=
  gblMapDelay_rel ha hb hf hc (.stem .leaf)

/-- `lmap : Tm Γ (Π A A[p]) → Tm Γ (Gd A n)`: the step `c ↦ later (map f c)` is
contractive. -/
theorem gblLmap_rel {R : PER} {a f f' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hf : gblTmRel R (gpPiP a (compT a fstT)) f f') :
    gblModRel (gblStepP n) R a (gblLmapP f) (gblLmapP f') := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, -, e1, e2, hg⟩ := (gblArr_tm ha ha).1 hf x x' hx
  obtain rfl := gblAt_det b1 a1
  refine ⟨_, _, _, a1, a2, gblLmapP_eval f x, gblLmapP_eval f' x', ?_⟩
  intro j _ c c' hcc
  exact ⟨_, _, gblLmapAt_eval e1 c, gblLmapAt_eval e2 c',
    gblLaterEl_ag (gblMap_el (gblPi_fun hg) hcc)⟩

/-- `lk : Tm Γ (□ₙ₊₁ A) → Tm Γ (Gd A n)`, the constant step. -/
theorem gblLk_rel {R : PER} {a d d' : Tree} {n : Nat} (hd : gblModRel (gblBox (n + 1)) R a d d') :
    gblModRel (gblStepP n) R a (gdLkP d) (gdLkP d') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := hd x x' hx
  refine ⟨S, _, _, h1, h2, gdLkP_eval d x, gdLkP_eval d' x', ?_⟩
  intro j hj c c' _
  exact ⟨y, y', gdLkAt_eval e1 c, gdLkAt_eval e2 c', gblAg_mono (by omega) hy⟩

/-- `ap : Tm Γ (Gd A n) → Tm Γ (□ₙ A) → Tm Γ (□ₙ₊₁ A)`. -/
theorem gblAp_rel {R : PER} {a s s' c c' : Tree} {n : Nat} (hs : gblModRel (gblStepP n) R a s s')
    (hc : gblModRel (gblBox n) R a c c') :
    gblModRel (gblBox (n + 1)) R a (gblApP s c) (gblApP s' c') := by
  intro x x' hx
  obtain ⟨S, s0, s0', h1, h2, e1, e2, hss⟩ := hs x x' hx
  obtain ⟨S', c0, c0', k1, -, f1, f2, hcc⟩ := hc x x' hx
  obtain rfl := gblAt_det h1 k1
  obtain ⟨q, q', g1, g2, hq⟩ := hss n (Nat.le_refl _) c0 c0' hcc
  exact ⟨S, q, q', h1, h2, gblApP_eval e1 f1 g1, gblApP_eval e2 f2 g2, hq⟩

/-- `ap (lmap f) c = later (map f c)`. -/
theorem gblApLmap_rel {R : PER} {a f f' c c' : Tree} {n : Nat} (ha : gblTyRel R a a)
    (hf : gblTmRel R (gpPiP a (compT a fstT)) f f') (hc : gblModRel (gblBox n) R a c c') :
    gblModRel (gblBox (n + 1)) R a (gblApP (gblLmapP f) c) (gblLaterP (gblMapP f' c')) := by
  intro x x' hx
  obtain ⟨Sa, Sb, g, g', a1, a2, b1, -, e1, e2, hg⟩ := (gblArr_tm ha ha).1 hf x x' hx
  obtain rfl := gblAt_det b1 a1
  obtain ⟨S', c0, c0', k1, -, f1, f2, hcc⟩ := hc x x' hx
  obtain rfl := gblAt_det a1 k1
  exact ⟨_, _, _, a1, a2, gblApP_eval (gblLmapP_eval f x) f1 (gblLmapAt_eval e1 c0),
    gblLaterP_eval (gblMapP_eval e2 f2), gblLaterEl_ag (gblMap_el (gblPi_fun hg) hcc)⟩

/-- `ap (lk d) c = d`. -/
theorem gblApLk_rel {R : PER} {a d d' c : Tree} {n : Nat}
    (hd : gblModRel (gblBox (n + 1)) R a d d') (hc : gblModRel (gblBox n) R a c c) :
    gblModRel (gblBox (n + 1)) R a (gblApP (gdLkP d) c) d' := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := hd x x' hx
  obtain ⟨S', c0, -, -, -, f1, -, -⟩ := hc x x (grRel_left hx)
  exact ⟨S, y, y', h1, h2, gblApP_eval (gdLkP_eval d x) f1 (gdLkAt_eval e1 c0), e2, hy⟩

/-- The program of `Π (Gd A n) (□ₙ₊₁ A)[p]`, the type of `löb`. -/
def gblLobTyP (n a : Tree) : Tree :=
  gpPiP (gblModP gblTag1 n a) (compT (gblModP gblTag0 (.stem n) a) fstT)

/-- **Löb as a term**: the constant program `K fixT` is a term of
`Π (Gd A n) (□ₙ₊₁ A)[p]`; equal guarded steps have equal fixed points
(`gblFix_ag`). -/
theorem gblLob_tm {R : PER} {n a : Tree} (ha : gblTyRel R a a) :
    gblTmRel R (gblLobTyP n a) (.fork .leaf fixT) (.fork .leaf fixT) := by
  unfold gblLobTyP
  rw [gblArr_tm (gblModP_rel gblTag1_lt ha) (gblModP_rel gblTag0_lt ha)]
  intro x x' hx
  obtain ⟨S, h1, h2, -, -⟩ := gblTyU_pt ha hx
  refine ⟨_, _, fixT, fixT, gblModP_at gblTag1_lt h1, gblModP_at gblTag1_lt h2,
    gblModP_at gblTag0_lt h1, gblModP_at gblTag0_lt h2, Eval.k _ _, Eval.k _ _,
    fun _ _ _ => rfl, fun s s' hs => ?_⟩
  have hs' : gblStepRel S (gdGrade n) s s' := hs
  show ∃ y y', Eval fixT s y ∧ Eval fixT s' y' ∧ gblAg S (gdGrade n + 1) y y'
  exact ⟨_, _, fixT_eval s, fixT_eval s', gblFix_ag hs'⟩

/-- **Löb's unfolding equation holds**: `löb · s = ap s (down (löb · s))` at
`□ₙ₊₁ A`; `down` is the identity, so the right side computes `s x` applied to
the fixed point. -/
theorem gblUnfold_rel {R : PER} {a s s' : Tree} {n : Nat} (hs : gblModRel (gblStepP n) R a s s') :
    gblModRel (gblBox (n + 1)) R a (gblLobApp s) (gblApP s' (gblLobApp s')) := by
  intro x x' hx
  obtain ⟨S, s0, s0', h1, h2, e1, e2, hss⟩ := hs x x' hx
  have hfix : gblAg S (n + 1) (fixOf s0) (fixOf s0') := gblFix_ag hss
  have hr : gblStepRel S n s0' s0' := gblStepRel_trans (gblStepRel_symm hss) hss
  obtain ⟨q, q', g1, g2, hq⟩ :=
    hr n (Nat.le_refl _) _ _ (gblAg_mono (Nat.le_succ n) (gblAg_right hfix))
  obtain rfl := g1.det g2
  have hq' : gblAg S (n + 1) q (fixOf s0') := gblAg_ext hq (fun k o _ h => fixT_fold g1 h)
  exact ⟨S, _, _, h1, h2, gblLobApp_eval e1, gblApP_eval e2 (gblLobApp_eval e2) g1,
    gblAg_trans hfix (gblAg_symm hq')⟩

/-- `done? : Tm Γ (□ₙ₊₁ A) → Tm Γ Bool`. -/
theorem gblDone_rel {R : PER} {a c c' : Tree} {k : Nat}
    (hc : gblModRel (gblBox (k + 1)) R a c c') :
    gblTmRel R (.fork .leaf .leaf) (gblDoneP (gdNat k) c) (gblDoneP (gdNat k) c') := by
  intro x x' hx
  obtain ⟨S, g, g', -, -, e1, e2, hg⟩ := hc x x' hx
  obtain ⟨o, o', f1, f2, ho⟩ := hg k (by omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨r, r', rfl, rfl, -⟩
  · exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool, gblDoneP_eval e1 f1 gblPost2_leaf,
      gblDoneP_eval e2 f2 gblPost2_leaf, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool, gblDoneP_eval e1 f1 (gblPost2_stem r),
      gblDoneP_eval e2 f2 (gblPost2_stem r'), .inl ⟨rfl, rfl⟩⟩

/-- `done? (now t) = true`. -/
theorem gblDoneNow_rel {R : PER} {a t : Tree} {k : Tree} (ht : gblTmRel R a t t) :
    gblTmRel R (.fork .leaf .leaf) (gblDoneP k (gblNowP t)) (.fork .leaf tt) := by
  intro x x' hx
  obtain ⟨S, y, -, -, -, e1, -, -⟩ := ht x x' hx
  exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool,
    gblDoneP_eval (gblNowP_eval e1) (gblNowEl_obs _ _) (gblPost2_stem y), Eval.k _ _,
    .inl ⟨rfl, rfl⟩⟩

/-- `done? (later c) = done? c`, one grade down. -/
theorem gblDoneLater_rel {R : PER} {a c c' : Tree} {k : Nat}
    (hc : gblModRel (gblBox (k + 1)) R a c c') :
    gblTmRel R (.fork .leaf .leaf) (gblDoneP (gdNat (k + 1)) (gblLaterP c))
      (gblDoneP (gdNat k) c') := by
  intro x x' hx
  obtain ⟨S, g, g', -, -, e1, e2, hg⟩ := hc x x' hx
  obtain ⟨o, o', f1, f2, ho⟩ := hg k (by omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨r, r', rfl, rfl, -⟩
  · exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool,
      gblDoneP_eval (gblLaterP_eval e1) (gblLaterEl_succ f1) gblPost2_leaf,
      gblDoneP_eval e2 f2 gblPost2_leaf, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool,
      gblDoneP_eval (gblLaterP_eval e1) (gblLaterEl_succ f1) (gblPost2_stem r),
      gblDoneP_eval e2 f2 (gblPost2_stem r'), .inl ⟨rfl, rfl⟩⟩

/-- `done? (later c) = false` at grade `0`. -/
theorem gblDoneLater0_rel {R : PER} {a c : Tree} (hc : gblModRel (gblBox 0) R a c c) :
    gblTmRel R (.fork .leaf .leaf) (gblDoneP .leaf (gblLaterP c)) (.fork .leaf ff) := by
  intro x x' hx
  obtain ⟨S, g, -, -, -, e1, -, -⟩ := hc x x' hx
  exact ⟨boolPER, _, _, gblK_at .bool, gblK_at .bool,
    gblDoneP_eval (gblLaterP_eval e1) (gblLaterEl_zero g) gblPost2_leaf, Eval.k _ _,
    .inr ⟨rfl, rfl⟩⟩

/-- **All elements of `□₀ A` are equal.** -/
theorem gblTriv_rel {R : PER} {a c d : Tree} (hc : gblModRel (gblBox 0) R a c c)
    (hd : gblModRel (gblBox 0) R a d d) : gblModRel (gblBox 0) R a c d := by
  intro x x' hx
  obtain ⟨S, y, -, h1, h2, e1, -, -⟩ := hc x x' hx
  obtain ⟨S', -, z, -, k2, -, f2, -⟩ := hd x x' hx
  obtain rfl := gblAt_det h2 k2
  exact ⟨S, y, z, h1, h2, e1, f2, gblAg_zero _ _ _⟩

/-- `tid`, the program `K idT`, is a total step. -/
theorem gblTid_rel {R : PER} {a : Tree} {n : Nat} (ha : gblTyRel R a a) :
    gblModRel (gblTStepP n) R a (.fork .leaf idT) (.fork .leaf idT) := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := ha x x' hx
  exact ⟨S, idT, idT, h1, h2, Eval.k _ _, Eval.k _ _,
    fun c c' h => ⟨c, c', idT_eval c, idT_eval c', h⟩⟩

end Gat
end TreeCalculus
