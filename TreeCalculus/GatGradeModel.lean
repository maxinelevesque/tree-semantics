/-
# A cost-graded modality in the type theory: a model with exact costs

`gdPres` (`GatGrade`) is the type theory `TT.pres` with grades and two boxes
over every type. This module extends the program model `gpModel` of
`TT.pres` (`GatPerModel`) to all eighteen new declarations, counting the cost
of a program exactly, by `Tree.EvalC`, and proves that the result is a model
of `gdPres`; so the extension is consistent.

**What is counted.** An element of `□ₙ A` (or `■ₙ A`) over `Γ` is a program
that computes, from each environment `x` of `Γ`, a **thunk** `c`; the grade
bounds the number of `EvalC` steps of the application `c △` (the thunk run on
the leaf). Computing the thunk from the environment is not counted (a
substitution into a box, which the theory does not have, would therefore
leave its thunks and their costs unchanged); work a thunk does inside, such
as `map`'s thunk recomputing the thunk it maps over, is counted. Grades are
the trees `stemⁿ △` (`gdNat`), read back by `gdGrade`.

* `c ∈ □ₙ A` at `x` (`gdPB`): **if** `c △` finishes in `m ≤ n` steps, its
  result is an element of the PER `A` denotes at `x` (partial correctness
  up to cost `n`). At `n = 0` this holds for every tree: every application
  costs at least one step.
* `c ∈ ■ₙ A` at `x` (`gdTB`): `c △` **does** finish in `m ≤ n` steps with an
  element of `A`. At `n = 0` nothing is in it.
* a step `s ∈ Step Γ A n` at `x` (`gdStep`): for every `j < n`, `s` sends every
  thunk of `□ⱼ A` to a thunk of `□ⱼ₊₁ A`; total steps (`gdStepT`) do the same
  for `■`.

The elements of `□ₙ A`, `Step` and `TStep` at an environment are all equal
to one another (`gdPBox`, `gdStepP`, `gdStepTP`): a partial box is a
proposition in this model. A finer equality, "both finish within `n` steps
or neither, with equal results", is not preserved by `map` and `löb`, whose
thunks run programs given only up to extensional equality, and so at a cost
the model cannot fix. Elements of `■ₙ A` are equal when their results are
(`gdTBox`). The operations:
* `next t` and `tnext t` give the thunk `K (t x)`, which finishes in exactly
  one step; `down` and `forget` are the identity; `run b` runs the thunk;
* `map f c` gives the thunk `λ_. f (x, (c x) △)` (`gdMapP`): if it finishes
  within `n` steps, the inner run `(c x) △` took fewer, so its result is in
  `A` (`gdMapAt_run`);
* `lmap f` is the step `c ↦ λ_. f (x, c △)` (`gdLmapP`), and `lk d` the
  constant step;
* **`löb F` is the fixed point `fixOf (F x)` of `Guarded`** (`compT fixT F`),
  and the total step `tid` is the identity.

* `gdNat`, `gdGrade`, `gdGrPER`   grades
* `gdPB`, `gdTB`, `gdStep`, `gdStepT`   the cost-graded predicates on thunks and steps
* **`gdLob`**                     **Löb, graded**: if `s` turns thunks good for `j` steps into
                                  thunks good for `j + 1`, for all `j < n`, then `fixOf s` is good
                                  for `n` steps (by induction on `j`; unfolding the fixed point
                                  costs a step, `fixT_unfold`)
* `gdMapAt_run`, `gdLmapThunk_run`   inversion of the thunks' runs, with costs
* `gdRel`, `gdRel_symm`, `gdRel_trans`, `gdRel_congr`   environment-indexed relations
* `gdNext_rel`, `gdMap_rel`, `gdLmap_rel`, `gdLk_rel`, `gdLob_rel`, `gdTNext_rel`,
  `gdRun_rel`, `gdRunNext_rel`, `gdLidT_rel`   the operations respect the model's relations
* `gdSort`, `gdOp`, **`gdModel`**  the model: `gpModel` below 73, the boxes above
* **`gdModel_isModel`**           **`gdModel` is a model of all 91 declarations of `gdPres`**
                                  (the first 73 are moved from `gpModel_isModel` along the symbols
                                  they use, `ggRen_declHolds`)
* `gdModel_sound`, **`gdConsistent`**   soundness, and `◇ ⊢ true = false : Bool` is not derivable
* **`gdBox_grade_matters`**       the grade is observed: the program `K (K j)`, whose thunk
                                  returns the non-boolean `j` in one step, is in `□₀ Bool` and not
                                  in `□₁ Bool`

Not proved here. The negative side (total Löb) is in `GatGradeLob`. Equality
in the partial boxes and steps is trivial, so the model validates every
equation between elements of `□`, `Step` and `TStep`, and the divergent
thunk is in every `□ₙ A`, so every partial box is inhabited and, its elements
being all equal, has exactly one element up to equality (syntactically too:
`löb (lmap q)` inhabits every well-formed `□ₙ A`). Membership of a given
program still depends on the grade (`gdBox_grade_matters`), but no internal
judgement tells two partial boxes apart: as in `GradedLob`'s `GBox`, partial correctness
says nothing about termination (`GatGradeLob` shows `löb (lmap q)` never
finishes). Costs are those of `EvalC` (each `K`, `S` or triage step counts
one) on the model's own programs (`compT`, closures compiled by `lam`); they
are not the costs of the runnable checker, and nothing here relates a box's
grade to the cost of checking a derivation. The relations are Lean
propositions, not realized by trees, as in `gpModel`.
-/
import TreeCalculus.GatGrade
import TreeCalculus.GatPerModel
import TreeCalculus.GatMigPush
import TreeCalculus.Guarded

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Grades -/

/-- The numeral `n`, the tree `stemⁿ △`. -/
def gdNat : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (gdNat n)

/-- Reading a grade: the number of stems on the left spine. -/
def gdGrade : Tree → Nat
  | .stem t => gdGrade t + 1
  | _ => 0

theorem gdGrade_stem (t : Tree) : gdGrade (.stem t) = gdGrade t + 1 := rfl
theorem gdGrade_leaf : gdGrade .leaf = 0 := rfl

theorem gdGrade_nat : ∀ n, gdGrade (gdNat n) = n
  | 0 => rfl
  | n + 1 => by rw [gdNat, gdGrade_stem, gdGrade_nat n]

/-- Grades: numerals, equal when they are the same tree. -/
def gdGrPER : PER where
  rel x y := x = y ∧ ∃ n, x = gdNat n
  symm := by
    intro a b h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, h⟩
  trans := by
    intro a b c h1 h2
    obtain ⟨rfl, h⟩ := h1
    obtain ⟨rfl, -⟩ := h2
    exact ⟨rfl, h⟩

/-! ## Thunks, graded by their exact cost -/

/-- **Correct up to cost `n`**: if the thunk `c` applied to `△` finishes in
`m ≤ n` steps of `EvalC`, its result is an element of `S`. -/
def gdPB (S : PER) (n : Nat) (c : Tree) : Prop :=
  ∀ r m, EvalC c .leaf r m → m ≤ n → S.rel r r

/-- **Finishes within cost `n`**: `c △` returns an element of `S` in `m ≤ n`
steps. -/
def gdTB (S : PER) (n : Nat) (c : Tree) : Prop :=
  ∃ r m, EvalC c .leaf r m ∧ m ≤ n ∧ S.rel r r

theorem gdPB_zero (S : PER) (c : Tree) : gdPB S 0 c := by
  intro r m h hm
  have := h.pos
  omega

theorem gdPB_mono {S : PER} {n n' : Nat} {c : Tree} (h : n' ≤ n) (hc : gdPB S n c) :
    gdPB S n' c :=
  fun r m e hm => hc r m e (Nat.le_trans hm h)

theorem gdTB_mono {S : PER} {n n' : Nat} {c : Tree} (h : n ≤ n') (hc : gdTB S n c) :
    gdTB S n' c := by
  obtain ⟨r, m, e, hm, hr⟩ := hc
  exact ⟨r, m, e, Nat.le_trans hm h, hr⟩

/-- Nothing finishes in zero steps. -/
theorem gdTB_zero (S : PER) (c : Tree) : ¬ gdTB S 0 c := by
  intro h
  obtain ⟨r, m, e, hm, -⟩ := h
  have := e.pos
  omega

theorem gdTB_PB {S : PER} {n : Nat} {c : Tree} (h : gdTB S n c) : gdPB S n c := by
  obtain ⟨r, m, e, -, hr⟩ := h
  intro r' m' e' _
  obtain ⟨rfl, -⟩ := e.det e'
  exact hr

/-- The thunk `K y` returns `y` in exactly one step. -/
theorem gdEvalC_K {y z r : Tree} {n : Nat} (h : EvalC (.fork .leaf y) z r n) : r = y ∧ n = 1 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem gdPB_K {S : PER} {n : Nat} {y : Tree} (hy : S.rel y y) : gdPB S n (.fork .leaf y) := by
  intro r m h _
  obtain ⟨rfl, -⟩ := gdEvalC_K h
  exact hy

/-- The partial box at cost `n` as a PER: the thunks correct up to cost `n`,
all equal. -/
def gdPBox (n : Nat) (S : PER) : PER where
  rel c c' := gdPB S n c ∧ gdPB S n c'
  symm := fun h => ⟨h.2, h.1⟩
  trans := fun h1 h2 => ⟨h1.1, h2.2⟩

/-- The total box at cost `n` as a PER: thunks finishing within `n` steps,
equal when their results are. -/
def gdTBox (n : Nat) (S : PER) : PER where
  rel c c' := ∃ r r' m m', EvalC c .leaf r m ∧ m ≤ n ∧ EvalC c' .leaf r' m' ∧ m' ≤ n ∧ S.rel r r'
  symm := by
    intro c c' h
    obtain ⟨r, r', m, m', e, hm, e', hm', hr⟩ := h
    exact ⟨r', r, m', m, e', hm', e, hm, S.symm hr⟩
  trans := by
    intro c c' c'' h1 h2
    obtain ⟨r, r', m, m', e, hm, e', hm', hr⟩ := h1
    obtain ⟨s, s', k, k', f, hk, f', hk', hs⟩ := h2
    obtain ⟨rfl, rfl⟩ := e'.det f
    exact ⟨r, s', m, k', e, hm, f', hk', S.trans hr hs⟩

theorem gdTBox_PBox {S : PER} {n : Nat} {c c' : Tree} (h : (gdTBox n S).rel c c') :
    (gdPBox n S).rel c c' := by
  obtain ⟨r, r', m, m', e, hm, e', hm', hr⟩ := h
  exact ⟨gdTB_PB ⟨r, m, e, hm, grRel_left hr⟩, gdTB_PB ⟨r', m', e', hm', grRel_right hr⟩⟩

/-! ## Steps, and Löb's rule -/

/-- **A guarded step up to `n`**: for every `j < n`, `s` turns every thunk
correct up to cost `j` into one correct up to cost `j + 1`. -/
def gdStep (S : PER) (n : Nat) (s : Tree) : Prop :=
  ∀ j, j < n → ∀ c, gdPB S j c → ∃ sc, Eval s c sc ∧ gdPB S (j + 1) sc

/-- **A total step up to `n`**: for every `j < n`, `s` turns every thunk
finishing within `j` steps into one finishing within `j + 1`. -/
def gdStepT (S : PER) (n : Nat) (s : Tree) : Prop :=
  ∀ j, j < n → ∀ c, gdTB S j c → ∃ sc, Eval s c sc ∧ gdTB S (j + 1) sc

/-- Guarded steps as a PER, all equal. -/
def gdStepP (n : Nat) (S : PER) : PER where
  rel s s' := gdStep S n s ∧ gdStep S n s'
  symm := fun h => ⟨h.2, h.1⟩
  trans := fun h1 h2 => ⟨h1.1, h2.2⟩

/-- Total steps as a PER, all equal. -/
def gdStepTP (n : Nat) (S : PER) : PER where
  rel s s' := gdStepT S n s ∧ gdStepT S n s'
  symm := fun h => ⟨h.2, h.1⟩
  trans := fun h1 h2 => ⟨h1.1, h2.2⟩

/-- **Löb's rule, graded, for the partial box**: the fixed point of a guarded
step is correct up to every cost `j ≤ n`. At `0` there is nothing to show; a
run of `fixOf s` within `j + 1` steps runs `s (fixOf s)` within `j` steps
(`fixT_unfold`), and `s` sends `fixOf s`, correct up to `j`, to a thunk
correct up to `j + 1`. -/
theorem gdLob_le {S : PER} {n : Nat} {s : Tree} (hs : gdStep S n s) :
    ∀ j, j ≤ n → gdPB S j (fixOf s) := by
  intro j
  induction j with
  | zero => intro _; exact gdPB_zero S _
  | succ j ih =>
    intro hj
    obtain ⟨sc, hsc, hP⟩ := hs j (by omega) _ (ih (by omega))
    intro r m h hm
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det hsc
    exact hP r m' h' (by omega)

/-- **Löb's rule at grade `n`.** -/
theorem gdLob {S : PER} {n : Nat} {s : Tree} (hs : gdStep S n s) : gdPB S n (fixOf s) :=
  gdLob_le hs n (Nat.le_refl n)

/-- The identity is a total step at every grade. -/
theorem gdStepT_id {S : PER} {n : Nat} : gdStepT S n idT :=
  fun j _ c hc => ⟨c, idT_eval c, gdTB_mono (Nat.le_succ j) hc⟩

/-! ## The programs, and their runs with costs -/

theorem gdEvC_app {V : Type} {ρ : V → Tree} {e1 e2 : Expr V} {r : Tree} {n : Nat}
    (h : EvC ρ (.app e1 e2) r n) :
    ∃ a b n1 n2 n3, EvC ρ e1 a n1 ∧ EvC ρ e2 b n2 ∧ EvalC a b r n3 ∧ n = n1 + n2 + n3 := by
  cases h with
  | app h1 h2 h3 => exact ⟨_, _, _, _, _, h1, h2, h3, rfl⟩

theorem gdEvC_const {V : Type} {ρ : V → Tree} {t r : Tree} {n : Nat}
    (h : EvC ρ (.const t) r n) : r = t ∧ n = 0 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem gdEvC_var {V : Type} {ρ : V → Tree} {x : V} {r : Tree} {n : Nat}
    (h : EvC ρ (.var x) r n) : r = ρ x ∧ n = 0 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem gdEvalC_leaf {z r : Tree} {n : Nat} (h : EvalC .leaf z r n) : r = .stem z ∧ n = 1 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem gdEvalC_stem {u z r : Tree} {n : Nat} (h : EvalC (.stem u) z r n) :
    r = .fork u z ∧ n = 1 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- The body of the thunk of `map f b` at `x`: `f (x, (b x) △)`; the variable
`some none` is `x`, `none` the thunk's argument. -/
def gdMapBody (f b : Tree) : Expr (Option (Option Empty)) :=
  .app (.const f) (.app (.app (.const .leaf) (.var (some none)))
    (.app (.app (.const b) (.var (some none))) (.var none)))

/-- `map f b`: at `x`, the thunk `gdMapAt f b x`. -/
def gdMapP (f b : Tree) : Tree := lam ρ0 (Expr.abs (gdMapBody f b))
/-- The thunk of `map f b` at `x`. -/
def gdMapAt (f b x : Tree) : Tree := lam (Expr.ext ρ0 x) (gdMapBody f b)

theorem gdMapP_eval (f b x : Tree) : Eval (gdMapP f b) x (gdMapAt f b x) :=
  lam_spec (lam_ev (Expr.ext ρ0 x) _)

/-- **A run of the thunk of `map f b` contains a strictly cheaper run of the
thunk of `b`.** -/
theorem gdMapAt_run {f b x r : Tree} {m : Nat} (h : EvalC (gdMapAt f b x) .leaf r m) :
    ∃ c r1 m1, Eval b x c ∧ EvalC c .leaf r1 m1 ∧ m1 < m ∧ Eval f (.fork x r1) r := by
  obtain ⟨m0, hev, hm0⟩ := lam_cost_conv h
  obtain ⟨a1, b1, n1, n2, n3, h1, h2, h3, rfl⟩ := gdEvC_app hev
  obtain ⟨rfl, rfl⟩ := gdEvC_const h1
  obtain ⟨a4, b4, k1, k2, k3, h4, h5, h6, rfl⟩ := gdEvC_app h2
  obtain ⟨a7, b7, j1, j2, j3, h7, h8, h9, rfl⟩ := gdEvC_app h4
  obtain ⟨rfl, rfl⟩ := gdEvC_const h7
  obtain ⟨rfl, rfl⟩ := gdEvC_var h8
  obtain ⟨rfl, rfl⟩ := gdEvalC_leaf h9
  obtain ⟨a10, b10, i1, i2, i3, h10, h11, h12, rfl⟩ := gdEvC_app h5
  obtain ⟨rfl, rfl⟩ := gdEvC_var h11
  obtain ⟨a13, b13, l1, l2, l3, h13, h14, h15, rfl⟩ := gdEvC_app h10
  obtain ⟨rfl, rfl⟩ := gdEvC_const h13
  obtain ⟨rfl, rfl⟩ := gdEvC_var h14
  obtain ⟨rfl, rfl⟩ := gdEvalC_stem h6
  exact ⟨_, _, _, h15.eval, h12, by omega, h3.eval⟩

/-- The body of the thunk of the step `lmap f` at `x` on `c`: `f (x, c △)`. -/
def gdLmapBody (f : Tree) : Expr (Option (Option (Option Empty))) :=
  .app (.const f) (.app (.app (.const .leaf) (.var (some (some none))))
    (.app (.var (some none)) (.var none)))

/-- `lmap f`: at `x`, the step `gdLmapAt f x`. -/
def gdLmapP (f : Tree) : Tree := lam ρ0 (Expr.abs (Expr.abs (gdLmapBody f)))
/-- The step of `lmap f` at `x`. -/
def gdLmapAt (f x : Tree) : Tree := lam (Expr.ext ρ0 x) (Expr.abs (gdLmapBody f))
/-- The thunk the step of `lmap f` at `x` makes from `c`. -/
def gdLmapThunk (f x c : Tree) : Tree := lam (Expr.ext (Expr.ext ρ0 x) c) (gdLmapBody f)

theorem gdLmapP_eval (f x : Tree) : Eval (gdLmapP f) x (gdLmapAt f x) :=
  lam_spec (lam_ev (Expr.ext ρ0 x) _)

theorem gdLmapAt_eval (f x c : Tree) : Eval (gdLmapAt f x) c (gdLmapThunk f x c) :=
  lam_spec (lam_ev _ _)

/-- **A run of the thunk made by `lmap f` contains a strictly cheaper run of
the thunk it was given.** -/
theorem gdLmapThunk_run {f x c r : Tree} {m : Nat} (h : EvalC (gdLmapThunk f x c) .leaf r m) :
    ∃ r1 m1, EvalC c .leaf r1 m1 ∧ m1 < m ∧ Eval f (.fork x r1) r := by
  obtain ⟨m0, hev, hm0⟩ := lam_cost_conv h
  obtain ⟨a1, b1, n1, n2, n3, h1, h2, h3, rfl⟩ := gdEvC_app hev
  obtain ⟨rfl, rfl⟩ := gdEvC_const h1
  obtain ⟨a4, b4, k1, k2, k3, h4, h5, h6, rfl⟩ := gdEvC_app h2
  obtain ⟨a7, b7, j1, j2, j3, h7, h8, h9, rfl⟩ := gdEvC_app h4
  obtain ⟨rfl, rfl⟩ := gdEvC_const h7
  obtain ⟨rfl, rfl⟩ := gdEvC_var h8
  obtain ⟨rfl, rfl⟩ := gdEvalC_leaf h9
  obtain ⟨a10, b10, i1, i2, i3, h10, h11, h12, rfl⟩ := gdEvC_app h5
  obtain ⟨rfl, rfl⟩ := gdEvC_var h10
  obtain ⟨rfl, rfl⟩ := gdEvC_var h11
  obtain ⟨rfl, rfl⟩ := gdEvalC_stem h6
  exact ⟨_, _, h12, by omega, h3.eval⟩

/-- The body of the constant step `lk d` at `x`: `d x`. -/
def gdLkBody (d : Tree) : Expr (Option (Option Empty)) := .app (.const d) (.var (some none))
/-- `lk d`: at `x`, the step ignoring its argument. -/
def gdLkP (d : Tree) : Tree := lam ρ0 (Expr.abs (gdLkBody d))
/-- The step of `lk d` at `x`. -/
def gdLkAt (d x : Tree) : Tree := lam (Expr.ext ρ0 x) (gdLkBody d)

theorem gdLkP_eval (d x : Tree) : Eval (gdLkP d) x (gdLkAt d x) := lam_spec (lam_ev _ _)

theorem gdLkAt_eval {d x y : Tree} (h : Eval d x y) (c : Tree) : Eval (gdLkAt d x) c y :=
  lam_spec (Ev.app (.const _) (.var _) h)

/-- `run b`: at `x`, run the thunk `b x` on `△`. -/
def gdRunP (b : Tree) : Tree := lam ρ0 (.app (.app (.const b) (.var none)) (.const .leaf))

theorem gdRunP_eval {b x c r : Tree} (h1 : Eval b x c) (h2 : Eval c .leaf r) :
    Eval (gdRunP b) x r :=
  lam_spec (Ev.app (Ev.app (.const _) (.var _) h1) (.const _) h2)

/-! ## Relations indexed by environments -/

/-- At related environments of `R`, the type `a` denotes one PER `S`, and the
two programs compute elements related by `Φ S`. For `Φ = id` this is the
equality of terms `gpTmRel`. -/
def gdRel (Φ : PER → PER) (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gpAt gpL a x S ∧ gpAt gpL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ (Φ S).rel y y'

theorem gdRel_symm {Φ : PER → PER} {R : PER} {a t t' : Tree} (h : gdRel Φ R a t t') :
    gdRel Φ R a t' t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x' x (R.symm hx)
  exact ⟨S, y', y, h2, h1, e2, e1, (Φ S).symm hy⟩

theorem gdRel_trans {Φ : PER → PER} {R : PER} {a t t' t'' : Tree} (h1 : gdRel Φ R a t t')
    (h2 : gdRel Φ R a t' t'') : gdRel Φ R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h1 x x' hx
  obtain ⟨S', z, z', b1, b2, f1, f2, hz⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gpAt_det a2 b1
  obtain rfl := e2.det f1
  exact ⟨_, _, _, a1, a2, e1, f2, (Φ S).trans hy hz⟩

theorem gdRel_congr {Φ : PER → PER} {R : PER} {a a' t t' : Tree} (ha : gpTyRel R a a') :
    gdRel Φ R a t t' ↔ gdRel Φ R a' t t' := by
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

theorem gdRel_resp {Φ : PER → PER} {g g' a a' t t' : Tree} (hg : gpConRel g g')
    (ha : gpTyRel (gpCtxEl g) a a') :
    gdRel Φ (gpCtxEl g) a t t' ↔ gdRel Φ (gpCtxEl g') a' t t' := by
  rw [← gpCtxEl_congr hg]
  exact gdRel_congr ha

theorem gdRel_mono {Φ Ψ : PER → PER} {R : PER} {a t t' : Tree}
    (hΦ : ∀ S c c', (Φ S).rel c c' → (Ψ S).rel c c') (h : gdRel Φ R a t t') :
    gdRel Ψ R a t t' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
  exact ⟨S, y, y', a1, a2, e1, e2, hΦ S y y' hy⟩

/-- The PER of a box sort over `R` and the type `a`. -/
def gdLiftPER (Φ : PER → PER) (R : PER) (a : Tree) : PER where
  rel := gdRel Φ R a
  symm := gdRel_symm
  trans := gdRel_trans

/-! ## The operations respect the relations -/

/-- `next`. -/
theorem gdNext_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gpTmRel R a t t') :
    gdRel (gdPBox n) R a (compT (.stem .leaf) t) (compT (.stem .leaf) t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, compT_eval e1 (Eval.stem _ _), compT_eval e2 (Eval.stem _ _),
    gdPB_K (grRel_left hy), gdPB_K (grRel_right hy)⟩

/-- The thunk of `map f c` at `x` is correct up to the cost `c` is. -/
theorem gdMap_PB {R : PER} {a b f c x : Tree} {n : Nat} {Sb : PER} (hx : R.rel x x)
    (hbx : gpAt gpL b x Sb) (hf : gpTmRel (gpExt R a) (compT b fstT) f f)
    (hc : gdRel (gdPBox n) R a c c) : gdPB Sb n (gdMapAt f c x) := by
  intro r m h hm
  obtain ⟨c0, r1, m1, hc0, hrun, hm1, hfr⟩ := gdMapAt_run h
  obtain ⟨Sa, cx, cx', a1, -, e1, -, hP, -⟩ := hc x x hx
  obtain rfl := e1.det hc0
  have hr1 : Sa.rel r1 r1 := hP r1 m1 hrun (by omega)
  obtain ⟨S', y, y', k1, -, ef, -, hy⟩ := hf (.fork x r1) (.fork x r1) (gpExt_mk hx a1 a1 hr1)
  obtain rfl := gpAt_det hbx (gpAt_comp_inv k1 (fstT_eval x r1))
  obtain rfl := hfr.det ef
  exact grRel_left hy

/-- `map`. -/
theorem gdMap_rel {R : PER} {a b f f' c c' : Tree} {n : Nat} (hb : gpTyRel R b b)
    (hf : gpTmRel (gpExt R a) (compT b fstT) f f') (hc : gdRel (gdPBox n) R a c c') :
    gdRel (gdPBox n) R b (gdMapP f c) (gdMapP f' c') := by
  have hff : gpTmRel (gpExt R a) (compT b fstT) f f := gpTmRel_trans hf (gpTmRel_symm hf)
  have hff' : gpTmRel (gpExt R a) (compT b fstT) f' f' := gpTmRel_trans (gpTmRel_symm hf) hf
  have hcc : gdRel (gdPBox n) R a c c := gdRel_trans hc (gdRel_symm hc)
  have hcc' : gdRel (gdPBox n) R a c' c' := gdRel_trans (gdRel_symm hc) hc
  intro x x' hx
  obtain ⟨Sb, h1, h2⟩ := hb x x' hx
  exact ⟨Sb, _, _, h1, h2, gdMapP_eval f c x, gdMapP_eval f' c' x',
    gdMap_PB (grRel_left hx) h1 hff hcc, gdMap_PB (grRel_right hx) h2 hff' hcc'⟩

/-- The step of `lmap f` at `x` is guarded at every grade: the thunk it makes
runs the thunk it was given at a strictly smaller cost. -/
theorem gdLmap_step {R : PER} {a f x : Tree} {S : PER} {n : Nat} (hx : R.rel x x)
    (hax : gpAt gpL a x S) (hf : gpTmRel (gpExt R a) (compT a fstT) f f) :
    gdStep S n (gdLmapAt f x) := by
  intro j _ c hc
  refine ⟨gdLmapThunk f x c, gdLmapAt_eval f x c, ?_⟩
  intro r m h hm
  obtain ⟨r1, m1, hrun, hm1, hfr⟩ := gdLmapThunk_run h
  have hr1 : S.rel r1 r1 := hc r1 m1 hrun (by omega)
  obtain ⟨S', y, y', k1, -, ef, -, hy⟩ := hf (.fork x r1) (.fork x r1) (gpExt_mk hx hax hax hr1)
  obtain rfl := gpAt_det hax (gpAt_comp_inv k1 (fstT_eval x r1))
  obtain rfl := hfr.det ef
  exact grRel_left hy

/-- `lmap`. -/
theorem gdLmap_rel {R : PER} {a f f' : Tree} {n : Nat} (ha : gpTyRel R a a)
    (hf : gpTmRel (gpExt R a) (compT a fstT) f f') :
    gdRel (gdStepP n) R a (gdLmapP f) (gdLmapP f') := by
  have hff : gpTmRel (gpExt R a) (compT a fstT) f f := gpTmRel_trans hf (gpTmRel_symm hf)
  have hff' : gpTmRel (gpExt R a) (compT a fstT) f' f' := gpTmRel_trans (gpTmRel_symm hf) hf
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := ha x x' hx
  exact ⟨S, _, _, h1, h2, gdLmapP_eval f x, gdLmapP_eval f' x',
    gdLmap_step (grRel_left hx) h1 hff, gdLmap_step (grRel_right hx) h2 hff'⟩

theorem gdLk_step {S : PER} {n : Nat} {d x y : Tree} (hd : Eval d x y) (hy : gdPB S n y) :
    gdStep S n (gdLkAt d x) := by
  intro j hj c _
  exact ⟨y, gdLkAt_eval hd c, gdPB_mono (by omega) hy⟩

/-- `lk`. -/
theorem gdLk_rel {R : PER} {a d d' : Tree} {n : Nat} (hd : gdRel (gdPBox n) R a d d') :
    gdRel (gdStepP n) R a (gdLkP d) (gdLkP d') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy, hy'⟩ := hd x x' hx
  exact ⟨S, _, _, h1, h2, gdLkP_eval d x, gdLkP_eval d' x', gdLk_step e1 hy, gdLk_step e2 hy'⟩

/-- **`löb`**: the fixed point of the step at each environment. -/
theorem gdLob_rel {R : PER} {a s s' : Tree} {n : Nat} (hs : gdRel (gdStepP n) R a s s') :
    gdRel (gdPBox n) R a (compT fixT s) (compT fixT s') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy, hy'⟩ := hs x x' hx
  exact ⟨S, _, _, h1, h2, compT_eval e1 (fixT_eval _), compT_eval e2 (fixT_eval _), gdLob hy,
    gdLob hy'⟩

/-- `tnext`: the thunk `K (t x)` finishes in one step. -/
theorem gdTNext_rel {R : PER} {a t t' : Tree} {n : Nat} (ht : gpTmRel R a t t') :
    gdRel (gdTBox (n + 1)) R a (compT (.stem .leaf) t) (compT (.stem .leaf) t') := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, _, _, h1, h2, compT_eval e1 (Eval.stem _ _), compT_eval e2 (Eval.stem _ _),
    y, y', 1, 1, EvalC.k _ _, by omega, EvalC.k _ _, by omega, hy⟩

/-- `run`. -/
theorem gdRun_rel {R : PER} {a b b' : Tree} {n : Nat} (hb : gdRel (gdTBox n) R a b b') :
    gpTmRel R a (gdRunP b) (gdRunP b') := by
  intro x x' hx
  obtain ⟨S, c, c', h1, h2, e1, e2, r, r', m, m', f1, -, f2, -, hr⟩ := hb x x' hx
  exact ⟨S, r, r', h1, h2, gdRunP_eval e1 f1.eval, gdRunP_eval e2 f2.eval, hr⟩

/-- `run (tnext t) = t`. -/
theorem gdRunNext_rel {R : PER} {a t : Tree} (ht : gpTmRel R a t t) :
    gpTmRel R a (gdRunP (compT (.stem .leaf) t)) t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := ht x x' hx
  exact ⟨S, y, y', h1, h2, gdRunP_eval (compT_eval e1 (Eval.stem _ _)) (Eval.k _ _), e2, hy⟩

/-- `tid`. -/
theorem gdLidT_rel {R : PER} {a : Tree} {n : Nat} (ha : gpTyRel R a a) :
    gdRel (gdStepTP n) R a (.fork .leaf idT) (.fork .leaf idT) := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := ha x x' hx
  exact ⟨S, _, _, h1, h2, Eval.k _ _, Eval.k _ _, gdStepT_id, gdStepT_id⟩

/-! ## The model -/

/-- The new sorts, at positions `73 + i`: grades (`i = 0`), `□` (3), `Step`
(7), `■` (11), `TStep` (16), each over the context `Γ`, the type `A` and the
grade given as arguments. -/
def gdSortX : Nat → List Tree → PER
  | 0, _ => gdGrPER
  | 3, as => gdLiftPER (gdPBox (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf)
  | 7, as => gdLiftPER (gdStepP (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf)
  | 11, as => gdLiftPER (gdTBox (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf)
  | 16, as => gdLiftPER (gdStepTP (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf)
  | _, _ => grEmpty

/-- The sorts: those of `gpModel` below 73. -/
def gdSort (S : Nat) (as : List Tree) : PER := if S < 73 then gpSort S as else gdSortX (S - 73) as

/-- The new operations, at positions `73 + i`. -/
def gdOpX : Nat → List Tree → Tree
  | 1, _ => .leaf
  | 2, as => .stem (as.getD 0 .leaf)
  | 4, as => compT (.stem .leaf) (as.getD 3 .leaf)
  | 5, as => as.getD 3 .leaf
  | 6, as => gdMapP (as.getD 4 .leaf) (as.getD 5 .leaf)
  | 8, as => gdLmapP (as.getD 3 .leaf)
  | 9, as => gdLkP (as.getD 3 .leaf)
  | 10, as => compT fixT (as.getD 3 .leaf)
  | 12, as => compT (.stem .leaf) (as.getD 3 .leaf)
  | 13, as => gdRunP (as.getD 3 .leaf)
  | 15, as => as.getD 3 .leaf
  | 17, _ => .fork .leaf idT
  | _, _ => .leaf

/-- The operations: those of `gpModel` below 73. -/
def gdOp (f : Nat) (as : List Tree) : Tree := if f < 73 then gpOp f as else gdOpX (f - 73) as

/-- **The program model of the type theory with graded boxes.** -/
def gdModel : Model Tree := ⟨fun S as => (gdSort S as).rel, gdOp⟩

theorem gdModel_rel0 (as : List Tree) (g g' : Tree) : gdModel.rel 0 as g g' ↔ gpConRel g g' :=
  Iff.rfl
theorem gdModel_rel2 (as : List Tree) (a a' : Tree) :
    gdModel.rel 2 as a a' ↔ gpTyRel (gpCtxEl (as.getD 0 .leaf)) a a' := Iff.rfl
theorem gdModel_rel3 (as : List Tree) (t t' : Tree) :
    gdModel.rel 3 as t t' ↔ gpTmRel (gpCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t' := Iff.rfl
theorem gdModel_rel73 (as : List Tree) (x y : Tree) :
    gdModel.rel 73 as x y ↔ (x = y ∧ ∃ n, x = gdNat n) := Iff.rfl
theorem gdModel_rel76 (as : List Tree) (b b' : Tree) :
    gdModel.rel 76 as b b' ↔ gdRel (gdPBox (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf) b b' := Iff.rfl
theorem gdModel_rel80 (as : List Tree) (b b' : Tree) :
    gdModel.rel 80 as b b' ↔ gdRel (gdStepP (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf) b b' := Iff.rfl
theorem gdModel_rel84 (as : List Tree) (b b' : Tree) :
    gdModel.rel 84 as b b' ↔ gdRel (gdTBox (gdGrade (as.getD 2 .leaf))) (gpCtxEl (as.getD 0 .leaf))
      (as.getD 1 .leaf) b b' := Iff.rfl
theorem gdModel_rel89 (as : List Tree) (b b' : Tree) :
    gdModel.rel 89 as b b' ↔ gdRel (gdStepTP (gdGrade (as.getD 2 .leaf)))
      (gpCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) b b' := Iff.rfl

theorem gdModel_op9 (as : List Tree) :
    gdModel.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
theorem gdModel_op14 (as : List Tree) :
    gdModel.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
theorem gdModel_op15 (as : List Tree) : gdModel.op 15 as = fstT := rfl
theorem gdModel_op16 (as : List Tree) : gdModel.op 16 as = sndT := rfl
theorem gdModel_op21 (as : List Tree) : gdModel.op 21 as = .leaf := rfl
theorem gdModel_op48 (as : List Tree) : gdModel.op 48 as = .fork .leaf .leaf := rfl
theorem gdModel_op50 (as : List Tree) : gdModel.op 50 as = .fork .leaf tt := rfl
theorem gdModel_op51 (as : List Tree) : gdModel.op 51 as = .fork .leaf ff := rfl
theorem gdModel_op74 (as : List Tree) : gdModel.op 74 as = .leaf := rfl
theorem gdModel_op75 (as : List Tree) : gdModel.op 75 as = .stem (as.getD 0 .leaf) := rfl
theorem gdModel_op77 (as : List Tree) :
    gdModel.op 77 as = compT (.stem .leaf) (as.getD 3 .leaf) := rfl
theorem gdModel_op78 (as : List Tree) : gdModel.op 78 as = as.getD 3 .leaf := rfl
theorem gdModel_op79 (as : List Tree) :
    gdModel.op 79 as = gdMapP (as.getD 4 .leaf) (as.getD 5 .leaf) := rfl
theorem gdModel_op81 (as : List Tree) : gdModel.op 81 as = gdLmapP (as.getD 3 .leaf) := rfl
theorem gdModel_op82 (as : List Tree) : gdModel.op 82 as = gdLkP (as.getD 3 .leaf) := rfl
theorem gdModel_op83 (as : List Tree) : gdModel.op 83 as = compT fixT (as.getD 3 .leaf) := rfl
theorem gdModel_op85 (as : List Tree) :
    gdModel.op 85 as = compT (.stem .leaf) (as.getD 3 .leaf) := rfl
theorem gdModel_op86 (as : List Tree) : gdModel.op 86 as = gdRunP (as.getD 3 .leaf) := rfl
theorem gdModel_op88 (as : List Tree) : gdModel.op 88 as = as.getD 3 .leaf := rfl
theorem gdModel_op90 (as : List Tree) : gdModel.op 90 as = .fork .leaf idT := rfl

/-- Unfold the syntax of `gdPres` and the model. -/
macro "gd_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ,
  gdModel_rel0, gdModel_rel2, gdModel_rel3, gdModel_rel73, gdModel_rel76, gdModel_rel80,
  gdModel_rel84, gdModel_rel89, gdModel_op9, gdModel_op14, gdModel_op15, gdModel_op16,
  gdModel_op21, gdModel_op48, gdModel_op50, gdModel_op51, gdModel_op74, gdModel_op75,
  gdModel_op77, gdModel_op78, gdModel_op79, gdModel_op81, gdModel_op82, gdModel_op83,
  gdModel_op85, gdModel_op86, gdModel_op88, gdModel_op90, gdGrade_stem, gdGrade_leaf,
  gpCtxEl_fork, gpCtxEl_leaf, Examples.CwF.Con, Examples.CwF.Ty, Examples.CwF.TmS,
  Examples.CwF.tySub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS, Examples.TT.emp,
  Examples.TT.bool0, Examples.TT.boolTy, Examples.TT.trueTm, Examples.TT.falseTm, gdGrS, gdZ,
  gdSuc, gdBxS, gdLtS, gdTBxS, gdLtTS, gdNextTm, gdDownTm, gdMapTm, gdLmapTm, gdLkTm, gdLobTm,
  gdTNextTm, gdTRunTm, gdForgetTm, gdLidTTm, gdCtx3, gdAp, gdBp] at *)

/-- Unfold the environments of an operation or sort declaration. -/
macro "gd_env" h:ident : tactic => `(tactic| simp only [Model.envRel, gdCtx3, List.cons_append,
  List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom. -/
macro "gd_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, gdCtx3, List.cons_append,
  List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag] at $h:ident)

set_option maxHeartbeats 1000000 in
/-- **The eighteen new declarations hold in the model.** -/
theorem gdExtra_holds : ∀ (i : Nat) (D : Decl), gdExtra[i]? = some D →
    gdModel.DeclHolds (73 + i) D := by
  intro i D hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    <;> simp [gdExtra] at hi <;> subst hi
  · -- 73 `Gr`
    intro ρ ρ' _ x y
    exact Iff.rfl
  · -- 74 `0`
    intro ρ ρ' _
    exact (gdModel_rel73 _ _ _).2 ⟨rfl, 0, rfl⟩
  · -- 75 `succ`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨k, _, k', _, rfl, rfl, hk, rfl, rfl⟩ := hρ
    gd_simp
    obtain ⟨rfl, n, rfl⟩ := hk
    exact ⟨rfl, n + 1, rfl⟩
  · -- 76 `□ₙ A`
    intro ρ ρ' hρ x y
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gd_simp
    obtain ⟨rfl, -⟩ := hk
    exact gdRel_resp hg ha
  · -- 77 `next`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gd_simp
    exact gdNext_rel ht
  · -- 78 `down`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gd_simp
    refine gdRel_mono ?_ hb
    intro S c c' h
    exact ⟨gdPB_mono (Nat.le_succ _) h.1, gdPB_mono (Nat.le_succ _) h.2⟩
  · -- 79 `map`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, b, _, b', _, rfl, rfl, hb,
      k, _, k', _, rfl, rfl, -, f, _, f', _, rfl, rfl, hf, c, _, c', _, rfl, rfl, hc,
      rfl, rfl⟩ := hρ
    gd_simp
    exact gdMap_rel (gpTyU_left hb) hf hc
  · -- 80 `Step Γ A n`
    intro ρ ρ' hρ x y
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gd_simp
    obtain ⟨rfl, -⟩ := hk
    exact gdRel_resp hg ha
  · -- 81 `lmap`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, -,
      f, _, f', _, rfl, rfl, hf, rfl, rfl⟩ := hρ
    gd_simp
    exact gdLmap_rel (gpTyU_left ha) hf
  · -- 82 `lk`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
    gd_simp
    exact gdLk_rel hd
  · -- 83 `löb`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
    gd_simp
    exact gdLob_rel hs
  · -- 84 `■ₙ A`
    intro ρ ρ' hρ x y
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gd_simp
    obtain ⟨rfl, -⟩ := hk
    exact gdRel_resp hg ha
  · -- 85 `tnext`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gd_simp
    exact gdTNext_rel ht
  · -- 86 `run`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gd_simp
    exact gdRun_rel hb
  · -- 87 `run (tnext t) = t`
    intro ρ hρ
    gd_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, -, k, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
    gd_simp
    exact gdRunNext_rel ht
  · -- 88 `forget`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, k, _, k', _, rfl, rfl, -,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gd_simp
    refine gdRel_mono ?_ hb
    intro S c c' h
    exact gdTBox_PBox h
  · -- 89 `TStep Γ A n`
    intro ρ ρ' hρ x y
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gd_simp
    obtain ⟨rfl, -⟩ := hk
    exact gdRel_resp hg ha
  · -- 90 `tid`
    intro ρ ρ' hρ
    gd_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, -,
      rfl, rfl⟩ := hρ
    gd_simp
    exact gdLidT_rel (gpTyU_left ha)

/-- Below 73 the model is `gpModel`. -/
theorem gdAgree (j : Nat) (hj : j < 73) :
    gdModel.rel (id j) = gpModel.rel j ∧ gdModel.op (id j) = gpModel.op j := by
  constructor
  · funext as
    show (gdSort j as).rel = (gpSort j as).rel
    simp [gdSort, hj]
  · funext as
    show gdOp j as = gpOp j as
    simp [gdOp, hj]

/-- **The program model of `gdPres`**: all 91 declarations hold, the 73 of
`TT.pres` as in `gpModel` (`gpModel_isModel`, moved along the symbols each
declaration uses), the eighteen new ones by `gdExtra_holds`. -/
theorem gdModel_isModel : gdModel.IsModel gdPres where
  symm := fun S as _ _ h => (gdSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gdSort S as).trans h1 h2
  decl := by
    intro k D hk
    by_cases hk73 : k < 73
    · have hk' : Examples.TT.pres[k]? = some D := by
        rw [gdPres, List.getElem?_append_left (by rw [Examples.TT.pres_length]; exact hk73)] at hk
        exact hk
      have hsym : ggSymDecl 73 D = true :=
        ggSymDecl_mono (Nat.le_of_lt hk73) D (ggSym_of_WF Examples.TT.pres_wf k D hk')
      have h := (ggRen_declHolds gpModel gdModel id 73 gdAgree k hk73 D hsym).2
        (gpModel_isModel.decl k D hk')
      rw [ggRen_id_decl (rn := id) (fun _ _ => rfl) D hsym] at h
      exact h
    · obtain ⟨i, rfl⟩ : ∃ i, k = 73 + i := ⟨k - 73, by omega⟩
      have hi : gdExtra[i]? = some D := by
        rw [gdPres, List.getElem?_append_right (by rw [Examples.TT.pres_length]; omega),
          Examples.TT.pres_length, Nat.add_sub_cancel_left] at hk
        exact hk
      exact gdExtra_holds i D hi

/-- **Soundness**: every judgement derivable in `gdPres` holds in the model. -/
theorem gdModel_sound {J : Judgement} (h : Derivable gdPres J) : gdModel.Holds J :=
  Model.sound_of_WF gdPres_wf gdModel_isModel h

/-- **The type theory with graded boxes is consistent**: `◇ ⊢ true = false : Bool`
is not derivable. -/
theorem gdConsistent : ¬ Derivable gdPres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  have H := gdModel_sound h [] trivial
  gd_simp
  obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e1.det (Eval.k _ _)
  obtain rfl := e2.det (Eval.k _ _)
  obtain rfl := gpAt_det k1 (gpK_at .bool)
  rcases hy with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **The grade is observed.** Over `◇`, the program `K (K j)` gives at the
one environment the thunk `K j`, which returns `j = △ △` (not a boolean) in
exactly one step: it is in `□₀ Bool` (nothing is observed in zero steps) and
not in `□₁ Bool`. So `down : □₁ A → □₀ A` loses information. -/
theorem gdBox_grade_matters :
    gdModel.rel 76 [.leaf, .fork .leaf .leaf, gdNat 0]
        (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) ∧
      ¬ gdModel.rel 76 [.leaf, .fork .leaf .leaf, gdNat 1]
        (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))
        (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) := by
  constructor
  · intro x x' hx
    exact ⟨boolPER, _, _, gpK_at .bool, gpK_at .bool, Eval.k _ _, Eval.k _ _, gdPB_zero _ _,
      gdPB_zero _ _⟩
  · intro H
    obtain ⟨S, y, y', k1, -, e1, -, hP, -⟩ := H .leaf .leaf ⟨rfl, rfl⟩
    obtain rfl := e1.det (Eval.k _ _)
    obtain rfl := gpAt_det k1 (gpK_at .bool)
    have := hP _ 1 (EvalC.k _ _) (Nat.le_refl 1)
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end Gat
end TreeCalculus
