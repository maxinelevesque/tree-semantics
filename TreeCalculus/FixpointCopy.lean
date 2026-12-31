/-
# Must every fixed point copy once per unfolding?

`Tree.GradedLobEssential` shows that one particular fixed point, `GradedLob.fixA f`, makes
exactly one counted copy per unfolding in `Tree.EvalU`, where an S step with a
uniform branch is free. This module asks whether that is a property of tree
calculus or of `GradedLob.fixA`. The answer has two halves.

**What a fixed point is here.** `PaidFix f X` says that `X` is an extensional
fixed point of the step `f` with a strict overhead in work: `f X` evaluates; whenever `X v`
finishes, `(f X) v` finishes with the same result at strictly smaller cost
(`EvalC` work); and whenever `(f X) v` finishes, `X v` finishes with the same
result at strictly greater cost. It is the restriction of `GradedLob.FixComb` to
one step (`FixComb.paidFix`). It does not say that `X` recurses:
`pad 1 (K △)` is a paid fixed point of `KK = K (K △)`, answering `△` in four
steps with no copy (`kPad_paidFix`, `kPad_copyfree`). The overhead only rules
out answering as cheaply as the unfolded call: the constant `K △` is an
extensional fixed point of the padded walk below (`kLeaf_extFix`), and no `K t`
is a paid fixed point of anything (`not_paidFix_K`). The growing work, and with
it the copies, come from the recursive structure of the step `stepP p`. A tree that does not finish on a leaf,
such as `Ω`, is not a paid fixed point of the padded walk either
(`not_paidFix_of_leaf`, `not_paidFix_diverge`), and `GradedLob.fixA f` is one of
every `f` for which `f (GradedLob.fixA f)` evaluates (`fixA_paidFix`).

**The step.** `stepP p` is the walk down the stems of its argument, with `p`
identities composed after each recursive call: `(stepP p) F` is the triage
closure `walkP p F` answering `△` on a leaf and on a fork, and `pad p F u` on
`stem u`. On `num k`, every paid fixed point `X` of `stepP p` finishes with `△`
(`paidFix_total`) at work at least `(3p + 2) k + 2` (`paidFix_cost`).

**First half: copied volume is forced, for every paid fixed point.** Every
`EvalU` run of every paid fixed point `X` of `stepP p` on `num k`, with volume
`V`, satisfies `3 p k + 1 ≤ 3 |X| + k + 3 V` (`paidFix_volume`). So for `p ≥ 1`
the copied volume grows by at least `p − 1/3` per unfolding, and a run with no
counted copy has `3 p k + 1 ≤ 3 |X| + k` (`paidFix_copyfree`): for `p ≥ 1` no
paid fixed point of `stepP p` runs on every `num k` without a counted copy
(`paidFix_copies_pos`). Nothing here uses self-reference: the bound is
`EvalU.cost_le_volume` applied to the work that the specification forces. The
same work bound with `EvalU.cost_le` forces a number of copies that depends on
`p` but not on `k` (`paidFix_count`); at `p = 4`, every run on
`num (3|X| + 10)` counts at least two (`paidFix_two_copies`).

**Second half: the count of copies is not forced to one per unfolding.**
`CopyPerUnfold f X` says that every `EvalU` run of `X v` counts at least one
copy more than some run of `(f X) v`. `GradedLob.fixA f` satisfies it for every `f`
(`fixA_copyPerUnfold`). The unrolled fixed point `X2 = GradedLob.fixA (f ∘ pad ∘ f)` at
`f = stepP 1` is a paid fixed point of `stepP 1` (`X2_paidFix`), has a run on
`num k` with `k / 2 + 1` counted copies (`X2_copies`), and fails
`CopyPerUnfold` at `num 1` (`X2_not_copyPerUnfold`): one duplication of its `ω`
serves two unfoldings. So "at least one essential copy per unfolding" is false
for paid fixed points in general; what every paid fixed point of `stepP p`
with `p ≥ 1` must pay is volume.

**The affine refusals, seen from the work bound.** No realizer of
`data j ⊸ B` in the volume discipline of `Tree.CopyIter` is a paid fixed point
of `stepP p` when `p ≥ j + 1` (`no_realV_paidFix`), and no realizer of
`data ⊸ B` with potential `n` in `Tree.CopyTyped` is one when `p ≥ 2^n`
(`no_real_paidFix`), for every type `B`. These refuse particular programs as
fixed points of particular steps, because of work; `GradedLob.no_real_unfoldPays`
refuses combinators at concrete types because of termination. Neither implies
the other.

* `PaidFix`, `FixComb.paidFix`, `not_paidFix_K`, `kLeaf_extFix`   paid fixed points of one
                                  step; constants are extensional fixed points but not paid ones
* `kPad_paidFix`, `kPad_copyfree` a paid fixed point that does not recurse and copies nothing
* `fixA_evalC`, `fixA_paidFix`    `GradedLob.fixA f` unfolds at an exact cost, and is a paid fixed point
* `pad`, `walkP`, `stepP`, `stepP_eval`   the padded walk
* `not_paidFix_of_leaf`, `not_paidFix_diverge`, `stepP_fixA_paidFix`   non-vacuity: trees
                                  that do not finish on a leaf, `Ω` among them, are excluded,
                                  `GradedLob.fixA (stepP p)` is included
* `paidFix_total`, `paidFix_cost` **every paid fixed point of `stepP p` finishes on `num k`
                                  with work at least `(3p + 2) k + 2`**
* `paidFix_volume`                **every run of it on `num k` copies volume `V` with
                                  `3 p k + 1 ≤ 3 |X| + k + 3 V`**
* `paidFix_copyfree`, `paidFix_copies_pos`   **without a counted copy, `3 p k + 1 ≤ 3 |X| + k`;
                                  for `p ≥ 1`, every run on `num (3 |X|)` counts a copy**
* `paidFix_count`, `paidFix_two_copies`   the count bound from `EvalU.cost_le`: a constant
                                  depending on `p`; at `p = 4`, two on `num (3|X|+10)`
* `CopyPerUnfold`, `fixA_copyPerUnfold`   one more copy than the unfolded call; `GradedLob.fixA` has it
* `X2`, `X2_paidFix`, `X2_copies`, `X2_not_copyPerUnfold`   **a paid fixed point of
                                  `stepP 1` with `k / 2 + 1` copies on `num k`, which does not
                                  pay one copy per unfolding**
* `no_realV_paidFix`, `no_real_paidFix`   affine programs are not paid fixed points of a step
                                  padded beyond their copy grade

Not proved here. The volume bound needs `p ≥ 1`: for the unpadded walk
`stepP 0`, whose specification forces only two steps per stem, the potential
`3 (|a| + |b|)` of `EvalU.cost_le_volume` gives nothing, and I do not know
whether some paid fixed point of `stepP 0` runs on every `num k` with no
counted copy. A lower bound on the *number* of copies that grows with the
number of unfoldings is not proved for any step: the potentials give only a
constant for fixed `p` (`paidFix_count`), which can exceed one; `X2` shows it cannot be one
per unfolding, the same construction unrolled `m` times should give one per
`m` (argued, not proved), and I conjecture, without proof, that repeated
doubling of a walker gives `O(log k)` copies on `num k`. Everything is about
strict evaluation (`EvalU`, `EvalC`), not disp's evaluator. `EvalU` is
nondeterministic: lower bounds are for every run, the upper bound of
`X2_copies` is for some run.
-/
import TreeCalculus.GradedLobEssential

namespace TreeCalculus
namespace Tree
namespace FixpointCopy
open Expr SymM GradedLob

/-! ## Paid fixed points of one step -/

/-- **`X` is a fixed point of `f` whose unfolding is paid for.** `f X`
evaluates; whenever `X v` finishes, `(f X) v` finishes with the same result at
strictly smaller work; and whenever `(f X) v` finishes, `X v` finishes with the
same result at strictly greater work. So `X v` and `(f X) v` finish on the same
arguments with the same results, and each call of `X` costs at least one step
more than the call it unfolds to. This is an extensional relation with an
overhead; it does not say that `X` recurses (`kPad_paidFix`). -/
def PaidFix (f X : Tree) : Prop :=
  (∃ fx, Eval f X fx) ∧
  (∀ v r n, EvalC X v r n → ∃ fx m, Eval f X fx ∧ EvalC fx v r m ∧ m < n) ∧
  (∀ fx, Eval f X fx → ∀ v r m, EvalC fx v r m → ∃ n, EvalC X v r n ∧ m < n)

/-- A fixed-point combinator in the sense of `GradedLob.FixComb` gives a paid
fixed point of every step `f` on which `f X` evaluates. -/
theorem FixComb.paidFix {Y f X fx : Tree} (hY : FixComb Y) (hX : Eval Y f X)
    (hfx : Eval f X fx) : PaidFix f X :=
  ⟨⟨fx, hfx⟩, hY.1.2 f X hX, hY.2 f X hX⟩

theorem evalC_pos {a b r : Tree} {n : Nat} (h : EvalC a b r n) : 1 ≤ n := by
  cases h <;> omega

/-- **No constant `K t` is a paid fixed point of anything**: it answers in one
step, and the call it unfolds to would need fewer. -/
theorem not_paidFix_K (f t : Tree) : ¬ PaidFix f (.fork .leaf t) := by
  rintro ⟨_, hu, _⟩
  obtain ⟨_, m, _, hm, l⟩ := hu .leaf t 1 (.k _ _)
  have := evalC_pos hm
  omega

/-- Every strict evaluation is an `EvalU` run, with some count of copies. -/
theorem evalC_evalU {a b r : Tree} {n : Nat} (h : EvalC a b r n) : ∃ c V, EvalU a b r n c V := by
  induction h with
  | leaf z => exact ⟨_, _, .leaf z⟩
  | stem u z => exact ⟨_, _, .stem u z⟩
  | k y z => exact ⟨_, _, .k y z⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    obtain ⟨_, _, h3⟩ := ih3
    exact ⟨_, _, .s h1 h2 h3⟩
  | tleaf w x y => exact ⟨_, _, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨_, _, h1⟩ := ih
    exact ⟨_, _, .tstem h1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    exact ⟨_, _, .tfork h1 h2⟩

theorem numSize : ∀ k, size (num k) = k + 1
  | 0 => rfl
  | k + 1 => by simp only [num, size, numSize k]

/-! ## The affine fixed point unfolds at an exact cost -/

theorem idTr_evalC (v : Tree) : EvalC CopyTyped.idTr v v (idCost v) := (Expr.idTr_evalU v).evalC

theorem idCost_pos (v : Tree) : 1 ≤ idCost v := by cases v <;> simp [idCost]

/-- **One unfolding of `GradedLob.fixA f`, exactly, in work**: a run of `GradedLob.fixA f` on `v`
is a run of `f` on the fixed point, giving `G`, and a run of `G v`, plus a
constant `U` (which depends on `f` only through `ω ω`) and the work of the
triage identity on `v`. -/
theorem fixA_evalC (f : Tree) : ∃ U, ∀ v r n, EvalC (GradedLob.fixA f) v r n ↔
    ∃ G n1 n2, EvalC f (GradedLob.fixA f) G n1 ∧ EvalC G v r n2 ∧ n = U + n1 + idCost v + n2 := by
  obtain ⟨n0, h0'⟩ := omegaA_self f
  have h0 := h0'.evalC
  refine ⟨n0 + 6, fun v r n => ⟨fun h => ?_, fun ⟨G, n1, n2, h1, h2, e⟩ => ?_⟩⟩
  · change EvalC (.fork (.stem (.fork (.stem (.fork .leaf f)) (pairW (omegaA f))))
      CopyTyped.idTr) v r n at h
    cases h with
    | s hA hI h3 =>
      obtain ⟨e1, e1'⟩ := hI.det (idTr_evalC v)
      subst e1 e1'
      cases hA with
      | s hK hP hf =>
        cases hK
        cases hP with
        | s hw1 hw2 hω =>
          cases hw1
          cases hw2
          obtain ⟨e2, e2'⟩ := hω.det h0
          subst e2 e2'
          exact ⟨_, _, _, hf, h3, by omega⟩
  · subst e
    exact (EvalC.s (.s (.k _ _) (.s (.k _ _) (.k _ _) h0) h1) (idTr_evalC v) h2).cast (by omega)

/-- **`GradedLob.fixA f` is a paid fixed point of `f`**, for every `f` on which
`f (GradedLob.fixA f)` evaluates. -/
theorem fixA_paidFix {f fx : Tree} (hfx : Eval f (GradedLob.fixA f) fx) : PaidFix f (GradedLob.fixA f) := by
  obtain ⟨U, hU⟩ := fixA_evalC f
  refine ⟨⟨fx, hfx⟩, fun v r n h => ?_, fun fx' hfx' v r m h => ?_⟩
  · obtain ⟨G, n1, n2, h1, h2, e⟩ := (hU v r n).1 h
    have := idCost_pos v
    exact ⟨G, n2, h1.eval, h2, by omega⟩
  · obtain ⟨n1, h1⟩ := hfx'.cost
    have := idCost_pos v
    exact ⟨_, (hU v r _).2 ⟨fx', n1, m, h1, h, rfl⟩, by omega⟩

/-! ## The padded walk -/

/-- `K (K △)`. -/
def KK : Tree := .fork .leaf (.fork .leaf .leaf)

/-- `F` followed by `p` triage identities: `S (K I) (… (S (K I) F))`. -/
def pad : Nat → Tree → Tree
  | 0, F => F
  | p + 1, F => .fork (.stem (.fork .leaf CopyTyped.idTr)) (pad p F)

/-- The triage closure `△ (△ △ (pad p F)) (K (K △))`: `△` on a leaf and on a
fork, `pad p F u` on `stem u`. -/
def walkP (p : Nat) (F : Tree) : Tree := .fork (.fork .leaf (pad p F)) KK

def padE : Nat → Expr (Option Empty) → Expr (Option Empty)
  | 0, e => e
  | p + 1, e => bF (bS (.const (.fork .leaf CopyTyped.idTr))) (padE p e)

def walkE (p : Nat) (e : Expr (Option Empty)) : Expr (Option Empty) :=
  bF (bF (.const .leaf) (padE p e)) (.const KK)

/-- **The padded walk** `λF. walkP p F`, compiled by `Expr.lamA`. -/
def stepP (p : Nat) : Tree := lamA ρ0 (walkE p (.var none))

theorem evU_padE {ρ : Option Empty → Tree} {e : Expr (Option Empty)} {A : Tree} {n c v : Nat}
    (h : EvU ρ e A n c v) : ∀ p, ∃ n', EvU ρ (padE p e) (pad p A) n' c v
  | 0 => ⟨n, h⟩
  | p + 1 => by
    obtain ⟨_, h1⟩ := evU_padE h p
    obtain ⟨_, hs⟩ := evU_bS (EvU.const (ρ := ρ) (.fork .leaf CopyTyped.idTr))
    obtain ⟨_, h2⟩ := evU_bF hs h1
    exact ⟨_, h2.cast rfl (by omega) (by omega)⟩

theorem evU_walkE {ρ : Option Empty → Tree} {e : Expr (Option Empty)} {A : Tree} {n c v : Nat}
    (h : EvU ρ e A n c v) (p : Nat) : ∃ n', EvU ρ (walkE p e) (walkP p A) n' c v := by
  obtain ⟨_, h1⟩ := evU_padE h p
  obtain ⟨_, h2⟩ := evU_bF (EvU.const (ρ := ρ) .leaf) h1
  obtain ⟨_, h3⟩ := evU_bF h2 (EvU.const (ρ := ρ) KK)
  exact ⟨_, h3.cast rfl (by omega) (by omega)⟩

theorem stepP_eval (p : Nat) (F : Tree) : Eval (stepP p) F (walkP p F) := by
  obtain ⟨_, h⟩ := evU_walkE (EvU.var (ρ := ext ρ0 F) none) p
  exact (lamA_evalU h).eval

theorem idTr_inv {y r : Tree} {n : Nat} (h : EvalC CopyTyped.idTr y r n) : r = y ∧ n = idCost y :=
  h.det (idTr_evalC y)

theorem pad_inv : ∀ (p : Nat) {F u r : Tree} {n : Nat}, EvalC (pad p F) u r n →
    ∃ m, EvalC F u r m ∧ m + 3 * p ≤ n
  | 0, _, _, _, _, h => ⟨_, h, by omega⟩
  | p + 1, F, u, r, n, h => by
    change EvalC (.fork (.stem (.fork .leaf CopyTyped.idTr)) (pad p F)) u r n at h
    cases h with
    | s hK hP hI =>
      cases hK
      obtain ⟨e, e'⟩ := idTr_inv hI
      subst e e'
      obtain ⟨m, hm, l⟩ := pad_inv p hP
      have := idCost_pos r
      exact ⟨m, hm, by omega⟩

theorem pad_run : ∀ (p : Nat) {F u r : Tree} {m : Nat}, EvalC F u r m →
    EvalC (pad p F) u r (m + p * (2 + idCost r))
  | 0, _, _, _, _, h => h.cast (by omega)
  | p + 1, _, _, _, _, h =>
    (EvalC.s (.k _ _) (pad_run p h) (idTr_evalC _)).cast (by rw [Nat.succ_mul]; omega)

theorem walkP_stem_inv {p : Nat} {F u r : Tree} {n : Nat} (h : EvalC (walkP p F) (.stem u) r n) :
    ∃ m, EvalC F u r m ∧ m + 3 * p + 1 ≤ n := by
  change EvalC (.fork (.fork .leaf (pad p F)) KK) (.stem u) r n at h
  cases h with
  | tstem h1 =>
    obtain ⟨m, hm, l⟩ := pad_inv p h1
    exact ⟨m, hm, by omega⟩

theorem walkP_leaf (p : Nat) (F : Tree) : EvalC (walkP p F) .leaf .leaf 1 := .tleaf _ _ _

theorem walkP_fork (p : Nat) (F a b : Tree) : EvalC (walkP p F) (.fork a b) .leaf 3 :=
  .tfork (.k _ _) (.k _ _)

theorem walkP_stem {p : Nat} {F u r : Tree} {m : Nat} (h : EvalC F u r m) :
    EvalC (walkP p F) (.stem u) r (m + p * (2 + idCost r) + 1) := .tstem (pad_run p h)

theorem walkP_leaf_inv {p : Nat} {F r : Tree} {n : Nat} (h : EvalC (walkP p F) .leaf r n) :
    r = .leaf ∧ n = 1 := h.det (walkP_leaf p F)

/-- **`PaidFix` does not mean that `X` recurses.** `KK = K (K △)` ignores its
argument, and `pad 1 (K △) = S (K I) (K △)` answers `△` in four steps on every
argument, where `KK X = K △` answers in one. So `pad 1 (K △)` is a paid fixed
point of `KK`; on every argument it has a run with no counted copy and no copied
volume (`kPad_copyfree`; `EvalU` also admits a run counting the uniform S step). `PaidFix` asks for an extensional fixed point with a strict
overhead in work, nothing more. The growing work of `paidFix_cost`, and with it
the copies, come from the recursive structure of the step `stepP p`. -/
theorem kPad_paidFix : PaidFix KK (pad 1 (.fork .leaf .leaf)) := by
  have hX : ∀ v, EvalC (pad 1 (.fork .leaf .leaf)) v .leaf 4 :=
    fun v => EvalC.s (.k _ _) (.k _ _) (.tleaf _ _ _)
  have hf : Eval KK (pad 1 (.fork .leaf .leaf)) (.fork .leaf .leaf) := .k _ _
  refine ⟨⟨_, hf⟩, fun v r n h => ?_, fun fx hfx v r m h => ?_⟩
  · obtain ⟨e, e'⟩ := h.det (hX v)
    subst e e'
    exact ⟨_, 1, hf, .k _ _, by omega⟩
  · have e := hfx.det hf
    subst e
    obtain ⟨e, e'⟩ := h.det (EvalC.k .leaf v)
    subst e e'
    exact ⟨4, hX v, by omega⟩

theorem kPad_copyfree (v : Tree) : EvalU (pad 1 (.fork .leaf .leaf)) v .leaf 4 0 0 :=
  EvalU.sl (fun z => .k _ z) (.k _ _) (.tleaf _ _ _)

/-- **The constant `K △` is an extensional fixed point of `stepP p`**: it and
`walkP p (K △)` answer `△` on every argument. It makes no copy and no
recursion; `not_paidFix_K` shows it is not a paid fixed point. -/
theorem kLeaf_extFix (p : Nat) (v : Tree) :
    Eval (.fork .leaf .leaf) v .leaf ∧ Eval (walkP p (.fork .leaf .leaf)) v .leaf := by
  refine ⟨.k _ _, ?_⟩
  cases v with
  | leaf => exact (walkP_leaf p _).eval
  | stem u => exact (walkP_stem (p := p) (EvalC.k .leaf u)).eval
  | fork a b => exact (walkP_fork p _ a b).eval

/-- **A tree that does not finish on a leaf is not a paid fixed point of
`stepP p`**: `walkP p X` finishes there. -/
theorem not_paidFix_of_leaf {p : Nat} {X : Tree} (hX : ∀ r n, ¬ EvalC X .leaf r n) :
    ¬ PaidFix (stepP p) X := by
  rintro ⟨_, _, hf⟩
  obtain ⟨n, h, _⟩ := hf _ (stepP_eval p _) .leaf .leaf 1 (walkP_leaf p _)
  exact hX _ _ h

/-- In particular `Ω = fixD idL`, which diverges on every argument, is not one. -/
theorem not_paidFix_diverge (p : Nat) : ¬ PaidFix (stepP p) (fixD idL) :=
  not_paidFix_of_leaf fun _ _ h => fixD_idL_diverges _ _ _ h.eval.evalD.disp.choose_spec

/-- `GradedLob.fixA (stepP p)` is a paid fixed point of `stepP p`. -/
theorem stepP_fixA_paidFix (p : Nat) : PaidFix (stepP p) (GradedLob.fixA (stepP p)) :=
  fixA_paidFix (stepP_eval p _)

/-! ## Every paid fixed point of the padded walk copies volume -/

/-- **Every paid fixed point of `stepP p` answers `△` on `num k`, with work at
least `(3p + 2) k + 2`.** -/
theorem paidFix_cost {p : Nat} {X : Tree} (hX : PaidFix (stepP p) X) :
    ∀ (k : Nat) {r : Tree} {n : Nat}, EvalC X (num k) r n → r = .leaf ∧ (3 * p + 2) * k + 2 ≤ n
  | 0, r, n, h => by
    obtain ⟨fx, m, hf, hm, l⟩ := hX.2.1 _ _ _ h
    have e := hf.det (stepP_eval p X)
    subst e
    obtain ⟨er, em⟩ := walkP_leaf_inv hm
    exact ⟨er, by omega⟩
  | k + 1, r, n, h => by
    obtain ⟨fx, m, hf, hm, l⟩ := hX.2.1 _ _ _ h
    have e := hf.det (stepP_eval p X)
    subst e
    obtain ⟨m', hm', l'⟩ := walkP_stem_inv (u := num k) hm
    obtain ⟨er, l''⟩ := paidFix_cost hX k hm'
    exact ⟨er, by rw [Nat.mul_succ]; omega⟩

/-- **Every paid fixed point of `stepP p` finishes on every `num k`.** -/
theorem paidFix_total {p : Nat} {X : Tree} (hX : PaidFix (stepP p) X) :
    ∀ k, ∃ n, EvalC X (num k) .leaf n
  | 0 => by
    obtain ⟨n, h, _⟩ := hX.2.2 _ (stepP_eval p X) .leaf .leaf 1 (walkP_leaf p X)
    exact ⟨n, h⟩
  | k + 1 => by
    obtain ⟨n, h⟩ := paidFix_total hX k
    obtain ⟨n', h', _⟩ := hX.2.2 _ (stepP_eval p X) _ _ _ (walkP_stem (p := p) h)
    exact ⟨n', h'⟩

/-- **Every run of a paid fixed point of `stepP p` on `num k` copies volume.**
For every `EvalU` run, with `V` the volume copied,
`3 p k + 1 ≤ 3 |X| + k + 3 V`. For `p ≥ 1` the volume grows by at least
`p − 1/3` per stem of the input, that is per unfolding of the specification,
whatever the fixed point. -/
theorem paidFix_volume {p k : Nat} {X r : Tree} {n c V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n c V) : 3 * (p * k) + 1 ≤ 3 * size X + k + 3 * V := by
  obtain ⟨er, l⟩ := paidFix_cost hX k h.evalC
  subst er
  have hv := h.cost_le_volume
  rw [numSize] at hv
  simp only [size] at hv
  rw [Nat.add_mul, Nat.mul_assoc] at l
  omega

/-- **A run with no counted copy**, of a paid fixed point of `stepP p` on
`num k`, has `3 p k + 1 ≤ 3 |X| + k`; so for `p ≥ 1`,
`k ≤ (3 |X| − 1) / (3p − 1)`. -/
theorem paidFix_copyfree {p k : Nat} {X r : Tree} {n V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n 0 V) : 3 * (p * k) + 1 ≤ 3 * size X + k := by
  obtain ⟨er, l⟩ := paidFix_cost hX k h.evalC
  subst er
  have hv := (EvalU.linear_of_no_copies h).1
  rw [numSize] at hv
  simp only [size] at hv
  rw [Nat.add_mul, Nat.mul_assoc] at l
  omega

/-- **For `p ≥ 1`, no paid fixed point of `stepP p` runs on every numeral
without a counted copy**: on `num (3 |X|)` it finishes, and every `EvalU` run
there counts at least one copy. -/
theorem paidFix_copies_pos {p : Nat} {X : Tree} (hp : 1 ≤ p) (hX : PaidFix (stepP p) X) :
    (∃ n, EvalC X (num (3 * size X)) .leaf n) ∧
    ∀ r n c V, EvalU X (num (3 * size X)) r n c V → 1 ≤ c := by
  refine ⟨paidFix_total hX _, fun r n c V h => ?_⟩
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have := paidFix_copyfree hX h
    have : 1 * (3 * size X) ≤ p * (3 * size X) := Nat.mul_le_mul_right _ hp
    omega
  · exact hc

/-- **The count of copies, from the potentials**: every `EvalU` run of a paid
fixed point of `stepP p` on `num k` with `c` counted copies satisfies
`(3p + 2) k + 5 ≤ 2^c (3 |X| + 3 k + 4)` (`EvalU.cost_le`). For a fixed
padding `p` this forces only a constant number of copies, about
`log₂ ((3p + 2) / 3)`, not a number that grows with `k`. -/
theorem paidFix_count {p k : Nat} {X r : Tree} {n c V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n c V) : (3 * p + 2) * k + 5 ≤ 2 ^ c * (3 * size X + 3 * k + 4) := by
  obtain ⟨er, l⟩ := paidFix_cost hX k h.evalC
  subst er
  have hc := h.cost_le
  rw [numSize] at hc
  simp only [size] at hc
  rw [show 3 * size X + 3 * k + 4 = 3 * (size X + (k + 1)) + 1 by omega]
  omega

/-- **The constant can exceed one**: every `EvalU` run of a paid fixed point of
`stepP 4` on `num (3 |X| + 10)` counts at least two copies (and there is a
run, `paidFix_total`). -/
theorem paidFix_two_copies {X r : Tree} {n c V : Nat} (hX : PaidFix (stepP 4) X)
    (h : EvalU X (num (3 * size X + 10)) r n c V) : 2 ≤ c := by
  have hb := paidFix_count hX h
  match c, hb with
  | 0, hb => simp only [Nat.pow_zero, Nat.one_mul] at hb; omega
  | 1, hb => simp only [Nat.pow_one] at hb; omega
  | _ + 2, _ => omega

/-! ## One copy per unfolding is not forced -/

/-- **Every run of `X v` counts at least one copy more than some run of the
call `(f X) v` it unfolds to.** This is one-way, like `GradedLob.UnfoldPays`:
a tree with no finishing call satisfies it vacuously, so it is meant alongside
`PaidFix`. -/
def CopyPerUnfold (f X : Tree) : Prop :=
  ∀ v r n c V, EvalU X v r n c V → ∃ fx n' c' V', Eval f X fx ∧ EvalU fx v r n' c' V' ∧ c' + 1 ≤ c

/-- **`GradedLob.fixA f` pays one copy per unfolding**, for every `f`
(`GradedLob.fixA_copies_ge`). -/
theorem fixA_copyPerUnfold (f : Tree) : CopyPerUnfold f (GradedLob.fixA f) := by
  intro v r n c V h
  obtain ⟨G, _, _, _, n2, c2, v2, h1, h2, l⟩ := fixA_copies_ge h
  exact ⟨G, n2, c2, v2, h1.eval, h2, by omega⟩

/-- The body of `f ∘ pad 1 ∘ f` at `f = stepP 1`. -/
def g2Body : Expr (Option Empty) := walkE 1 (padE 1 (walkE 1 (.var none)))

/-- `λF. walkP 1 (pad 1 (walkP 1 F))`, compiled by `Expr.lamA`. -/
def g2 : Tree := lamA ρ0 g2Body

def G2 (F : Tree) : Tree := walkP 1 (pad 1 (walkP 1 F))

/-- **The unrolled fixed point**: `GradedLob.fixA` of the twice-unfolded step. -/
def X2 : Tree := GradedLob.fixA g2

theorem g2_evalU (F : Tree) : ∃ n V, EvalU g2 F (G2 F) n 0 V := by
  obtain ⟨_, h1⟩ := evU_walkE (EvU.var (ρ := ext ρ0 F) none) 1
  obtain ⟨_, h2⟩ := evU_padE h1 1
  obtain ⟨_, h3⟩ := evU_walkE h2 1
  have h := lamA_evalU (e := g2Body) h3
  have e : ecopies g2Body = 0 := rfl
  rw [e] at h
  exact ⟨_, _, h⟩

theorem walkP_stem_leaf {p : Nat} {F u : Tree} {m : Nat} (h : EvalC F u .leaf m) :
    EvalC (walkP p F) (.stem u) .leaf (m + 3 * p + 1) :=
  (walkP_stem (p := p) h).cast (by simp only [idCost]; omega)

theorem pad1_leaf {F u : Tree} {m : Nat} (h : EvalC F u .leaf m) :
    EvalC (pad 1 F) u .leaf (m + 3) :=
  (pad_run 1 h).cast (by simp [idCost])

/-- The work of `X2` and of the call it unfolds to, on every argument: both
answer `△`, the unfolded call is cheaper, and by less than `A + 5`. -/
theorem X2_runs : ∃ A, ∀ v, ∃ cX cW, EvalC X2 v .leaf cX ∧ EvalC (walkP 1 X2) v .leaf cW ∧
    cW < cX ∧ cX < A + 5 + cW := by
  obtain ⟨U, hU⟩ := fixA_evalC g2
  obtain ⟨ng, Vg, hg⟩ := g2_evalU X2
  have hgC := hg.evalC
  have hX : ∀ v n2, EvalC (G2 X2) v .leaf n2 → EvalC X2 v .leaf (U + ng + idCost v + n2) :=
    fun v n2 h => (hU v .leaf _).2 ⟨_, ng, n2, hgC, h, rfl⟩
  refine ⟨U + ng, fun v => ?_⟩
  induction v with
  | leaf =>
    exact ⟨_, _, hX .leaf 1 (walkP_leaf 1 _), walkP_leaf 1 _, by simp [idCost],
      by simp [idCost]⟩
  | fork a b _ _ =>
    exact ⟨_, _, hX _ 3 (walkP_fork 1 _ a b), walkP_fork 1 _ a b, by simp [idCost],
      by simp [idCost]⟩
  | stem u ih =>
    obtain ⟨cX, cW, hx, hw, l1, l2⟩ := ih
    have hG : EvalC (G2 X2) (.stem u) .leaf (cW + 3 + 3 * 1 + 1) :=
      walkP_stem_leaf (pad1_leaf hw)
    exact ⟨_, _, hX _ _ hG, walkP_stem_leaf (p := 1) hx, by simp [idCost]; omega,
      by simp [idCost]; omega⟩

/-- **`X2` is a paid fixed point of `stepP 1`.** -/
theorem X2_paidFix : PaidFix (stepP 1) X2 := by
  obtain ⟨A, hA⟩ := X2_runs
  refine ⟨⟨_, stepP_eval 1 X2⟩, fun v r n h => ?_, fun fx hfx v r m h => ?_⟩
  · obtain ⟨cX, cW, hx, hw, l, _⟩ := hA v
    obtain ⟨e, e'⟩ := h.det hx
    subst e e'
    exact ⟨_, cW, stepP_eval 1 X2, hw, l⟩
  · have e := hfx.det (stepP_eval 1 X2)
    subst e
    obtain ⟨cX, cW, hx, hw, l, _⟩ := hA v
    obtain ⟨e, e'⟩ := h.det hw
    subst e e'
    exact ⟨cX, hx, l⟩

theorem pad1_leafU {F u : Tree} {n c V : Nat} (h : EvalU F u .leaf n c V) :
    ∃ n', EvalU (pad 1 F) u .leaf n' c V :=
  ⟨_, (EvalU.sl (fun z => .k CopyTyped.idTr z) h (Expr.idTr_evalU .leaf)).cast rfl (by omega)
    (by omega)⟩

theorem walkP1_stemU {F u : Tree} {n c V : Nat} (h : EvalU F u .leaf n c V) :
    ∃ n', EvalU (walkP 1 F) (.stem u) .leaf n' c V := by
  obtain ⟨_, h1⟩ := pad1_leafU h
  exact ⟨_, .tstem h1⟩

/-- **`X2` has a run on `num k` with `k / 2 + 1` counted copies**, although the
specification unfolds `k + 1` times: one duplication of its `ω` serves two
unfoldings. -/
theorem X2_copies : ∀ k, ∃ n V, EvalU X2 (num k) .leaf n (k / 2 + 1) V := by
  obtain ⟨ng, Vg, hg⟩ := g2_evalU X2
  have hX : ∀ v n2 c2 V2, EvalU (G2 X2) v .leaf n2 c2 V2 →
      ∃ n V, EvalU X2 v .leaf n (c2 + 1) V := fun v n2 c2 V2 h => by
    obtain ⟨n, h'⟩ := fixA_run hg h
    exact ⟨n, _, h'.cast rfl (by omega) rfl⟩
  have two : ∀ k, (∃ n V, EvalU X2 (num k) .leaf n (k / 2 + 1) V) ∧
      (∃ n V, EvalU X2 (num (k + 1)) .leaf n ((k + 1) / 2 + 1) V) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hX _ _ _ _ (.tleaf _ _ _), ?_⟩
      have h0 : EvalU (walkP 1 X2) .leaf .leaf 1 0 0 := .tleaf _ _ _
      obtain ⟨_, h1⟩ := pad1_leafU h0
      obtain ⟨_, h2⟩ := walkP1_stemU h1
      exact hX _ _ _ _ h2
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨n, V, h⟩ := ih.1
      obtain ⟨_, h1⟩ := walkP1_stemU h
      obtain ⟨_, h2⟩ := pad1_leafU h1
      obtain ⟨_, h3⟩ := walkP1_stemU h2
      obtain ⟨n', V', h4⟩ := hX _ _ _ _ h3
      exact ⟨n', V', h4.cast rfl (by omega) rfl⟩
  exact fun k => (two k).1

/-- Every run of the call `X2` unfolds to on `stem △` counts a copy: it runs
`X2` on a leaf, and every run of `GradedLob.fixA` counts one. -/
theorem walkP1_X2_copies {r : Tree} {n c V : Nat} (h : EvalU (walkP 1 X2) (.stem .leaf) r n c V) :
    1 ≤ c := by
  change EvalU (.fork (.fork .leaf (.fork (.stem (.fork .leaf CopyTyped.idTr)) X2)) KK)
    (.stem .leaf) r n c V at h
  cases h with
  | tstem h1 =>
    obtain ⟨_, _, _, _, _, _, c2, _, _, _, _, _, hy, _, l, _⟩ := EvalU.s_inv h1
    obtain ⟨_, _, _, _, _, _, _, _, _, l'⟩ := fixA_copies_ge hy
    omega

/-- **`X2` does not pay one copy per unfolding**: on `stem △` it has a run
with one counted copy, and every run of the call it unfolds to has at least
one. -/
theorem X2_not_copyPerUnfold : ¬ CopyPerUnfold (stepP 1) X2 := by
  intro hC
  obtain ⟨n, V, h⟩ := X2_copies 1
  obtain ⟨fx, n', c', V', hf, h', l⟩ := hC _ _ _ _ _ h
  have e := hf.det (stepP_eval 1 X2)
  subst e
  have := walkP1_X2_copies h'
  omega

/-! ## Affine programs are not paid fixed points of a padded walk -/

/-- **No realizer of `data j ⊸ B` in the volume discipline of `Tree.CopyIter`
is a paid fixed point of `stepP p` when `p ≥ j + 1`**, for every type `B`: the
discipline pays volume `j` per node of the argument, and the fixed point needs
more than `p − 1/3` per unfolding (`paidFix_volume`). -/
theorem no_realV_paidFix {j n p : Nat} {B : CopyIter.Ty} {X : Tree}
    (hX : CopyIter.Real (.arr (.data j) B) n X) (hp : j + 1 ≤ p) : ¬ PaidFix (stepP p) X := by
  intro hF
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * size X + 3 * n + 3 * j := ⟨_, rfl⟩
  obtain ⟨r, w, c, vol, m', hr, _, hv⟩ := hX (j * size (num k)) (num k) (Nat.le_refl _)
  have h := paidFix_volume hF hr
  rw [numSize, Nat.mul_succ] at hv
  have hpk : (j + 1) * k ≤ p * k := Nat.mul_le_mul_right k hp
  rw [Nat.succ_mul] at hpk
  omega

/-- **No realizer of `data ⊸ B` with potential `n` in `Tree.CopyTyped` is a
paid fixed point of `stepP p` when `p ≥ 2^n`**, for every type `B`: its runs
make at most `n` copies, so their work is at most `2^n` times linear
(`EvalU.cost_le`), and the fixed point needs `(3p + 2) k`. -/
theorem no_real_paidFix {n p : Nat} {B : CopyTyped.Ty} {X : Tree}
    (hX : CopyTyped.Real (.arr .data B) n X) (hp : 2 ^ n ≤ p) : ¬ PaidFix (stepP p) X := by
  intro hF
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ n := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = M * (3 * size X + 4) := ⟨_, rfl⟩
  obtain ⟨r, k', m', hr, _, hkm⟩ := hX 0 (num k) trivial
  obtain ⟨w, V, hU⟩ := hr.evalU
  obtain ⟨er, l⟩ := paidFix_cost hF k hU.evalC
  subst er
  have hc := hU.cost_le
  rw [numSize] at hc
  simp only [size] at hc
  have hpow : 2 ^ k' ≤ M := hM ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ k' * (3 * (size X + (k + 1)) + 1) ≤ M * (3 * (size X + (k + 1)) + 1) :=
    Nat.mul_le_mul_right _ hpow
  have e : M * (3 * (size X + (k + 1)) + 1) = 3 * (M * k) + M * (3 * size X + 4) := by
    rw [show 3 * (size X + (k + 1)) + 1 = 3 * k + (3 * size X + 4) by omega, Nat.mul_add,
      Nat.mul_left_comm]
  have hpk : M * k ≤ p * k := Nat.mul_le_mul_right k (hM ▸ hp)
  rw [Nat.add_mul, Nat.mul_assoc] at l
  omega

end FixpointCopy
end Tree
end TreeCalculus
