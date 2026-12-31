/-
# Löb's rule graded by steps and copies, on disp's evaluator

A fixed point is a program that copies itself: `fixD step` (`SymMachine`) runs
`ω ω`, and the self-application duplicates `ω`. This module prices that
diagonal exactly in both of disp's resources, the dispatches of disp's count
(`Tree.EvalDisp`) and the copies, every use of the S rule (`Tree.EvalDS`), and
asks at which budgets Löb's rule holds and at which it is refused.

**The price.** For a step not written as a constant function
(`isKLit step = false`), a run of `fixD step` on `x` is a run of `step` on the
fixed point, giving `G`, and a run of `G x`, plus exactly `dStep G` dispatches
and `dCopy G` copies: 19 and 19, or 17 and 18 when `G` is a constant function,
whose identity disp's K-discard skips. Of those, the self-application `ω ω`
accounts for 15 and 15, whatever the step. So for such steps no run of the
fixed point fits in fewer than 18 dispatches or 18 copies, and one does fit in
exactly 18 and 18. The condition is needed: for the constant step `K (K △)`
the K-discard skips the self-application, and a run costs 2 and 2. The walk
down `m` stems unfolds `m + 1` times and costs exactly `25 (m + 1)`
dispatches and `24 (m + 1)` copies.

**The refusal.** The affine discipline of `Tree.CopyTyped` bounds by a
constant the copies made by the compiled value of a closed program of type
`data ⊸ A`, and disp's evaluator copies no more than strict evaluation, so the
walk, which takes `25 (m + 1)` steps on `num m`, is not such a value: its
copies grow with the depth of its recursion. No realizer of
`(T ⊸ T) ⊸ T` at `T = data ⊸ data` in `CopyTyped`, or at `T = data j ⊸ data j`
in the volume discipline of `Tree.CopyIter` (which iterates), pays for its
unfolding (`UnfoldPays`): applied to the identity it would give a tree that
terminates on a leaf and whose every call there is paid for by a cheaper call
of itself. A fortiori none is a fixed-point combinator (`FixComb`, which adds
the converse, folding, direction).

**Graded Löb.** `GBox A B n k f` says every call of `f` on an `A` that
finishes within `n` dispatches and `k` copies returns a `B`: the claim that a
run succeeds is mentioned, never cashed. For `F` not written as a constant
function, if `F` preserves the box at grades `(n, k)` with `n + 17 ≤ N` and
`k + 18 ≤ K`, the box of `fixD F` holds at `(N, K)`: the later is the price of
one unfolding, paid in both resources at once, and copies alone suffice to
pay it. Below 18 in either resource the box of such a fixed point is empty and
holds with no premise. For the total box, which asserts that the run finishes
within budget, Löb's rule fails at every grade: the identity preserves it and
its fixed point never finishes.

* `dispRun`, `dispRun_sound`        disp's evaluator with fuel and both counts, sound
* `EvalDS.det`, `EvalS.evalDS_le`   the copies of disp's evaluator are determined and at most
                                    those of strict evaluation
* `omegaD_self_exact`               `ω ω` costs 15 dispatches and 15 copies, for every step
* `fixD_disp_iff`, `fixD_ds_iff`    **one unfolding, exactly, for a step not written as a
                                    constant function: `n = n1 + n2 + dStep G`,
                                    `k = k1 + k2 + dCopy G`**
* `fixD_price`, `fixD_price_tight`  for such a step every run costs at least 18 and 18, and one
                                    costs exactly that; `fixD_constStep_cheap` the condition is
                                    needed
* `fixD_idL_diverges`               the fixed point of the identity never finishes
* `walk_exact`                      **depth `m + 1` costs `25 (m + 1)` dispatches and
                                    `24 (m + 1)` copies**
* `not_typed_of_copies_unbounded`, `walk_untyped`   **the refusal: a tree with unbounded copies
                                    is not the compiled value of a closed typed program of type
                                    `data ⊸ A`, so the walk is not one**
* `UnfoldPays`, `FixComb`, `kOmega_unfoldPays`, `kOmega_not_fixComb`   paying for the unfolding,
                                    which `K Ω` does vacuously, and fixed-point combinators
* `fixT_fixComb`                    the combinator of `Tree.Guarded` is a fixed-point combinator
* `no_real_unfoldPays`, `no_typed_unfoldPays`, `no_realV_unfoldPays` (and the `FixComb`
                                    corollaries)   no affine realizer of `(T ⊸ T) ⊸ T`, at
                                    `T = data ⊸ data` resp. `data j ⊸ data j`, pays for its
                                    unfolding
* `Within`, `GBox`, `fixD_within`   budgets in both resources, and the graded box
* `glob`                            **graded Löb with the exact shift `(17, 18)`, for `F` not
                                    written as a constant function**
* `glob_all`, `glob_copies`         Löb at every grade; Löb paid in copies alone (same condition)
* `glob_below`                      below one unfolding's price the box is empty (same condition)
* `TBox`, `tbox_lob_fails`          **for the box that cashes the claim, Löb fails at every grade**
* `Prov`, `runChk`, `runChk_iff`, `prov_diagonal`   provability within `(n, k)` for a checker
                                    tree, and the diagonal lemma with its exact cost for the
                                    checker that runs the claim (same condition)

Not proved here. The box is semantic: it is about runs, and the checker of
`Prov` is the trivial one that runs the claim on the proof. Löb's theorem for
a checker that verifies proofs in a theory, with derivability conditions
whose costs are counted (the setting of Critch's bounded Löb theorem, whose
resource is proof length in characters, not evaluator dispatches), is not
attempted here; neither is a box internal to tree calculus. (The ninth GAT
round proves a bounded Löb of that kind for proof systems over trees:
`GatProvLob*`, `GatProvLobX*`.) The copy measure is
every use of the S rule, as `Tree.EvalDS` counts it; most of the `dCopy G`
copies of an unfolding route the argument or come from compiling the
identity, and that the 15 copies inside `ω ω` all copy `ω` is argued, not
proved (the module `GradedLobEssential` proves one essential copy per
unfolding for an affinely compiled variant). The shifts and prices are those of this `fixD`
on this evaluator, for steps not written as constant functions, not lower
bounds for every fixed point. The refusals concern the compiled values of
closed programs at the stated types only; a typed program may contain any
tree as a constant of type `data`. They use only that affine programs
terminate within a constant number of copies, which is the known reason
affine calculi have no fixed points; what is new here is only the exact
accounting in tree calculus.
-/
import TreeCalculus.SymInduction
import TreeCalculus.CopyIter

namespace TreeCalculus
namespace Tree
namespace GradedLob
open Expr SymM

/-! ## disp's evaluator with both counts -/

/-- The body of a constant function `△ △ w`. -/
def kArg : Tree → Tree
  | .fork .leaf w => w
  | t => t

theorem isKLit_eq {t : Tree} (h : isKLit t = true) : t = .fork .leaf (kArg t) := by
  match t, h with
  | .fork .leaf _, _ => rfl

theorem ne_of_isKLit {t : Tree} (h : isKLit t = false) : ∀ w, t ≠ .fork .leaf w := by
  intro w e; subst e; simp [isKLit] at h

/-- disp's eager evaluator with fuel, returning the result, disp's step count
(`Tree.EvalDisp`) and the copies (`Tree.EvalDS`, every use of the S rule). -/
def dispRun : Nat → Tree → Tree → Option (Tree × Nat × Nat)
  | 0, _, _ => none
  | _ + 1, .leaf, z => some (.stem z, 0, 0)
  | _ + 1, .stem u, z => some (.fork u z, 0, 0)
  | _ + 1, .fork .leaf y, _ => some (y, 1, 0)
  | n + 1, .fork (.stem x) y, z =>
    match dispRun n x z with
    | none => none
    | some (xz, n1, c1) =>
      if isKLit xz then some (kArg xz, kc x n1 + 1, c1 + 1) else
      match dispRun n y z with
      | none => none
      | some (yz, n2, c2) =>
        match dispRun n xz yz with
        | none => none
        | some (r, n3, c3) => some (r, kc x n1 + kc y n2 + n3 + 1, c1 + c2 + c3 + 1)
  | _ + 1, .fork (.fork w _) _, .leaf => some (w, 1, 0)
  | n + 1, .fork (.fork _ x) _, .stem u =>
    match dispRun n x u with
    | none => none
    | some (r, m, c) => some (r, m + 1, c)
  | n + 1, .fork (.fork _ _) y, .fork u v =>
    match dispRun n y u with
    | none => none
    | some (yu, n1, c1) =>
      match dispRun n yu v with
      | none => none
      | some (r, n2, c2) => some (r, n1 + n2 + 1, c1 + c2)

/-- **The runner is sound** for both counts. -/
theorem dispRun_sound : ∀ (n : Nat) {a b r : Tree} {m c : Nat},
    dispRun n a b = some (r, m, c) → EvalDisp a b r m ∧ EvalDS a b r c := by
  intro n
  induction n with
  | zero => intro a b r m c h; simp [dispRun] at h
  | succ n ih =>
    intro a b r m c h
    match a, b with
    | .leaf, z =>
      simp only [dispRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.leaf _, .leaf _⟩
    | .stem u, z =>
      simp only [dispRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.stem _ _, .stem _ _⟩
    | .fork .leaf y, z =>
      simp only [dispRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.k _ _, .k _ _⟩
    | .fork (.stem x) y, z =>
      simp only [dispRun] at h
      cases hx : dispRun n x z with
      | none => simp [hx] at h
      | some p =>
        obtain ⟨xz, n1, c1⟩ := p
        obtain ⟨hx1, hx2⟩ := ih hx
        simp only [hx] at h
        cases hk : isKLit xz with
        | true =>
          simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [isKLit_eq hk] at hx1 hx2
          exact ⟨.sk hx1, .sk hx2⟩
        | false =>
          simp only [hk, Bool.false_eq_true, ite_false] at h
          cases hy : dispRun n y z with
          | none => simp [hy] at h
          | some q =>
            obtain ⟨yz, n2, c2⟩ := q
            obtain ⟨hy1, hy2⟩ := ih hy
            simp only [hy] at h
            cases hr : dispRun n xz yz with
            | none => simp [hr] at h
            | some s =>
              obtain ⟨r', n3, c3⟩ := s
              obtain ⟨hr1, hr2⟩ := ih hr
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨.s hx1 (ne_of_isKLit hk) hy1 hr1, .s hx2 (ne_of_isKLit hk) hy2 hr2⟩
    | .fork (.fork w x) y, .leaf =>
      simp only [dispRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.tleaf _ _ _, .tleaf _ _ _⟩
    | .fork (.fork w x) y, .stem u =>
      simp only [dispRun] at h
      cases hx : dispRun n x u with
      | none => simp [hx] at h
      | some p =>
        obtain ⟨r', m', c'⟩ := p
        obtain ⟨h1, h2⟩ := ih hx
        simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨.tstem h1, .tstem h2⟩
    | .fork (.fork w x) y, .fork u v =>
      simp only [dispRun] at h
      cases hy : dispRun n y u with
      | none => simp [hy] at h
      | some p =>
        obtain ⟨yu, n1, c1⟩ := p
        obtain ⟨h1, h2⟩ := ih hy
        simp only [hy] at h
        cases hr : dispRun n yu v with
        | none => simp [hr] at h
        | some q =>
          obtain ⟨r', n2, c2⟩ := q
          obtain ⟨h3, h4⟩ := ih hr
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨.tfork h1 h3, .tfork h2 h4⟩

/-- **The copy count of disp's evaluator is determined.** -/
theorem _root_.TreeCalculus.Tree.EvalDS.det {a b r r' : Tree} {n m : Nat} (h : EvalDS a b r n)
    (h' : EvalDS a b r' m) : r = r' ∧ n = m := by
  induction h generalizing r' m with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, e'⟩ := ih h1
      cases e; cases e'
      exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e1 e2 f1 f2
      obtain ⟨e3, f3⟩ := ih3 h3
      exact ⟨e3, by omega⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => obtain ⟨e, f⟩ := ih h1; exact ⟨e, by omega⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      subst e1 f1
      obtain ⟨e2, f2⟩ := ih2 h2
      exact ⟨e2, by omega⟩

/-- **disp's evaluator copies no more than strict evaluation.** The K-discard
skips `y z`, and with it the copies `y z` would have made. -/
theorem EvalS.evalDS_le {a b r : Tree} {k : Nat} (h : EvalS a b r k) :
    ∃ k', EvalDS a b r k' ∧ k' ≤ k := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨0, .k y z, Nat.le_refl _⟩
  | @s x y z xz yz r n1 n2 n3 _ _ h3 ih1 ih2 ih3 =>
    obtain ⟨k1, h1, l1⟩ := ih1
    obtain ⟨k2, h2, l2⟩ := ih2
    obtain ⟨k3, h3', l3⟩ := ih3
    by_cases hk : ∃ w, xz = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hk
      cases h3
      exact ⟨k1 + 1, .sk h1, by omega⟩
    · exact ⟨_, .s h1 (fun w e => hk ⟨w, e⟩) h2 h3', by omega⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨k1, h1, l1⟩ := ih
    exact ⟨k1, .tstem h1, l1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨k1, h1, l1⟩ := ih1
    obtain ⟨k2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

theorem _root_.TreeCalculus.Tree.EvalDS.cast {a b r : Tree} {n m : Nat} (h : EvalDS a b r n) (e : n = m) :
    EvalDS a b r m := e ▸ h

theorem isKLit_false {t : Tree} (h : ∀ w, t ≠ .fork .leaf w) : isKLit t = false := by
  cases hk : isKLit t
  · rfl
  · exact absurd (isKLit_eq hk) (h _)

/-! ## One unfolding of `fixD`, exactly -/

/-- The pair `S (K w) (K w)`: on any argument it runs `w w`. -/
def pairW (w : Tree) : Tree := .fork (.stem (.fork .leaf w)) (.fork .leaf w)

/-- The head of the fixed point: `S (K step) (S (K ω) (K ω))`, which on any
argument runs `step (ω ω)` when `step` is not written as a constant function (for
one that is, disp's K-discard skips `ω ω`). -/
def headD (step : Tree) : Tree := .fork (.stem (.fork .leaf step)) (pairW (omegaD step))

theorem fixD_eq (step : Tree) : fixD step = .fork (.stem (headD step)) idL := rfl

theorem headD_nk (step : Tree) : isKLit (headD step) = false := rfl
theorem idL_nk : isKLit idL = false := rfl
theorem kK (w : Tree) : isKLit (.fork .leaf w) = true := rfl

/-- **The self-application `ω ω` costs 15 of disp's steps and makes 15
copies**, whatever the step: checked by running it, with the step a
variable. -/
theorem omegaD_self_run (step : Tree) :
    dispRun 40 (omegaD step) (omegaD step) = some (fixD step, 15, 15) := rfl

theorem omegaD_self_exact (step : Tree) :
    EvalDisp (omegaD step) (omegaD step) (fixD step) 15 ∧
    EvalDS (omegaD step) (omegaD step) (fixD step) 15 :=
  dispRun_sound 40 (omegaD_self_run step)

theorem idL_ds (x : Tree) : EvalDS idL x x 1 := .sk (.stem .leaf x)

theorem pairW_disp (step x : Tree) : EvalDisp (pairW (omegaD step)) x (fixD step) 16 :=
  (EvalDisp.s (.k _ _) (ne_of_isKLit (omegaD_nk step)) (.k _ _) (omegaD_self_exact step).1).cast
    (by simp [kc, isKLit])

theorem pairW_ds (step x : Tree) : EvalDS (pairW (omegaD step)) x (fixD step) 16 :=
  (EvalDS.s (.k _ _) (ne_of_isKLit (omegaD_nk step)) (.k _ _) (omegaD_self_exact step).2).cast
    (by simp)

theorem pairW_disp_inv {step x r : Tree} {n : Nat} (h : EvalDisp (pairW (omegaD step)) x r n) :
    r = fixD step ∧ n = 16 :=
  let ⟨e1, e2⟩ := h.det (pairW_disp step x); ⟨e1, e2⟩

theorem pairW_ds_inv {step x r : Tree} {n : Nat} (h : EvalDS (pairW (omegaD step)) x r n) :
    r = fixD step ∧ n = 16 :=
  let ⟨e1, e2⟩ := EvalDS.det h (pairW_ds step x); ⟨e1, e2⟩

/-- For `step` not written as a constant function, the head runs `step` on the fixed
point, for 17 more of disp's steps. -/
theorem headD_disp_iff {step x G : Tree} {m : Nat} (hs : isKLit step = false) :
    EvalDisp (headD step) x G m ↔ ∃ n1, EvalDisp step (fixD step) G n1 ∧ m = n1 + 17 := by
  constructor
  · intro h
    cases h with
    | sk h1 => exact absurd (h1.det (.k _ _)).1.symm (ne_of_isKLit hs _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := h1.det (.k _ _)
      obtain ⟨e2, f2⟩ := pairW_disp_inv h2
      subst e1 e2 f1 f2
      exact ⟨_, h3, by simp [kc, isKLit, pairW]; omega⟩
  · rintro ⟨n1, h, rfl⟩
    exact (EvalDisp.s (.k _ _) (ne_of_isKLit hs) (pairW_disp step x) h).cast
      (by simp [kc, isKLit, pairW]; omega)

/-- For `step` not written as a constant function, the head makes 17 copies besides
those of `step` on the fixed point. -/
theorem headD_ds_iff {step x G : Tree} {m : Nat} (hs : isKLit step = false) :
    EvalDS (headD step) x G m ↔ ∃ k1, EvalDS step (fixD step) G k1 ∧ m = k1 + 17 := by
  constructor
  · intro h
    cases h with
    | sk h1 => exact absurd (EvalDS.det h1 (.k _ _)).1.symm (ne_of_isKLit hs _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := EvalDS.det h1 (.k _ _)
      obtain ⟨e2, f2⟩ := pairW_ds_inv h2
      subst e1 e2 f1 f2
      exact ⟨_, h3, by omega⟩
  · rintro ⟨k1, h, rfl⟩
    exact (EvalDS.s (.k _ _) (ne_of_isKLit hs) (pairW_ds step x) h).cast (by omega)

/-- disp's price of one unfolding, beyond the work of `step` and of its
result: 17 steps if the result is written as a constant function (disp's
K-discard then skips the identity), 19 otherwise. -/
def dStep (G : Tree) : Nat := if isKLit G then 17 else 19

/-- The copies of one unfolding, beyond those of `step` and of its result:
18 if the result is a constant function, 19 otherwise. -/
def dCopy (G : Tree) : Nat := if isKLit G then 18 else 19

/-- **One unfolding of `fixD`, exactly, in disp's steps.** For a step not
written as a constant function, `fixD step` finishes on `x` in `n` steps iff
`step (fixD step)` finishes with some `G` in `n1`, `G x` finishes in `n2`, and
`n = n1 + n2 + dStep G`. -/
theorem fixD_disp_iff {step x r : Tree} {n : Nat} (hs : isKLit step = false) :
    EvalDisp (fixD step) x r n ↔ ∃ G n1 n2, EvalDisp step (fixD step) G n1 ∧
      EvalDisp G x r n2 ∧ n = n1 + n2 + dStep G := by
  rw [fixD_eq]
  constructor
  · intro h
    cases h with
    | sk h1 =>
      obtain ⟨n1, h1', rfl⟩ := (headD_disp_iff hs).1 h1
      exact ⟨_, n1, 1, h1', .k _ _, by simp only [kc, headD_nk, dStep, kK]; try simp; try omega⟩
    | s h1 hne h2 h3 =>
      obtain ⟨n1, h1', rfl⟩ := (headD_disp_iff hs).1 h1
      obtain ⟨e2, f2⟩ := h2.det (idL_eval x)
      subst e2 f2
      exact ⟨_, n1, _, h1', h3, by
        simp only [kc, headD_nk, idL_nk, dStep, isKLit_false hne]; try simp; try omega⟩
  · rintro ⟨G, n1, n2, h1, h2, rfl⟩
    have hh := (headD_disp_iff (x := x) hs).2 ⟨n1, h1, rfl⟩
    cases hk : isKLit G with
    | true =>
      rw [isKLit_eq hk] at hh h2
      obtain ⟨e, f⟩ := h2.det (.k _ _)
      subst e f
      exact (EvalDisp.sk hh).cast (by simp only [kc, headD_nk, dStep, hk]; try simp; try omega)
    | false =>
      exact (EvalDisp.s hh (ne_of_isKLit hk) (idL_eval x) h2).cast
        (by simp only [kc, headD_nk, idL_nk, dStep, hk]; try simp; try omega)

/-- **One unfolding of `fixD`, exactly, in copies**, for `step` not written as a
constant function: `k = k1 + k2 + dCopy G`. -/
theorem fixD_ds_iff {step x r : Tree} {k : Nat} (hs : isKLit step = false) :
    EvalDS (fixD step) x r k ↔ ∃ G k1 k2, EvalDS step (fixD step) G k1 ∧
      EvalDS G x r k2 ∧ k = k1 + k2 + dCopy G := by
  rw [fixD_eq]
  constructor
  · intro h
    cases h with
    | sk h1 =>
      obtain ⟨k1, h1', rfl⟩ := (headD_ds_iff hs).1 h1
      exact ⟨_, k1, 0, h1', .k _ _, by simp only [dCopy, kK]; try simp; try omega⟩
    | s h1 hne h2 h3 =>
      obtain ⟨k1, h1', rfl⟩ := (headD_ds_iff hs).1 h1
      obtain ⟨e2, f2⟩ := EvalDS.det h2 (idL_ds x)
      subst e2 f2
      exact ⟨_, k1, _, h1', h3, by simp only [dCopy, isKLit_false hne]; try simp; try omega⟩
  · rintro ⟨G, k1, k2, h1, h2, rfl⟩
    have hh := (headD_ds_iff (x := x) hs).2 ⟨k1, h1, rfl⟩
    cases hk : isKLit G with
    | true =>
      rw [isKLit_eq hk] at hh h2
      obtain ⟨e, f⟩ := EvalDS.det h2 (.k _ _)
      subst e f
      exact (EvalDS.sk hh).cast (by simp only [dCopy, hk]; try simp; try omega)
    | false =>
      exact (EvalDS.s hh (ne_of_isKLit hk) (idL_ds x) h2).cast (by simp only [dCopy, hk]; try simp; try omega)

/-! ## The price of an unfolding, and a fixed point that never closes -/

theorem kLit_disp {w x r : Tree} {m : Nat} (h : EvalDisp (.fork .leaf w) x r m) : r = w ∧ m = 1 :=
  h.det (.k _ _)

/-- **For a step not written as a constant function, every run of
`fixD step` costs at least 18 of disp's steps and 18 copies.** The condition
is needed: `fixD_constStep_cheap`. -/
theorem fixD_price {step x r : Tree} {n k : Nat} (hs : isKLit step = false)
    (h1 : EvalDisp (fixD step) x r n) (h2 : EvalDS (fixD step) x r k) : 18 ≤ n ∧ 18 ≤ k := by
  obtain ⟨G, n1, n2, _, hG, e⟩ := (fixD_disp_iff hs).1 h1
  obtain ⟨G', k1, k2, _, _, e'⟩ := (fixD_ds_iff hs).1 h2
  refine ⟨?_, ?_⟩
  · cases hk : isKLit G with
    | true =>
      rw [isKLit_eq hk] at hG
      have := (kLit_disp hG).2
      simp only [dStep, hk] at e; simp at e; omega
    | false => simp only [dStep, hk] at e; simp at e; omega
  · unfold dCopy at e'; split at e' <;> omega

/-- **The condition on the step is needed**: for the constant step `K (K △)`,
disp's K-discard skips the self-application, and `fixD (K (K △))` on a leaf
costs 2 steps and 2 copies. -/
theorem fixD_constStep_cheap :
    EvalDisp (fixD (.fork .leaf (.fork .leaf .leaf))) .leaf .leaf 2 ∧
    EvalDS (fixD (.fork .leaf (.fork .leaf .leaf))) .leaf .leaf 2 :=
  dispRun_sound 10 (by decide)

/-- **The price is attained**: `fixD (stem leaf)` on a leaf costs exactly 18
steps and 18 copies. -/
theorem fixD_price_tight :
    EvalDisp (fixD (.stem .leaf)) .leaf (fixD (.stem .leaf)) 18 ∧
    EvalDS (fixD (.stem .leaf)) .leaf (fixD (.stem .leaf)) 18 :=
  dispRun_sound 60 (by decide)

/-- Every step of a run that loops through the identity is paid for, so the
fixed point of the identity never finishes. -/
theorem fixD_idL_diverges : ∀ n x r, ¬ EvalDisp (fixD idL) x r n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x r h
    obtain ⟨G, n1, n2, h1, h2, e⟩ := (fixD_disp_iff idL_nk).1 h
    obtain ⟨eG, _⟩ := h1.det (idL_eval _)
    subst eG
    have : dStep (fixD idL) = 19 := rfl
    exact ih n2 (by omega) x r h2

/-! ## A recursion of depth `m`, exactly -/

/-- `λF. △ (△ △ F) (K (K △))`: the step of a walk down the stems of its
argument. Its result `walkG F` is a triage closure: on a leaf it answers a
leaf, on `stem u` it calls `F u`, on a fork it answers a leaf. -/
def walkStep : Tree :=
  Expr.lam ρ0 (bF (bF (.const .leaf) (.var none)) (.const (.fork .leaf (.fork .leaf .leaf))))

def walkG (F : Tree) : Tree := .fork (.fork .leaf F) (.fork .leaf (.fork .leaf .leaf))

theorem walkStep_run (F : Tree) : dispRun 20 walkStep F = some (walkG F, 5, 5) := rfl

theorem walkStep_nk : isKLit walkStep = false := rfl

/-- **The walk on `num m` unfolds the diagonal `m + 1` times and costs exactly
`25 (m + 1)` of disp's steps and `24 (m + 1)` copies.** -/
theorem walk_exact (m : Nat) :
    EvalDisp (fixD walkStep) (num m) .leaf (25 * (m + 1)) ∧
    EvalDS (fixD walkStep) (num m) .leaf (24 * (m + 1)) := by
  obtain ⟨hs1, hs2⟩ := dispRun_sound 20 (walkStep_run (fixD walkStep))
  have hd : dStep (walkG (fixD walkStep)) = 19 := rfl
  have hc : dCopy (walkG (fixD walkStep)) = 19 := rfl
  induction m with
  | zero =>
    exact ⟨(fixD_disp_iff walkStep_nk).2 ⟨_, 5, 1, hs1, .tleaf _ _ _, by rw [hd]⟩,
      (fixD_ds_iff walkStep_nk).2 ⟨_, 5, 0, hs2, .tleaf _ _ _, by rw [hc]⟩⟩
  | succ m ih =>
    exact ⟨(fixD_disp_iff walkStep_nk).2 ⟨_, 5, _, hs1, .tstem ih.1, by rw [hd]; omega⟩,
      (fixD_ds_iff walkStep_nk).2 ⟨_, 5, _, hs2, .tstem ih.2, by rw [hc]; omega⟩⟩

/-! ## The refusal: affine programs make boundedly many copies -/

/-- **No tree whose copies on disp's evaluator are unbounded is the compiled
value of a closed `Tree.CopyTyped` program of type `data ⊸ A`.** Such
programs make at most `cost p` copies under strict evaluation, and disp's
evaluator copies no more. (The tree may still occur inside a typed program, as
a constant of type `data`, which is never applied.) -/
theorem not_typed_of_copies_unbounded {P : Tree}
    (hP : ∀ K, ∃ x r k, EvalDS P x r k ∧ K < k)
    {p : CopyTyped.Tm Empty} {A : CopyTyped.Ty}
    (h : CopyTyped.Typed CopyTyped.Γ0 p (.arr .data A)) {k0 : Nat}
    (hc : EvS ρ0 p.compile P k0) : False := by
  obtain ⟨P', k0', hP', hx⟩ := CopyTyped.closed_copies h
  obtain ⟨e, _⟩ := CopyTyped.evS_det hc hP'
  subst e
  obtain ⟨x, r, k, hk, hlt⟩ := hP (CopyTyped.cost p)
  obtain ⟨r', k', hr', hk'⟩ := hx x
  obtain ⟨k'', hds, hle⟩ := EvalS.evalDS_le hr'
  obtain ⟨_, e⟩ := EvalDS.det hk hds
  omega

/-- **The walk is not affine.** The fixed point `fixD walkStep`, linear in
its depth on numerals (`walk_exact`), is not the compiled value of any closed
`Tree.CopyTyped` program of type `data ⊸ A`: its copies grow with the depth of
the recursion. -/
theorem walk_untyped {p : CopyTyped.Tm Empty} {A : CopyTyped.Ty}
    (h : CopyTyped.Typed CopyTyped.Γ0 p (.arr .data A)) {k0 : Nat}
    (hc : EvS ρ0 p.compile (fixD walkStep) k0) : False :=
  not_typed_of_copies_unbounded
    (fun K => ⟨num K, .leaf, _, (walk_exact K).2, by omega⟩) h hc

/-- **Unfolding is paid for.** `Y` gives a tree `X` on every `f`, and every
call of `X` that finishes is paid for by a call of `f X`: `f X` evaluates and
the same call of it finishes at a strictly smaller cost. This is one direction
of a fixed point only: a `Y` whose result diverges everywhere satisfies it
vacuously (`K Ω` does). -/
def UnfoldPays (Y : Tree) : Prop :=
  (∀ f, ∃ X, Eval Y f X) ∧
  ∀ f X, Eval Y f X → ∀ v r n, EvalC X v r n → ∃ fx m, Eval f X fx ∧ EvalC fx v r m ∧ m < n

/-- **A fixed-point combinator that pays for its unfolding**: unfolding is paid
for, and conversely every call of `f X` that finishes induces the same call of
`X`, finishing at a strictly greater cost. So `X v` finishes exactly when
`(f X) v` does, with the same result. -/
def FixComb (Y : Tree) : Prop :=
  UnfoldPays Y ∧
  ∀ f X, Eval Y f X → ∀ fx, Eval f X fx → ∀ v r m, EvalC fx v r m → ∃ n, EvalC X v r n ∧ m < n

theorem FixComb.unfoldPays {Y : Tree} (h : FixComb Y) : UnfoldPays Y := h.1

/-- The constant `K Ω` (with `Ω = fixD idL`) pays for its unfolding vacuously:
its result never finishes. -/
theorem kOmega_unfoldPays : UnfoldPays (.fork .leaf (fixD idL)) := by
  refine ⟨fun f => ⟨_, .k _ _⟩, fun f X hX v r n h => ?_⟩
  have e := hX.det (.k _ _)
  subst e
  exact absurd (h.eval.evalD.disp.choose_spec) (fixD_idL_diverges _ _ _)

/-- **…but it is not a fixed-point combinator**: on `f = K △`, the call
`(f X) v` finishes and `X v` does not. -/
theorem kOmega_not_fixComb : ¬ FixComb (.fork .leaf (fixD idL)) := by
  rintro ⟨_, hfold⟩
  obtain ⟨n, h, _⟩ := hfold (.fork .leaf .leaf) _ (.k _ _) .leaf (.k _ _) .leaf _ 1 (.leaf _)
  exact fixD_idL_diverges _ _ _ h.eval.evalD.disp.choose_spec

/-- **The combinator of `Tree.Guarded` is a fixed-point combinator that pays
for its unfolding.** -/
theorem fixT_fixComb : FixComb fixT := by
  refine ⟨⟨fun f => ⟨_, fixT_eval f⟩, fun f X hX v r n h => ?_⟩, fun f X hX fx hfx v r m h => ?_⟩
  · have e := hX.det (fixT_eval f)
    subst e
    obtain ⟨fx, m, h1, h2, h3⟩ := fixT_unfold h
    exact ⟨fx, m, h1, h2, h3⟩
  · have e := hX.det (fixT_eval f)
    subst e
    obtain ⟨n, hn⟩ := (fixT_fold hfx h.eval).cost
    obtain ⟨fx', m', h1, h2, h3⟩ := fixT_unfold hn
    have e1 := h1.det hfx
    subst e1
    obtain ⟨_, e2⟩ := h2.det h
    exact ⟨n, hn, by omega⟩

/-- The type `(T ⊸ T) ⊸ T` at `T = data ⊸ data`. -/
def fixTy : CopyTyped.Ty :=
  .arr (.arr (.arr .data .data) (.arr .data .data)) (.arr .data .data)

/-- The identity realizes `T ⊸ T` with potential zero, at every `T`. -/
theorem idTr_real (T : CopyTyped.Ty) : CopyTyped.Real (.arr T T) 0 CopyTyped.idTr :=
  fun m v hv => ⟨v, 0, m, id_affine v, hv, by omega⟩

theorem evalS_eval {a b r : Tree} {k : Nat} (h : EvalS a b r k) : Eval a b r := by
  obtain ⟨_, hc⟩ := CopyTyped.evalS_evalC h
  exact hc.eval

/-- A tree that pays for its unfolding gives, on the identity, a tree with no
finishing call on a leaf: each call would be paid for by a cheaper call of
the same tree. -/
theorem unfoldPays_id {Y X : Tree} (hfix : UnfoldPays Y) (hX : Eval Y CopyTyped.idTr X) :
    ∀ c r, ¬ EvalC X .leaf r c := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro r h
    obtain ⟨fx, m, h1, h2, h3⟩ := hfix.2 _ X hX .leaf r c h
    have e := h1.det (evalS_eval (id_affine X))
    subst e
    exact ih m h3 r h2

/-- **No realizer of `((data ⊸ data) ⊸ (data ⊸ data)) ⊸ (data ⊸ data)` in
the affine discipline pays for its unfolding.** Applied to the identity it
would give a tree that finishes on a leaf (realizers of `data ⊸ data`
terminate) and has no finishing call there (`unfoldPays_id`). -/
theorem no_real_unfoldPays {Y : Tree} {n : Nat} (hY : CopyTyped.Real fixTy n Y) :
    ¬ UnfoldPays Y := by
  intro hfix
  obtain ⟨X, k, m', hX, hR, _⟩ := hY 0 _ (idTr_real _)
  obtain ⟨r, k2, m2, hr, _, _⟩ := hR 0 .leaf trivial
  obtain ⟨c, hc⟩ := CopyTyped.evalS_evalC hr
  exact unfoldPays_id hfix (evalS_eval hX) c r hc

/-- So none is a fixed-point combinator. -/
theorem no_real_fixComb {Y : Tree} {n : Nat} (hY : CopyTyped.Real fixTy n Y) : ¬ FixComb Y :=
  fun h => no_real_unfoldPays hY h.1

/-- **The compiled value of no closed typed program of type
`((data ⊸ data) ⊸ (data ⊸ data)) ⊸ (data ⊸ data)` pays for its unfolding.** -/
theorem no_typed_unfoldPays {p : CopyTyped.Tm Empty} (h : CopyTyped.Typed CopyTyped.Γ0 p fixTy)
    {P : Tree} {k0 : Nat} (hc : EvS ρ0 p.compile P k0) : ¬ UnfoldPays P := by
  obtain ⟨P', k0', m, hP', hR, _⟩ := h.sound ρ0 (fun e => nomatch e) (fun e => nomatch e)
  obtain ⟨e, _⟩ := CopyTyped.evS_det hc hP'
  subst e
  exact no_real_unfoldPays hR

theorem no_typed_fixComb {p : CopyTyped.Tm Empty} (h : CopyTyped.Typed CopyTyped.Γ0 p fixTy)
    {P : Tree} {k0 : Nat} (hc : EvS ρ0 p.compile P k0) : ¬ FixComb P :=
  fun hf => no_typed_unfoldPays h hc hf.1

/-- The type `(T ⊸ T) ⊸ T` at `T = data j ⊸ data j`, in the volume discipline
of `Tree.CopyIter`, which has iteration. -/
def fixTyV (j : Nat) : CopyIter.Ty :=
  .arr (.arr (.arr (.data j) (.data j)) (.arr (.data j) (.data j))) (.arr (.data j) (.data j))

theorem idTr_realV (T : CopyIter.Ty) : CopyIter.Real (.arr T T) 0 CopyTyped.idTr :=
  fun m v hv => ⟨v, _, 0, 0, m, Expr.idTr_evalU v, hv, by omega⟩

/-- **Nor does any realizer of `fixTyV j` in the volume discipline**, although
that discipline iterates (`Tree.CopyIter.iter_real`): its realizers still
terminate. -/
theorem no_realV_unfoldPays {Y : Tree} {j n : Nat} (hY : CopyIter.Real (fixTyV j) n Y) :
    ¬ UnfoldPays Y := by
  intro hfix
  obtain ⟨X, _, _, _, m', hX, hR, _⟩ := hY 0 _ (idTr_realV _)
  obtain ⟨r, _, _, _, _, hr, _, _⟩ := hR (j * size .leaf) .leaf (Nat.le_refl _)
  exact unfoldPays_id hfix hX.eval _ r hr.evalC

theorem no_realV_fixComb {Y : Tree} {j n : Nat} (hY : CopyIter.Real (fixTyV j) n Y) :
    ¬ FixComb Y :=
  fun h => no_realV_unfoldPays hY h.1

/-! ## A two-resource box, and Löb's rule at each grade -/

/-- `f a` finishes with `r` on disp's evaluator within `n` steps and `k`
copies. -/
def Within (n k : Nat) (f a r : Tree) : Prop :=
  ∃ n' k', EvalDisp f a r n' ∧ EvalDS f a r k' ∧ n' ≤ n ∧ k' ≤ k

theorem Within.mono {n k n' k' : Nat} {f a r : Tree} (h : Within n k f a r) (hn : n ≤ n')
    (hk : k ≤ k') : Within n' k' f a r := by
  obtain ⟨n0, k0, h1, h2, l1, l2⟩ := h
  exact ⟨n0, k0, h1, h2, by omega, by omega⟩

/-- **The graded box**, in the partial-correctness reading: every call of `f`
on an argument satisfying `A` that finishes within `n` steps and `k` copies
returns a result satisfying `B`. It mentions runs and never asserts that one
exists. -/
def GBox (A : Tree → Prop) (B : Tree → Tree → Prop) (n k : Nat) (f : Tree) : Prop :=
  ∀ a r, A a → Within n k f a r → B a r

theorem GBox.mono {A : Tree → Prop} {B : Tree → Tree → Prop} {n k n' k' : Nat} {f : Tree}
    (h : GBox A B n' k' f) (hn : n ≤ n') (hk : k ≤ k') : GBox A B n k f :=
  fun a r ha hw => h a r ha (hw.mono hn hk)

theorem _root_.TreeCalculus.Tree.EvalDS.evalD {a b r : Tree} {k : Nat} (h : EvalDS a b r k) :
    EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ ih => exact .sk ih
  | s _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem dStep_ge (G : Tree) : 17 ≤ dStep G := by unfold dStep; split <;> omega
theorem dCopy_ge (G : Tree) : 18 ≤ dCopy G := by unfold dCopy; split <;> omega

/-- One unfolding inside a budget, for `step` not written as a constant function: a
run of the fixed point within `(n, k)` is a run of `step` on it and a run of the
result within `(n - 17, k - 18)`. -/
theorem fixD_within {step x r : Tree} {n k : Nat} (hs : isKLit step = false)
    (h : Within n k (fixD step) x r) :
    ∃ G, EvalD step (fixD step) G ∧ 17 ≤ n ∧ 18 ≤ k ∧ Within (n - 17) (k - 18) G x r := by
  obtain ⟨n', k', h1, h2, l1, l2⟩ := h
  obtain ⟨G, n1, n2, hG, hx, e⟩ := (fixD_disp_iff hs).1 h1
  obtain ⟨G', k1, k2, hG', hx', e'⟩ := (fixD_ds_iff hs).1 h2
  have eG : G' = G := hG'.evalD.det hG.evalD
  subst eG
  have := dStep_ge G'
  have := dCopy_ge G'
  exact ⟨G', hG.evalD, by omega, by omega, n2, k2, hx, hx', by omega, by omega⟩

/-- **Graded Löb, with the exact shift.** Let `F`, not written as a constant
function (`isKLit F = false`), turn every tree whose box
holds at a grade `(n, k)` into one whose box holds at the same grade, but only
at grades with `n + 17 ≤ N` and `k + 18 ≤ K`. Then the box of `fixD F` holds
at `(N, K)`. The later is paid by the unfolding, in both resources at once:
17 steps and 18 copies. -/
theorem glob {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree} (hs : isKLit F = false)
    {N K : Nat}
    (hF : ∀ n k X, n + 17 ≤ N → k + 18 ≤ K → GBox A B n k X →
      ∃ G, EvalD F X G ∧ GBox A B n k G) :
    GBox A B N K (fixD F) := by
  have key : ∀ n, n ≤ N → ∀ k, k ≤ K → GBox A B n k (fixD F) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn k hk a r ha hw
      obtain ⟨G, hG, l1, l2, hw'⟩ := fixD_within hs hw
      have hX := ih (n - 17) (by omega) (by omega) (k - 18) (by omega)
      obtain ⟨G', hG', hbox⟩ := hF (n - 17) (k - 18) _ (by omega) (by omega) hX
      have e : G' = G := hG'.det hG
      subst e
      exact hbox a r ha hw'
  exact key N (Nat.le_refl _) K (Nat.le_refl _)

/-- **Löb's rule at every grade**: if `F`, not written as a constant function,
preserves the box at every grade,
the box of its fixed point holds at every grade. -/
theorem glob_all {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree} (hs : isKLit F = false)
    (hF : ∀ n k X, GBox A B n k X → ∃ G, EvalD F X G ∧ GBox A B n k G) (N K : Nat) :
    GBox A B N K (fixD F) :=
  glob hs fun n k X _ _ => hF n k X

/-- **Löb's rule paid in copies alone.** If `F`, not written as a constant
function, preserves the box at every
step budget and at copy budgets `k` with `k + 18 ≤ K`, the box of its fixed
point holds at copy budget `K` and every step budget. -/
theorem glob_copies {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree}
    (hs : isKLit F = false) {K : Nat}
    (hF : ∀ n k X, k + 18 ≤ K → GBox A B n k X → ∃ G, EvalD F X G ∧ GBox A B n k G) (N : Nat) :
    GBox A B N K (fixD F) :=
  glob hs fun n k X _ hk => hF n k X hk

/-- **Below the price of one unfolding the box is empty**: with fewer than 18
steps or 18 copies, the box of `fixD F` holds with no premise, for every `F`
not written as a constant function, since no run of it fits
(`fixD_price`). -/
theorem glob_below {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree} (hs : isKLit F = false)
    {N K : Nat} (hNK : N < 18 ∨ K < 18) : GBox A B N K (fixD F) := by
  rintro a r _ ⟨n', k', h1, h2, l1, l2⟩
  have := fixD_price hs h1 h2
  omega

/-! ## The box that cashes the claim: Löb fails at every grade -/

/-- The total box: on every argument satisfying `A`, `f` finishes within `n`
steps and `k` copies with a result satisfying `B`. -/
def TBox (A : Tree → Prop) (B : Tree → Tree → Prop) (n k : Nat) (f : Tree) : Prop :=
  ∀ a, A a → ∃ r, Within n k f a r ∧ B a r

/-- **Löb's rule fails for the total box, at every grade.** The identity
preserves the total box at every grade (and so in its shifted form too), and
the box of its fixed point holds at no grade, since `fixD idL` never finishes. -/
theorem tbox_lob_fails :
    (∀ n k X, TBox (fun _ => True) (fun _ _ => True) n k X →
      ∃ G, EvalD idL X G ∧ TBox (fun _ => True) (fun _ _ => True) n k G)
    ∧ ∀ N K, ¬ TBox (fun _ => True) (fun _ _ => True) N K (fixD idL) := by
  refine ⟨fun n k X h => ⟨X, (idL_eval X).evalD, h⟩, fun N K h => ?_⟩
  obtain ⟨r, ⟨n', _, h1, _⟩, _⟩ := h .leaf trivial
  exact fixD_idL_diverges n' _ _ h1

/-! ## Provability for a checker tree -/

/-- **Graded provability.** `φ` is provable for the checker `chk` within `n`
steps and `k` copies when some proof `π` makes `chk` accept the pair
`△ φ π`, answering `tt`, within that budget on disp's evaluator. -/
def Prov (chk : Tree) (n k : Nat) (φ : Tree) : Prop :=
  ∃ π, Within n k chk (.fork φ π) tt

theorem Prov.mono {chk φ : Tree} {n k n' k' : Nat} (h : Prov chk n k φ) (hn : n ≤ n')
    (hk : k ≤ k') : Prov chk n' k' φ :=
  let ⟨π, hw⟩ := h; ⟨π, hw.mono hn hk⟩

/-- The checker that runs the claim on the proof: claims are programs, a proof
is an input on which the claim answers `tt`. It is the triage closure
`△ (△ △ △) I`, which on `△ φ π` runs `I φ` and then `φ π`. -/
def runChk : Tree := .fork (.fork .leaf .leaf) idL

/-- The checker costs two steps and one copy over the claim's run. -/
theorem runChk_iff {φ π r : Tree} {n k : Nat} :
    Within n k runChk (.fork φ π) r ↔ 2 ≤ n ∧ 1 ≤ k ∧ Within (n - 2) (k - 1) φ π r := by
  constructor
  · rintro ⟨n', k', h1, h2, l1, l2⟩
    cases h1 with
    | tfork h11 h12 =>
      cases h2 with
      | tfork h21 h22 =>
        obtain ⟨e1, f1⟩ := h11.det (idL_eval φ)
        obtain ⟨e2, f2⟩ := EvalDS.det h21 (idL_ds φ)
        subst e1 e2 f1 f2
        exact ⟨by omega, by omega, _, _, h12, h22, by omega, by omega⟩
  · rintro ⟨l1, l2, n', k', h1, h2, l3, l4⟩
    exact ⟨_, _, .tfork (idL_eval φ) h1, .tfork (idL_ds φ) h2, by omega, by omega⟩

/-- **The graded diagonal lemma for the run checker.** For `F` not written as
a constant function, the diagonal claim `ψ = fixD F` is provable within
`(n, k)` iff `F ψ` evaluates, within `(n1, k1)`, to a claim `G` that is
provable within what is left once `F ψ` and one unfolding are paid:
`n - n1 - dStep G` steps and `k - k1 - dCopy G` copies. -/
theorem prov_diagonal {F : Tree} (hs : isKLit F = false) {n k : Nat} :
    Prov runChk n k (fixD F) ↔ ∃ G n1 k1, EvalDisp F (fixD F) G n1 ∧ EvalDS F (fixD F) G k1 ∧
      n1 + dStep G ≤ n ∧ k1 + dCopy G ≤ k ∧
      Prov runChk (n - n1 - dStep G) (k - k1 - dCopy G) G := by
  constructor
  · rintro ⟨π, hw⟩
    obtain ⟨l1, l2, n', k', h1, h2, l3, l4⟩ := runChk_iff.1 hw
    obtain ⟨G, n1, n2, hG, hx, e⟩ := (fixD_disp_iff hs).1 h1
    obtain ⟨G', k1, k2, hG', hx', e'⟩ := (fixD_ds_iff hs).1 h2
    have eG : G' = G := hG'.evalD.det hG.evalD
    subst eG
    refine ⟨G', n1, k1, hG, hG', by omega, by omega, π, runChk_iff.2 ⟨?_, ?_, n2, k2, hx, hx', ?_, ?_⟩⟩
    all_goals omega
  · rintro ⟨G, n1, k1, hG, hG', l1, l2, π, hw⟩
    obtain ⟨l3, l4, n2, k2, h1, h2, l5, l6⟩ := runChk_iff.1 hw
    refine ⟨π, runChk_iff.2 ⟨?_, ?_, _, _, (fixD_disp_iff hs).2 ⟨G, n1, n2, hG, h1, rfl⟩,
      (fixD_ds_iff hs).2 ⟨G, k1, k2, hG', h2, rfl⟩, ?_, ?_⟩⟩
    all_goals have := dStep_ge G; have := dCopy_ge G; omega

end GradedLob
end Tree
end TreeCalculus
