/-
# disp's count as the clock: the fixed point's exact unfolding, and Löb on the count

`Disp.slob_disp` and `GuardedTripos.lob_piD` already make disp's step count the
clock of a guarded predicate: at stage `n`, a function is correct on its runs
of at most `n` counted steps (`SType.piD`), later is the index shift, and the
Löb rule holds, realized by the fixed point `fixOf`, because one unfolding costs
at least one counted step (`fixT_unfold_disp`). `Total.fixT_fold_disp` bounds
the unfolding above by `fixOverhead = 33`. This module makes the unfolding exact
and uses it.

**The exact unfolding.** For `f` not written as a constant function (the
condition `hf` of every theorem below that names `13` or `14`), a run of
`fixOf f` on `v` is exactly a run of `f` on the fixed point, giving `fx` in
`k1` counted steps, followed by the call `fx v` in `k2`, in `k1 + k2 + 14` in
all; or, when `fx` is a written constant function `△ △ r`, by nothing, in
`k1 + 13`: the K-discard skips the identity's dispatch and the call
(`fixOf_cost`). When `f` is itself a written constant function `△ △ g`, the
overhead is much smaller: `3` in all when `g` is `△ △ w`, and `4` beyond the
call `g v` otherwise (`fixOf_cost_K`). The constants come from derivations built by a small tactic,
`disp_run`, which tries disp's rules in order; the builder inside `ω` takes ten
steps (`bld_eval`). **Löb on the count** (`lob_count`, for such `f`): to show that every run
of the fixed point satisfies a postcondition `Q a r j`, which may read the
count `j`, it is enough to show it for every way the unfolded program can
finish in exactly `n` steps, assuming it of every run of the fixed point of
fewer than `n` steps. It is strong induction on disp's count with the unfolding
substituted; later is one counted step.

**The model Nat eliminator, exactly.** Its run on `n` is its body's, sixteen
steps more (`natElim_unfold`); on `0` it answers the base in `17`
(`natElim_cost_zero`); on `succ k` it costs `kc s a + 19` when the step's value
`s k` is a written constant function, which answers without the recursive
call, and `kc s a + t + c + 19` otherwise, with `t` the recursive call's count
and `c` the step's application to its answer (`natElim_cost_succ`). So the
copying eliminator costs `19 n + 17` on `n` (`natElim_succArm_cost`), the
counterexample of `FormWalk2` answers on `2` in `22` (`natElim_divArm_cost`),
and two arms whose values answer `w` on every hypothesis in one step cost `19`
and `20 n + 37` on `n + 1` (`natElim_lazy_strict`): the K-discard's saving is
the whole recursive call, unbounded, and depends on how the arm is written.
`natElim_count_ge` is a lower bound proved by `lob_count`: if the step's value
on a natural is never a written constant function, every run on `n` costs at
least `19 |n| + 17`, whether or not the arms finish (induction on `n` would
prove it as well; it is here to exercise `lob_count`).

**The bridge to `GPred`.** `costPred Q` is a guarded predicate of
`GuardedTripos` whose stage is disp's count: at stage `n`, a function every run
of which within `n` counted steps satisfies `Q`. Its index shift at `n + 1` is
the predicate at `n` (`shift_costPred`); for a postcondition that does not read
the count it is `GPred.piDPred` (`costPred_eq_piD`), so the tripos's Löb rule
holds for it, realized by `fixT` (`lob_costPred`).

* `disp_run`, `EvalDisp.cast'`      building disp derivations with the count left open
* `bldT`, `bld_eval`, `omega_omega`, `fix_head`   the pieces of one unfolding, with counts
* `fixOf_fold_exact`, `fixOf_fold_exactK`, **`fixOf_cost`**   **for `f` not written as a
                                    constant function, the unfolding of the fixed point costs
                                    exactly `14` (or `13` through the K-discard)**
* `fixOf_cost_K`                    for `f = △ △ g`: `3`, or `4` beyond the call
* **`lob_count`**                   Löb induction on disp's count, the unfolding exact
* `natElimStep_disp`, `natElim_unfold`, `natElim_cost_zero`, **`natElim_cost_succ`**   **the
                                    model Nat eliminator's exact count**
* `natT`, `natElim_succArm_cost`, `natElim_divArm_cost`   `19 n + 17`; `22` on the
                                    counterexample
* `lazyArm`, `strictArm`, **`natElim_lazy_strict`**   the K-discard's saving is unbounded and
                                    depends on how the arm is written
* `natLen`, `natElim_count_ge`      a lower bound by `lob_count`
* `costPred`, `shift_costPred`, `costPred_eq_piD`, `lob_costPred`   disp's count as the stage
                                    of a `GPred`

Not proved here. The constants are for this repository's `fixOf` (`Guarded`),
not disp's `fix` (`lib/prelude.disp`), whose count is not modelled; nor is
`fixD` of `SymMachine`. `fixOf_cost` requires that `f` not be written as a
constant function; that case, where the fixed point ignores itself, has its own
law (`fixOf_cost_K`), and `lob_count` is stated only for the first. `lob_count` is a proof principle about the fixed point itself, not a
rule uniform in the function as `slob_disp` is: there is no uniform Löb rule
here for postconditions that read the count, and none is realized by a tree.
The stage of `costPred` is disp's count only for the runs the predicate speaks
about; `GEnt` runs its realizers with `Eval`, uncounted, so `lob_costPred` says
nothing about the cost of `fixT` itself. No later of `c > 1` steps is defined:
since, for `f` not written as a constant function, every unfolding costs at
least `13` steps, a rule letting the step overrun its budget by a fixed number
of steps should still hold for such `f`, but it is
neither stated nor proved.
Guarded predicates are closed downwards in the stage, so they speak of safety
(every run within `n` steps is good, including lower bounds and exact counts of
runs that finish); termination within a budget is not of that form and is not
proved by these rules (`Total.fix_total_cost` proves it by induction).
-/
import TreeCalculus.LaterStep
import TreeCalculus.GuardedTripos

namespace TreeCalculus
namespace Tree
namespace LaterClock
open Expr FormWalk FormWalk2 LaterStep

/-! ## Building disp derivations -/

theorem EvalDisp.cast' {a b r : Tree} {n m : Nat} (h : EvalDisp a b r n) (e : n = m) :
    EvalDisp a b r m := e ▸ h

/-- Builds a derivation of disp's evaluator on a goal whose function and
argument are known up to hypotheses, with the count left open: the rules are
tried in order, the K-discard before the full S step. -/
syntax "disp_run" : tactic
macro_rules
  | `(tactic| disp_run) => `(tactic| first
      | assumption
      | exact EvalDisp.leaf _
      | exact EvalDisp.stem _ _
      | exact EvalDisp.k _ _
      | exact EvalDisp.tleaf _ _ _
      | (apply EvalDisp.tstem; disp_run)
      | (apply EvalDisp.tfork; disp_run; disp_run)
      | (apply EvalDisp.sk; disp_run)
      | (apply EvalDisp.s; disp_run; (first | assumption | (intro w h; cases h)); disp_run; disp_run))

/-! ## The fixed point's unfolding, exactly -/

/-- The builder inside `ω`: on `w` it builds `λv. w w v`. It does not mention
`f`. -/
def bldT : Tree := lam (ext ρ0 Tree.leaf) (abs selfApp)

theorem omegaOf_eq (f : Tree) : omegaOf f = .fork (.stem (.fork .leaf f)) bldT := rfl

theorem fixOf_eq (f : Tree) :
    fixOf f = .fork (.stem (.fork (.stem (.fork .leaf (omegaOf f))) (.fork .leaf (omegaOf f)))) idS :=
  rfl

/-- `ω` builds the fixed point from itself in ten counted steps. -/
theorem bld_eval (f : Tree) : EvalDisp bldT (omegaOf f) (fixOf f) 10 := by
  rw [omegaOf_eq]; unfold bldT; simp only [lam, abs, selfApp]
  apply EvalDisp.cast'
  · disp_run
  · rfl

theorem bldT_not_K : isKLit bldT = false := rfl

theorem fixOf_not_K (f : Tree) : isKLit (fixOf f) = false := rfl

/-- For `f` not written as a constant function, `ω ω` runs `f` on the fixed point, eleven
counted steps beyond `f`'s run. -/
theorem omega_omega {f fx : Tree} {k1 : Nat} (hf : ∀ g, f ≠ .fork .leaf g)
    (h1 : EvalDisp f (fixOf f) fx k1) : EvalDisp (omegaOf f) (omegaOf f) fx (k1 + 11) := by
  rw [omegaOf_eq]
  refine EvalDisp.cast' (.s (.k _ _) hf (bld_eval f) h1) ?_
  rw [show kc (.fork .leaf f) 1 = 0 from rfl, show kc bldT 10 = 10 from rfl]
  omega

/-- The first branch of the fixed point, on any argument: `ω ω`, one step more. -/
theorem fix_head {f fx v : Tree} {k1 : Nat} (hf : ∀ g, f ≠ .fork .leaf g)
    (h1 : EvalDisp f (fixOf f) fx k1) :
    EvalDisp (.fork (.stem (.fork .leaf (omegaOf f))) (.fork .leaf (omegaOf f))) v fx (k1 + 12) := by
  refine EvalDisp.cast' (.s (.k _ _) (omegaOf_not_K f) (.k _ _) (omega_omega hf h1)) ?_
  simp [kc, isKLit]

/-- **Folding, exactly.** For `f` not written as a constant function: if `f`
on the fixed point gives `fx` in `k1` counted
steps, and `fx`, not a written constant function, gives `r` on `v` in `k2`,
the fixed point gives `r` on `v` in exactly `k1 + k2 + 14`. -/
theorem fixOf_fold_exact {f fx v r : Tree} {k1 k2 : Nat} (hf : ∀ g, f ≠ .fork .leaf g)
    (h1 : EvalDisp f (fixOf f) fx k1) (hfx : ∀ w, fx ≠ .fork .leaf w) (h2 : EvalDisp fx v r k2) :
    EvalDisp (fixOf f) v r (k1 + k2 + 14) := by
  rw [fixOf_eq]
  refine EvalDisp.cast' (.s (fix_head hf h1) hfx (idS_disp v) h2) ?_
  simp [kc, isKLit, idS]
  omega

/-- **Folding, exactly, through the K-discard.** For `f` not written as a
constant function: if `f` on the fixed point is a written constant function
`△ △ w`, the fixed point answers `w` on every argument in exactly `k1 + 13`:
neither the identity nor the call is run. -/
theorem fixOf_fold_exactK {f w v : Tree} {k1 : Nat} (hf : ∀ g, f ≠ .fork .leaf g)
    (h1 : EvalDisp f (fixOf f) (.fork .leaf w) k1) : EvalDisp (fixOf f) v w (k1 + 13) := by
  rw [fixOf_eq]
  refine EvalDisp.cast' (.sk (fix_head hf h1)) ?_
  simp [kc, isKLit]

/-- **The fixed point's unfolding costs disp an exact count.** For `f` not
written as a constant function, a run of the fixed point on `v` is exactly a
run of `f` on the fixed point, giving `fx`, followed by: nothing, `13` steps in
all beyond `f`'s, when `fx` is a written constant function `△ △ r`; the call
`fx v`, `14` steps beyond the two runs, otherwise. -/
theorem fixOf_cost {f v r : Tree} {m : Nat} (hf : ∀ g, f ≠ .fork .leaf g) :
    EvalDisp (fixOf f) v r m ↔ ∃ fx k1, EvalDisp f (fixOf f) fx k1 ∧
      ((fx = .fork .leaf r ∧ m = k1 + 13) ∨
        ((∀ w, fx ≠ .fork .leaf w) ∧ ∃ k2, EvalDisp fx v r k2 ∧ m = k1 + k2 + 14)) := by
  constructor
  · intro h
    obtain ⟨fx, m', hfx, h2, _⟩ := fixT_unfold_disp h
    obtain ⟨k1, h1⟩ := hfx.disp
    refine ⟨fx, k1, h1, ?_⟩
    by_cases hK : ∃ w, fx = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hK
      obtain ⟨rfl, -⟩ := k_inv h2
      exact .inl ⟨rfl, (h.det (fixOf_fold_exactK hf h1)).2⟩
    · have hne : ∀ w, fx ≠ .fork .leaf w := fun w e => hK ⟨w, e⟩
      exact .inr ⟨hne, m', h2, (h.det (fixOf_fold_exact hf h1 hne h2)).2⟩
  · rintro ⟨fx, k1, h1, ⟨rfl, rfl⟩ | ⟨hne, k2, h2, rfl⟩⟩
    · exact fixOf_fold_exactK hf h1
    · exact fixOf_fold_exact hf h1 hne h2

/-- **The unfolding when `f` is itself a written constant function `△ △ g`.**
Then `ω ω` is read off by the K-discard in one step, without building the
fixed point, and the fixed point on `v` answers: `w` in exactly `3` steps when
`g` is a written constant function `△ △ w`; `g v`, in exactly `4` steps beyond
that call, otherwise. With `fixOf_cost` this gives the unfolding's count for
every `f`; the overhead is `13` or `14` only when `f` is not written as a
constant function. -/
theorem fixOf_cost_K {g v r : Tree} {m : Nat} :
    EvalDisp (fixOf (.fork .leaf g)) v r m ↔
      ((g = .fork .leaf r ∧ m = 3) ∨
        ((∀ w, g ≠ .fork .leaf w) ∧ ∃ k2, EvalDisp g v r k2 ∧ m = k2 + 4)) := by
  have hω : EvalDisp (omegaOf (.fork .leaf g)) (omegaOf (.fork .leaf g)) g 1 := by
    rw [omegaOf_eq]
    exact EvalDisp.cast' (.sk (.k _ _)) rfl
  have hhead : EvalDisp (.fork (.stem (.fork .leaf (omegaOf (.fork .leaf g))))
      (.fork .leaf (omegaOf (.fork .leaf g)))) v g 2 :=
    EvalDisp.cast' (.s (.k _ _) (omegaOf_not_K _) (.k _ _) hω) (by simp [kc, isKLit])
  have foldK : ∀ w, g = .fork .leaf w → EvalDisp (fixOf (.fork .leaf g)) v w 3 := by
    rintro w rfl
    rw [fixOf_eq]
    exact EvalDisp.cast' (.sk hhead) (by simp [kc, isKLit])
  have fold : ∀ k2, (∀ w, g ≠ .fork .leaf w) → EvalDisp g v r k2 →
      EvalDisp (fixOf (.fork .leaf g)) v r (k2 + 4) := by
    intro k2 hne h2
    rw [fixOf_eq]
    refine EvalDisp.cast' (.s hhead hne (idS_disp v) h2) ?_
    simp [kc, isKLit, idS]
    omega
  constructor
  · intro h
    obtain ⟨fx, m', hfx, h2, _⟩ := fixT_unfold_disp h
    have e := hfx.det (EvalD.k _ _)
    subst e
    by_cases hK : ∃ w, fx = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hK
      obtain ⟨rfl, -⟩ := k_inv h2
      exact .inl ⟨rfl, (h.det (foldK _ rfl)).2⟩
    · have hne : ∀ w, fx ≠ .fork .leaf w := fun w e => hK ⟨w, e⟩
      exact .inr ⟨hne, m', h2, (h.det (fold m' hne h2)).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, k2, h2, rfl⟩)
    · exact foldK _ rfl
    · exact fold k2 hne h2

/-- **Sol's example**: with `f = △ △ (△ △ w)`, the fixed point answers `w` in
`3` counted steps, not `1 + 13`. -/
example (w v : Tree) : EvalDisp (fixOf (.fork .leaf (.fork .leaf w))) v w 3 :=
  fixOf_cost_K.mpr (.inl ⟨rfl, rfl⟩)

/-! ## Löb on disp's count -/

/-- **Löb induction on disp's count, with the unfolding exact**, for `f` not
written as a constant function. To show that every run of the fixed point
satisfies `Q` (which may mention the run's count),
it is enough to show, at each count `n`, that every way the unfolded program
can finish in exactly `n` counted steps satisfies `Q`, assuming that every run
of the fixed point of fewer than `n` steps does: later is one step of disp's
count. -/
theorem lob_count {f : Tree} (hf : ∀ g, f ≠ .fork .leaf g) (Q : Tree → Tree → Nat → Prop)
    (h : ∀ n, (∀ a r j, EvalDisp (fixOf f) a r j → j < n → Q a r j) →
      ∀ fx k1, EvalDisp f (fixOf f) fx k1 →
        (∀ a w, fx = .fork .leaf w → n = k1 + 13 → Q a w n) ∧
        (∀ a r k2, (∀ w, fx ≠ .fork .leaf w) → EvalDisp fx a r k2 → n = k1 + k2 + 14 → Q a r n)) :
    ∀ a r j, EvalDisp (fixOf f) a r j → Q a r j := by
  intro a r j
  induction j using Nat.strongRecOn generalizing a r with
  | _ j ih =>
    intro hj
    obtain ⟨fx, k1, h1, hc⟩ := (fixOf_cost hf).mp hj
    have hQ := h j (fun a' r' j' h' hlt => ih j' hlt a' r' h') fx k1 h1
    rcases hc with ⟨e, hm⟩ | ⟨hne, k2, h2, hm⟩
    · exact hQ.1 a r e hm
    · exact hQ.2 a r k2 hne h2 hm

/-! ## The model Nat eliminator, exactly -/

theorem natElimStep_disp (z s X : Tree) : EvalDisp (natElimStep z s) X (natBody z s X) 2 := by
  unfold natElimStep natBody
  apply EvalDisp.cast'
  · disp_run
  · simp [kc, isKLit]

theorem natElimStep_not_K (z s : Tree) : ∀ g, natElimStep z s ≠ .fork .leaf g := by
  intro g h; cases h

theorem natBody_not_K (z s X : Tree) : ∀ w, natBody z s X ≠ .fork .leaf w := by
  intro w h; cases h

/-- The unfolding of the eliminator: its run on `n` is the body's, `16` counted
steps more. -/
theorem natElim_unfold {z s n r : Tree} {j : Nat} :
    EvalDisp (natElimT z s) n r j ↔ ∃ k2, EvalDisp (natBody z s (natElimT z s)) n r k2 ∧ j = k2 + 16 := by
  rw [show natElimT z s = fixOf (natElimStep z s) from rfl, fixOf_cost (natElimStep_not_K z s)]
  constructor
  · rintro ⟨fx, k1, h1, hc⟩
    obtain ⟨rfl, rfl⟩ := h1.det (natElimStep_disp z s _)
    rcases hc with ⟨e, -⟩ | ⟨-, k2, h2, rfl⟩
    · exact absurd e (natBody_not_K z s _ r)
    · exact ⟨k2, h2, by omega⟩
  · rintro ⟨k2, h2, rfl⟩
    exact ⟨_, 2, natElimStep_disp z s _, .inr ⟨natBody_not_K z s _, k2, h2, by omega⟩⟩

/-- **On zero, the eliminator answers the base in `17` counted steps.** -/
theorem natElim_cost_zero {z s r : Tree} {j : Nat} :
    EvalDisp (natElimT z s) .leaf r j ↔ r = z ∧ j = 17 := by
  rw [natElim_unfold]
  constructor
  · rintro ⟨k2, h2, rfl⟩
    have h2' : EvalDisp (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) (natElimT z s))))
        .leaf r k2 := h2
    cases h2'
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, .tleaf _ _ _, rfl⟩

/-- **On a successor, the eliminator's exact count.** On `succ k`, the step
gives `g` on `k` in `a` counted steps. If `g` is a written constant function
`△ △ r`, the eliminator answers `r` in `kc s a + 19`, and the recursive call is
not run. Otherwise the recursive call gives `ih` in `t`, `g` gives `r` on `ih`
in `c`, and the eliminator answers `r` in exactly `kc s a + t + c + 19`. -/
theorem natElim_cost_succ {z s k r : Tree} {j : Nat} :
    EvalDisp (natElimT z s) (succT k) r j ↔ ∃ g a, EvalDisp s k g a ∧
      ((g = .fork .leaf r ∧ j = kc s a + 19) ∨
        ((∀ w, g ≠ .fork .leaf w) ∧ ∃ ih t c, EvalDisp (natElimT z s) k ih t ∧
          EvalDisp g ih r c ∧ j = kc s a + t + c + 19)) := by
  rw [natElim_unfold]
  constructor
  · rintro ⟨k2, h2, rfl⟩
    have h2' : EvalDisp (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) (natElimT z s))))
        (.fork .leaf k) r k2 := h2
    cases h2' with
    | tfork h3 h4 =>
      obtain ⟨rfl, rfl⟩ := k_inv h3
      cases h4 with
      | sk h5 => exact ⟨_, _, h5, .inl ⟨rfl, by omega⟩⟩
      | s h5 hne h6 h7 =>
        refine ⟨_, _, h5, .inr ⟨hne, _, _, _, h6, h7, ?_⟩⟩
        simp only [kc, fixOf_not_K, natElimT]
        simp
        omega
  · rintro ⟨g, a, h5, ⟨rfl, rfl⟩ | ⟨hne, ih, t, c, h6, h7, rfl⟩⟩
    · exact ⟨_, .tfork (.k _ _) (.sk h5), by omega⟩
    · refine ⟨_, .tfork (.k _ _) (.s h5 hne h6 h7), ?_⟩
      simp only [kc, fixOf_not_K, natElimT]
      simp
      omega

/-- disp's numeral `n`. -/
def natT : Nat → Tree
  | 0 => .leaf
  | n + 1 => .fork .leaf (natT n)

/-- **The copying eliminator costs `19 n + 17`.** With the arms `zero` and
`{_, ih} => succ ih`, on the numeral `n` the eliminator answers `n` in exactly
`19 n + 17` counted steps. -/
theorem natElim_succArm_cost (n : Nat) :
    EvalDisp (natElimT .leaf succArm) (natT n) (natT n) (19 * n + 17) := by
  induction n with
  | zero => exact natElim_cost_zero.mpr ⟨rfl, rfl⟩
  | succ n ih =>
    refine natElim_cost_succ.mpr ⟨Tree.stem Tree.leaf, 1, EvalDisp.k _ _,
      .inr ⟨(fun w e => by cases e), _, _, 0, ih, EvalDisp.stem _ _, ?_⟩⟩
    simp [kc, isKLit, succArm]
    omega

/-- **The counterexample's count**: on `2`, with the step `divArm`, the
eliminator answers `△` in `22` counted steps, though its recursive call on `1`
never finishes. -/
theorem natElim_divArm_cost : EvalDisp (natElimT .leaf divArm) twoD .leaf 22 :=
  natElim_cost_succ.mpr ⟨_, 3, divArm_one, .inl ⟨rfl, by simp [kc, isKLit, divArm]⟩⟩

/-- `{_} => K w`: the step's value on every `k` is the written constant
function `△ △ w`. -/
def lazyArm (w : Tree) : Tree := .fork .leaf (.fork .leaf w)

/-- `{_} => S (K (K w)) △`: the step's value on every `k` answers `w` on every
argument, as `K w` does, but is not written as a constant function. -/
def strictArm (w : Tree) : Tree := .fork .leaf (constS w)

/-- **The K-discard's saving is unbounded, and depends on how the arm is
written.** The two arms give, on every `k`, functions that answer `w` on every
hypothesis in one step. With the first, the eliminator answers `w` on every
successor in `19` counted steps, without the recursive call; with the second,
on the numeral `n + 1` it answers `w` in `20 n + 37`. -/
theorem natElim_lazy_strict (z w : Tree) :
    (∀ k, EvalDisp (natElimT z (lazyArm w)) (succT k) w 19) ∧
      ∀ n, EvalDisp (natElimT z (strictArm w)) (natT (n + 1)) w (20 * n + 37) := by
  refine ⟨fun k => natElim_cost_succ.mpr ⟨_, 1, .k _ _, .inl ⟨rfl, by simp [kc, isKLit, lazyArm]⟩⟩, ?_⟩
  have key : ∀ n, ∃ r, EvalDisp (natElimT z (strictArm w)) (natT n) r (20 * n + 17) := by
    intro n
    induction n with
    | zero => exact ⟨z, natElim_cost_zero.mpr ⟨rfl, rfl⟩⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨w, natElim_cost_succ.mpr ⟨_, 1, .k _ _, .inr ⟨constS_not_K w, r, _, 1, hr,
        constS_eval w r, ?_⟩⟩⟩
      simp [kc, isKLit, strictArm]
      omega
  intro n
  obtain ⟨r, hr⟩ := key n
  refine natElim_cost_succ.mpr ⟨_, 1, .k _ _, .inr ⟨constS_not_K w, r, _, 1, hr,
    constS_eval w r, ?_⟩⟩
  simp [kc, isKLit, strictArm]

/-- The length of a numeral. -/
def natLen : Tree → Nat
  | .fork .leaf n => natLen n + 1
  | _ => 0

/-- **A lower bound on disp's count, by Löb on the count.** If the step's value
on a natural is never a written constant function (so the K-discard never
skips the recursive call), every run of the eliminator on a natural `n` costs
at least `19 |n| + 17` counted steps, whatever the arms do and whether or not
they finish. -/
theorem natElim_count_ge {z s : Tree}
    (hs : ∀ k g a, IsNat k → EvalDisp s k g a → ∀ w, g ≠ .fork .leaf w) :
    ∀ n r j, EvalDisp (natElimT z s) n r j → IsNat n → 19 * natLen n + 17 ≤ j := by
  refine lob_count (natElimStep_not_K z s) _ ?_
  intro n ih fx k1 h1
  obtain ⟨rfl, rfl⟩ := h1.det (natElimStep_disp z s _)
  refine ⟨fun a w e => absurd e (natBody_not_K z s _ w), fun a r k2 _ h2 hn ha => ?_⟩
  have h2' : EvalDisp (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) (natElimT z s))))
      a r k2 := h2
  cases ha with
  | zero => cases h2'; simp [natLen]; omega
  | @succ k hk =>
    cases h2' with
    | tfork h3 h4 =>
      obtain ⟨rfl, rfl⟩ := k_inv h3
      cases h4 with
      | sk h5 => exact absurd rfl (hs k _ _ hk h5 _)
      | @s _ _ _ _ _ _ n1 n2 n3 h5 _ h6 _ =>
        have hkc : kc (natElimT z s) n2 = n2 := by simp [kc, fixOf_not_K, natElimT]
        have := ih k _ n2 h6 (by omega) hk
        simp only [natLen]
        omega

/-! ## The bridge to `GPred` -/

/-- **A guarded predicate whose stage is disp's count.** At stage `n`, a
function `F` is a realizer when every run `F a` that disp finishes within `n`
counted steps satisfies `Q a r j`, where `j` is the run's count. -/
def costPred (Q : Tree → Tree → Nat → Prop) : GPred Unit :=
  ⟨fun _ n F => ∀ a r j, EvalDisp F a r j → j ≤ n → Q a r j, fun h a r j hr hj => h a r j hr (by omega)⟩

/-- **Later is one step of disp's count**: `GPred`'s index shift of a
`costPred`, at stage `n + 1`, is the predicate at stage `n`. -/
theorem shift_costPred (Q : Tree → Tree → Nat → Prop) (n : Nat) (F : Tree) :
    (GPred.shift (costPred Q)).P () (n + 1) F ↔ (costPred Q).P () n F := by
  constructor
  · intro h; exact h n (Nat.lt_succ_self n)
  · intro h m hm; exact (costPred Q).mono_le (Nat.le_of_lt_succ hm) h

/-- With a postcondition that does not read the count, a `costPred` is a
dependent function type of `SType.piD`. -/
theorem costPred_eq_piD (A : Tree → Prop) (D : Tree → Tree → Prop) :
    costPred (fun a r _ => A a → D a r) =
      GPred.piDPred (fun _ => SType.ofPred A) (fun _ a => SType.ofPred (D a)) := by
  have key : ∀ n F, (costPred (fun a r _ => A a → D a r)).P () n F ↔
      (GPred.piDPred (fun _ => SType.ofPred A) (fun _ a => SType.ofPred (D a))).P () n F := by
    intro n F
    constructor
    · intro h j hj a ha r m hm hmj
      exact h a r m hm (by omega) ha
    · intro h a r j hr hj ha
      exact h n (Nat.le_refl n) a ha r j hr hj
  cases hc : costPred (fun a r _ => A a → D a r) with
  | mk P mono =>
    cases hp : GPred.piDPred (fun _ => SType.ofPred A) (fun _ a => SType.ofPred (D a)) with
    | mk P' mono' =>
      have : P = P' := by
        funext x n F
        cases x
        have := key n F
        rw [hc, hp] at this
        exact propext this
      subst this
      rfl

/-- **The Löb rule of the tripos, at disp's count**, for postconditions that do
not read the count (`GPred.lob_piD`, realized by `fixT`). -/
theorem lob_costPred (A : Tree → Prop) (D : Tree → Tree → Prop) :
    GEnt (GPred.imp (GPred.shift (costPred (fun a r _ => A a → D a r))) (costPred (fun a r _ => A a → D a r)))
      (costPred (fun a r _ => A a → D a r)) := by
  rw [costPred_eq_piD]
  exact GPred.lob_piD _ _

end LaterClock
end Tree
end TreeCalculus
