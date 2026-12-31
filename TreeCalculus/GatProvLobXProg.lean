/-
# The checker of the sized provability system as a tree

`GatProvLobXSys` checks proofs with a Lean function `gpwChk`. Here the same
checker is a first-order program of `Tree.FO` (`Programs`), compiled by
`GatRun`'s computable compiler into a closed tree `gpwCT`, with an exact
characterization: for every axiom-scheme tree `Ax`, grade `kN`, candidate proof
`t` (any tree) and sentence `s`,

  `Eval gpwCT (△ Ax (△ kN (△ t s))) tt ↔ ∃ c, GpwChkR Ax △ t s c ∧ c ≤ gpwVal kN`

(`gpwCT_tt`), it answers `ff` otherwise (`gpwCT_ff`), and it always answers
(`gpwCT_total`). So bounded provability, and with it the box, is a statement
about this one tree: `gpwPrv Ax k s ↔ ∃ t, Eval gpwCT (△ Ax (△ ⌜k⌝ (△ t s))) tt`
(`gpwPrv_iff_CT`), and `gpwTrue Ax (gpwBox kN f x)` holds exactly when `f x`
evaluates to some `c` and `gpwCT` accepts some proof of `c` within `kN`
(`gpwBox_true_CT`).

**The program** `gpwProg` has twenty-one functions (indexed 0 to 20): equality of trees (`gtEqF`
of `GatTree`, function 0), binary increment, addition and size (`gpwInc`,
`gpwAdd`, `gpwSizeB`, with `gpwVal` of the result the intended number), the
zero test and the comparisons `≤`, `<` of binary numerals by value
(`gpwLL`), the fuel-bounded evaluator `Tree.ap` with unary fuel (function 7,
`gpwAp_run`), lookup of a hypothesis, the conclusion of the generic rule
(`gpwChain`), the checker (function 10) and the acceptance test (function 11),
then bounded proof search (functions 12 to 20): binary predecessor, the lists
of `GatProvLobXSys.gpwAll` (all trees of size at most a bound, built by a
loop over a binary counter), and a loop running the acceptance test on each.
The de Bruijn terms were generated from a version with named variables by a
script outside the repository; the proofs below check them directly.

**Correctness.** Each function is proved to compute a Lean mirror (`*_run`,
by building the runs), and each mirror is proved to compute the intended
value (`gpwAdd_val`, `gpwSizeB_val`, `gpwLL_eq`, …). For the checker the mirror
`gpwChkT` returns `△` or `△ (△ s cT)` with `gpwVal cT` the cost, related to
`gpwChk` by `gpwChkT_rel`. Runs are deterministic, so the compiled tree is
exact.

* `gpwProg`, `gpwProg_wf`         the first-order program
* `gpwInc_run`, `gpwAdd_run`, `gpwSizeB_run`, `gpwLL_run`, **`gpwAp_run`**, `gpwNth_run`,
  `gpwChain_run`, **`gpwChkT_run`**, `gpwAcc_run`   the runs
* `gpwAdd_val`, `gpwSizeB_val`, `gpwLL_eq`, **`gpwChkT_rel`**, **`gpwAccB_iff`**   their meaning
* `gpwCT`, **`gpwCT_tt`**, `gpwCT_ff`, `gpwCT_total`   **the checker as a tree, exactly**
* **`gpwPrv_iff_CT`**, **`gpwBox_true_CT`**   provability and the box as statements about `gpwCT`
* `gpwDec_run`, `gpwStep_run`, **`gpwAll_run`**, `gpwAny_run`   the enumeration of all trees
                                  of size at most `gpwVal kN` (`GatProvLobXSys.gpwAll`) and the loop
* `gpwSearchT`, **`gpwSearchT_tt`**, `gpwSearchT_ff`   **bounded proof search as a tree**:
                                  `Eval gpwSearchT (△ Ax (△ kN s)) tt ↔ gpwPrv Ax (gpwVal kN) s`

Not proved here. This module itself does not bound the cost of `gpwCT`
or `gpwSearchT`; round 13 `GatSearchUpperBound` proves unconditional
upper bounds for both by executable structural recurrences. A simplified
size-only closed form remains open. The search is finite but enumerates
doubly exponentially many trees in the bound.
The trees are not run on examples (nothing here measures them). No FairBot
tree is built from the search (see `GatProvLobXBot`). The box of
`GatProvLobXSys` is still defined through the Lean checker; that it is a
statement about `gpwCT` is a theorem (`gpwBox_true_CT`), not the definition,
and the internal conditions are not derived from a description of `gpwCT`
inside the system.
-/
import TreeCalculus.GatRun
import TreeCalculus.GatProvLobXSys

namespace TreeCalculus
namespace Gat

/-! ## The program -/

def gpwIncF : Tree.FO :=
  (.case (.var 0) (.stem .leaf) (.fork .leaf (.call 1 (.var 0))) (.stem (.var 0)))

def gpwAddF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.var 0) (.case (.var 1) (.var 2) (.fork .leaf (.call 1 (.call 2 (.fork (.var 1) (.var 0))))) (.stem (.call 2 (.fork (.var 2) (.var 0))))) (.case (.var 2) (.var 3) (.stem (.call 2 (.fork (.var 1) (.var 0)))) (.fork .leaf (.call 2 (.fork (.var 2) (.var 0)))))))

def gpwSizeF : Tree.FO :=
  (.case (.var 0) (.stem .leaf) (.call 1 (.call 3 (.var 0))) (.call 1 (.call 2 (.fork (.call 3 (.var 1)) (.call 3 (.var 0))))))

def gpwZeroF : Tree.FO :=
  (.case (.var 0) (.stem .leaf) .leaf (.call 4 (.var 0)))

def gpwLeF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.stem .leaf) (.case (.var 1) .leaf (.call 5 (.fork (.var 1) (.var 0))) (.call 6 (.fork (.var 2) (.var 0)))) (.case (.var 2) (.call 4 (.var 0)) (.call 5 (.fork (.var 1) (.var 0))) (.call 5 (.fork (.var 2) (.var 0))))))

def gpwLtF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 2) (.stem .leaf) (.call 6 (.fork (.var 0) (.var 1))) (.call 5 (.fork (.var 0) (.var 2)))) (.case (.var 3) (.case (.call 4 (.var 0)) (.stem .leaf) .leaf .leaf) (.call 6 (.fork (.var 0) (.var 1))) (.call 6 (.fork (.var 0) (.var 2))))))

def gpwApF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 3) .leaf (.case (.var 2) (.stem (.stem (.var 1))) (.stem (.fork (.var 0) (.var 2))) (.case (.var 1) (.stem (.var 0)) (.case (.call 7 (.fork (.var 3) (.fork (.var 0) (.var 4)))) .leaf (.case (.call 7 (.fork (.var 4) (.fork (.var 2) (.var 5)))) .leaf (.call 7 (.fork (.var 5) (.fork (.var 1) (.var 0)))) .leaf) .leaf) (.case (.var 5) (.stem (.var 1)) (.call 7 (.fork (.var 5) (.fork (.var 1) (.var 0)))) (.case (.call 7 (.fork (.var 6) (.fork (.var 4) (.var 1)))) .leaf (.call 7 (.fork (.var 7) (.fork (.var 0) (.var 1)))) .leaf)))) .leaf)))

def gpwNthF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 2) (.stem (.var 1)) (.call 8 (.fork (.var 1) (.var 0))) (.stem (.var 3)))))

def gpwChainF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.var 0) (.var 1) (.case (.var 1) (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))) (.call 9 (.fork (.var 0) (.var 2))))) (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))) (.call 9 (.fork (.var 1) (.var 3))))) (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 1) (.fork (.fork .leaf (.var 0)) .leaf))) (.call 9 (.fork (.var 2) (.var 4))))))))

def gpwChkF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.stem (.fork (.fork .leaf (.fork (.var 1) (.fork .leaf (.fork (.var 0) (.var 1))))) (.call 3 (.var 4))))) (.case (.var 0) (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.var 3) (.fork .leaf (.fork (.var 1) (.var 0))))) (.fork .leaf (.fork (.fork .leaf (.fork (.var 3) (.var 1))) (.fork .leaf (.fork (.var 3) (.var 0))))))) (.call 3 (.var 7)))))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.case (.call 10 (.fork (.var 9) (.fork (.var 7) (.var 1)))) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.call 10 (.fork (.var 16) (.fork (.var 14) (.var 7)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 4) (.var 1))) .leaf (.stem (.fork (.var 4) (.call 2 (.fork (.call 2 (.fork (.var 8) (.var 1))) (.stem (.fork .leaf (.stem .leaf))))))) .leaf)) .leaf)) .leaf .leaf))) .leaf)) (.case (.var 0) (.case (.var 3) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 7 (.fork (.var 3) (.fork (.var 1) (.var 0)))) .leaf (.stem (.fork (.fork (.stem .leaf) (.fork (.var 2) (.fork (.var 1) (.var 0)))) (.call 3 (.var 10)))) .leaf))) (.case (.var 0) (.case (.var 4) .leaf .leaf (.case (.call 10 (.fork (.var 11) (.fork (.var 9) (.var 0)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.var 0) (.var 4))) .leaf (.stem (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.fork .leaf (.var 2)) .leaf))) (.call 2 (.fork (.call 2 (.fork (.var 1) (.call 3 (.var 5)))) (.stem (.stem (.stem .leaf))))))) .leaf)) .leaf)) (.case (.var 0) (.case (.var 5) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 4) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 7 (.fork (.var 7) (.fork (.var 5) (.var 4)))) .leaf (.case (.call 7 (.fork (.var 4) (.fork (.var 2) (.var 1)))) .leaf (.case (.call 0 (.fork (.var 1) (.var 0))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 14) (.fork (.var 8) (.var 7)))) (.fork (.stem (.stem .leaf)) (.fork (.var 14) (.fork (.var 4) (.var 3)))))) (.call 3 (.var 22)))) .leaf) .leaf) .leaf))))))) (.case (.var 0) (.case (.var 6) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 10 (.fork (.var 15) (.fork (.var 3) (.var 0)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.var 0) (.var 4))) .leaf (.stem (.fork (.call 9 (.fork (.var 7) (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.fork .leaf (.var 2)) .leaf))))) (.call 3 (.var 16)))) .leaf)) .leaf))) (.case (.var 0) (.case (.call 8 (.fork (.var 10) (.var 7))) .leaf (.case (.var 0) (.stem (.fork .leaf .leaf)) (.stem (.fork .leaf .leaf)) (.stem (.fork (.var 0) (.var 1)))) .leaf) (.case (.var 0) (.case (.var 8) .leaf .leaf (.case (.call 7 (.fork (.var 1) (.fork (.var 15) (.var 0)))) .leaf (.stem (.fork (.var 0) (.call 3 (.var 13)))) .leaf)) .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))))

def gpwAccF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 10 (.fork (.var 5) (.fork .leaf (.var 1)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 1) (.var 3))) .leaf (.call 5 (.fork (.var 1) (.var 7))) .leaf)) .leaf))))

def gpwDecF : Tree.FO :=
  (.case (.var 0) .leaf (.fork .leaf (.var 0)) (.case (.call 4 (.var 0)) (.stem (.call 12 (.var 0))) .leaf .leaf))

def gpwMapStemF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.fork (.stem (.var 1)) (.call 13 (.var 0))))

def gpwAppF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.var 0) (.var 1) (.fork (.var 1) (.call 14 (.fork (.var 0) (.var 2))))))

def gpwPairAF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.fork (.var 3) (.var 1)) (.call 15 (.fork (.var 3) (.var 0))))))

def gpwPairsF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.call 14 (.fork (.call 15 (.fork (.var 1) (.var 2))) (.call 16 (.fork (.var 0) (.var 2)))))))

def gpwStepF : Tree.FO :=
  (.fork .leaf (.call 14 (.fork (.call 13 (.var 0)) (.call 16 (.fork (.var 0) (.var 0))))))

def gpwAllF : Tree.FO :=
  (.case (.call 4 (.var 0)) (.call 17 (.call 18 (.call 12 (.var 0)))) .leaf .leaf)

def gpwAnyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 11 (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 3))))) (.call 19 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0))))) (.stem .leaf) .leaf)))))

def gpwSearchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 19 (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.call 18 (.var 1))))))))

/-- **The program**: equality, binary arithmetic, comparison, the evaluator,
lookup, the conclusion of the generic rule, the checker and the acceptance test
(functions 0 to 11), and bounded proof search (functions 12 to 20). -/
def gpwProg : List Tree.FO :=
  [gtEqF, gpwIncF, gpwAddF, gpwSizeF, gpwZeroF, gpwLeF, gpwLtF, gpwApF, gpwNthF, gpwChainF,
    gpwChkF, gpwAccF, gpwDecF, gpwMapStemF, gpwAppF, gpwPairAF, gpwPairsF, gpwStepF, gpwAllF,
    gpwAnyF, gpwSearchF]

theorem gpwProg_wf : Tree.WFP gpwProg := by
  intro f body h
  have hall : gpwProg.all (fun b => gtWfeB gpwProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-- One step of a run: a variable, a constructor, a `case` on a variable, or a
call in a result position whose run is a hypothesis. -/
syntax "gpw_nav" : tactic
macro_rules
  | `(tactic| gpw_nav) => `(tactic| first
    | exact Tree.Run.var rfl
    | exact Tree.Run.leaf
    | refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    | refine Tree.Run.stem ?_
    | refine Tree.Run.fork ?_ ?_
    | refine Tree.Run.call ?_ rfl (by assumption))

/-- A `case` on a call, whose run is the given term. -/
syntax "gpw_call " term : tactic
macro_rules
  | `(tactic| gpw_call $h) => `(tactic| first
    | refine Tree.Run.caseLeaf (Tree.Run.call ?_ rfl $h) ?_
    | refine Tree.Run.caseStem (Tree.Run.call ?_ rfl $h) ?_
    | refine Tree.Run.caseFork (Tree.Run.call ?_ rfl $h) ?_)


/-! ## Equality, binary arithmetic and comparison -/

theorem gpwEq_run : ∀ a b : Tree, Tree.Run gpwProg [.fork a b] gtEqF (gtBool (decide (a = b)))
  | .leaf, .leaf => by repeat gt_step
  | .leaf, .stem _ => by repeat gt_step
  | .leaf, .fork _ _ => by repeat gt_step
  | .stem _, .leaf => by repeat gt_step
  | .stem a, .stem b => by
    have ih := gpwEq_run a b
    simp only [Tree.stem.injEq]
    repeat gt_step
  | .stem _, .fork _ _ => by repeat gt_step
  | .fork _ _, .leaf => by repeat gt_step
  | .fork _ _, .stem _ => by repeat gt_step
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gpwEq_run a1 b1
    have ih2 := gpwEq_run a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    repeat gt_step

/-- Binary increment. -/
def gpwInc : Tree → Tree
  | .leaf => .stem .leaf
  | .stem u => .fork .leaf (gpwInc u)
  | .fork _ w => .stem w

theorem gpwInc_run : ∀ t : Tree, Tree.Run gpwProg [t] gpwIncF (gpwInc t)
  | .leaf => by repeat gpw_nav
  | .stem u => by have ih := gpwInc_run u; repeat gpw_nav
  | .fork _ _ => by repeat gpw_nav

theorem gpwInc_val : ∀ t : Tree, gpwVal (gpwInc t) = gpwVal t + 1
  | .leaf => rfl
  | .stem u => by simp only [gpwInc, gpwVal, gpwInc_val u] <;> omega
  | .fork _ w => by simp only [gpwInc, gpwVal] <;> omega

/-- Binary addition. -/
def gpwAdd : Tree → Tree → Tree
  | .leaf, y => y
  | .stem x, .leaf => .stem x
  | .stem x, .stem y => .fork .leaf (gpwInc (gpwAdd x y))
  | .stem x, .fork _ y => .stem (gpwAdd x y)
  | .fork a x, .leaf => .fork a x
  | .fork _ x, .stem y => .stem (gpwAdd x y)
  | .fork _ x, .fork _ y => .fork .leaf (gpwAdd x y)

theorem gpwAdd_run : ∀ x y : Tree, Tree.Run gpwProg [.fork x y] gpwAddF (gpwAdd x y)
  | .leaf, _ => by repeat gpw_nav
  | .stem _, .leaf => by repeat gpw_nav
  | .stem x, .stem y => by
    have ih := gpwAdd_run x y
    have hi := gpwInc_run (gpwAdd x y)
    repeat gpw_nav
  | .stem x, .fork _ y => by have ih := gpwAdd_run x y; repeat gpw_nav
  | .fork _ _, .leaf => by repeat gpw_nav
  | .fork _ x, .stem y => by have ih := gpwAdd_run x y; repeat gpw_nav
  | .fork _ x, .fork _ y => by have ih := gpwAdd_run x y; repeat gpw_nav

theorem gpwAdd_val : ∀ x y : Tree, gpwVal (gpwAdd x y) = gpwVal x + gpwVal y
  | .leaf, y => by simp only [gpwAdd, gpwVal] <;> omega
  | .stem _, .leaf => by simp only [gpwAdd, gpwVal] <;> omega
  | .stem x, .stem y => by simp only [gpwAdd, gpwVal, gpwInc_val, gpwAdd_val x y] <;> omega
  | .stem x, .fork _ y => by simp only [gpwAdd, gpwVal, gpwAdd_val x y] <;> omega
  | .fork _ _, .leaf => by simp only [gpwAdd, gpwVal] <;> omega
  | .fork _ x, .stem y => by simp only [gpwAdd, gpwVal, gpwAdd_val x y] <;> omega
  | .fork _ x, .fork _ y => by simp only [gpwAdd, gpwVal, gpwAdd_val x y] <;> omega

/-- The size of a tree, as a binary numeral. -/
def gpwSizeB : Tree → Tree
  | .leaf => .stem .leaf
  | .stem u => gpwInc (gpwSizeB u)
  | .fork a b => gpwInc (gpwAdd (gpwSizeB a) (gpwSizeB b))

theorem gpwSizeB_run : ∀ t : Tree, Tree.Run gpwProg [t] gpwSizeF (gpwSizeB t)
  | .leaf => by repeat gpw_nav
  | .stem u => by
    have i1 := gpwSizeB_run u
    have i2 := gpwInc_run (gpwSizeB u)
    repeat gpw_nav
  | .fork a b => by
    have ia := gpwSizeB_run a
    have ib := gpwSizeB_run b
    have i3 := gpwAdd_run (gpwSizeB a) (gpwSizeB b)
    have i4 := gpwInc_run (gpwAdd (gpwSizeB a) (gpwSizeB b))
    repeat gpw_nav

theorem gpwSizeB_val : ∀ t : Tree, gpwVal (gpwSizeB t) = t.size
  | .leaf => rfl
  | .stem u => by simp only [gpwSizeB, gpwInc_val, gpwSizeB_val u, Tree.size]
  | .fork a b => by
    simp only [gpwSizeB, gpwInc_val, gpwAdd_val, gpwSizeB_val a, gpwSizeB_val b, Tree.size]

/-- Whether a binary numeral is zero. -/
def gpwZeroB : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork _ t => gpwZeroB t

theorem gpwZero_run : ∀ t : Tree, Tree.Run gpwProg [t] gpwZeroF (gtBool (gpwZeroB t))
  | .leaf => by repeat gpw_nav
  | .stem _ => by repeat gpw_nav
  | .fork _ t => by have ih := gpwZero_run t; repeat gpw_nav

theorem gpwZeroB_eq : ∀ t : Tree, gpwZeroB t = decide (gpwVal t = 0)
  | .leaf => rfl
  | .stem u => by
    show false = decide (2 * gpwVal u + 1 = 0)
    exact (decide_eq_false (by omega)).symm
  | .fork _ u => by
    show gpwZeroB u = decide (2 * gpwVal u = 0)
    rw [gpwZeroB_eq u]
    exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩

/-- Comparison of binary numerals by value: `(≤, <)`. -/
def gpwLL : Tree → Tree → Bool × Bool
  | .leaf, .leaf => (true, false)
  | .leaf, .stem _ => (true, true)
  | .leaf, .fork _ y => (true, !gpwZeroB y)
  | .stem _, .leaf => (false, false)
  | .stem x, .stem y => gpwLL x y
  | .stem x, .fork _ y => ((gpwLL x y).2, (gpwLL x y).2)
  | .fork _ x, .leaf => (gpwZeroB x, false)
  | .fork _ x, .stem y => ((gpwLL x y).1, (gpwLL x y).1)
  | .fork _ x, .fork _ y => gpwLL x y

theorem gpwLL_run : ∀ x y : Tree,
    Tree.Run gpwProg [.fork x y] gpwLeF (gtBool (gpwLL x y).1) ∧
    Tree.Run gpwProg [.fork x y] gpwLtF (gtBool (gpwLL x y).2)
  | .leaf, .leaf => ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .leaf, .stem _ => ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .leaf, .fork a y => by
    have iz := gpwZero_run y
    refine ⟨by repeat gpw_nav, ?_⟩
    show Tree.Run gpwProg [.fork .leaf (.fork a y)] gpwLtF (gtBool (!gpwZeroB y))
    cases hz : gpwZeroB y
    · rw [hz] at iz
      repeat gpw_nav
      gpw_call iz
      repeat gpw_nav
    · rw [hz] at iz
      repeat gpw_nav
      gpw_call iz
      repeat gpw_nav
  | .stem _, .leaf => ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .stem x, .stem y => by
    obtain ⟨i1, i2⟩ := gpwLL_run x y
    exact ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .stem x, .fork _ y => by
    obtain ⟨i1, i2⟩ := gpwLL_run x y
    exact ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .fork _ x, .leaf => by
    have iz := gpwZero_run x
    exact ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .fork _ x, .stem y => by
    obtain ⟨i1, i2⟩ := gpwLL_run x y
    exact ⟨by repeat gpw_nav, by repeat gpw_nav⟩
  | .fork _ x, .fork _ y => by
    obtain ⟨i1, i2⟩ := gpwLL_run x y
    exact ⟨by repeat gpw_nav, by repeat gpw_nav⟩

theorem gpwDecPair {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p'] [Decidable q']
    (h1 : p ↔ p') (h2 : q ↔ q') : (decide p, decide q) = (decide p', decide q') := by
  rw [decide_eq_decide.2 h1, decide_eq_decide.2 h2]

/-- **The comparison is by value.** -/
theorem gpwLL_eq : ∀ x y : Tree,
    gpwLL x y = (decide (gpwVal x ≤ gpwVal y), decide (gpwVal x < gpwVal y))
  | .leaf, .leaf => rfl
  | .leaf, .stem y => by
    show (true, true) = (decide (0 ≤ 2 * gpwVal y + 1), decide (0 < 2 * gpwVal y + 1))
    rw [decide_eq_true (by omega : 0 ≤ 2 * gpwVal y + 1),
      decide_eq_true (by omega : 0 < 2 * gpwVal y + 1)]
  | .leaf, .fork _ y => by
    show (true, !gpwZeroB y) = (decide (0 ≤ 2 * gpwVal y), decide (0 < 2 * gpwVal y))
    rw [gpwZeroB_eq y, decide_eq_true (by omega : 0 ≤ 2 * gpwVal y)]
    by_cases h : gpwVal y = 0
    · rw [decide_eq_true h, decide_eq_false (by omega : ¬ 0 < 2 * gpwVal y)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega : 0 < 2 * gpwVal y)]; rfl
  | .stem x, .leaf => by
    show (false, false) = (decide (2 * gpwVal x + 1 ≤ 0), decide (2 * gpwVal x + 1 < 0))
    rw [decide_eq_false (by omega : ¬ 2 * gpwVal x + 1 ≤ 0),
      decide_eq_false (by omega : ¬ 2 * gpwVal x + 1 < 0)]
  | .stem x, .stem y => by
    show gpwLL x y = (decide (2 * gpwVal x + 1 ≤ 2 * gpwVal y + 1),
      decide (2 * gpwVal x + 1 < 2 * gpwVal y + 1))
    rw [gpwLL_eq x y]
    exact gpwDecPair ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => by omega, fun h => by omega⟩
  | .stem x, .fork _ y => by
    show ((gpwLL x y).2, (gpwLL x y).2) = (decide (2 * gpwVal x + 1 ≤ 2 * gpwVal y),
      decide (2 * gpwVal x + 1 < 2 * gpwVal y))
    rw [gpwLL_eq x y]
    exact gpwDecPair ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => by omega, fun h => by omega⟩
  | .fork _ x, .leaf => by
    show (gpwZeroB x, false) = (decide (2 * gpwVal x ≤ 0), decide (2 * gpwVal x < 0))
    rw [gpwZeroB_eq x]
    exact gpwDecPair (q := False) ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => h.elim, fun h => by omega⟩
  | .fork _ x, .stem y => by
    show ((gpwLL x y).1, (gpwLL x y).1) = (decide (2 * gpwVal x ≤ 2 * gpwVal y + 1),
      decide (2 * gpwVal x < 2 * gpwVal y + 1))
    rw [gpwLL_eq x y]
    exact gpwDecPair ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => by omega, fun h => by omega⟩
  | .fork _ x, .fork _ y => by
    show gpwLL x y = (decide (2 * gpwVal x ≤ 2 * gpwVal y), decide (2 * gpwVal x < 2 * gpwVal y))
    rw [gpwLL_eq x y]
    exact gpwDecPair ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => by omega, fun h => by omega⟩

/-! ## The evaluator, lookup, and the conclusion of the generic rule -/

/-- **The evaluator with unary fuel computes `Tree.ap`.** -/
theorem gpwAp_run : ∀ (n f x : Tree),
    Tree.Run gpwProg [.fork n (.fork f x)] gpwApF (gtOpt id (Tree.ap (gpwFuel n) f x))
  | .leaf, _, _ => by repeat gpw_nav
  | .fork _ _, _, _ => by repeat gpw_nav
  | .stem m, .leaf, x => by repeat gpw_nav
  | .stem m, .stem u, x => by repeat gpw_nav
  | .stem m, .fork .leaf y, x => by repeat gpw_nav
  | .stem m, .fork (.stem x0) y, x => by
    have h1 := gpwAp_run m x0 x
    cases e1 : Tree.ap (gpwFuel m) x0 x with
    | none =>
      rw [e1] at h1
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = none := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      repeat gpw_nav
      gpw_call h1
      repeat gpw_nav
    | some xz =>
      rw [e1] at h1
      have h2 := gpwAp_run m y x
      cases e2 : Tree.ap (gpwFuel m) y x with
      | none =>
        rw [e2] at h2
        have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = none := by
          simp only [gpwFuel, Tree.ap, e1, e2]
        rw [g]
        repeat gpw_nav
        gpw_call h1
        repeat gpw_nav
        gpw_call h2
        repeat gpw_nav
      | some yz =>
        rw [e2] at h2
        have h3 := gpwAp_run m xz yz
        have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = Tree.ap (gpwFuel m) xz yz := by
          simp only [gpwFuel, Tree.ap, e1, e2]
        rw [g]
        repeat gpw_nav
        gpw_call h1
        repeat gpw_nav
        gpw_call h2
        repeat gpw_nav
  | .stem m, .fork (.fork w x1) y, .leaf => by repeat gpw_nav
  | .stem m, .fork (.fork w x1) y, .stem u => by
    have h := gpwAp_run m x1 u
    have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.stem u) = Tree.ap (gpwFuel m) x1 u := by
      simp only [gpwFuel, Tree.ap]
    rw [g]
    repeat gpw_nav
  | .stem m, .fork (.fork w x1) y, .fork u v => by
    have h1 := gpwAp_run m y u
    cases e1 : Tree.ap (gpwFuel m) y u with
    | none =>
      rw [e1] at h1
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.fork u v) = none := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      repeat gpw_nav
      gpw_call h1
      repeat gpw_nav
    | some yu =>
      rw [e1] at h1
      have h2 := gpwAp_run m yu v
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.fork u v) = Tree.ap (gpwFuel m) yu v := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      repeat gpw_nav
      gpw_call h1
      repeat gpw_nav

theorem gpwNth_run : ∀ (ctx i : Tree),
    Tree.Run gpwProg [.fork ctx i] gpwNthF (gtOpt id (gpwNth ctx (gpwFuel i)))
  | .leaf, _ => by repeat gpw_nav
  | .stem _, _ => by repeat gpw_nav
  | .fork _ _, .leaf => by repeat gpw_nav
  | .fork _ r, .stem i => by have ih := gpwNth_run r i; repeat gpw_nav
  | .fork _ _, .fork _ _ => by repeat gpw_nav

theorem gpwChain_run : ∀ (hs c : Tree), Tree.Run gpwProg [.fork hs c] gpwChainF (gpwChain hs c)
  | .leaf, _ => by repeat gpw_nav
  | .stem _, _ => by repeat gpw_nav
  | .fork e r, c => by
    have ih := gpwChain_run r c
    cases e <;> repeat gpw_nav

/-! ## The checker -/

/-- An accepted proof: the sentence and the cost as a binary numeral. -/
def gpwOptT (s c : Tree) : Tree := .stem (.fork s c)
/-- Five and seven, in binary. -/
def gpwFive : Tree := .stem (.fork .leaf (.stem .leaf))
def gpwSeven : Tree := .stem (.stem (.stem .leaf))

def gpwKT (t : Tree) : Tree → Tree
  | .fork φ ψ => gpwOptT (gpwImp φ (gpwImp ψ φ)) (gpwSizeB t)
  | _ => .leaf

def gpwST (t : Tree) : Tree → Tree
  | .fork φ (.fork ψ χ) => gpwOptT (gpwSAx φ ψ χ) (gpwSizeB t)
  | _ => .leaf

def gpwMPT2 (B c1 A : Tree) : Tree → Tree
  | .stem (.fork A2 c2) =>
    match decide (A = A2) with
    | true => gpwOptT B (gpwAdd (gpwAdd c1 c2) gpwFive)
    | false => .leaf
  | _ => .leaf

def gpwMPT (r1 r2 : Tree) : Tree :=
  match r1 with
  | .stem (.fork (.fork .leaf (.fork A B)) c1) => gpwMPT2 B c1 A r2
  | _ => .leaf

def gpwRunT (t : Tree) : Tree → Tree
  | .fork n (.fork f x) =>
    match Tree.ap (gpwFuel n) f x with
    | some v => gpwOptT (gpwEv f x v) (gpwSizeB t)
    | none => .leaf
  | _ => .leaf

def gpwNecT (kN : Tree) : Tree → Tree
  | .stem (.fork s c) =>
    match (gpwLL c kN).1 with
    | true => gpwOptT (gpwQ kN s) (gpwAdd (gpwAdd c (gpwSizeB kN)) gpwSeven)
    | false => .leaf
  | _ => .leaf

def gpwBcT (t : Tree) : Tree → Tree
  | .fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y))) =>
    match Tree.ap (gpwFuel n) f x, Tree.ap (gpwFuel m) g y with
    | some c, some c2 =>
      match decide (c = c2) with
      | true => gpwOptT (gpwImp (gpwBox kN f x) (gpwBox kN g y)) (gpwSizeB t)
      | false => .leaf
    | _, _ => .leaf
  | _ => .leaf

def gpwSealT (t hs kN : Tree) : Tree → Tree
  | .stem (.fork s c) =>
    match (gpwLL c kN).1 with
    | true => gpwOptT (gpwChain hs (gpwQ kN s)) (gpwSizeB t)
    | false => .leaf
  | _ => .leaf

def gpwHypT (ctx i : Tree) : Tree :=
  match gpwNth ctx (gpwFuel i) with
  | some e => gpwOptT (gpwEntS e) (gpwEntK e)
  | none => .leaf

def gpwAxT (Ax t : Tree) : Tree → Tree
  | .fork n Y =>
    match Tree.ap (gpwFuel n) Ax Y with
    | some s => gpwOptT s (gpwSizeB t)
    | none => .leaf
  | _ => .leaf

/-- **What the first-order checker computes**: `△` for a rejected proof, or
`△ (△ s cT)` with `s` the sentence and `gpwVal cT` the cost. -/
def gpwChkT (Ax : Tree) : Tree → Tree → Tree
  | _, .leaf => .leaf
  | _, .stem _ => .leaf
  | _, .fork .leaf pl => gpwKT (.fork .leaf pl) pl
  | _, .fork (.stem .leaf) pl => gpwST (.fork (.stem .leaf) pl) pl
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) => gpwMPT (gpwChkT Ax ctx p) (gpwChkT Ax ctx q)
  | _, .fork (.stem (.stem .leaf)) .leaf => .leaf
  | _, .fork (.stem (.stem .leaf)) (.stem _) => .leaf
  | _, .fork (.stem (.stem (.stem .leaf))) pl => gpwRunT (.fork (.stem (.stem (.stem .leaf))) pl) pl
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) => gpwNecT kN (gpwChkT Ax ctx p)
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf => .leaf
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _) => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl => gpwBcT (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl) pl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) =>
    gpwSealT (.fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T))) hs kN (gpwChkT Ax hs T)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _) => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf) => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)) => .leaf
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i => gpwHypT ctx i
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl => gpwAxT Ax (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl) pl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _ => .leaf
  | _, .fork (.fork _ _) _ => .leaf
  | _, .fork (.stem (.fork _ _)) _ => .leaf
  | _, .fork (.stem (.stem (.fork _ _))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _ => .leaf
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _ => .leaf

/-- The tree computed for an optional sentence and cost. -/
def gpwRelO : Option (Tree × Nat) → Tree → Prop
  | none, r => r = .leaf
  | some (s, c), r => ∃ cT, r = .stem (.fork s cT) ∧ gpwVal cT = c

/-- **The mirror computes the checker.** -/
theorem gpwChkT_rel (Ax : Tree) : ∀ (ctx t : Tree), gpwRelO (gpwChk Ax ctx t) (gpwChkT Ax ctx t)
  | _, .leaf => rfl
  | _, .stem _ => rfl
  | _, .fork .leaf pl => by
    rcases pl with _ | _ | ⟨φ, ψ⟩
    · exact rfl
    · exact rfl
    · exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
  | _, .fork (.stem .leaf) pl => by
    rcases pl with _ | _ | ⟨φ, _ | _ | ⟨ψ, χ⟩⟩
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) => by
    have ihp := gpwChkT_rel Ax ctx p
    have ihq := gpwChkT_rel Ax ctx q
    show gpwRelO (gpwMPC (gpwChk Ax ctx p) (gpwChk Ax ctx q)) (gpwMPT (gpwChkT Ax ctx p) (gpwChkT Ax ctx q))
    rcases hp : gpwChk Ax ctx p with _ | ⟨s1, c1⟩
    · rw [hp] at ihp
      have e : gpwChkT Ax ctx p = .leaf := ihp
      rw [e]
      exact rfl
    · rw [hp] at ihp
      obtain ⟨c1T, e1, v1⟩ := ihp
      rw [e1]
      rcases s1 with _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨A, B⟩⟩
      all_goals first
        | exact rfl
        | (rcases hq : gpwChk Ax ctx q with _ | ⟨A2, c2⟩
           · rw [hq] at ihq
             have e : gpwChkT Ax ctx q = .leaf := ihq
             rw [e]
             exact rfl
           · rw [hq] at ihq
             obtain ⟨c2T, e2, v2⟩ := ihq
             rw [e2]
             by_cases hA : A = A2
             · subst hA
               simp only [gpwMPC, gpwMPT, gpwMPT2]
               exact ⟨_, rfl, by rw [gpwAdd_val, gpwAdd_val, v1, v2]; rfl⟩
             · simp only [gpwMPC, gpwMPT, gpwMPT2, gpwIfF hA, decide_eq_false hA]
               exact rfl)
  | _, .fork (.stem (.stem .leaf)) .leaf => rfl
  | _, .fork (.stem (.stem .leaf)) (.stem _) => rfl
  | _, .fork (.stem (.stem (.stem .leaf))) pl => by
    rcases pl with _ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · cases e : Tree.ap (gpwFuel n) f x with
      | none =>
        simp only [gpwChk, gpwChkT, gpwRunC, gpwRunT, e]
        exact rfl
      | some v =>
        simp only [gpwChk, gpwChkT, gpwRunC, gpwRunT, e]
        exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) => by
    have ihp := gpwChkT_rel Ax ctx p
    rcases hp : gpwChk Ax ctx p with _ | ⟨s, c⟩
    · rw [hp] at ihp
      have e : gpwChkT Ax ctx p = .leaf := ihp
      simp only [gpwChk, gpwChkT, hp, e, gpwNecC, gpwNecT]
      exact rfl
    · rw [hp] at ihp
      obtain ⟨cT, e, v⟩ := ihp
      have hl := gpwLL_eq cT kN
      by_cases hc : c ≤ gpwVal kN
      · have d : (gpwLL cT kN).1 = true := by rw [hl]; exact decide_eq_true (by omega)
        simp only [gpwChk, gpwChkT, hp, e, gpwNecC, gpwNecT, d, gpwIfT hc]
        exact ⟨_, rfl, by rw [gpwAdd_val, gpwAdd_val, gpwSizeB_val, v]; rfl⟩
      · have d : (gpwLL cT kN).1 = false := by rw [hl]; exact decide_eq_false (by omega)
        simp only [gpwChk, gpwChkT, hp, e, gpwNecC, gpwNecT, d, gpwIfF hc]
        exact rfl
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf => rfl
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _) => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl => by
    rcases pl with _ | _ | ⟨kN, _ | _ | ⟨_ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩, _ | _ | ⟨m, _ | _ | ⟨g, y⟩⟩⟩⟩
    all_goals first
      | exact rfl
      | (cases e1 : Tree.ap (gpwFuel n) f x with
         | none =>
           simp only [gpwChk, gpwChkT, gpwBcC, gpwBcT, e1]
           exact rfl
         | some c =>
           cases e2 : Tree.ap (gpwFuel m) g y with
           | none =>
             simp only [gpwChk, gpwChkT, gpwBcC, gpwBcT, e1, e2]
             exact rfl
           | some c2 =>
             by_cases hc : c = c2
             · subst hc
               simp only [gpwChk, gpwChkT, gpwBcC, gpwBcT, e1, e2]
               exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
             · simp only [gpwChk, gpwChkT, gpwBcC, gpwBcT, e1, e2, gpwIfF hc, decide_eq_false hc]
               exact rfl)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) => by
    have ihp := gpwChkT_rel Ax hs T
    rcases hp : gpwChk Ax hs T with _ | ⟨s, c⟩
    · rw [hp] at ihp
      have e : gpwChkT Ax hs T = .leaf := ihp
      simp only [gpwChk, gpwChkT, hp, e, gpwSealC, gpwSealT]
      exact rfl
    · rw [hp] at ihp
      obtain ⟨cT, e, v⟩ := ihp
      have hl := gpwLL_eq cT kN
      by_cases hc : c ≤ gpwVal kN
      · have d : (gpwLL cT kN).1 = true := by rw [hl]; exact decide_eq_true (by omega)
        simp only [gpwChk, gpwChkT, hp, e, gpwSealC, gpwSealT, d, gpwIfT hc]
        exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
      · have d : (gpwLL cT kN).1 = false := by rw [hl]; exact decide_eq_false (by omega)
        simp only [gpwChk, gpwChkT, hp, e, gpwSealC, gpwSealT, d, gpwIfF hc]
        exact rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _) => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf) => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)) => rfl
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i => by
    cases e : gpwNth ctx (gpwFuel i) with
    | none =>
      simp only [gpwChk, gpwChkT, gpwHypC, gpwHypT, e]
      exact rfl
    | some e' =>
      simp only [gpwChk, gpwChkT, gpwHypC, gpwHypT, e]
      exact ⟨_, rfl, rfl⟩
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl => by
    rcases pl with _ | _ | ⟨n, Y⟩
    · exact rfl
    · exact rfl
    · cases e : Tree.ap (gpwFuel n) Ax Y with
      | none =>
        simp only [gpwChk, gpwChkT, gpwAxC, gpwAxT, e]
        exact rfl
      | some s =>
        simp only [gpwChk, gpwChkT, gpwAxC, gpwAxT, e]
        exact ⟨_, rfl, by rw [gpwSizeB_val]; simp only [Tree.size] <;> omega⟩
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _ => rfl
  | _, .fork (.fork _ _) _ => rfl
  | _, .fork (.stem (.fork _ _)) _ => rfl
  | _, .fork (.stem (.stem (.fork _ _))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _ => rfl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _ => rfl

theorem gpwChkT_shape (Ax ctx t : Tree) :
    gpwChkT Ax ctx t = .leaf ∨ ∃ s cT, gpwChkT Ax ctx t = .stem (.fork s cT) := by
  have h := gpwChkT_rel Ax ctx t
  revert h
  cases gpwChk Ax ctx t with
  | none => intro h; exact Or.inl h
  | some p =>
    obtain ⟨s, c⟩ := p
    rintro ⟨cT, e, _⟩
    exact Or.inr ⟨s, cT, e⟩

/-- **The first-order checker computes the mirror, on every input.** -/
theorem gpwChkT_run (Ax : Tree) : ∀ (ctx t : Tree),
    Tree.Run gpwProg [.fork Ax (.fork ctx t)] gpwChkF (gpwChkT Ax ctx t)
  | _, .leaf => by repeat gpw_nav
  | _, .stem _ => by repeat gpw_nav
  | _, .fork .leaf pl => by
    rcases pl with _ | _ | ⟨φ, ψ⟩
    · repeat gpw_nav
    · repeat gpw_nav
    · have := gpwSizeB_run (.fork .leaf (.fork φ ψ))
      repeat gpw_nav
  | _, .fork (.stem .leaf) pl => by
    rcases pl with _ | _ | ⟨φ, _ | _ | ⟨ψ, χ⟩⟩
    · repeat gpw_nav
    · repeat gpw_nav
    · repeat gpw_nav
    · repeat gpw_nav
    · have := gpwSizeB_run (.fork (.stem .leaf) (.fork φ (.fork ψ χ)))
      repeat gpw_nav
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) => by
    have ip := gpwChkT_run Ax ctx p
    have iq := gpwChkT_run Ax ctx q
    rcases gpwChkT_shape Ax ctx p with hp | ⟨s1, c1, hp⟩
    · rw [hp] at ip
      simp only [gpwChkT, hp, gpwMPT]
      repeat gpw_nav
      gpw_call ip
      repeat gpw_nav
    · rw [hp] at ip
      rcases s1 with _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨A, B⟩⟩
      all_goals first
        | (simp only [gpwChkT, hp, gpwMPT]
           repeat gpw_nav
           gpw_call ip
           repeat gpw_nav
           done)
        | (rcases gpwChkT_shape Ax ctx q with hq | ⟨A2, c2, hq⟩
           · rw [hq] at iq
             simp only [gpwChkT, hp, hq, gpwMPT, gpwMPT2]
             repeat gpw_nav
             gpw_call ip
             repeat gpw_nav
             gpw_call iq
             repeat gpw_nav
           · rw [hq] at iq
             have ie := gpwEq_run A A2
             have i1 := gpwAdd_run c1 c2
             have i2 := gpwAdd_run (gpwAdd c1 c2) gpwFive
             by_cases hA : A = A2
             · subst hA
               rw [decide_eq_true (rfl : A = A)] at ie
               simp only [gpwChkT, hp, hq, gpwMPT, gpwMPT2]
               repeat gpw_nav
               gpw_call ip
               repeat gpw_nav
               gpw_call iq
               repeat gpw_nav
               gpw_call ie
               repeat gpw_nav
             · rw [decide_eq_false hA] at ie
               simp only [gpwChkT, hp, hq, gpwMPT, gpwMPT2, decide_eq_false hA]
               repeat gpw_nav
               gpw_call ip
               repeat gpw_nav
               gpw_call iq
               repeat gpw_nav
               gpw_call ie
               repeat gpw_nav)
  | _, .fork (.stem (.stem .leaf)) .leaf => by repeat gpw_nav
  | _, .fork (.stem (.stem .leaf)) (.stem _) => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem .leaf))) pl => by
    rcases pl with _ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩
    · repeat gpw_nav
    · repeat gpw_nav
    · repeat gpw_nav
    · repeat gpw_nav
    · have ia := gpwAp_run n f x
      have isz := gpwSizeB_run (.fork (.stem (.stem (.stem .leaf))) (.fork n (.fork f x)))
      cases e : Tree.ap (gpwFuel n) f x with
      | none =>
        rw [e] at ia
        simp only [gpwChkT, gpwRunT, e]
        repeat gpw_nav
        gpw_call ia
        repeat gpw_nav
      | some v =>
        rw [e] at ia
        simp only [gpwChkT, gpwRunT, e]
        repeat gpw_nav
        gpw_call ia
        repeat gpw_nav
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) => by
    have ip := gpwChkT_run Ax ctx p
    rcases gpwChkT_shape Ax ctx p with hp | ⟨s, c, hp⟩
    · rw [hp] at ip
      simp only [gpwChkT, hp, gpwNecT]
      repeat gpw_nav
      gpw_call ip
      repeat gpw_nav
    · rw [hp] at ip
      have il := (gpwLL_run c kN).1
      have isz := gpwSizeB_run kN
      have i1 := gpwAdd_run c (gpwSizeB kN)
      have i2 := gpwAdd_run (gpwAdd c (gpwSizeB kN)) gpwSeven
      cases hl : (gpwLL c kN).1
      · rw [hl] at il
        simp only [gpwChkT, hp, gpwNecT, hl]
        repeat gpw_nav
        gpw_call ip
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [hl] at il
        simp only [gpwChkT, hp, gpwNecT, hl]
        repeat gpw_nav
        gpw_call ip
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _) => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl => by
    rcases pl with _ | _ | ⟨kN, _ | _ | ⟨_ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩, _ | _ | ⟨m, _ | _ | ⟨g, y⟩⟩⟩⟩
    all_goals first
      | (repeat gpw_nav
         done)
      | (have ia := gpwAp_run n f x
         have ib := gpwAp_run m g y
         have isz := gpwSizeB_run (.fork (.stem (.stem (.stem (.stem (.stem .leaf)))))
           (.fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y)))))
         cases e1 : Tree.ap (gpwFuel n) f x with
         | none =>
           rw [e1] at ia
           simp only [gpwChkT, gpwBcT, e1]
           repeat gpw_nav
           gpw_call ia
           repeat gpw_nav
         | some c =>
           rw [e1] at ia
           cases e2 : Tree.ap (gpwFuel m) g y with
           | none =>
             rw [e2] at ib
             simp only [gpwChkT, gpwBcT, e1, e2]
             repeat gpw_nav
             gpw_call ia
             repeat gpw_nav
             gpw_call ib
             repeat gpw_nav
           | some c2 =>
             rw [e2] at ib
             have ie := gpwEq_run c c2
             by_cases hc : c = c2
             · subst hc
               rw [decide_eq_true (rfl : c = c)] at ie
               simp only [gpwChkT, gpwBcT, e1, e2]
               repeat gpw_nav
               gpw_call ia
               repeat gpw_nav
               gpw_call ib
               repeat gpw_nav
               gpw_call ie
               repeat gpw_nav
             · rw [decide_eq_false hc] at ie
               simp only [gpwChkT, gpwBcT, e1, e2, decide_eq_false hc]
               repeat gpw_nav
               gpw_call ia
               repeat gpw_nav
               gpw_call ib
               repeat gpw_nav
               gpw_call ie
               repeat gpw_nav)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) => by
    have ip := gpwChkT_run Ax hs T
    rcases gpwChkT_shape Ax hs T with hp | ⟨s, c, hp⟩
    · rw [hp] at ip
      simp only [gpwChkT, hp, gpwSealT]
      repeat gpw_nav
      gpw_call ip
      repeat gpw_nav
    · rw [hp] at ip
      have il := (gpwLL_run c kN).1
      have isz := gpwSizeB_run (.fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)))
      have ich := gpwChain_run hs (gpwQ kN s)
      cases hl : (gpwLL c kN).1
      · rw [hl] at il
        simp only [gpwChkT, hp, gpwSealT, hl]
        repeat gpw_nav
        gpw_call ip
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [hl] at il
        simp only [gpwChkT, hp, gpwSealT, hl]
        repeat gpw_nav
        gpw_call ip
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _) => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf) => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)) => by repeat gpw_nav
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i => by
    have inn := gpwNth_run ctx i
    cases e : gpwNth ctx (gpwFuel i) with
    | none =>
      rw [e] at inn
      simp only [gpwChkT, gpwHypT, e]
      repeat gpw_nav
      gpw_call inn
      repeat gpw_nav
    | some e' =>
      rw [e] at inn
      simp only [gpwChkT, gpwHypT, e]
      rcases e' with _ | _ | ⟨k, s⟩
      all_goals
        repeat gpw_nav
        gpw_call inn
        repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl => by
    rcases pl with _ | _ | ⟨n, Y⟩
    · repeat gpw_nav
    · repeat gpw_nav
    · have ia := gpwAp_run n Ax Y
      have isz := gpwSizeB_run (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.fork n Y))
      cases e : Tree.ap (gpwFuel n) Ax Y with
      | none =>
        rw [e] at ia
        simp only [gpwChkT, gpwAxT, e]
        repeat gpw_nav
        gpw_call ia
        repeat gpw_nav
      | some s =>
        rw [e] at ia
        simp only [gpwChkT, gpwAxT, e]
        repeat gpw_nav
        gpw_call ia
        repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _ => by repeat gpw_nav
  | _, .fork (.fork _ _) _ => by repeat gpw_nav
  | _, .fork (.stem (.fork _ _)) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.fork _ _))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _ => by repeat gpw_nav
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _ => by repeat gpw_nav

/-! ## Acceptance, and the tree -/

/-- What the acceptance test computes. -/
def gpwAccB (Ax kN t s : Tree) : Bool :=
  match gpwChkT Ax .leaf t with
  | .stem (.fork s1 c) => decide (s1 = s) && (gpwLL c kN).1
  | _ => false

theorem gpwAcc_run (Ax kN t s : Tree) :
    Tree.Run gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF (gtBool (gpwAccB Ax kN t s)) := by
  have ic := gpwChkT_run Ax .leaf t
  rcases gpwChkT_shape Ax .leaf t with h | ⟨s1, c, h⟩
  · rw [h] at ic
    simp only [gpwAccB, h]
    repeat gpw_nav
    gpw_call ic
    repeat gpw_nav
  · rw [h] at ic
    have ie := gpwEq_run s1 s
    have il := (gpwLL_run c kN).1
    by_cases hs : s1 = s
    · rw [decide_eq_true hs] at ie
      simp only [gpwAccB, h, decide_eq_true hs, Bool.true_and]
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav
    · rw [decide_eq_false hs] at ie
      simp only [gpwAccB, h, decide_eq_false hs, Bool.false_and]
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav

/-- **The acceptance test is exact.** -/
theorem gpwAccB_iff {Ax kN t s : Tree} :
    gpwAccB Ax kN t s = true ↔ ∃ c, GpwChkR Ax .leaf t s c ∧ c ≤ gpwVal kN := by
  have hr := gpwChkT_rel Ax .leaf t
  constructor
  · intro h
    cases hc : gpwChk Ax .leaf t with
    | none =>
      rw [hc] at hr
      have e : gpwChkT Ax .leaf t = .leaf := hr
      simp [gpwAccB, e] at h
    | some p =>
      obtain ⟨s', c'⟩ := p
      rw [hc] at hr
      obtain ⟨cT, e, v⟩ := hr
      simp only [gpwAccB, e, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hl⟩ := h
      rw [gpwLL_eq] at hl
      have := of_decide_eq_true hl
      exact ⟨c', gpwChk_iff.1 hc, by omega⟩
  · rintro ⟨c, hR, hle⟩
    have hc := gpwChk_of_R hR
    rw [hc] at hr
    obtain ⟨cT, e, v⟩ := hr
    simp only [gpwAccB, e]
    rw [gpwLL_eq]
    exact decide_eq_true (by omega)

/-- **The checker as a tree**: function 11 of `gpwProg`, compiled. -/
def gpwCT : Tree := Tree.fxEntry gpwProg 11

theorem gpwCT_run (a r : Tree) : Tree.Run gpwProg [a] gpwAccF r ↔ Tree.Eval gpwCT a r :=
  (Tree.fxCompile_exact gpwProg gpwProg_wf (f := 11) (body := gpwAccF) rfl).2 a r

theorem gpwCT_eval (Ax kN t s : Tree) :
    Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) (gtBool (gpwAccB Ax kN t s)) :=
  (gpwCT_run _ _).1 (gpwAcc_run Ax kN t s)

theorem gpwCT_det {Ax kN t s r : Tree} (h : Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) r) :
    r = gtBool (gpwAccB Ax kN t s) :=
  Tree.Run.det ((gpwCT_run _ _).2 h) (gpwAcc_run Ax kN t s)

/-- **The tree accepts exactly the proofs of `s` of cost at most `gpwVal kN`.** -/
theorem gpwCT_tt {Ax kN t s : Tree} :
    Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) Tree.tt ↔
      ∃ c, GpwChkR Ax .leaf t s c ∧ c ≤ gpwVal kN := by
  constructor
  · intro h
    have e := gpwCT_det h
    apply gpwAccB_iff.1
    cases hb : gpwAccB Ax kN t s with
    | false => rw [hb] at e; cases e
    | true => rfl
  · intro h
    have e := gpwAccB_iff.2 h
    have := gpwCT_eval Ax kN t s
    rw [e] at this
    exact this

/-- It answers `ff` on every other input of this shape. -/
theorem gpwCT_ff {Ax kN t s : Tree} :
    Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) Tree.ff ↔
      ¬ ∃ c, GpwChkR Ax .leaf t s c ∧ c ≤ gpwVal kN := by
  constructor
  · intro h hc
    have e := gpwCT_det h
    rw [gpwAccB_iff.2 hc] at e
    cases e
  · intro h
    have := gpwCT_eval Ax kN t s
    cases hb : gpwAccB Ax kN t s with
    | false => rw [hb] at this; exact this
    | true => exact absurd (gpwAccB_iff.1 hb) h

/-- It always answers. -/
theorem gpwCT_total (Ax kN t s : Tree) :
    Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) Tree.tt ∨
      Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t s))) Tree.ff := by
  by_cases h : ∃ c, GpwChkR Ax .leaf t s c ∧ c ≤ gpwVal kN
  · exact Or.inl (gpwCT_tt.2 h)
  · exact Or.inr (gpwCT_ff.2 h)

/-- **Bounded provability is a statement about the tree `gpwCT`.** -/
theorem gpwPrv_iff_CT {Ax : Tree} {k : Nat} {s : Tree} :
    gpwPrv Ax k s ↔ ∃ t, Tree.Eval gpwCT (.fork Ax (.fork (gpwN k) (.fork t s))) Tree.tt := by
  constructor
  · rintro ⟨t, c, hR, hc⟩
    exact ⟨t, gpwCT_tt.2 ⟨c, hR, by rw [gpwVal_N]; exact hc⟩⟩
  · rintro ⟨t, h⟩
    obtain ⟨c, hR, hc⟩ := gpwCT_tt.1 h
    exact ⟨t, c, hR, by rw [gpwVal_N] at hc; exact hc⟩

/-- **The box is a statement about the tree `gpwCT`**: `box kN f x` is true
exactly when `f x` evaluates to some `c` and `gpwCT` accepts some proof of `c`
within `kN`. -/
theorem gpwBox_true_CT {Ax kN f x : Tree} :
    gpwTrue Ax (gpwBox kN f x) ↔ ∃ n c, Tree.ap n f x = some c ∧
      ∃ t, Tree.Eval gpwCT (.fork Ax (.fork kN (.fork t c))) Tree.tt := by
  constructor
  · rintro ⟨n, c, h1, t, c', hR, hc⟩
    exact ⟨n, c, h1, t, gpwCT_tt.2 ⟨c', hR, hc⟩⟩
  · rintro ⟨n, c, h1, t, h⟩
    obtain ⟨c', hR, hc⟩ := gpwCT_tt.1 h
    exact ⟨n, c, h1, t, c', hR, hc⟩


/-! ## Bounded proof search as a tree -/

/-- Binary predecessor, by value (`0 - 1 = 0`). -/
def gpwDec : Tree → Tree
  | .leaf => .leaf
  | .stem u => .fork .leaf u
  | .fork _ u =>
    match gpwZeroB u with
    | true => .leaf
    | false => .stem (gpwDec u)

theorem gpwDec_run : ∀ t : Tree, Tree.Run gpwProg [t] gpwDecF (gpwDec t)
  | .leaf => by repeat gpw_nav
  | .stem _ => by repeat gpw_nav
  | .fork a u => by
    have iz := gpwZero_run u
    have ih := gpwDec_run u
    cases hz : gpwZeroB u
    · rw [hz] at iz
      simp only [gpwDec, hz]
      repeat gpw_nav
      gpw_call iz
      repeat gpw_nav
    · rw [hz] at iz
      simp only [gpwDec, hz]
      repeat gpw_nav
      gpw_call iz
      repeat gpw_nav

theorem gpwDec_val : ∀ t : Tree, gpwVal (gpwDec t) = gpwVal t - 1
  | .leaf => rfl
  | .stem u => by simp only [gpwDec, gpwVal] <;> omega
  | .fork _ u => by
    have hz := gpwZeroB_eq u
    cases h : gpwZeroB u
    · rw [h] at hz
      have hu : gpwVal u ≠ 0 := fun e => by simp [e] at hz
      have ih := gpwDec_val u
      simp only [gpwDec, h, gpwVal, ih] <;> omega
    · rw [h] at hz
      have hu : gpwVal u = 0 := of_decide_eq_true hz.symm
      simp only [gpwDec, h, gpwVal, hu] <;> omega

theorem gpwMapStem_run : ∀ l : List Tree,
    Tree.Run gpwProg [Tree.encEnv l] gpwMapStemF (Tree.encEnv (l.map Tree.stem))
  | [] => by repeat gpw_nav
  | _ :: r => by have ih := gpwMapStem_run r; repeat gpw_nav

theorem gpwApp_run : ∀ l1 l2 : List Tree,
    Tree.Run gpwProg [.fork (Tree.encEnv l1) (Tree.encEnv l2)] gpwAppF (Tree.encEnv (l1 ++ l2))
  | [], _ => by repeat gpw_nav
  | _ :: r, l2 => by have ih := gpwApp_run r l2; repeat gpw_nav

theorem gpwPairA_run (x : Tree) : ∀ l : List Tree,
    Tree.Run gpwProg [.fork x (Tree.encEnv l)] gpwPairAF
      (Tree.encEnv (l.map (fun b => Tree.fork x b)))
  | [] => by repeat gpw_nav
  | _ :: r => by have ih := gpwPairA_run x r; repeat gpw_nav

theorem gpwPairs_run (l : List Tree) : ∀ l1 : List Tree,
    Tree.Run gpwProg [.fork (Tree.encEnv l1) (Tree.encEnv l)] gpwPairsF
      (Tree.encEnv (l1.flatMap (fun a => l.map (fun b => Tree.fork a b))))
  | [] => by simp only [List.flatMap_nil]; repeat gpw_nav
  | a :: r => by
    have ih := gpwPairs_run l r
    have ia := gpwPairA_run a l
    have iapp := gpwApp_run (l.map (fun b => Tree.fork a b))
      (r.flatMap (fun a => l.map (fun b => Tree.fork a b)))
    simp only [List.flatMap_cons]
    repeat gpw_nav

theorem gpwStep_run (l : List Tree) :
    Tree.Run gpwProg [Tree.encEnv l] gpwStepF
      (Tree.encEnv (.leaf :: (l.map Tree.stem ++
        l.flatMap (fun a => l.map (fun b => Tree.fork a b))))) := by
  have i1 := gpwMapStem_run l
  have i2 := gpwPairs_run l l
  have i3 := gpwApp_run (l.map Tree.stem) (l.flatMap (fun a => l.map (fun b => Tree.fork a b)))
  repeat gpw_nav

/-- **The enumeration `gpwAll`, computed**: a finite list containing every tree
of size at most `gpwVal kN` (a superset: it also contains some larger trees). -/
theorem gpwAll_run : ∀ (n : Nat) (kN : Tree), gpwVal kN = n →
    Tree.Run gpwProg [kN] gpwAllF (Tree.encEnv (gpwAll n))
  | 0, kN, h => by
    have iz := gpwZero_run kN
    have hz : gpwZeroB kN = true := by rw [gpwZeroB_eq]; exact decide_eq_true h
    rw [hz] at iz
    repeat gpw_nav
    gpw_call iz
    repeat gpw_nav
  | n + 1, kN, h => by
    have iz := gpwZero_run kN
    have hz : gpwZeroB kN = false := by rw [gpwZeroB_eq]; exact decide_eq_false (by omega)
    rw [hz] at iz
    have idec := gpwDec_run kN
    have ih := gpwAll_run n (gpwDec kN) (by rw [gpwDec_val]; omega)
    have istep := gpwStep_run (gpwAll n)
    repeat gpw_nav
    gpw_call iz
    repeat gpw_nav

theorem gpwAny_run (Ax kN s : Tree) : ∀ l : List Tree,
    Tree.Run gpwProg [.fork Ax (.fork kN (.fork s (Tree.encEnv l)))] gpwAnyF
      (gtBool (l.any (fun t => gpwAccB Ax kN t s)))
  | [] => by repeat gpw_nav
  | t :: r => by
    have ia := gpwAcc_run Ax kN t s
    have ih := gpwAny_run Ax kN s r
    cases hb : gpwAccB Ax kN t s
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.false_or]
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.true_or]
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav

theorem gpwSearch_run (Ax kN s : Tree) :
    Tree.Run gpwProg [.fork Ax (.fork kN s)] gpwSearchF
      (gtBool ((gpwAll (gpwVal kN)).any (fun t => gpwAccB Ax kN t s))) := by
  have iall := gpwAll_run (gpwVal kN) kN rfl
  have iany := gpwAny_run Ax kN s (gpwAll (gpwVal kN))
  repeat gpw_nav

theorem gpwAnyAcc_iff {Ax kN s : Tree} :
    (gpwAll (gpwVal kN)).any (fun t => gpwAccB Ax kN t s) = true ↔ gpwPrv Ax (gpwVal kN) s := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.any_eq_true.1 h
    obtain ⟨c, hR, hc⟩ := gpwAccB_iff.1 ht
    exact ⟨t, c, hR, hc⟩
  · rintro ⟨t, c, hR, hc⟩
    exact List.any_eq_true.2 ⟨t, gpwPrv_finite hR hc, gpwAccB_iff.2 ⟨c, hR, hc⟩⟩

/-- **Bounded proof search as a tree**: function 20 of `gpwProg`, compiled. On
`△ Ax (△ kN s)` it runs the checker `gpwAccF` on every tree of size at most
`gpwVal kN`. -/
def gpwSearchT : Tree := Tree.fxEntry gpwProg 20

theorem gpwSearchT_run (a r : Tree) : Tree.Run gpwProg [a] gpwSearchF r ↔ Tree.Eval gpwSearchT a r :=
  (Tree.fxCompile_exact gpwProg gpwProg_wf (f := 20) (body := gpwSearchF) rfl).2 a r

/-- **The search tree decides bounded provability.** -/
theorem gpwSearchT_tt {Ax kN s : Tree} :
    Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.tt ↔ gpwPrv Ax (gpwVal kN) s := by
  constructor
  · intro h
    have e := Tree.Run.det ((gpwSearchT_run _ _).2 h) (gpwSearch_run Ax kN s)
    apply gpwAnyAcc_iff.1
    cases hb : (gpwAll (gpwVal kN)).any (fun t => gpwAccB Ax kN t s) with
    | false => rw [hb] at e; cases e
    | true => rfl
  · intro h
    have := (gpwSearchT_run _ _).1 (gpwSearch_run Ax kN s)
    rw [gpwAnyAcc_iff.2 h] at this
    exact this

theorem gpwSearchT_ff {Ax kN s : Tree} :
    Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.ff ↔ ¬ gpwPrv Ax (gpwVal kN) s := by
  constructor
  · intro h hp
    have e := Tree.Run.det ((gpwSearchT_run _ _).2 h) (gpwSearch_run Ax kN s)
    rw [gpwAnyAcc_iff.2 hp] at e
    cases e
  · intro h
    have := (gpwSearchT_run _ _).1 (gpwSearch_run Ax kN s)
    cases hb : (gpwAll (gpwVal kN)).any (fun t => gpwAccB Ax kN t s) with
    | false => rw [hb] at this; exact this
    | true => exact absurd (gpwAnyAcc_iff.1 hb) h

end Gat
end TreeCalculus
