/-
# A reflective reversible tree calculus in six rules, and a lower bound for its kind

`RevTC` has nine rules: `sym`, `eval`, and seven forward rules on tree calculus's five
body shapes, three of them for `tri`. Its lower bound only covers deleting its own
rules. This module and `RevTCDesignCore`, `RevTCDesignTri`, `RevTCDesignLoop`,
`RevTCDesignCompile`, `RevTCDesignNec` and `RevTCDesignBound` give a calculus of the same
kind with **six rules**, and a lower bound for a class of such calculi.

**The calculus** (`RtdApply p x p' y`). Programs, reversal and `sym` are as in `RevTC`:
`△` is `eval`, `(△, q)` runs the body `q` forwards, `(△△, q)` runs it backwards, and
`rtcRev` swaps the two markers (an involution on all trees).

| rule  | program                  | input          | output program            | output     | premise                   |
|-------|--------------------------|----------------|---------------------------|------------|---------------------------|
| sym   | `p'`                     | `y`            | `p`                       | `x`        | `p x ⇒ p' y`              |
| eval  | `△`                      | `(c, x)`       | `△`                       | `(c', y)`  | `c x ⇒ c' y`              |
| stem  | `(△, △)`                 | `x`            | `(△△, △)`                 | `△x`       |                           |
| rot   | `(△, (△, a))`            | `(u, (v, w))`  | `(△△, (△, a))`            | `(w, y)`   | `a (u, v) ⇒ _ y`          |
| seq   | `(△, (△k, (a, b)))`      | `x`            | `(△△, (△k, (a, b)))`      | `z`        | `a x ⇒ _ y`, `b y ⇒ _ z`  |
| push  | `(△, ((k₁, k₂), u))`     | `x`            | `(△△, ((k₁, k₂), u))`     | `(u, x)`   |                           |

Compared with `RevTC`: `eval`, `stem` and `rot` are the same trees; `seq` reads its two
parts from the right of the body instead of `(△a, b)`; `push` reads its constant from
the right of a fork body instead of `△u`; the three `tri` rules are gone, and bodies
`△u` have no runs. So a fork body `(τ, s)` is a *case on its left part* `τ`, which is
never run: `τ = △` gives `rot s`, a stem gives `seq` on `s`, a fork gives `push s`. In
`seq` the `k`, and in `push` the `(k₁, k₂)`, only select the rule.

**Branching without `tri`.** `eval` on the program `(△, (t, s))`, built from data `t`,
applies `rot`, `seq` or `push` according to the shape of `t`, and returns `t` untouched
inside the reversed program. Evaluating such a program, rearranging, and evaluating the
reversed program permutes a constant according to the shape of `t` (`rtdDisp_run`).
From that, `rtdTri a b c` has exactly the runs of RevCore's `tri a b c`, exit assertion
included (`rtdRun_tri_iff`).

**Main results.**

* **The contract** (`rtd_contract`): `RtdApply p x p' y → p' = rtcRev p ∧ RtdApply p' y p x ∧
  ∀ q z, RtdApply p' y q z ↔ q = p ∧ z = x`; every tree is a partial injection
  (`rtdRun_det`, `rtdRun_inj`); running `rtcRev p` is running `p` backwards
  (`rtdRun_rev_iff`).
* **Reflection.** `rtdRun_eval_fork_iff`; running a program from the data backwards
  (`rtdUncall_iff`); copying a tree by building a program and evaluating it
  (`rtdCopy_iff`); **branching from `eval`** (`rtdRun_tri_iff`); **loops from `eval`**
  (`rtdLoop_iff`, the construction of `RevTCLoop` carried over).
* **Exact compilation** (`rtd_compile_iff`): for `P.allowed okNoEval = true` and any
  `ok` with `SimOk ok`, `RtdRun (rtdCompile P) x y ↔ Run ok P x y`.
* **Universality** (`rtd_universal`): if `M.WF` and `M.Computes f` then
  `RtdRun (rtdCompile (tapeProg M)) t y ↔ f t = some y`. Granting the cited completeness of
  reversible Turing machines (Bennett; Axelsen and Glück) and the unformalised transport
  of their input/output convention to `Rtm.Computes`, every computable partial injection
  on trees is a tree of this calculus.
* **Every rule is necessary** (`RevTCDesignNec`): deleting any one of the six loses one of
  six functions the full calculus computes (`rtdF_necessary_summary`, `rtd_six_necessary`),
  by the invariants of `RevTCBounds`. So no sub-calculus has five rules and the same
  abilities.
* **Examples.** `rtdDouble_iff`, `rtdHalve_iff` (flipping the marker halves), `rtd_graft`.

**A lower bound for a class** (`RevTCDesignBound`). A *marker pattern calculus* has the
programs, reversal, `sym` and `eval` above, and a list of forward rules, each given by
patterns `B` (body), `I` (input), `O` (output) and premises `(k, J, K)` (the sub-program
`σ k` maps `J σ` to `K σ`), such that distinct rules have disjoint domains `((△, B), I)`
and disjoint ranges `((△, B), O)`, and each rule is well moded in both directions. Both
the nine-rule and the six-rule calculus are members (`rtcRules_apply_iff`,
`rtdXi_apply_iff`). **Every member that compiles the eval-free RevCore programs exactly
has at least three distinct forward rules besides `eval` and `sym`**
(`rtdG_compile_needs_three`): three related inputs (`(t, ρ)` for `t` each of `△`, `△△`,
`(△, △)`) give related outputs unless three distinct rules fire at one point
(`rtdG_rel`), and RevCore's `tri` separates them. With the six-rule calculus,
`rtdG_min_three_or_four`: **the least number of forward rules besides `eval` of a member
of the class that compiles RevCore exactly is 3 or 4**, so the least number of rules
counting `sym` and `eval` is 5 or 6.

**Not proved here.**

* Whether a member of the class with three forward rules compiles RevCore exactly. By
  `rtdG_rel`, implementing the separating witness `rtdW` forces three distinct forward
  rules (individual branches are not restricted); the same three would also have to
  provide stem growth, leaf growth, composition from a leaf and the right-spine moves.
* Lower bounds outside the class: `eval` among the body rules, other polarity schemes,
  higher-order rules, or rules that run data as code other than through `eval`.
* (Each `tri` rule of the nine-rule calculus is necessary on its own among its rule
  deletions: `RevTCTri`.)
* Compiling RevCore programs that use RevCore's own `eval`; cost (`rtdTri` evaluates two
  dispatch programs and the branch per branch, plus constant rearranging; not measured).
* The completeness of reversible Turing machines (cited) and the transport of their
  convention to `Rtm.Computes` (not formalised).

Core library only; no `sorry`, no new axioms, no `native_decide`. `#print axioms` on the
main theorems shows a subset of `propext`, `Classical.choice` and `Quot.sound`.
-/
import TreeCalculus.RevTCDesignCompile
import TreeCalculus.RevTCDesignNec
import TreeCalculus.RevTCDesignBound

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Prog Run okNoEval)

/-- Runs of the class member given by the four forward rules are runs of the six-rule
calculus. -/
theorem rtdGRun_xi_iff {p x y : Tree} : RtdGRun rtdXiRules p x y ↔ RtdRun p x y :=
  rtdXi_apply_iff

/-- Runs of the class member given by the seven forward rules of `RevTCCore` are runs of
the nine-rule calculus. -/
theorem rtdGRun_rtc_iff {p x y : Tree} : RtdGRun rtcRules p x y ↔ RtcRun p x y :=
  rtcRules_apply_iff

/-- **The least number of forward rules is three or four.** The six-rule calculus is a
member of the class with four forward rules that compiles every eval-free RevCore program
exactly; every member that does so has three distinct forward rules. -/
theorem rtdG_min_three_or_four :
    (RtdGDisj rtdXiRules ∧ (∀ r ∈ rtdXiRules, r.scoped = true) ∧ rtdXiRules.length = 4 ∧
      ∀ P : Prog, P.allowed okNoEval = true →
        ∃ T, ∀ x y, RtdGRun rtdXiRules T x y ↔ Run okNoEval P x y) ∧
    (∀ R : List RtdRule, RtdGDisj R → (∀ r ∈ R, r.scoped = true) →
      (∀ P : Prog, P.allowed okNoEval = true →
        ∃ T, ∀ x y, RtdGRun R T x y ↔ Run okNoEval P x y) →
      RtdThree R ∧ 3 ≤ R.length) :=
  ⟨⟨rtdXi_disj, rtdXi_scoped, rfl, fun P hP =>
      ⟨rtdCompile P, fun x y => by rw [rtdGRun_xi_iff]; exact rtd_compile_iff P hP x y⟩⟩,
    fun _ hD hsc hc => ⟨rtdG_compile_needs_three hD hsc hc, rtdG_compile_rules_ge_three hD hsc hc⟩⟩

/-- The nine-rule calculus is a member of the class too, with seven forward rules. -/
theorem rtc_in_class :
    RtdGDisj rtcRules ∧ (∀ r ∈ rtcRules, r.scoped = true) ∧ rtcRules.length = 7 ∧
      ∀ P : Prog, P.allowed okNoEval = true →
        ∃ T, ∀ x y, RtdGRun rtcRules T x y ↔ Run okNoEval P x y :=
  ⟨rtcRules_disj, rtcRules_scoped, rfl, fun P hP =>
    ⟨rtcCompile P, fun x y => by rw [rtdGRun_rtc_iff]; exact rtc_compile_iff P hP x y⟩⟩

end RevTC
end TreeCalculus
