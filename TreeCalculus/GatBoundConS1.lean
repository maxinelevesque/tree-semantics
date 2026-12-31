/-
# Bounded consistency in the base system `S₁`: by running the search, and not below half the grade

The base system `S₁ = gpwPrv gpbAx` of `GatPrudentBotAx` has no reflection
rule. Its sentences are quantifier-free: implications, evaluation claims and
its own bounded box. This module settles what can be proved here about the
cost of `Con_K = □_K ⊥ ⇒ ⊥` (`gpbCon K`) in `S₁`.

**Upper bound, by running** (`gbkS1_con_run`). The search tree answers `ff` on
`△ gpbAx (△ ⌜K⌝ ⊥)` (`S₁` is consistent, and `gpwSearchT_ff`), in some number
`n` of steps; then `S₁ ⊢ Con_K` at cost `n + 10 |S| + 10 |gpbAx| + 20 B K + 60000`
(`S = gpwSearchT`): the run proves the search's `ff`, search reflection R1
gives `□_K ⊥ ⇒ S … ⇓ tt`, and determinism R4 refutes the pair. So `S₁` does prove
every `Con_K`. No bound on `n` is proved in this module: the search enumerates a height-bounded
collection (`gpwAll`) that contains every tree of size at most `K` and grows
doubly exponentially, and `GatProvLobXProg` gives no
cost bound for the search tree. `GatSearchUpperBound` and `GatSearchUpperS1`
now supply structural runtime and consistency-proof bounds. The later
`GatSearchClosedS1` eliminates their candidate-dependent computations into
an arithmetic size-only bound on this same counted witness and proof grade.

**Lower bound, by bounded Löb** (`gbkS1_con_lower`): every proof of `Con_K` in
`S₁` has cost `m` with `K < 2m + 1800 B K + 3193700`, so at least about `K / 2`
(round 11's `gpbS1_noCon`, restated). Combined with the upper bound, it is
also a lower bound on the search's running time (`gbkS1_search_lower`).

**What blocks a better lower bound.** The Friedman–Pudlák lower bounds
(`n^ε`, Pudlák 1986 Thm 3.1; `n / log² n`, Pudlák 1987) use a formalized,
polynomially bounded necessitation inside the theory (Pudlák's Handbook
Lemma 6.2.1: "`‖φ‖ ≤ n` implies `‖Pr(n, φ)‖ ≤ f(n)`", provable in `T`); a
quantifier-free system without free variables cannot state that implication,
so the argument does not apply. Löb's argument, which only uses the
derivability conditions for fixed sentences, gives the linear bound above.
A system-specific lower bound (every `S₁`-proof of a closed search fact costs
at least the search's steps) would need an invariant showing that no rule of
`S₁` (in particular R2 with hypotheses, the template rule and Löb-style
arguments) can shortcut a run; that is not proved. So in `S₁` the cost of
`Con_K` is known to lie between about `K / 2` and the search's running time.

* `gbkS1_search_ff`, **`gbkS1_con_run`**   `S₁` proves `Con_K` by running the search
* **`gbkS1_con_lower`**, `gbkS1_search_lower`   at least about `K / 2`

Not proved here. No lower bound beyond the linear one. Round 13
`GatSearchUpperS1.gsuS1_con` supplies an unconditional executable recursive
upper bound in `K`, using the actual search cost; a simplified size-only
closed form remains open. Compare `GatBoundConSys`,
where the extension `S₁⁺` proves its own `Con_K` at cost linear in `K`; the two
sentences have the same tree but different meanings (each box is its own
system's provability), so this is not a comparison of the same statement.
-/
import TreeCalculus.GatPrudentBotSys

namespace TreeCalculus
namespace Gat

/-- The search for a proof of `⊥` in `S₁` within `K` answers `ff`. -/
theorem gbkS1_search_ff (K : Nat) : Tree.Eval gpwSearchT (gfbQuery gpbAx K .leaf) Tree.ff := by
  have h := gpwSearchT_ff (Ax := gpbAx) (kN := gpwN K) (s := .leaf)
  rw [gpwVal_N] at h
  exact h.2 (gpbConsistent K)

/-- **`S₁` proves `Con_K` by running its search**: at cost `n + 10 |S| + 10 |gpbAx| + 20 B K + 60000`,
where `n` is the number of steps of the search's run. -/
theorem gbkS1_con_run (K : Nat) : ∃ n, Tree.EvalC gpwSearchT (gfbQuery gpbAx K .leaf) Tree.ff n ∧
    gpwPrv gpbAx (n + 10 * gpwSearchT.size + 10 * gpbAx.size + 20 * gpwB K + 60000) (gpbCon K) := by
  obtain ⟨n, hn⟩ := (gbkS1_search_ff K).cost
  refine ⟨n, hn, ?_⟩
  have r1 : gpwPrv gpbAx _ (gpwImp (gpwBx K .leaf)
      (gpwEv gpwSearchT (gfbQuery gpbAx K .leaf) Tree.tt)) :=
    gpbAx_R1 (gpwN K) .leaf
  have r4 := gpbAx_R4 gpwSearchT (gfbQuery gpbAx K .leaf) .leaf
  have p := gpbSyl r1 r4
  have run := gpwPrv_run (Ax := gpbAx) hn
  have p' := gpbPerm p run
  have b1 := gpwN_size K
  refine gpwPrv_mono ?_ p'
  simp only [gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
  omega

/-- **The lower bound in `S₁`** (bounded Löb): `K < 2m + 1800 B K + 3193700` for every
proof of `Con_K` of cost `m`. -/
theorem gbkS1_con_lower {K m : Nat} (h : gpwPrv gpbAx m (gpbCon K)) :
    K < 2 * m + 1800 * gpwB K + 3193700 := by
  apply Nat.lt_of_not_le
  intro hk
  exact gpbS1_noCon (K := K) (m := m) (by omega) h

/-- **Löb bounds the search's running time from below**: the search for a proof
of `⊥` within `K` runs at least about `K / 2` steps. -/
theorem gbkS1_search_lower {K n : Nat}
    (hn : Tree.EvalC gpwSearchT (gfbQuery gpbAx K .leaf) Tree.ff n) :
    K < 2 * (n + 10 * gpwSearchT.size + 10 * gpbAx.size + 20 * gpwB K + 60000)
      + 1800 * gpwB K + 3193700 := by
  obtain ⟨n', hn', hp⟩ := gbkS1_con_run K
  have e := (Tree.EvalC.det hn hn').2
  subst e
  exact gbkS1_con_lower hp

end Gat
end TreeCalculus
