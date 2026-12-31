/-
# FairBot cooperates with itself, by bounded Löb's theorem for provability

The open-source prisoner's dilemma of Critch's paper (and of Barasz et al.,
"Robust cooperation in the prisoner's dilemma: program equilibrium via
provability logic", arXiv:1401.5577), in the proof system over trees
of `GatProvLobTree`. Bots see each other's code. A tree bot `prog t`
cooperates against `Y` when the tree `t`, applied to the code of `Y`, evaluates
to a leaf. FairBot with budget `k`, `fair k`, cooperates against `Y` exactly
when the system has a proof of cost at most `k` that `Y` cooperates against
`fair k` (`gpvPlays`). The system knows FairBot's definition in one direction,
as the axiom `□ₖ (play Y (fair k)) ⇒ play (fair k) Y` of cost 1, and knows a
tree bot's move from its run (`ev t ⌜Y⌝ leaf ⇒ play (prog t) Y`). Both axioms
are true, so the system stays sound (`GatProvLobTree.gpvSound`).

**FairBot against itself.** The sentence `ψ = play (fair k) (fair k)` satisfies
`⊢₁ □ₖ ψ ⇒ ψ` (the axiom with `Y = fair k`), so bounded Löb's theorem for
provability (`gpvTreeLob`, with `m = 1`) gives `⊢₁₇₉ ψ` as soon as
`263 ≤ k`; so FairBot with budget `k ≥ 263` cooperates with itself
(`gpvFair_self`), and its proof of the opponent's cooperation costs at most
179. At budget 0 it defects against everything, since every proof costs at
least one (`gpvFair_zero`).

**FairBot is not exploited.** DefectBot, the tree `K (stem leaf)`, maps every
code to `stem leaf` and so defects against everyone (`gpvDB_defects`). FairBot
defects against it at every budget (`gpvFair_vs_DB`): a proof that DefectBot
cooperates would, by soundness, make it cooperate. Against CooperateBot,
`K leaf`, FairBot cooperates from budget 4 on (`gpvFair_vs_CB`): the run of
`K leaf` takes one step and the proof costs 4.

* `gpvDB`, `gpvCB`                 DefectBot and CooperateBot, as trees
* **`gpvFair_self`**               **`263 ≤ k → gpvPlays (fair k) (fair k)`** (cooperation, by
                                   bounded Löb for provability)
* `gpvFair_self_prv`               the proof found costs at most 179
* `gpvFair_zero`                   at budget 0 FairBot defects against every bot
* **`gpvFair_vs_DB`**, `gpvDB_defects`   **FairBot defects against DefectBot, at every budget**
* `gpvFair_vs_CB`                  `4 ≤ k → gpvPlays (fair k) gpvCB`

Not proved here. FairBot is not a tree here (`GatFairBot` builds one over the
sized system): its move is defined by the system's
bounded provability, which no tree computes here (the checker is a Lean
function, and since the cost of a proof does not count the size of its
formulas there are infinitely many proofs of each cost, so bounded proof
search is not a finite loop). Its code `fork leaf ⌜k⌝` is a name, not a
program, and the system knows its definition through an axiom rather than by
reading its code; in Critch's setting FairBot is a program and that
implication is a theorem of the theory with a proof of length `O(log k)`. The
threshold 263 is what the proof gives, not the least budget at which FairBot
cooperates with itself; between 1 and 262 its move is not determined here.
Cooperation between FairBots with different budgets (Critch's robust
cooperation) is not proved, though it can be stated externally as two
`gpvPlays` propositions.
-/
import TreeCalculus.GatProvLobTree

namespace TreeCalculus
namespace Gat

/-- DefectBot: the tree `K (stem leaf)`, which answers `stem leaf` (defect) to
every code. -/
def gpvDB : GpvBot := .prog (.fork .leaf (.stem .leaf))

/-- CooperateBot: the tree `K leaf`, which answers `leaf` (cooperate) to every
code. -/
def gpvCB : GpvBot := .prog (.fork .leaf .leaf)

/-- DefectBot defects against every bot. -/
theorem gpvDB_defects (Y : GpvBot) : ¬ gpvPlays gpvDB Y := by
  rintro ⟨n, h⟩
  have e := gpvAp_K h
  cases e

/-- FairBot's definition, known to the system at cost 1, against itself:
`⊢₁ □ₖ ψ ⇒ ψ` for `ψ = play (fair k) (fair k)`. -/
theorem gpvFair_hyp (k : Nat) :
    gpvPrv 1 (.imp (gpvBx k (.play (.fair k) (.fair k))) (.play (.fair k) (.fair k))) :=
  ⟨.fair k (.fair k), rfl, Nat.le_refl _⟩

/-- By bounded Löb for provability: from budget 263 on, the system proves at
cost 179 that FairBot cooperates with itself. -/
theorem gpvFair_self_prv {k : Nat} (hk : 263 ≤ k) :
    gpvPrv 179 (.play (.fair k) (.fair k)) :=
  gpvTreeLob (gpvFair_hyp k) (by omega)

/-- **FairBot with budget `k ≥ 263` cooperates with itself.** -/
theorem gpvFair_self {k : Nat} (hk : 263 ≤ k) : gpvPlays (.fair k) (.fair k) := by
  show gpvPrv k (.play (.fair k) (.fair k))
  exact gpvPrv_mono (by omega) (gpvFair_self_prv hk)

/-- At budget 0 FairBot defects against every bot: every proof costs at least 1. -/
theorem gpvFair_zero (Y : GpvBot) : ¬ gpvPlays (.fair 0) Y := by
  rintro ⟨p, _, hc⟩
  have := gpvCost_pos p
  omega

/-- **FairBot is not exploited by DefectBot**, at any budget. -/
theorem gpvFair_vs_DB (k : Nat) : ¬ gpvPlays (.fair k) gpvDB :=
  fun h => gpvDB_defects (.fair k) (gpvSound_prv h)

/-- FairBot cooperates with CooperateBot from budget 4 on. -/
theorem gpvFair_vs_CB {k : Nat} (hk : 4 ≤ k) : gpvPlays (.fair k) gpvCB := by
  have h1 : gpvPrv 1 (.imp (.ev (.fork .leaf .leaf) (gpvBotEnc (.fair k)) .leaf)
      (.play gpvCB (.fair k))) := ⟨.prog (.fork .leaf .leaf) (.fair k), rfl, Nat.le_refl _⟩
  have h2 : gpvPrv (1 + 1) (.ev (.fork .leaf .leaf) (gpvBotEnc (.fair k)) .leaf) :=
    gpvPrv_run (Tree.EvalC.k _ _)
  exact gpvPrv_mono (by omega) (gpvPrv_mp h1 h2)

/-- The checker runs: FairBot's proof at budget 4 that CooperateBot cooperates
with it, and its cost. -/
example :
    gpvCheck (.mp (.prog (.fork .leaf .leaf) (.fair 4))
        (.run (.fork .leaf .leaf) (gpvBotEnc (.fair 4)) .leaf 1)) = some (.play gpvCB (.fair 4))
    ∧ gpvCost (.mp (.prog (.fork .leaf .leaf) (.fair 4))
        (.run (.fork .leaf .leaf) (gpvBotEnc (.fair 4)) .leaf 1)) = 4 := by
  decide +kernel

end Gat
end TreeCalculus
