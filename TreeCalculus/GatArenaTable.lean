/-
# One arena for proof, simulation and similarity bots: the cross table, equilibria and robustness

Seven bots, all closed trees in one calculus, each given the other's code:
DefectBot `gfbDB` and CooperateBot `gfbCB` (round 10), CliqueBot `garCQ τ`
and the similarity bot `garSM σ` (they read code: the equality test),
the grounded simulator `garGS tt b` (it runs code: the `EvalC`-budgeted
interpreter, default Cooperate), FairBot `gpbFB k` and PrudentBot `gpbPB k`
(they prove: round 11's proof search in `S₁` and `S₂ = S₁ + Con_{4k}`).
`GatArenaBots` gives the reading and running bots' exact behaviour,
`GatArenaLower` a lower bound on the proof-based bots' running time.

**The window.** The table holds for every FairBot/PrudentBot budget
`k ≥ gpbThr` (round 11's threshold) and every simulation budget `b` with
`GarWin b k`: `13478 ≤ b` (so that the simulator finishes simulating CliqueBot
and the similarity bot, which cost 10391 and at most 13478 steps against it)
and `2 (4004 b + 4 |garX| + 10000) ≤ k` (so that FairBot and PrudentBot can
afford to prove what the simulator does by running it). The window is not
empty: `b = 13478` works for every large enough `k` (`garWin_ex`).

**The table** (`garTable`; row = the bot that answers; tags `τ`, `σ` any):

|              | DB | CB | CQ | SM | GS | FB | PB |
|--------------|----|----|----|----|----|----|----|
| DefectBot    | D  | D  | D  | D  | D  | D  | D  |
| CooperateBot | C  | C  | C  | C  | C  | C  | C  |
| CliqueBot    | D  | D  | C  | D  | D  | D  | D  |
| Similarity   | D  | D  | D  | C  | D  | D  | D  |
| GS (dflt C)  | D  | C  | D  | D  | C  | C  | C  |
| FairBot      | D  | C  | D  | D  | C  | C  | C  |
| PrudentBot   | D  | D  | D  | D  | C  | C  | C  |

**How each kind of cell is proved, and what it costs.** DB and CB answer in
one step. CliqueBot and the similarity bot compare code: exact costs, e.g.
CliqueBot answers the simulator in exactly 10391 steps, DefectBot in 4460,
CooperateBot in 4578 (`GatArenaBots`). The simulator copies runs that fit its
budget (cost at most `4000 j + 2855` for a run of cost `j`) and answers `C`
on timeouts (cost at most `4000 (b + 1) + 2456`). FairBot's and PrudentBot's
cells are theorems of their systems, never runs of the search: defections
against bots that defect against them by soundness (`garFB_def_of`,
`garPB_def_of`), the round-11 cells from round 11.

**The cross-mechanism cells, FairBot/PrudentBot against the simulator.**
The simulator's run of FairBot (or PrudentBot) against itself times out:
every run of their search costs more than `181 k + 18` steps
(`garFB_cost`, `garPB_cost`), far beyond `b`. So the simulator answers its
default, `C`. Its run against FairBot is then an ordinary computation of at
most `4000 (b + 1) + 2456` steps, which `S₁` proves by running it, at cost
`4000 (b + 1) + 2456 + |GS| + |FB| + 8` (`garGS_FB_prv`); so FairBot finds a
proof within `k` and cooperates. PrudentBot also needs `S₂` to prove that the
simulator defects against DefectBot, which it does by running that cheap
game. No Löb is needed in these cells. Note the asymmetry: FairBot cooperates
with the simulator because the simulator's default is `C`; the simulator never
learns what FairBot does.

**Equilibria** (`garNash_iff`, `garNash_class`). For Prisoner's Dilemma
payoffs `T > R > P > S` (`GarPD`; moves: a tree cooperates when it answers
`tt`, anything else, including no answer, is defection), a self-cooperating
`X` makes `(X, X)` a Nash equilibrium of the program game over **all** trees
exactly when `X` is unexploitable (whoever gets `X`'s cooperation cooperates
back). Classified: `(X, X)` is an equilibrium for CliqueBot, the similarity
bot, FairBot and PrudentBot (cooperative), and for DefectBot (mutual
defection); not for CooperateBot (DefectBot exploits it), not for the
simulator with default `C` (the tree `garE` exploits it), and not for the
simulator with default `D` and budget `b ≥ 1` (it defects against itself, and
CooperateBot then gets `R > P` against it; at `b = 0` it always defects and is
an equilibrium like DefectBot).

**Robustness across mechanisms** (`garRobust`): CliqueBots with different
tags defect against each other; similarity bots with any tags cooperate;
simulators with the same default answer it to each other whatever their
budgets; FairBot and PrudentBot cooperate (round 11); the simulator cooperates
with FairBot and with PrudentBot in both directions (in the window); and
every pair across {CliqueBot, similarity bot} × {each other, simulator,
FairBot, PrudentBot} defects in both directions.

Prior work. Oesterheld ("A note on the compatibility of different robust
program equilibria of the Prisoner's Dilemma", arXiv:2211.05057, Thm 1)
proves on paper, with unbounded PA and randomness, that DUPOC (FairBot),
CIMCIC, PrudentBot_θ and ε-grounded FairBot cooperate pairwise (for
`0 < ε ≤ 2/3` and `θ ≤ 1 − ε`) and form
equilibria, and that CliqueBot (CwC) is compatible with none of them; the
cells FB–GS, PB–GS, FB–PB and CQ–others here are bounded, deterministic,
cost-explicit, machine-checked counterparts. Unlike ε-grounded FairBot, the
deterministic simulator here is exploitable (with default `C`) or
self-defecting (with default `D`), see `garGS_dilemma`. Oesterheld, Treutlein,
Grosse, Conitzer and Foerster (NeurIPS 2023) study similarity given as a
number; here similarity is a code comparison with a tolerance (the tag).

* `garFB_def_of`, `garPB_def_of`   defection against defectors, by soundness
* `garNum_size`, `garGS_size`, `garBlo`, `GarWin`, `garWin_ex`   the window
* `garGS_FB_prv`, **`garFB_GS`**, **`garPB_GS`**   the cross-mechanism cells
* `garRowCQ`, `garRowSM`, `garRowGS`, `garRowFB`, `garRowPB`, **`garTable`**   the table
* `GarPD`, `garPD0`, `garPay`, `GarNash`, `garNash_of`, `garNash_not`, **`garNash_iff`**,
  `garNash_DB`, **`garNash_class`**   equilibria
* **`garRobust`**                  robustness across mechanisms

Not proved here. Mixed strategies are not covered: every bot is deterministic,
and the simulator is the deterministic analogue of ε-grounding, not
ε-grounding. The table is for one FairBot/PrudentBot budget `k` and one
simulation budget `b` in the window; below `13478` the table is not stated
(below `10391`, the exact cost of CliqueBot's run against the simulator, the
simulator would time out and cooperate with a defecting CliqueBot, but no
theorem says so), and for `b` comparable to `k` nothing is proved about the
simulator against FairBot or PrudentBot (their search would then have to be
bounded from above, and FairBot would have to prove a run longer than its
budget). The equilibrium notion is pure Nash over all trees for a single
symmetric pair `(X, X)`; equilibria between different bots are not
classified. The costs of FairBot's and PrudentBot's own runs are bounded only
from below. The similarity bot's tolerance is one fixed subtree (the tag);
no graded similarity is treated.
-/
import TreeCalculus.GatArenaLower

namespace TreeCalculus
namespace Gat

/-! ## Proof-based bots defect against defectors, by soundness -/

theorem garFB_def_of {k : Nat} {Y : Tree} (h : Tree.Eval Y (gpbFB k) Tree.ff) :
    Tree.Eval (gpbFB k) Y Tree.ff := by
  apply (gpbFB_defect_iff k Y).2
  intro hp
  have ht : ∃ m, Tree.ap m Y (gpbFB k) = some Tree.tt := gpwSound_prv gpbAx_true hp
  have e := Tree.Eval.det h (Tree.eval_iff_ap.2 ht)
  simp [Tree.tt, Tree.ff] at e

theorem garPB_def_of {k k' K : Nat} {Y : Tree} (h : Tree.Eval Y (gpbP k k' K) Tree.ff) :
    Tree.Eval (gpbP k k' K) Y Tree.ff := by
  apply (gpbP_defect_iff k k' K Y).2
  rintro ⟨p1, _⟩
  have ht : ∃ m, Tree.ap m Y (gpbP k k' K) = some Tree.tt := gpwSound_prv gpbAx_true p1
  have e := Tree.Eval.det h (Tree.eval_iff_ap.2 ht)
  simp [Tree.tt, Tree.ff] at e

/-! ## The window -/

theorem garNum_size : ∀ b : Nat, (Tree.num b).size = b + 1
  | 0 => rfl
  | b + 1 => by simp only [Tree.num, Tree.size, garNum_size b]

theorem garGS_size (d : Tree) (b : Nat) :
    (garGS d b).size = 2 * garX.size + 2 * d.size + 2 * b + 22 := by
  simp only [garGS, garBot, garW, gfbSelf, Tree.size, garNum_size]
  omega

/-- The simulation budget above which the simulator finishes simulating
CliqueBot and the similarity bot. -/
def garBlo : Nat := 13478

/-- **The window** of simulation budgets `b` for the FairBot/PrudentBot budget `k`. -/
def GarWin (b k : Nat) : Prop := garBlo ≤ b ∧ 2 * (4004 * b + 4 * garX.size + 10000) ≤ k

theorem garWin_ex (k : Nat) (hk : 2 * (4004 * garBlo + 4 * garX.size + 10000) ≤ k) :
    GarWin garBlo k :=
  ⟨Nat.le_refl _, hk⟩

/-! ## The cross-mechanism cells -/

/-- **`S₁` proves that the simulator cooperates with FairBot**, by running it,
at an explicit cost, once the simulator's budget is below FairBot's search. -/
theorem garGS_FB_prv (k b : Nat) (hb : b ≤ 181 * k + 18) :
    gpwPrv gpbAx (4000 * (b + 1) + 2456 + (garGS Tree.tt b).size + (gpbFB k).size + 8)
      (gpwEv (garGS Tree.tt b) (gpbFB k) Tree.tt) := by
  have hf : ∀ r j, Tree.EvalC (gpbFB k) (garGS Tree.tt b) r j → b < j := fun r j h => by
    have := garFB_cost k h
    omega
  obtain ⟨n, hn, -, hnb⟩ := garGS_default hf
  exact gpwPrv_mono (by omega) (gpwPrv_run (Ax := gpbAx) hn)

/-- **FairBot cooperates with the simulator** (in the window). -/
theorem garFB_GS (k b : Nat) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    Tree.Eval (gpbFB k) (garGS Tree.tt b) Tree.tt := by
  have hb := gpbBig_of k hk
  unfold GarWin garBlo at hw
  have p := garGS_FB_prv k b (by omega)
  apply (gpbFB_coop_iff k _).2
  refine gpwPrv_mono ?_ p
  have hs := garGS_size Tree.tt b
  have ht : Tree.tt.size = 2 := rfl
  omega

/-- **PrudentBot cooperates with the simulator** (in the window): `S₁` proves the
simulator cooperates with it, and `S₂` that the simulator defects against
DefectBot, both by running. -/
theorem garPB_GS (k b : Nat) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    Tree.Eval (gpbPB k) (garGS Tree.tt b) Tree.tt := by
  have hb := gpbBig_of k hk
  unfold GarWin garBlo at hw
  have hs := garGS_size Tree.tt b
  have ht : Tree.tt.size = 2 := rfl
  apply (gpbP_coop_iff k k (4 * k) _).2
  constructor
  · have hf : ∀ r j, Tree.EvalC (gpbP k k (4 * k)) (garGS Tree.tt b) r j → b < j :=
      fun r j h => by
        have := garPB_cost k k (4 * k) h
        omega
    obtain ⟨n, hn, -, hnb⟩ := garGS_default hf
    have p := gpwPrv_run (Ax := gpbAx) hn
    refine gpwPrv_mono ?_ p
    have hP : (gpbPB k).size = (gpbP k k (4 * k)).size := rfl
    omega
  · have hDB : Tree.EvalC gfbDB (garGS Tree.tt b) Tree.ff 1 := Tree.EvalC.k _ _
    obtain ⟨n, hn, -, hnb⟩ := garGS_copy hDB (by omega)
    have p := gpbPrv2_of (K := 4 * k) (gpwPrv_run (Ax := gpbAx) hn)
    unfold gpbPrv2 at p ⊢
    refine gpwPrv_mono ?_ p
    have hc := gpbCon_size (4 * k)
    have hN := gpwN_size (4 * k)
    have h4 := gpbB_quad (k := k) (by omega)
    have hψ : (gpwEv (garGS Tree.tt b) gfbDB Tree.ff).size = (garGS Tree.tt b).size + 9 := by
      simp only [gpwEv, gfbDB, Tree.ff, Tree.size]
      omega
    have hd : gfbDB.size = 3 := rfl
    omega

/-! ## The table, row by row -/

theorem garRowCQ (k b : Nat) (τ σ : Tree) :
    Tree.Eval (garCQ τ) gfbDB Tree.ff ∧ Tree.Eval (garCQ τ) gfbCB Tree.ff ∧
    Tree.Eval (garCQ τ) (garCQ τ) Tree.tt ∧ Tree.Eval (garCQ τ) (garSM σ) Tree.ff ∧
    Tree.Eval (garCQ τ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garCQ τ) (gpbFB k) Tree.ff ∧
    Tree.Eval (garCQ τ) (gpbPB k) Tree.ff := by
  refine ⟨garCQ_def ?_, garCQ_def ?_, (garCQ_coop_iff τ _).2 rfl, garCQ_def ?_, garCQ_def ?_,
    garCQ_def ?_, garCQ_def ?_⟩
  · simp [gfbDB, garCQ, garBot, garW, gfbSelf]
  · simp [gfbCB, garCQ, garBot, garW, gfbSelf]
  · simp [garSM, garCQ, garBot, garW, gfbSelf]
  · simp [garGS, garCQ, garBot, garW, gfbSelf]
  · simp [gpbFB, gfbFOf, gfbComp, garCQ, garBot, garW, gfbSelf]
  · simp [gpbPB, gpbP, gpbPBOf, gpbI, garCQ, garBot, garW, gfbSelf]

theorem garRowSM (k b : Nat) (τ σ : Tree) :
    Tree.Eval (garSM σ) gfbDB Tree.ff ∧ Tree.Eval (garSM σ) gfbCB Tree.ff ∧
    Tree.Eval (garSM σ) (garCQ τ) Tree.ff ∧ Tree.Eval (garSM σ) (garSM σ) Tree.tt ∧
    Tree.Eval (garSM σ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garSM σ) (gpbFB k) Tree.ff ∧
    Tree.Eval (garSM σ) (gpbPB k) Tree.ff := by
  refine ⟨garSM_def ?_, garSM_def ?_, garSM_def ?_, (garSM_coop_iff σ _).2 ⟨σ, rfl⟩,
    garSM_def ?_, garSM_def ?_, garSM_def ?_⟩
  · intro t; simp [gfbDB, garSM, garBot, garW, gfbSelf]
  · intro t; simp [gfbCB, garSM, garBot, garW, gfbSelf]
  · intro t; simp [garCQ, garSM, garBot, garW, gfbSelf]
  · intro t; simp [garGS, garSM, garBot, garW, gfbSelf]
  · intro t; simp [gpbFB, gfbFOf, gfbComp, garSM, garBot, garW, gfbSelf]
  · intro t; simp [gpbPB, gpbP, gpbPBOf, gpbI, garSM, garBot, garW, gfbSelf]

theorem garRowGS (k b : Nat) (τ σ : Tree) (hw : GarWin b k) :
    Tree.Eval (garGS Tree.tt b) gfbDB Tree.ff ∧ Tree.Eval (garGS Tree.tt b) gfbCB Tree.tt ∧
    Tree.Eval (garGS Tree.tt b) (garCQ τ) Tree.ff ∧ Tree.Eval (garGS Tree.tt b) (garSM σ) Tree.ff ∧
    Tree.Eval (garGS Tree.tt b) (garGS Tree.tt b) Tree.tt ∧
    Tree.Eval (garGS Tree.tt b) (gpbFB k) Tree.tt ∧ Tree.Eval (garGS Tree.tt b) (gpbPB k) Tree.tt := by
  unfold GarWin garBlo at hw
  have hDB : Tree.EvalC gfbDB (garGS Tree.tt b) Tree.ff 1 := Tree.EvalC.k _ _
  have hCB : Tree.EvalC gfbCB (garGS Tree.tt b) Tree.tt 1 := Tree.EvalC.k _ _
  obtain ⟨n1, h1, -⟩ := garGS_copy hDB (by omega)
  obtain ⟨n2, h2, -⟩ := garGS_copy hCB (by omega)
  obtain ⟨n3, h3, -⟩ := garGS_copy (garCQ_GS_cost Tree.tt τ b) (by omega)
  obtain ⟨m4, hm4, e4⟩ := garSM_GS_cost Tree.tt σ b
  obtain ⟨n4, h4, -⟩ := garGS_copy e4 (by omega)
  obtain ⟨n5, h5, -⟩ := garGS_self Tree.tt b
  have hF : ∀ r j, Tree.EvalC (gpbFB k) (garGS Tree.tt b) r j → b < j := fun r j h => by
    have := garFB_cost k h
    omega
  have hP : ∀ r j, Tree.EvalC (gpbPB k) (garGS Tree.tt b) r j → b < j := fun r j h => by
    have := garPB_cost k k (4 * k) h
    omega
  obtain ⟨n6, h6, -⟩ := garGS_default hF
  obtain ⟨n7, h7, -⟩ := garGS_default hP
  exact ⟨h1.eval, h2.eval, h3.eval, h4.eval, h5.eval, h6.eval, h7.eval⟩

theorem garRowFB (k b : Nat) (τ σ : Tree) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    Tree.Eval (gpbFB k) gfbDB Tree.ff ∧ Tree.Eval (gpbFB k) gfbCB Tree.tt ∧
    Tree.Eval (gpbFB k) (garCQ τ) Tree.ff ∧ Tree.Eval (gpbFB k) (garSM σ) Tree.ff ∧
    Tree.Eval (gpbFB k) (garGS Tree.tt b) Tree.tt ∧ Tree.Eval (gpbFB k) (gpbFB k) Tree.tt ∧
    Tree.Eval (gpbFB k) (gpbPB k) Tree.tt := by
  have hb := gpbBig_of k hk
  have hFC : (gpbFB k).size + 13 ≤ k := by
    revert hb
    generalize (gpbPB k).size = P
    generalize (gpbFB k).size = F
    intro hb
    omega
  exact ⟨gpbFB_DB k, gpbFB_CB_of k hFC, garFB_def_of (garRowCQ k b τ σ).2.2.2.2.2.1,
    garFB_def_of (garRowSM k b τ σ).2.2.2.2.2.1, garFB_GS k b hk hw, gpbFB_self_of k hb,
    (gpbMutual k hk).2⟩

theorem garRowPB (k b : Nat) (τ σ : Tree) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    Tree.Eval (gpbPB k) gfbDB Tree.ff ∧ Tree.Eval (gpbPB k) gfbCB Tree.ff ∧
    Tree.Eval (gpbPB k) (garCQ τ) Tree.ff ∧ Tree.Eval (gpbPB k) (garSM σ) Tree.ff ∧
    Tree.Eval (gpbPB k) (garGS Tree.tt b) Tree.tt ∧ Tree.Eval (gpbPB k) (gpbFB k) Tree.tt ∧
    Tree.Eval (gpbPB k) (gpbPB k) Tree.tt :=
  ⟨gpbP_DB k k (4 * k), gpbP_CB k k (4 * k), garPB_def_of (garRowCQ k b τ σ).2.2.2.2.2.2,
    garPB_def_of (garRowSM k b τ σ).2.2.2.2.2.2, garPB_GS k b hk hw, (gpbMutual k hk).1,
    gpbPB_self k hk⟩

/-- **The cross table** of DefectBot, CooperateBot, CliqueBot, the similarity
bot, the grounded simulator (default `C`), FairBot and PrudentBot, for every
`k ≥ gpbThr` and every simulation budget `b` in the window. Row `A`, column
`B`: what `A` answers on `B`'s code. -/
theorem garTable (k b : Nat) (τ σ : Tree) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    (Tree.Eval gfbDB gfbDB Tree.ff ∧ Tree.Eval gfbDB gfbCB Tree.ff ∧
      Tree.Eval gfbDB (garCQ τ) Tree.ff ∧ Tree.Eval gfbDB (garSM σ) Tree.ff ∧
      Tree.Eval gfbDB (garGS Tree.tt b) Tree.ff ∧ Tree.Eval gfbDB (gpbFB k) Tree.ff ∧
      Tree.Eval gfbDB (gpbPB k) Tree.ff) ∧
    (Tree.Eval gfbCB gfbDB Tree.tt ∧ Tree.Eval gfbCB gfbCB Tree.tt ∧
      Tree.Eval gfbCB (garCQ τ) Tree.tt ∧ Tree.Eval gfbCB (garSM σ) Tree.tt ∧
      Tree.Eval gfbCB (garGS Tree.tt b) Tree.tt ∧ Tree.Eval gfbCB (gpbFB k) Tree.tt ∧
      Tree.Eval gfbCB (gpbPB k) Tree.tt) ∧
    (Tree.Eval (garCQ τ) gfbDB Tree.ff ∧ Tree.Eval (garCQ τ) gfbCB Tree.ff ∧
      Tree.Eval (garCQ τ) (garCQ τ) Tree.tt ∧ Tree.Eval (garCQ τ) (garSM σ) Tree.ff ∧
      Tree.Eval (garCQ τ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garCQ τ) (gpbFB k) Tree.ff ∧
      Tree.Eval (garCQ τ) (gpbPB k) Tree.ff) ∧
    (Tree.Eval (garSM σ) gfbDB Tree.ff ∧ Tree.Eval (garSM σ) gfbCB Tree.ff ∧
      Tree.Eval (garSM σ) (garCQ τ) Tree.ff ∧ Tree.Eval (garSM σ) (garSM σ) Tree.tt ∧
      Tree.Eval (garSM σ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garSM σ) (gpbFB k) Tree.ff ∧
      Tree.Eval (garSM σ) (gpbPB k) Tree.ff) ∧
    (Tree.Eval (garGS Tree.tt b) gfbDB Tree.ff ∧ Tree.Eval (garGS Tree.tt b) gfbCB Tree.tt ∧
      Tree.Eval (garGS Tree.tt b) (garCQ τ) Tree.ff ∧ Tree.Eval (garGS Tree.tt b) (garSM σ) Tree.ff ∧
      Tree.Eval (garGS Tree.tt b) (garGS Tree.tt b) Tree.tt ∧
      Tree.Eval (garGS Tree.tt b) (gpbFB k) Tree.tt ∧ Tree.Eval (garGS Tree.tt b) (gpbPB k) Tree.tt) ∧
    (Tree.Eval (gpbFB k) gfbDB Tree.ff ∧ Tree.Eval (gpbFB k) gfbCB Tree.tt ∧
      Tree.Eval (gpbFB k) (garCQ τ) Tree.ff ∧ Tree.Eval (gpbFB k) (garSM σ) Tree.ff ∧
      Tree.Eval (gpbFB k) (garGS Tree.tt b) Tree.tt ∧ Tree.Eval (gpbFB k) (gpbFB k) Tree.tt ∧
      Tree.Eval (gpbFB k) (gpbPB k) Tree.tt) ∧
    (Tree.Eval (gpbPB k) gfbDB Tree.ff ∧ Tree.Eval (gpbPB k) gfbCB Tree.ff ∧
      Tree.Eval (gpbPB k) (garCQ τ) Tree.ff ∧ Tree.Eval (gpbPB k) (garSM σ) Tree.ff ∧
      Tree.Eval (gpbPB k) (garGS Tree.tt b) Tree.tt ∧ Tree.Eval (gpbPB k) (gpbFB k) Tree.tt ∧
      Tree.Eval (gpbPB k) (gpbPB k) Tree.tt) :=
  ⟨⟨gpbDB_any _, gpbDB_any _, gpbDB_any _, gpbDB_any _, gpbDB_any _, gpbDB_any _, gpbDB_any _⟩,
    ⟨gpbCB_any _, gpbCB_any _, gpbCB_any _, gpbCB_any _, gpbCB_any _, gpbCB_any _, gpbCB_any _⟩,
    garRowCQ k b τ σ, garRowSM k b τ σ, garRowGS k b τ σ hw, garRowFB k b τ σ hk hw,
    garRowPB k b τ σ hk hw⟩

/-! ## Equilibria -/

/-- Prisoner's Dilemma payoffs `T > R > P > S`. -/
structure GarPD where
  T : Nat
  R : Nat
  P : Nat
  S : Nat
  hTR : R < T
  hRP : P < R
  hPS : S < P

/-- The payoffs of Oesterheld (2022): `T, R, P, S = 4, 3, 1, 0`. -/
def garPD0 : GarPD := ⟨4, 3, 1, 0, by omega, by omega, by omega⟩

/-- The payoff of `A` against `B`: a tree cooperates when it answers `tt`;
anything else (another answer, or none) is defection. -/
noncomputable def garPay (g : GarPD) (A B : Tree) : Nat := by
  classical
  exact if Tree.Eval A B Tree.tt then (if Tree.Eval B A Tree.tt then g.R else g.S)
    else (if Tree.Eval B A Tree.tt then g.T else g.P)

/-- **A Nash equilibrium of the program game over all trees.** -/
def GarNash (g : GarPD) (A B : Tree) : Prop :=
  (∀ A', garPay g A' B ≤ garPay g A B) ∧ (∀ B', garPay g B' A ≤ garPay g B A)

section
variable (g : GarPD) {A B : Tree}

theorem garPay_cc (h1 : Tree.Eval A B Tree.tt) (h2 : Tree.Eval B A Tree.tt) : garPay g A B = g.R := by
  simp [garPay, h1, h2]
theorem garPay_cd (h1 : Tree.Eval A B Tree.tt) (h2 : ¬ Tree.Eval B A Tree.tt) : garPay g A B = g.S := by
  simp [garPay, h1, h2]
theorem garPay_dc (h1 : ¬ Tree.Eval A B Tree.tt) (h2 : Tree.Eval B A Tree.tt) : garPay g A B = g.T := by
  simp [garPay, h1, h2]
theorem garPay_dd (h1 : ¬ Tree.Eval A B Tree.tt) (h2 : ¬ Tree.Eval B A Tree.tt) : garPay g A B = g.P := by
  simp [garPay, h1, h2]

end

theorem garNot_tt {A B : Tree} (h : Tree.Eval A B Tree.ff) : ¬ Tree.Eval A B Tree.tt := fun h' => by
  have e := Tree.Eval.det h h'
  simp [Tree.tt, Tree.ff] at e

/-- An unexploitable self-cooperator is a Nash equilibrium with itself. -/
theorem garNash_of (g : GarPD) {X : Tree} (hX : Tree.Eval X X Tree.tt)
    (hu : ∀ Y, Tree.Eval X Y Tree.tt → Tree.Eval Y X Tree.tt) : GarNash g X X := by
  have key : ∀ Y, garPay g Y X ≤ garPay g X X := by
    intro Y
    rw [garPay_cc g hX hX]
    by_cases h1 : Tree.Eval X Y Tree.tt
    · rw [garPay_cc g (hu Y h1) h1]
      exact Nat.le_refl _
    · by_cases h2 : Tree.Eval Y X Tree.tt
      · rw [garPay_cd g h2 h1]
        have := g.hPS
        have := g.hRP
        omega
      · rw [garPay_dd g h2 h1]
        have := g.hRP
        omega
  exact ⟨key, key⟩

/-- An exploitable self-cooperator is not. -/
theorem garNash_not (g : GarPD) {X : Tree} (hX : Tree.Eval X X Tree.tt) (Y : Tree)
    (h1 : Tree.Eval X Y Tree.tt) (h2 : ¬ Tree.Eval Y X Tree.tt) : ¬ GarNash g X X := by
  intro N
  have h := N.1 Y
  rw [garPay_dc g h2 h1, garPay_cc g hX hX] at h
  have := g.hTR
  omega

/-- **For a self-cooperating tree, `(X, X)` is a Nash equilibrium over all
trees exactly when `X` is unexploitable.** -/
theorem garNash_iff (g : GarPD) {X : Tree} (hX : Tree.Eval X X Tree.tt) :
    GarNash g X X ↔ ∀ Y, Tree.Eval X Y Tree.tt → Tree.Eval Y X Tree.tt := by
  constructor
  · intro N Y h1
    exact Classical.byContradiction (fun h2 => garNash_not g hX Y h1 h2 N)
  · exact garNash_of g hX

/-- Mutual defection: `(DefectBot, DefectBot)` is a Nash equilibrium. -/
theorem garNash_DB (g : GarPD) : GarNash g gfbDB gfbDB := by
  have hn : ∀ Y, ¬ Tree.Eval gfbDB Y Tree.tt := fun Y => garNot_tt (gpbDB_any Y)
  have key : ∀ Y, garPay g Y gfbDB ≤ garPay g gfbDB gfbDB := by
    intro Y
    rw [garPay_dd g (hn _) (hn _)]
    by_cases h2 : Tree.Eval Y gfbDB Tree.tt
    · rw [garPay_cd g h2 (hn Y)]
      have := g.hPS
      omega
    · rw [garPay_dd g h2 (hn Y)]
      exact Nat.le_refl _
  exact ⟨key, key⟩

/-- **The classification.** CliqueBot, the similarity bot, FairBot and
PrudentBot (cooperative) and DefectBot (defection) are equilibria with
themselves; CooperateBot (exploited by DefectBot), the simulator with default
`C` (exploited by `garE`) and, for budget `b ≥ 1`, the simulator with default
`D` (CooperateBot does better against it than it does against itself) are
not. -/
theorem garNash_class (g : GarPD) (k b : Nat) (τ σ : Tree) (hk : gpbThr ≤ k) (hb : 1 ≤ b) :
    GarNash g (garCQ τ) (garCQ τ) ∧ GarNash g (garSM σ) (garSM σ) ∧
    GarNash g (gpbFB k) (gpbFB k) ∧ GarNash g (gpbPB k) (gpbPB k) ∧
    GarNash g gfbDB gfbDB ∧ ¬ GarNash g gfbCB gfbCB ∧
    ¬ GarNash g (garGS Tree.tt b) (garGS Tree.tt b) ∧
    ¬ GarNash g (garGS Tree.ff b) (garGS Tree.ff b) := by
  refine ⟨garNash_of g ((garCQ_coop_iff τ _).2 rfl) (garCQ_unexpl τ),
    garNash_of g ((garSM_coop_iff σ _).2 ⟨σ, rfl⟩) (garSM_unexpl σ),
    garNash_of g (gpbFB_self_of k (gpbBig_of k hk)) (gpbFB_unexploitable k),
    garNash_of g (gpbPB_self k hk) (gpbP_unexploitable k k (4 * k)),
    garNash_DB g,
    garNash_not g (gpbCB_any _) gfbDB (gpbCB_any _) (garNot_tt (gpbDB_any _)),
    ?_, ?_⟩
  · obtain ⟨n, hn, -⟩ := garGS_self Tree.tt b
    obtain ⟨he1, he2⟩ := garGS_exploited Tree.tt b
    exact garNash_not g hn.eval garE he1 (garNot_tt he2)
  · intro N
    obtain ⟨n, hn, -⟩ := garGS_self Tree.ff b
    have hs := garNot_tt hn.eval
    have hCB : Tree.EvalC gfbCB (garGS Tree.ff b) Tree.tt 1 := Tree.EvalC.k _ _
    obtain ⟨m, hm, -⟩ := garGS_copy hCB hb
    have h := N.1 gfbCB
    rw [garPay_cc g (gpbCB_any _) hm.eval, garPay_dd g hs hs] at h
    have := g.hRP
    omega

/-! ## Robustness across mechanisms -/

theorem garCQ_ne {τ τ' : Tree} (h : τ ≠ τ') : garCQ τ ≠ garCQ τ' := by
  intro e
  apply h
  simpa [garCQ, garBot, garW, gfbSelf] using e

/-- **Which distinct cooperative bots still cooperate.** -/
theorem garRobust (k b : Nat) (hk : gpbThr ≤ k) (hw : GarWin b k) :
    -- CliqueBots with different tags defect against each other
    (∀ τ τ', τ ≠ τ' → Tree.Eval (garCQ τ) (garCQ τ') Tree.ff) ∧
    -- similarity bots with any tags cooperate
    (∀ σ σ', Tree.Eval (garSM σ) (garSM σ') Tree.tt) ∧
    -- simulators with the same default answer it to each other, any budgets
    (∀ d b1 b2, Tree.Eval (garGS d b1) (garGS d b2) d) ∧
    -- FairBot and PrudentBot cooperate
    (Tree.Eval (gpbFB k) (gpbPB k) Tree.tt ∧ Tree.Eval (gpbPB k) (gpbFB k) Tree.tt) ∧
    -- the simulator and FairBot cooperate, both ways
    (Tree.Eval (garGS Tree.tt b) (gpbFB k) Tree.tt ∧ Tree.Eval (gpbFB k) (garGS Tree.tt b) Tree.tt) ∧
    -- the simulator and PrudentBot cooperate, both ways
    (Tree.Eval (garGS Tree.tt b) (gpbPB k) Tree.tt ∧ Tree.Eval (gpbPB k) (garGS Tree.tt b) Tree.tt) ∧
    -- CliqueBot and the similarity bot defect, both ways, against each other and
    -- against the simulator, FairBot and PrudentBot
    (∀ τ σ, (Tree.Eval (garCQ τ) (garSM σ) Tree.ff ∧ Tree.Eval (garSM σ) (garCQ τ) Tree.ff) ∧
      (Tree.Eval (garCQ τ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garGS Tree.tt b) (garCQ τ) Tree.ff) ∧
      (Tree.Eval (garSM σ) (garGS Tree.tt b) Tree.ff ∧ Tree.Eval (garGS Tree.tt b) (garSM σ) Tree.ff) ∧
      (Tree.Eval (garCQ τ) (gpbFB k) Tree.ff ∧ Tree.Eval (gpbFB k) (garCQ τ) Tree.ff) ∧
      (Tree.Eval (garCQ τ) (gpbPB k) Tree.ff ∧ Tree.Eval (gpbPB k) (garCQ τ) Tree.ff) ∧
      (Tree.Eval (garSM σ) (gpbFB k) Tree.ff ∧ Tree.Eval (gpbFB k) (garSM σ) Tree.ff) ∧
      (Tree.Eval (garSM σ) (gpbPB k) Tree.ff ∧ Tree.Eval (gpbPB k) (garSM σ) Tree.ff)) := by
  refine ⟨fun τ τ' h => garCQ_def (garCQ_ne h).symm,
    fun σ σ' => (garSM_coop_iff σ _).2 ⟨σ', rfl⟩,
    fun d b1 b2 => (garGS_pair d b1 b2).1,
    ⟨(gpbMutual k hk).2, (gpbMutual k hk).1⟩, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, h, -⟩ := garRowGS k b .leaf .leaf hw
    exact ⟨h, garFB_GS k b hk hw⟩
  · obtain ⟨-, -, -, -, -, -, h⟩ := garRowGS k b .leaf .leaf hw
    exact ⟨h, garPB_GS k b hk hw⟩
  · intro τ σ
    obtain ⟨-, -, -, c1, c2, c3, c4⟩ := garRowCQ k b τ σ
    obtain ⟨-, -, s1, -, s2, s3, s4⟩ := garRowSM k b τ σ
    obtain ⟨-, -, g1, g2, -, -, -⟩ := garRowGS k b τ σ hw
    obtain ⟨-, -, f1, f2, -, -, -⟩ := garRowFB k b τ σ hk hw
    obtain ⟨-, -, p1, p2, -, -, -⟩ := garRowPB k b τ σ hk hw
    exact ⟨⟨c1, s1⟩, ⟨c2, g1⟩, ⟨s2, g2⟩, ⟨c3, f1⟩, ⟨c4, p1⟩, ⟨s3, f2⟩, ⟨s4, p2⟩⟩

end Gat
end TreeCalculus
