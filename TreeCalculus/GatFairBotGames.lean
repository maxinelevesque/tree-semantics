/-
# FairBot's games, as evaluation facts proved without running FairBot

`GatFairBot` builds FairBot as a tree, `gfbF k`, over the bounded proof search
tree of the sized system with the axiom scheme `gfbAx`, and proves its defining
fact inside the system at cost `16 |gfbF k| + 12 |Y| + 3600` (`gfbDef`). With
bounded Löb for that system (`gpwTreeLob`, `gpwRobust_both`) and its soundness
(`gpwSound`, `gfbAx_true`), the games become facts about runs of trees. None
of them is checked by running FairBot: each is a Lean proof that the run
exists (FairBot's search is doubly exponential in its budget).

Sizes: `|gfbF k| = gfbFc + 2 |⌜k⌝|` (`gfbF_size`), where `gfbFc` is the size of
FairBot without its numeral (it contains the search tree `gpwSearchT` three
times and the axiom scheme twice, so seven copies of the search tree in all;
evaluated, `gfbFc = 1,606,019`), and `|⌜k⌝| ≤ gpwB k = 2 · bitlength k + 1`.
Evaluated likewise, the thresholds below are `gfbSelfThr = 15,964,757,944`,
`2 gfbFc + 282 = 3,212,320` and `gfbRobThr = 44,665,931,520`.

**Self-cooperation** (`gfbSelfCoop`). For every `k` with

  `3456 |gfbF k| + 2 · 3600 + 3203900 + 1800 gpwB k ≤ k`   (`gfbSelfCoop_of`),

in particular for every `k ≥ gfbSelfThr = 2 (3456 gfbFc + 2 · 3600 + 3203900) + 64 · 8712²`,
`Eval (gfbF k) (gfbF k) tt`. The system proves `(gfbF k) (gfbF k) ⇓ tt`
(`gfbSelfCoop_prv`, by bounded Löb from the defining fact with `Y = gfbF k`);
soundness makes it true.

**DefectBot** (`gfbF_DB`). `gfbDB = △ △ ff` answers `ff` to everything; for
every `k`, `Eval (gfbF k) gfbDB ff`: by soundness the system proves no false
claim `gfbDB (gfbF k) ⇓ tt`, so the search answers `ff`.

**CooperateBot** (`gfbF_CB`). `gfbCB = △ △ tt`; for every `k` with
`|gfbF k| + 13 ≤ k`, in particular every `k ≥ 2 gfbFc + 282`,
`Eval (gfbF k) gfbCB tt`: the claim `gfbCB (gfbF k) ⇓ tt` has a proof by one
step of running, of cost `|gfbF k| + 13`.

**Robust cooperation** (`gfbRobust`). FairBots with different budgets cooperate
with each other. If `gfbR0 + 9138 (gpwB k + gpwB l) ≤ k` and `≤ l`, with
`gfbR0 = 7248 gfbFc + 6 · 3600 + 4110540` (`gfbRobust_of`), then
`Eval (gfbF k) (gfbF l) tt ∧ Eval (gfbF l) (gfbF k) tt`; in particular for
`gfbRobThr ≤ k ≤ l ≤ 2k`, `gfbRobThr = 2 (gfbR0 + 18276) + 64 · 18276²`. The
condition involves `log k` and `log l` through the numerals, and it must: a
FairBot whose budget is below the size of the other's code cannot read the
sentence it searches a proof of.

* `gfbSelfCoop_prv`, `gfbSelfCoop_of`, **`gfbSelfCoop`**   **`gfbSelfThr ≤ k → Eval (gfbF k) (gfbF k) tt`**
* **`gfbF_DB`**                    **`Eval (gfbF k) gfbDB ff`**, every `k`
* `gfbF_CB_of`, **`gfbF_CB`**      **`2 gfbFc + 282 ≤ k → Eval (gfbF k) gfbCB tt`**
* `gfbRobust_of`, `gfbB_double`, **`gfbRobust`**   **`gfbRobThr ≤ k → k ≤ l → l ≤ 2k →
                                   Eval (gfbF k) (gfbF l) tt ∧ Eval (gfbF l) (gfbF k) tt`**

Which facts are theorems of the system: the defining fact (`gfbDef`), the
sentences `(gfbF k) (gfbF k) ⇓ tt` and `(gfbF k) (gfbF l) ⇓ tt` (by bounded Löb,
inside the system), `gfbCB (gfbF k) ⇓ tt` (by running `gfbCB`). Which are Lean
metatheorems: the evaluation facts themselves (from those, by soundness), the
defection against DefectBot (by soundness: nothing false is provable), and
FairBot's behaviour (`gfbF_coop_iff`).

Not proved here. The thresholds are what the proofs give, with the crude
bound `gpwB k² ≤ 16k + 16` of `GatProvLobX` for the logarithms, and the fuel
bounds of `GatFairBot`; they are astronomically larger than any budget at
which FairBot could be run, and nothing is said about smaller budgets. The
constant `gfbFc` is a definition (the size of `gfbF 0` less its numeral), not a
numeral computed here; it is linear in the size of `gpwSearchT`. Robust
cooperation is proved for budgets within a factor 2 of each other (and, in
`gfbRobust_of`, whenever both pass the logarithmic condition). PrudentBot is
not built: it must prove that its opponent defects against DefectBot, which
for a FairBot opponent means proving that a search answers `ff`, an
unprovability claim; this system has no rule for that (in the arithmetic
setting PrudentBot uses a stronger theory, PA + Con(PA)). (`GatPrudentBot*`
builds PrudentBot over a variant with such rules and a second level.)
-/
import TreeCalculus.GatFairBot
import TreeCalculus.GatProvLobXBot

namespace TreeCalculus
namespace Gat

/-! ## Self-cooperation -/

/-- **The system proves that FairBot cooperates with itself**, by bounded Löb
from the defining fact, when the budget passes the condition. -/
theorem gfbSelfCoop_prv (k : Nat)
    (hk : 3456 * (gfbF k).size + 2 * gfbC0 + 3203900 + 1800 * gpwB k ≤ k) :
    ∃ n, gpwPrv gfbAx n (gpwEv (gfbF k) (gfbF k) Tree.tt) := by
  have hH := gfbDef k (gfbF k)
  exact ⟨_, gpwTreeLob hH (by simp only [gpwEv, Tree.size, Tree.tt]; omega)⟩

/-- **FairBot cooperates with itself**, as an evaluation fact. -/
theorem gfbSelfCoop_of (k : Nat)
    (hk : 3456 * (gfbF k).size + 2 * gfbC0 + 3203900 + 1800 * gpwB k ≤ k) :
    Tree.Eval (gfbF k) (gfbF k) Tree.tt := by
  obtain ⟨n, hn⟩ := gfbSelfCoop_prv k hk
  have ht : ∃ m, Tree.ap m (gfbF k) (gfbF k) = some Tree.tt := gpwSound_prv gfbAx_true hn
  exact Tree.eval_iff_ap.2 ht

/-- `64 Q²`, kept behind a name: the thresholds' squares exceed `2^32`, and
neither `omega` nor unification should meet them as literals. -/
def gfbSqOf (Q : Nat) : Nat := 64 * Q * Q

/-- `gpwLogThr` with the square behind its name. -/
theorem gfbLogThr {k Q : Nat} (hk : gfbSqOf Q ≤ k) : 2 * Q * gpwB k ≤ k :=
  gpwLogThr (gpwB_sq k) hk

theorem gfbHalf {X y k : Nat} (h1 : 2 * X ≤ k) (h2 : 2 * y ≤ k) : X + y ≤ k := by omega

/-- The threshold of self-cooperation. -/
def gfbSelfThr : Nat := 2 * (3456 * gfbFc + 2 * gfbC0 + 3203900) + gfbSqOf 8712

/-- **FairBot cooperates with itself for every budget `k ≥ gfbSelfThr`.** -/
theorem gfbSelfCoop (k : Nat) (hk : gfbSelfThr ≤ k) : Tree.Eval (gfbF k) (gfbF k) Tree.tt := by
  apply gfbSelfCoop_of
  have h1 := gfbF_size k
  have h2 := gpwN_size k
  unfold gfbSelfThr at hk
  have hk' : 2 * (3456 * gfbFc + 2 * gfbC0 + 3203900) ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
  have h3 : 2 * 8712 * gpwB k ≤ k := gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  clear hk
  revert h1 h2 hk' h3
  generalize gfbFc = F
  generalize gfbC0 = C
  generalize (gfbF k).size = s
  generalize (gpwN k).size = v
  generalize gpwB k = b
  intro h1 h2 hk' h3
  have eA : 3456 * s + 2 * C + 3203900 + 1800 * b ≤ (3456 * F + 2 * C + 3203900) + 8712 * b := by
    clear hk' h3
    subst h1
    omega
  have h3' : 2 * (8712 * b) ≤ k := by rw [← Nat.mul_assoc]; exact h3
  exact Nat.le_trans eA (gfbHalf hk' h3')

/-! ## DefectBot and CooperateBot -/

/-- DefectBot: `ff` to everything. -/
def gfbDB : Tree := .fork .leaf Tree.ff

/-- CooperateBot: `tt` to everything. -/
def gfbCB : Tree := .fork .leaf Tree.tt

/-- **FairBot defects against DefectBot, for every budget.** -/
theorem gfbF_DB (k : Nat) : Tree.Eval (gfbF k) gfbDB Tree.ff := by
  apply (gfbF_defect_iff k gfbDB).2
  intro hp
  have ht : ∃ m, Tree.ap m gfbDB (gfbF k) = some Tree.tt := gpwSound_prv gfbAx_true hp
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- FairBot cooperates with CooperateBot once its budget pays for one step of
running on its own code. -/
theorem gfbF_CB_of (k : Nat) (hk : (gfbF k).size + 13 ≤ k) : Tree.Eval (gfbF k) gfbCB Tree.tt := by
  apply (gfbF_coop_iff k gfbCB).2
  have h : gpwPrv gfbAx (1 + (Tree.fork .leaf Tree.tt).size + (gfbF k).size + 8)
      (gpwEv (.fork .leaf Tree.tt) (gfbF k) Tree.tt) :=
    gpwPrv_run (Tree.EvalC.k Tree.tt (gfbF k))
  exact gpwPrv_mono (by simp only [Tree.size, Tree.tt]; omega) h

/-- **FairBot cooperates with CooperateBot for every budget `k ≥ 2 gfbFc + 282`.** -/
theorem gfbF_CB (k : Nat) (hk : 2 * gfbFc + 282 ≤ k) : Tree.Eval (gfbF k) gfbCB Tree.tt := by
  apply gfbF_CB_of
  have h1 := gfbF_size k
  have h2 := gpwN_size k
  have h3 := gpwLogThr (Q := 2) (gpwB_sq k) (by omega)
  omega

/-! ## Robust cooperation -/

/-- The constant of robust cooperation. -/
def gfbR0 : Nat := 7248 * gfbFc + 6 * gfbC0 + 4110540

/-- **FairBots with budgets `k` and `l` cooperate with each other** when both
budgets pass the condition, by Critch's robust cooperation (`gpwRobust_both`). -/
theorem gfbRobust_of (k l : Nat) (hk : gfbR0 + 9138 * (gpwB k + gpwB l) ≤ k)
    (hl : gfbR0 + 9138 * (gpwB k + gpwB l) ≤ l) :
    Tree.Eval (gfbF k) (gfbF l) Tree.tt ∧ Tree.Eval (gfbF l) (gfbF k) Tree.tt := by
  have hA := gfbDef k (gfbF l)
  have hB := gfbDef l (gfbF k)
  have sk := gfbF_size k
  have sl := gfbF_size l
  have nk := gpwN_size k
  have nl := gpwN_size l
  unfold gfbR0 at hk hl
  have hR := gpwRobust_both (gpwSys gfbAx) (A := gpwEv (gfbF k) (gfbF l) Tree.tt)
    (Bs := gpwEv (gfbF l) (gfbF k) Tree.tt) hA hB
    (by
      rw [gpwSys_K]
      show 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
          + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
          + 1770 * ((gpwEv (gfbF k) (gfbF l) Tree.tt).size + (gpwEv (gfbF l) (gfbF k) Tree.tt).size)
          + 1890 * (gpwB k + gpwB l) + 640 * 6384 ≤ k
      simp only [gpwEv, Tree.size, Tree.tt]
      omega)
    (by
      rw [gpwSys_K]
      show 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
          + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
          + 1770 * ((gpwEv (gfbF k) (gfbF l) Tree.tt).size + (gpwEv (gfbF l) (gfbF k) Tree.tt).size)
          + 1890 * (gpwB k + gpwB l) + 640 * 6384 ≤ l
      simp only [gpwEv, Tree.size, Tree.tt]
      omega)
  obtain ⟨⟨n1, p1⟩, ⟨n2, p2⟩⟩ := hR
  have t1 : ∃ m, Tree.ap m (gfbF k) (gfbF l) = some Tree.tt := gpwSound_prv gfbAx_true p1
  have t2 : ∃ m, Tree.ap m (gfbF l) (gfbF k) = some Tree.tt := gpwSound_prv gfbAx_true p2
  exact ⟨Tree.eval_iff_ap.2 t1, Tree.eval_iff_ap.2 t2⟩

theorem gfbLenf_succ (f n : Nat) :
    gpwLenf (f + 1) n = if n = 0 then 0 else gpwLenf f (n / 2) + 1 := by
  simp only [gpwLenf]

/-- Doubling adds one bit: `gpwB (2k) = gpwB k + 2` for `k ≥ 1`. -/
theorem gfbB_double {k : Nat} (hk : 1 ≤ k) : gpwB (2 * k) = gpwB k + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold gpwB
  have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  have h0 : ¬ (2 * j + 1 + 1 = 0) := by omega
  rw [e1, gfbLenf_succ (2 * j + 1) (2 * j + 1 + 1), gpwIfF h0]
  have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [e2, gpwLenf_irr (2 * j + 1) (j + 1) (j + 1) (by omega) (Nat.le_refl _)]
  omega

/-- The threshold of robust cooperation for budgets within a factor 2. -/
def gfbRobThr : Nat := 2 * (gfbR0 + 18276) + gfbSqOf 18276

/-- **Robust cooperation: FairBots whose budgets are above `gfbRobThr` and
within a factor 2 of each other cooperate with each other.** -/
theorem gfbRobust (k l : Nat) (hk : gfbRobThr ≤ k) (hkl : k ≤ l) (hlk : l ≤ 2 * k) :
    Tree.Eval (gfbF k) (gfbF l) Tree.tt ∧ Tree.Eval (gfbF l) (gfbF k) Tree.tt := by
  unfold gfbRobThr at hk
  have hk' : 2 * (gfbR0 + 18276) ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
  have h2 : 2 * 18276 * gpwB k ≤ k := gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  clear hk
  have hk1 : 1 ≤ k := by
    revert hk'
    generalize gfbR0 = R
    intro hk'
    omega
  have h1 : gpwB l ≤ gpwB k + 2 := by
    rw [← gfbB_double hk1]
    exact gpwB_mono hlk
  have key : gfbR0 + 9138 * (gpwB k + gpwB l) ≤ k := by
    revert hk' h2 h1
    generalize gfbR0 = R
    generalize gpwB k = bk
    generalize gpwB l = bl
    intro hk' h2 h1
    omega
  exact gfbRobust_of k l key (Nat.le_trans key hkl)

end Gat
end TreeCalculus
