/-
# The classic bots as trees: the full outcome table of DefectBot, CooperateBot, FairBot and PrudentBot

The four bots, all closed trees answering `tt` (cooperate) or `ff` (defect):
DefectBot `gfbDB = △ △ ff`, CooperateBot `gfbCB = △ △ tt`, FairBot over the base
system, `gpbFB k` (`GatPrudentBotAx`), and PrudentBot `gpbPB k = gpbP k k (4k)`
(`GatPrudentBot`): both searches with budget `k`, the second in
`S₂ = S₁ + Con_{4k}`. `Eval A B r` reads "`A`, given `B`'s code, answers `r`".

**For every budget** (no threshold):

* DefectBot defects and CooperateBot cooperates against everyone (one step);
* FairBot defects against DefectBot (`gpbFB_DB`), by soundness of `S₁`;
* PrudentBot defects against DefectBot (`gpbP_DB`), by soundness of `S₁`, and
  **against CooperateBot** (`gpbP_CB`), by soundness of `S₂`: `S₂` cannot prove
  the false `CooperateBot DefectBot ⇓ ff`. This holds for all budgets `k, k', K`.

**Above a threshold.** Let `big k` be
`100000 (|gpbPB k| + |gpbFB k| + B k) + 100000000 ≤ k`. Then
(`gpbPB_self_of`, `gpbFB_self_of`, `gpbMutual_of`, `gpbFB_CB_of`):

* PrudentBot cooperates with itself: `S₁` proves `PB PB ⇓ tt` by bounded Löb
  from PrudentBot's cooperation clause, its second hypothesis discharged by
  necessitation of an `S₁`-proof of `Con_{4k} ⇒ PB DB ⇓ ff` (`gpbConDB`, from the
  first defection clause and `gpbRefute`, which needs `4k ≥ k + 6 |PB| + 20147`);
* FairBot cooperates with itself (bounded Löb from `gpbFB_defC`);
* PrudentBot and FairBot cooperate with each other, both directions (Critch's
  robust cooperation `gpwRobust_both`, with `S₁ ⊢ Con_{4k} ⇒ FB DB ⇓ ff` discharged
  the same way);
* FairBot cooperates with CooperateBot (`|FB| + 13 ≤ k`).

`big k` holds for every `k ≥ gpbThr = 2 (100000 (gpbPc + gpbFBc + 12) + 100000000) + 64 · 1100000²`
(`gpbBig_of`), where `gpbPc` and `gpbFBc` are the sizes of PrudentBot and FairBot
without their numerals (`|gpbPB k| = gpbPc + 5 |⌜k⌝| + 3 |⌜4k⌝|`, `|gpbFB k| = gpbFBc + 2 |⌜k⌝|`).

**The table** (`gpbTable`, for `k ≥ gpbThr`; row = the bot that answers):

|              | vs DB | vs CB | vs FB | vs PB |
|--------------|-------|-------|-------|-------|
| DefectBot    | D     | D     | D     | D     |
| CooperateBot | C     | C     | C     | C     |
| FairBot      | D     | C     | C     | C     |
| PrudentBot   | D     | D     | C     | C     |

**Which facts are theorems of which system.** Theorems of `S₁`: the defining
facts of FairBot and PrudentBot, `Con_{4k} ⇒ X DB ⇓ ff` for `X` = FairBot and
PrudentBot (so `X DB ⇓ ff` is a theorem of `S₂`), and the cooperation sentences
`PB PB ⇓ tt`, `FB FB ⇓ tt`, `PB FB ⇓ tt`, `FB PB ⇓ tt`, `FB CB ⇓ tt` (by bounded Löb
inside `S₁`, or by running `CB`). Lean metatheorems: every evaluation fact of the
table (from those theorems by soundness, or from the bots' exact behaviour),
the defections against DefectBot and PrudentBot's defection against
CooperateBot (by soundness of `S₁` and `S₂`: nothing false is provable), and the
bots' behaviour (`gpbFB_coop_iff`, `gpbP_coop_iff`).

* `gpbDB_any`, `gpbCB_any`, `gpbFB_DB`, **`gpbP_DB`**, **`gpbP_CB`**   every budget
* `gpbB_quad`, **`gpbConDB`**   `S₁ ⊢ Con_K ⇒ X DB ⇓ ff` from `X`'s defection clause
* `gpbPB_self_of`, `gpbFB_self_of`, `gpbMutual_of`, `gpbFB_CB_of`   above `big k`
* `gpbThr`, **`gpbBig_of`**, **`gpbPB_self`**, **`gpbMutual`**, **`gpbTable`**

Related work. Duclaux et al. formalize bounded PrudentBot in Lean
(github.com/ColombanD/open-source-game-theory); there provability is a
stipulated inductive predicate `Pf`, consulted via `decide`, with a primitive
diagonal formula, and a single-tier PrudentBot at one budget defects against
itself (`outcome_PrudentBot_vs_PrudentBot`), so a two-tier variant is needed.
Here provability is acceptance by a checker that is itself a tree, the bots
name themselves by tree self-reference (`gfbSelf`), and the two tiers are the
two systems: both of PrudentBot's searches use the budget `k`, but the second
is in `S₂`, with `Con_{4k}`, and the grade `4k` exceeds `k`.

Not proved here. The thresholds are astronomically larger than any budget at
which these trees could be run, and nothing is said below them. Nothing is
proved about PrudentBot with `K ≤ k`; in particular, whether a PrudentBot whose
`Con` grade equals its budget defects against itself (as the single-tier bot
of Duclaux et al. does) is open here: the proof above needs
`4k ≥ k + 6 |PB| + 20147` to refute `□_k (DB PB ⇓ tt)` from `Con_{4k}`. The
table is for one common budget `k`; FairBot and PrudentBot with different
budgets are not treated (except through the `_of` lemmas' conditions, which
fix both at `k`). Games against the round-10 FairBot `gfbF` are not treated:
its system has no rule about `gpbAx`'s searches.
-/
import TreeCalculus.GatPrudentBot

namespace TreeCalculus
namespace Gat

/-! ## Facts for every budget -/

theorem gpbDB_any (X : Tree) : Tree.Eval gfbDB X Tree.ff := Tree.Eval.k _ _

theorem gpbCB_any (X : Tree) : Tree.Eval gfbCB X Tree.tt := Tree.Eval.k _ _

/-- **FairBot over `S₁` defects against DefectBot, for every budget.** -/
theorem gpbFB_DB (k : Nat) : Tree.Eval (gpbFB k) gfbDB Tree.ff := by
  apply (gpbFB_defect_iff k gfbDB).2
  intro hp
  have ht : ∃ m, Tree.ap m gfbDB (gpbFB k) = some Tree.tt := gpwSound_prv gpbAx_true hp
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **PrudentBot defects against DefectBot, for all budgets.** -/
theorem gpbP_DB (k k' K : Nat) : Tree.Eval (gpbP k k' K) gfbDB Tree.ff := by
  apply (gpbP_defect_iff k k' K gfbDB).2
  rintro ⟨p1, _⟩
  have ht : ∃ m, Tree.ap m gfbDB (gpbP k k' K) = some Tree.tt := gpwSound_prv gpbAx_true p1
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **PrudentBot defects against CooperateBot, for all budgets**: `S₂` is
sound, so it does not prove that CooperateBot defects against DefectBot. -/
theorem gpbP_CB (k k' K : Nat) : Tree.Eval (gpbP k k' K) gfbCB Tree.ff := by
  apply (gpbP_defect_iff k k' K gfbCB).2
  rintro ⟨_, p2⟩
  have ht : ∃ m, Tree.ap m gfbCB gfbDB = some Tree.ff := gpbPrv2_sound p2
  obtain ⟨m, hm⟩ := ht
  have e : Tree.ff = Tree.tt := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-! ## `S₁ ⊢ Con_K ⇒ X DB ⇓ ff` -/

/-- Doubling twice adds four to the numeral bound. -/
theorem gpbB_quad {k : Nat} (hk : 1 ≤ k) : gpwB (4 * k) = gpwB k + 4 := by
  have e : 4 * k = 2 * (2 * k) := by omega
  rw [e, gfbB_double (by omega : 1 ≤ 2 * k), gfbB_double hk]

/-- **From a bot's defection clause against DefectBot, `S₁` proves
`Con_K ⇒ X DB ⇓ ff`**, when `K` exceeds the budget by `6 |X| + 20147`. -/
theorem gpbConDB (X : Tree) {j m K : Nat}
    (hX : gpwPrv gpbAx m
      (gpwImp (gpwImp (gpwBx j (gpwEv gfbDB X Tree.tt)) .leaf) (gpwEv X gfbDB Tree.ff)))
    (hK : 6 * X.size + 20147 + j ≤ K) :
    gpwPrv gpbAx (m + 40 * X.size + 70 * gpwB K + 31000)
      (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff)) := by
  have hr : gpwPrv gpbAx (X.size + 12) (gpwEv gfbDB X Tree.ff) := by
    have h := gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.ff X)
    exact gpwPrv_mono (by simp only [Tree.size, Tree.ff]; omega) h
  have r := gpbRefute hr (j := j) (K := K) (by simp only [gfbDB, Tree.size, Tree.ff]; omega)
  have s := gpbSyl r hX
  have b1 := gpwN_size j
  have b2 := gpwN_size K
  have c := gpwB_mono (show j ≤ K by omega)
  refine gpwPrv_mono ?_ s
  simp only [gpbCon, gfbDB, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
  try simp only [Nat.mul_add]
  omega

/-! ## Above the threshold -/

/-- **PrudentBot cooperates with itself**, when `big k`. -/
theorem gpbPB_self_of (k : Nat)
    (hk : 100000 * ((gpbPB k).size + (gpbFB k).size + gpwB k) + 100000000 ≤ k) :
    Tree.Eval (gpbPB k) (gpbPB k) Tree.tt := by
  have hP : (gpbPB k).size = (gpbP k k (4 * k)).size := rfl
  have b1 := gpwN_size k
  have b2 := gpwN_size (4 * k)
  have h4 : gpwB (4 * k) = gpwB k + 4 := gpbB_quad (by omega)
  have c := gpbConDB (gpbP k k (4 * k)) (gpbP_defD1 k k (4 * k) gfbDB) (j := k) (K := 4 * k)
    (by omega)
  have c' : gpwPrv gpbAx (1100 * (gpbP k k (4 * k)).size + 70 * gpwB k + 400000)
      (gpwImp (gpbCon (4 * k)) (gpwEv (gpbP k k (4 * k)) gfbDB Tree.ff)) :=
    gpwPrv_mono (by simp only [gfbDB, Tree.size, Tree.ff]; omega) c
  have n := gpwPrv_nec c' (k := k) (by omega)
  have d := gpbPerm (gpbP_defC k k (4 * k) (gpbP k k (4 * k))) n
  obtain ⟨M, hM⟩ : ∃ M, M = 2700 * (gpbP k k (4 * k)).size + 100 * gpwB k + 800000 := ⟨_, rfl⟩
  have d' : gpwPrv gpbAx M (gpwImp (gpwBx k (gpwEv (gpbP k k (4 * k)) (gpbP k k (4 * k)) Tree.tt))
      (gpwEv (gpbP k k (4 * k)) (gpbP k k (4 * k)) Tree.tt)) := by
    rw [hM]
    refine gpwPrv_mono ?_ d
    simp only [gpbCon, gfbDB, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
    omega
  have hG : (gpwEv (gpbP k k (4 * k)) (gpbP k k (4 * k)) Tree.tt).size
      = 2 * (gpbP k k (4 * k)).size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have L := gpwTreeLob d' (by rw [hG]; simp only [Nat.mul_add]; omega)
  have ht : ∃ m, Tree.ap m (gpbP k k (4 * k)) (gpbP k k (4 * k)) = some Tree.tt :=
    gpwSound_prv gpbAx_true L
  exact Tree.eval_iff_ap.2 ht

/-- **FairBot over `S₁` cooperates with itself**, when `big k`. -/
theorem gpbFB_self_of (k : Nat)
    (hk : 100000 * ((gpbPB k).size + (gpbFB k).size + gpwB k) + 100000000 ≤ k) :
    Tree.Eval (gpbFB k) (gpbFB k) Tree.tt := by
  have hH := gpbFB_defC k (gpbFB k)
  obtain ⟨M, hM⟩ : ∃ M, M = 300 * (gpbFB k).size + 300 * (gpbFB k).size + 200000 := ⟨_, rfl⟩
  have hH' : gpwPrv gpbAx M (gpwImp (gpwBx k (gpwEv (gpbFB k) (gpbFB k) Tree.tt))
      (gpwEv (gpbFB k) (gpbFB k) Tree.tt)) := by
    rw [hM]; exact hH
  have hG : (gpwEv (gpbFB k) (gpbFB k) Tree.tt).size = 2 * (gpbFB k).size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have L := gpwTreeLob hH' (by rw [hG]; simp only [Nat.mul_add]; omega)
  have ht : ∃ m, Tree.ap m (gpbFB k) (gpbFB k) = some Tree.tt := gpwSound_prv gpbAx_true L
  exact Tree.eval_iff_ap.2 ht

/-- **FairBot cooperates with CooperateBot** once `|FB| + 13 ≤ k`. -/
theorem gpbFB_CB_of (k : Nat) (hk : (gpbFB k).size + 13 ≤ k) : Tree.Eval (gpbFB k) gfbCB Tree.tt := by
  apply (gpbFB_coop_iff k gfbCB).2
  have h : gpwPrv gpbAx (1 + (Tree.fork .leaf Tree.tt).size + (gpbFB k).size + 8)
      (gpwEv (.fork .leaf Tree.tt) (gpbFB k) Tree.tt) :=
    gpwPrv_run (Tree.EvalC.k Tree.tt (gpbFB k))
  exact gpwPrv_mono (by simp only [Tree.size, Tree.tt]; omega) h

/-- **PrudentBot and FairBot cooperate with each other**, when `big k`. -/
theorem gpbMutual_of (k : Nat)
    (hk : 100000 * ((gpbPB k).size + (gpbFB k).size + gpwB k) + 100000000 ≤ k) :
    Tree.Eval (gpbPB k) (gpbFB k) Tree.tt ∧ Tree.Eval (gpbFB k) (gpbPB k) Tree.tt := by
  have hP : (gpbPB k).size = (gpbP k k (4 * k)).size := rfl
  have b1 := gpwN_size k
  have b2 := gpwN_size (4 * k)
  have h4 : gpwB (4 * k) = gpwB k + 4 := gpbB_quad (by omega)
  have c := gpbConDB (gpbFB k) (gpbFB_defD k gfbDB) (j := k) (K := 4 * k) (by omega)
  have c' : gpwPrv gpbAx (400 * (gpbFB k).size + 70 * gpwB k + 300000)
      (gpwImp (gpbCon (4 * k)) (gpwEv (gpbFB k) gfbDB Tree.ff)) :=
    gpwPrv_mono (by simp only [gfbDB, Tree.size, Tree.ff]; omega) c
  have n := gpwPrv_nec c' (k := k) (by omega)
  have hA := gpbPerm (gpbP_defC k k (4 * k) (gpbFB k)) n
  have hA' : gpwPrv gpbAx (1100 * (gpbP k k (4 * k)).size + 1000 * (gpbFB k).size + 100 * gpwB k
      + 700000)
      (gpwImp (gpwBx k (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt))
        (gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt)) := by
    refine gpwPrv_mono ?_ hA
    simp only [gpbCon, gfbDB, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
    try simp only [Nat.mul_add]
    omega
  have hB := gpbFB_defC k (gpbP k k (4 * k))
  obtain ⟨mA, hmA⟩ : ∃ mA, mA = 1100 * (gpbP k k (4 * k)).size + 1000 * (gpbFB k).size
      + 100 * gpwB k + 700000 := ⟨_, rfl⟩
  obtain ⟨mB, hmB⟩ : ∃ mB, mB = 300 * (gpbFB k).size + 300 * (gpbP k k (4 * k)).size + 200000 :=
    ⟨_, rfl⟩
  have hA'' : gpwPrv gpbAx mA (gpwImp (gpwBx k (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt))
      (gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt)) := by rw [hmA]; exact hA'
  have hB' : gpwPrv gpbAx mB (gpwImp (gpwBx k (gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt))
      (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt)) := by rw [hmB]; exact hB
  have hs1 : (gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt).size
      = (gpbP k k (4 * k)).size + (gpbFB k).size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have hs2 : (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt).size
      = (gpbP k k (4 * k)).size + (gpbFB k).size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have hR := gpwRobust_both (gpwSys gpbAx) (A := gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt)
    (Bs := gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt) hA'' hB'
    (by
      rw [gpwSys_K]
      show 3 * mA + 3 * mB
          + 1770 * ((gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt).size
            + (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt).size)
          + 1890 * (gpwB k + gpwB k) + 640 * 6384 ≤ k
      rw [hs1, hs2]
      simp only [Nat.mul_add]
      omega)
    (by
      rw [gpwSys_K]
      show 3 * mA + 3 * mB
          + 1770 * ((gpwEv (gpbP k k (4 * k)) (gpbFB k) Tree.tt).size
            + (gpwEv (gpbFB k) (gpbP k k (4 * k)) Tree.tt).size)
          + 1890 * (gpwB k + gpwB k) + 640 * 6384 ≤ k
      rw [hs1, hs2]
      simp only [Nat.mul_add]
      omega)
  obtain ⟨⟨n1, p1⟩, ⟨n2, p2⟩⟩ := hR
  have t1 : ∃ m, Tree.ap m (gpbP k k (4 * k)) (gpbFB k) = some Tree.tt := gpwSound_prv gpbAx_true p1
  have t2 : ∃ m, Tree.ap m (gpbFB k) (gpbP k k (4 * k)) = some Tree.tt := gpwSound_prv gpbAx_true p2
  exact ⟨Tree.eval_iff_ap.2 t1, Tree.eval_iff_ap.2 t2⟩

/-! ## The threshold -/

/-- **The threshold of the games.** -/
def gpbThr : Nat := 2 * (100000 * (gpbPc + gpbFBc + 12) + 100000000) + gfbSqOf 1100000

/-- Above `gpbThr`, the condition `big k` of the games holds. -/
theorem gpbBig_of (k : Nat) (hk : gpbThr ≤ k) :
    100000 * ((gpbPB k).size + (gpbFB k).size + gpwB k) + 100000000 ≤ k := by
  unfold gpbThr at hk
  have hk' : 2 * (100000 * (gpbPc + gpbFBc + 12) + 100000000) ≤ k :=
    Nat.le_trans (Nat.le_add_right _ _) hk
  have h3 : 2 * 1100000 * gpwB k ≤ k := gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  clear hk
  have s1 := gpbPB_size k
  have s2 := gpbFB_size k
  have b1 := gpwN_size k
  have b2 := gpwN_size (4 * k)
  revert hk' s1 s2
  generalize gpbPc = cP
  generalize gpbFBc = cF
  intro hk' s1 s2
  simp only [Nat.mul_add] at hk' ⊢
  have hk1 : 1 ≤ k := by omega
  have h4 := gpbB_quad hk1
  omega

/-- **PrudentBot cooperates with itself for every `k ≥ gpbThr`.** -/
theorem gpbPB_self (k : Nat) (hk : gpbThr ≤ k) : Tree.Eval (gpbPB k) (gpbPB k) Tree.tt :=
  gpbPB_self_of k (gpbBig_of k hk)

/-- **PrudentBot and FairBot cooperate with each other for every `k ≥ gpbThr`.** -/
theorem gpbMutual (k : Nat) (hk : gpbThr ≤ k) :
    Tree.Eval (gpbPB k) (gpbFB k) Tree.tt ∧ Tree.Eval (gpbFB k) (gpbPB k) Tree.tt :=
  gpbMutual_of k (gpbBig_of k hk)

/-- **The outcome table** of DefectBot, CooperateBot, FairBot and PrudentBot,
for every budget `k ≥ gpbThr`. Row `A`, column `B`: what `A` answers on `B`'s code. -/
theorem gpbTable (k : Nat) (hk : gpbThr ≤ k) :
    (Tree.Eval gfbDB gfbDB Tree.ff ∧ Tree.Eval gfbDB gfbCB Tree.ff ∧
      Tree.Eval gfbDB (gpbFB k) Tree.ff ∧ Tree.Eval gfbDB (gpbPB k) Tree.ff) ∧
    (Tree.Eval gfbCB gfbDB Tree.tt ∧ Tree.Eval gfbCB gfbCB Tree.tt ∧
      Tree.Eval gfbCB (gpbFB k) Tree.tt ∧ Tree.Eval gfbCB (gpbPB k) Tree.tt) ∧
    (Tree.Eval (gpbFB k) gfbDB Tree.ff ∧ Tree.Eval (gpbFB k) gfbCB Tree.tt ∧
      Tree.Eval (gpbFB k) (gpbFB k) Tree.tt ∧ Tree.Eval (gpbFB k) (gpbPB k) Tree.tt) ∧
    (Tree.Eval (gpbPB k) gfbDB Tree.ff ∧ Tree.Eval (gpbPB k) gfbCB Tree.ff ∧
      Tree.Eval (gpbPB k) (gpbFB k) Tree.tt ∧ Tree.Eval (gpbPB k) (gpbPB k) Tree.tt) := by
  have hb := gpbBig_of k hk
  have hM := gpbMutual_of k hb
  have hFC : (gpbFB k).size + 13 ≤ k := by
    revert hb
    generalize (gpbPB k).size = P
    generalize (gpbFB k).size = F
    intro hb
    simp only [Nat.mul_add] at hb
    omega
  exact ⟨⟨gpbDB_any _, gpbDB_any _, gpbDB_any _, gpbDB_any _⟩,
    ⟨gpbCB_any _, gpbCB_any _, gpbCB_any _, gpbCB_any _⟩,
    ⟨gpbFB_DB k, gpbFB_CB_of k hFC, gpbFB_self_of k hb, hM.2⟩,
    ⟨gpbP_DB k k (4 * k), gpbP_CB k k (4 * k), hM.1, gpbPB_self_of k hb⟩⟩

end Gat
end TreeCalculus
