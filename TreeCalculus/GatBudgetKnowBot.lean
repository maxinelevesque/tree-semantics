/-
# Agents that read each other's checkers, and FairBot's cooperation as a fixed point

Two additions to `GatBudgetKnowComp` and `GatBudgetKnowFix`, both built on the
bounded search tree `gpwSearchT` of `GatProvLobXProg`
(`Eval gpwSearchT (△ Ax (△ ⌜k⌝ φ)) tt ↔ gpwPrv Ax k φ`).

**Agents with different systems.** An agent is a pair `(Ax, k)`: its axiom
scheme and its budget. "Agent `(Ax, k)` knows `φ`" is the evaluation claim
`gbwKS Ax k φ = (gpwSearchT (△ Ax (△ ⌜k⌝ φ)) ⇓ tt)`, which every reader of the
language takes as true exactly when `gpwPrv Ax k φ` (`gbwKS_true`); unlike the
quoted box of `GatBudgetKnowComp`, it names the other agent's checker and
scheme. Each level of a nest of such claims (`gbwKNest`) writes the whole
search tree, so its measure grows by at least `|gpwSearchT| + 5` per level
(`gbwMu_KNest`), and the iterate along chains of such agents (`gbwHEIt`) fails
from depth `n + 1` on as soon as one agent of the chain's kind has a scheme
bounded by `A`, a budget at most `r`, and `2r + 2 + A < n (|gpwSearchT| + 5)`
(`gbwHE_unreachable`). The bound is again about sentence size, now with the
checker's size as the unit.

**FairBot's scheme is bounded** (`gbwFB_bd`): every output of `gfbAx` on `Y`
has measure at most `2|Y| + |gpwSearchT| + |gfbAx| + 3`, from the description
of its outputs (`gfbAx_eval`). So the depth bounds of `GatBudgetKnowComp` apply
to the system FairBot reasons in.

**FairBot's cooperation is a fixed point of "it knows it".** Let
`A_k = (gfbF k (gfbF k) ⇓ tt)`. By FairBot's exact behaviour
(`gfbF_coop_iff`), `A_k` is true iff FairBot's system proves `A_k` within `k`,
iff `□ₖ A_k` is true (`gbwFBA_fix`, `gbwFBA_box`): the cooperation fact says
that it is known at FairBot's budget, as `H_a` does in `GatBudgetKnowFix`. The
system proves one direction, `□ₖ A_k ⇒ A_k`, cheaply (`gbwFBA_def`, from
`gfbDef`), and bounded Löb turns it into a proof of `A_k` of cost
`gbwFBCost k ≤ k` (`gbwFBA_prv`), for every `k ≥ gfbSelfThr` (`gbwFB_self`).
So FairBot knows that it cooperates, within its own budget, and the fact is
true; and yet the iterate `□ₖ A_k`, `□ₖ □ₖ A_k`, … fails at depth `n + 1` once
`2k + 2 + |gpwSearchT| + |gfbAx| + 3 < 8n` (`gbwFB_iter_fails`).

**Two FairBots with different budgets** (`gbwFB_mutual`, `gbwFB_mutual_thr`).
With `A = (gfbF k (gfbF l) ⇓ tt)` and `B = (gfbF l (gfbF k) ⇓ tt)`:
`A` is true iff the `k`-agent knows `B`, `B` is true iff the `l`-agent knows
`A` (a two-sentence fixed point: each cooperation fact is the other agent's
knowledge of the other), and both agents know both facts within their budgets
(everyone knows, at the profile `(k, l)`), above Critch's robust-cooperation
condition (`gpwRobust`), in particular for `gfbRobThr ≤ k ≤ l ≤ 2k`.

This is a machine-checked, bounded instance of the remark of Critch, Dennis
and Russell (2022) that Löbian cooperation creates common knowledge (their
"cooperative affidavit"): what is created is a fixed point proved at a finite
budget, together with knowledge of it by both agents; the iterates are not
created. It is not an answer to their Open Problem 7 (a bounded GL tracking
proof lengths): no modal logic is axiomatized here.

* `gbwKS`, **`gbwKS_true`**, `gbwKNest`, `gbwKNest_true_cons`, `gbwMu_KS`, **`gbwMu_KNest`**
* `gbwHEIt`, **`gbwHE_unreachable`**   heterogeneous iterates fail beyond depth `(2r + 2 + A)/(|gpwSearchT| + 5)`
* `gbwFst_size`, `gbwSnd_size`, **`gbwFB_bd`**   `GbwAxBd gfbAx (|gpwSearchT| + |gfbAx| + 3)`
* `gbwFB_true`, `gbwFBA`, **`gbwFBA_fix`**, `gbwFBA_box`, `gbwFBA_def`, `gbwFBCost`, **`gbwFBA_prv`**
* `gbwFB_selfCond`, **`gbwFB_self`**, **`gbwFB_iter_fails`**
* `gbwPair`, **`gbwFB_mutual`**, **`gbwFB_mutual_thr`**

Not proved here. No direct derivation of `A_k ⇒ □ₖ A_k` for arbitrary `k` is
constructed (FairBot's cooperation implying that the search found a proof would
need a rule from the search's answer back to a box, which `gfbAx` lacks); that
direction is used as the metatheorem `gfbF_coop_iff`. Above `gfbSelfThr` the
implication is derivable trivially, since `⊢ₖ A_k` (`gbwFB_self`) gives `□ₖ A_k`
by necessitation. The agents of the FairBot results share FairBot's
system and differ in budgets. For heterogeneous agents only the negative
result (iterates fail) is proved; no positive fixed point among agents with
different schemes is built, since it would need each scheme to reflect the
others' provability. The node counts of `gpwSearchT` and `gfbAx` are not
computed here; the bounds keep them as sizes.
-/
import TreeCalculus.GatBudgetKnowComp
import TreeCalculus.GatFairBotGames

namespace TreeCalculus
namespace Gat

/-! ## Agents that name each other's checkers -/

/-- "Agent `(Ax, k)` knows `φ`": its bounded search answers `tt`. -/
def gbwKS (Ax : Tree) (k : Nat) (φ : Tree) : Tree :=
  gpwEv gpwSearchT (.fork Ax (.fork (gpwN k) φ)) Tree.tt

/-- **The claim is true exactly when the agent knows `φ`**, for every reader. -/
theorem gbwKS_true (R Ax : Tree) (k : Nat) (φ : Tree) :
    gpwTrue R (gbwKS Ax k φ) ↔ gpwPrv Ax k φ := by
  show (∃ n, Tree.ap n gpwSearchT (.fork Ax (.fork (gpwN k) φ)) = some Tree.tt) ↔ _
  rw [← Tree.eval_iff_ap, gpwSearchT_tt, gpwVal_N]

/-- Nested knowledge claims along a list of agents, outermost first. -/
def gbwKNest : List (Tree × Nat) → Tree → Tree
  | [], φ => φ
  | p :: ps, φ => gbwKS p.1 p.2 (gbwKNest ps φ)

theorem gbwKNest_true_cons (R : Tree) (p : Tree × Nat) (ps : List (Tree × Nat)) (φ : Tree) :
    gpwTrue R (gbwKNest (p :: ps) φ) ↔ gpwPrv p.1 p.2 (gbwKNest ps φ) :=
  gbwKS_true R p.1 p.2 _

theorem gbwMu_KS (Ax : Tree) (k : Nat) (φ : Tree) :
    gbwMu (gbwKS Ax k φ) = gpwSearchT.size + Ax.size + (gpwN k).size + φ.size + 3 := by
  simp only [gbwKS, gbwMu_ev, Tree.size]
  omega

/-- **Each level writes the search tree.** -/
theorem gbwMu_KNest : ∀ (ps : List (Tree × Nat)) (φ : Tree),
    gbwMu φ + ps.length * (gpwSearchT.size + 5) ≤ gbwMu (gbwKNest ps φ)
  | [], φ => by simp [gbwKNest]
  | p :: ps, φ => by
    have ih := gbwMu_KNest ps φ
    have h1 := gbwMu_le (gbwKNest ps φ)
    have h2 := gpwSize_pos p.1
    have h3 := gpwSize_pos (gpwN p.2)
    show gbwMu φ + (ps.length + 1) * (gpwSearchT.size + 5) ≤ gbwMu (gbwKS p.1 p.2 (gbwKNest ps φ))
    rw [gbwMu_KS, Nat.add_mul, Nat.one_mul]
    generalize ps.length * (gpwSearchT.size + 5) = P at *
    omega

/-- The iterate along chains of agents with their own systems. -/
def gbwHEIt (R : Tree) {I : Type} (ag : I → Tree × Nat) (n : Nat) (φ : Tree) : Prop :=
  ∀ c : List I, c.length = n → gpwTrue R (gbwKNest (c.map ag) φ)

/-- **Heterogeneous iterates fail**: if agent `i₀` has a scheme bounded by `A`
and a budget at most `r`, the iterate fails at depth `n + 1` once
`2r + 2 + A < n (|gpwSearchT| + 5)`. -/
theorem gbwHE_unreachable {I : Type} (ag : I → Tree × Nat) (i₀ : I) {A r : Nat}
    (hA : GbwAxBd (ag i₀).1 A) (hr : (ag i₀).2 ≤ r) (R φ : Tree) {n : Nat}
    (hn : 2 * r + 2 + A < n * (gpwSearchT.size + 5)) : ¬ gbwHEIt R ag (n + 1) φ := by
  intro h
  have h1 := h (List.replicate (n + 1) i₀) (by simp)
  rw [List.replicate_succ, List.map_cons, gbwKNest_true_cons] at h1
  have h2 := gbwPrv_mu hA (gpwPrv_mono hr h1)
  have h3 := gbwMu_KNest (List.map ag (List.replicate n i₀)) φ
  simp only [List.length_map, List.length_replicate] at h3
  generalize n * (gpwSearchT.size + 5) = P at *
  omega

/-! ## FairBot's scheme is bounded -/

theorem gbwFst_size : ∀ u : Tree, (gfbFst u).size ≤ u.size
  | .leaf => Nat.le_refl _
  | .stem _ => Nat.le_refl _
  | .fork _ _ => by simp only [gfbFst, Tree.size]; omega

theorem gbwSnd_size : ∀ u : Tree, (gfbSnd u).size ≤ u.size
  | .leaf => Nat.le_refl _
  | .stem _ => Nat.le_refl _
  | .fork _ _ => by simp only [gfbSnd, Tree.size]; omega

/-- **FairBot's axiom scheme is bounded** by `|gpwSearchT| + |gfbAx| + 3`. -/
theorem gbwFB_bd : GbwAxBd gfbAx (gpwSearchT.size + gfbAx.size + 3) := by
  intro n Y s h
  have e := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (gfbAx_eval gpwSearchT Y)
  subst e
  cases Y with
  | leaf =>
    show gbwMu (gpwImp .leaf .leaf) ≤ _
    rw [gbwMu_imp]
    have := gbwMu_le Tree.leaf
    simp only [Tree.size] at *
    omega
  | stem u =>
    show gbwMu (gfbR1 gpwSearchT gfbAx (gfbFst u) (gfbSnd u)) ≤ _
    simp only [gfbR1, gbwMu_imp, gbwMu_ev]
    have := gbwFst_size u
    have := gbwSnd_size u
    simp only [Tree.size]
    omega
  | fork u v =>
    show gbwMu (gfbR2 (gfbFst u) (gfbSnd u) (gfbFst v) (gfbFst (gfbSnd v))
      (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v)))) ≤ _
    simp only [gfbR2, gbwMu_imp, gbwMu_ev]
    have := gbwFst_size u
    have := gbwSnd_size u
    have := gbwFst_size v
    simp only [Tree.size]
    omega

/-! ## FairBot's cooperation as a fixed point -/

/-- FairBot's move against `Y` is known-cooperation. -/
theorem gbwFB_true (k : Nat) (Y : Tree) :
    gpwTrue gfbAx (gpwEv (gfbF k) Y Tree.tt) ↔ gpwPrv gfbAx k (gpwEv Y (gfbF k) Tree.tt) := by
  rw [← gfbF_coop_iff]
  show (∃ n, Tree.ap n (gfbF k) Y = some Tree.tt) ↔ _
  exact Tree.eval_iff_ap.symm

/-- `A_k`: FairBot cooperates with itself. -/
def gbwFBA (k : Nat) : Tree := gpwEv (gfbF k) (gfbF k) Tree.tt

/-- **`A_k` says that it is known within `k`.** -/
theorem gbwFBA_fix (k : Nat) : gpwTrue gfbAx (gbwFBA k) ↔ gpwPrv gfbAx k (gbwFBA k) :=
  gbwFB_true k (gfbF k)

theorem gbwFBA_box (k : Nat) : gpwTrue gfbAx (gpwBx k (gbwFBA k)) ↔ gpwTrue gfbAx (gbwFBA k) := by
  rw [gbwFBA_fix]
  show gpwTrue gfbAx (gpwQ (gpwN k) (gbwFBA k)) ↔ _
  rw [gpwQ_true, gpwVal_N]

/-- One direction inside the system: `⊢ □ₖ A_k ⇒ A_k`. -/
theorem gbwFBA_def (k : Nat) :
    gpwPrv gfbAx (28 * (gfbF k).size + gfbC0) (gpwImp (gpwBx k (gbwFBA k)) (gbwFBA k)) :=
  gpwPrv_mono (by omega) (gfbDef k (gfbF k))

/-- The cost of the proof of `A_k`. -/
def gbwFBCost (k : Nat) : Nat := 2256 * (gfbF k).size + 2 * gfbC0 + 1200 * gpwB k + 1922900

/-- **FairBot proves that it cooperates, within its own budget.** -/
theorem gbwFBA_prv (k : Nat)
    (hk : 3456 * (gfbF k).size + 2 * gfbC0 + 3203900 + 1800 * gpwB k ≤ k) :
    gpwPrv gfbAx (gbwFBCost k) (gbwFBA k) ∧ gbwFBCost k ≤ k := by
  have h := gpwTreeLob (gbwFBA_def k) (by simp only [gbwFBA, gpwEv, Tree.size, Tree.tt]; omega)
  refine ⟨gpwPrv_mono ?_ h, ?_⟩
  · unfold gbwFBCost
    simp only [gbwFBA, gpwEv, Tree.size, Tree.tt]
    omega
  · unfold gbwFBCost
    omega

/-- The condition of `gbwFBA_prv` holds from `gfbSelfThr` on (as in `gfbSelfCoop`). -/
theorem gbwFB_selfCond (k : Nat) (hk : gfbSelfThr ≤ k) :
    3456 * (gfbF k).size + 2 * gfbC0 + 3203900 + 1800 * gpwB k ≤ k := by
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

/-- **FairBot's cooperation is a known fixed point**: from `gfbSelfThr` on,
FairBot knows `A_k` within `k`, `A_k` is true, `A_k` says that it is known
within `k`, and the system proves `□ₖ A_k ⇒ A_k`. -/
theorem gbwFB_self (k : Nat) (hk : gfbSelfThr ≤ k) :
    gpwPrv gfbAx k (gbwFBA k) ∧ gpwTrue gfbAx (gbwFBA k) ∧
      (gpwTrue gfbAx (gbwFBA k) ↔ gpwPrv gfbAx k (gbwFBA k)) ∧
      (gpwTrue gfbAx (gpwBx k (gbwFBA k)) ↔ gpwTrue gfbAx (gbwFBA k)) ∧
      gpwPrv gfbAx (28 * (gfbF k).size + gfbC0) (gpwImp (gpwBx k (gbwFBA k)) (gbwFBA k)) := by
  obtain ⟨h1, h2⟩ := gbwFBA_prv k (gbwFB_selfCond k hk)
  have hp : gpwPrv gfbAx k (gbwFBA k) := gpwPrv_mono h2 h1
  exact ⟨hp, (gbwFBA_fix k).2 hp, gbwFBA_fix k, gbwFBA_box k, gbwFBA_def k⟩

/-- **The iterates of FairBot's cooperation fail**: `□ₖ^{n+1} A_k` is false once
`2k + 2 + |gpwSearchT| + |gfbAx| + 3 < 8n`. -/
theorem gbwFB_iter_fails (k : Nat) {n : Nat}
    (hn : 2 * k + 2 + (gpwSearchT.size + gfbAx.size + 3) < 8 * n) :
    ¬ gpwTrue gfbAx (gbwNest (List.replicate (n + 1) k) (gbwFBA k)) :=
  gbwRep_not_true gbwFB_bd k (gbwFBA k) hn

/-! ## Two FairBots -/

/-- The profile of two agents: `true ↦ k`, `false ↦ l`. -/
def gbwPair (k l : Nat) : Bool → Nat := fun b => if b then k else l

/-- **Two FairBots: a two-sentence fixed point, known by both.** -/
theorem gbwFB_mutual (k l : Nat) (hk : gfbR0 + 9138 * (gpwB k + gpwB l) ≤ k)
    (hl : gfbR0 + 9138 * (gpwB k + gpwB l) ≤ l) :
    gbwEK gfbAx (gbwPair k l) (gpwEv (gfbF k) (gfbF l) Tree.tt) ∧
      gbwEK gfbAx (gbwPair k l) (gpwEv (gfbF l) (gfbF k) Tree.tt) ∧
      (gpwTrue gfbAx (gpwEv (gfbF k) (gfbF l) Tree.tt) ↔
        gpwPrv gfbAx k (gpwEv (gfbF l) (gfbF k) Tree.tt)) ∧
      (gpwTrue gfbAx (gpwEv (gfbF l) (gfbF k) Tree.tt) ↔
        gpwPrv gfbAx l (gpwEv (gfbF k) (gfbF l) Tree.tt)) := by
  have hA := gfbDef k (gfbF l)
  have hB := gfbDef l (gfbF k)
  have sk := gfbF_size k
  have sl := gfbF_size l
  have nk := gpwN_size k
  have nl := gpwN_size l
  unfold gfbR0 at hk hl
  have hbk : 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
      + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
      + 1770 * ((gpwSys gfbAx).sz (gpwEv (gfbF k) (gfbF l) Tree.tt)
        + (gpwSys gfbAx).sz (gpwEv (gfbF l) (gfbF k) Tree.tt))
      + 1890 * ((gpwSys gfbAx).B k + (gpwSys gfbAx).B l) + 640 * gpwK (gpwSys gfbAx) ≤ k := by
    rw [gpwSys_K]
    show 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
        + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
        + 1770 * ((gpwEv (gfbF k) (gfbF l) Tree.tt).size + (gpwEv (gfbF l) (gfbF k) Tree.tt).size)
        + 1890 * (gpwB k + gpwB l) + 640 * 6384 ≤ k
    simp only [gpwEv, Tree.size, Tree.tt]
    omega
  have hbl : 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
      + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
      + 1770 * ((gpwSys gfbAx).sz (gpwEv (gfbF k) (gfbF l) Tree.tt)
        + (gpwSys gfbAx).sz (gpwEv (gfbF l) (gfbF k) Tree.tt))
      + 1890 * ((gpwSys gfbAx).B k + (gpwSys gfbAx).B l) + 640 * gpwK (gpwSys gfbAx) ≤ l := by
    rw [gpwSys_K]
    show 3 * (16 * (gfbF k).size + 12 * (gfbF l).size + gfbC0)
        + 3 * (16 * (gfbF l).size + 12 * (gfbF k).size + gfbC0)
        + 1770 * ((gpwEv (gfbF k) (gfbF l) Tree.tt).size + (gpwEv (gfbF l) (gfbF k) Tree.tt).size)
        + 1890 * (gpwB k + gpwB l) + 640 * 6384 ≤ l
    simp only [gpwEv, Tree.size, Tree.tt]
    omega
  have pA := gpwRobust (gpwSys gfbAx) (A := gpwEv (gfbF k) (gfbF l) Tree.tt)
    (Bs := gpwEv (gfbF l) (gfbF k) Tree.tt) hA hB (by omega) (by omega)
  have pB := gpwRobust (gpwSys gfbAx) (A := gpwEv (gfbF l) (gfbF k) Tree.tt)
    (Bs := gpwEv (gfbF k) (gfbF l) Tree.tt) hB hA (by omega) (by omega)
  have aK : gpwPrv gfbAx k (gpwEv (gfbF k) (gfbF l) Tree.tt) := gpwPrv_mono (by omega) pA
  have aL : gpwPrv gfbAx l (gpwEv (gfbF k) (gfbF l) Tree.tt) := gpwPrv_mono (by omega) pA
  have bK : gpwPrv gfbAx k (gpwEv (gfbF l) (gfbF k) Tree.tt) := gpwPrv_mono (by omega) pB
  have bL : gpwPrv gfbAx l (gpwEv (gfbF l) (gfbF k) Tree.tt) := gpwPrv_mono (by omega) pB
  refine ⟨?_, ?_, gbwFB_true k (gfbF l), gbwFB_true l (gfbF k)⟩
  · intro b
    cases b
    · exact aL
    · exact aK
  · intro b
    cases b
    · exact bL
    · exact bK

/-- **Two FairBots with budgets within a factor 2, above `gfbRobThr`.** -/
theorem gbwFB_mutual_thr (k l : Nat) (hk : gfbRobThr ≤ k) (hkl : k ≤ l) (hlk : l ≤ 2 * k) :
    gbwEK gfbAx (gbwPair k l) (gpwEv (gfbF k) (gfbF l) Tree.tt) ∧
      gbwEK gfbAx (gbwPair k l) (gpwEv (gfbF l) (gfbF k) Tree.tt) ∧
      (gpwTrue gfbAx (gpwEv (gfbF k) (gfbF l) Tree.tt) ↔
        gpwPrv gfbAx k (gpwEv (gfbF l) (gfbF k) Tree.tt)) ∧
      (gpwTrue gfbAx (gpwEv (gfbF l) (gfbF k) Tree.tt) ↔
        gpwPrv gfbAx l (gpwEv (gfbF k) (gfbF l) Tree.tt)) := by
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
  exact gbwFB_mutual k l key (Nat.le_trans key hkl)

end Gat
end TreeCalculus
