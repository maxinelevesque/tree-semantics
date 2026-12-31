/-
# The second level collapses: PrudentBot over the one system `S₁⁺`

Round 11's PrudentBot needs two systems: `S₁` for its first search, and
`S₂ = S₁ + Con_K` for the second (`GatPrudentBotSys`), because `S₁` cannot
cheaply refute a cooperation of DefectBot that would need `Con_K`. Over the
extension `S₁⁺ = gpwPrv gbkAx` of `GatBoundConSys`, which proves its own `Con_K`
at cost linear in `K`, the second level is no longer a stronger system.

**The collapse** (`gbkCollapse`, `gbkLift`). With `S₂⁺ = S₁⁺ + Con_K`, defined as
round 11 defines `S₂` (`gbkPrv2 K n ψ :⇔ S₁⁺ ⊢_n Con_K ⇒ ψ`, `Con_K` now read in `S₁⁺`):

* every `S₂⁺`-proof of cost `s` gives an `S₁⁺`-proof of cost `s + 8510 K + 2 B K + 39049`;
* every `S₁⁺`-proof of cost `n` of `ψ` gives an `S₂⁺`-proof of cost `n + |ψ| + B K + 22`.

So `S₂⁺` and `S₁⁺` have the same theorems, with costs within an additive
`O(K + |ψ|)` of each other (`O(K)` for a fixed `ψ`); round 11's `S₂` was strictly stronger than `S₁` at bounded
cost (`gpbS1_noCon`, `gpbS1_cannot`), and here the gap is a price, not a level.

**PrudentBot over `S₁⁺` alone** (`gbkP k k' K = gpbPBOf gpwSearchT gbkAx k k' K`, the
round-11 tree with the scheme `gbkAx`; `gbkPB k = gbkP k k (4k)`). Exactly
(`gbkP_coop_iff`): it cooperates with `X` iff `S₁⁺ ⊢_k X P ⇓ tt` and
`S₂⁺ ⊢_{k'} X DB ⇓ ff`; by the collapse, the second condition is sandwiched
between single-system provability (`gbkP_coop_single`, `gbkP_coop_of_single`):
it follows from `S₁⁺ ⊢_n X DB ⇓ ff` with `n + |X DB ⇓ ff| + B K + 22 ≤ k'`, and
implies `S₁⁺ ⊢_{k' + 8510 K + 2 B K + 39049} X DB ⇓ ff`. Its defining facts are
theorems of `S₁⁺` (`gbkP_defC`, `gbkP_defD1`, the round-11 proofs with `gbkAx`'s
R1–R3). The cells of round 11's table that use the second level hold for it:

* it defects against DefectBot and against CooperateBot at every budget
  (`gbkP_DB`, `gbkP_CB`); the latter by soundness of `S₂⁺`, which here is
  soundness of `S₁⁺` alone, since `Con_K` is a theorem of `S₁⁺`;
* it cooperates with itself for every `k ≥ gbkThr`, an explicit threshold
  (`gbkPB_self`, by bounded Löb in `S₁⁺`, as `gpbPB_self`);
* DefectBot and CooperateBot against it, by one step (`gbkTable_PB`).

**Why the query keeps `Con_K`.** A PrudentBot whose second query is the bare
`X DB ⇓ ff` (one system, a second budget `k'`) would need, inside the Löb
hypothesis at grade `k`, a proof of `□_{k'} (P DB ⇓ ff)`, which refutes
`□_k (DB P ⇓ tt)`; in `S₁⁺` that refutation is reflection at grade `k`, which
costs about `8510 k` (and at least about `k / 2` by Löb), more than the `k / 2`
the Löb hypothesis may cost. With `Con_{4k}` as a hypothesis in the query, the
refutation is cheap (determinism under `Con`, `gbkRefute`), as in round 11. So
the collapse is at the level of theorems and costs (above), not of the bot's
query; this is the bounded form of the observation (Duclaux et al.) that a
single-tier PrudentBot defects against itself.

* `gbkPrv2`, `gbkSearch2_tt`, `gbkSearch2_ff`, `gbkPrv2_sound`, **`gbkCollapse`**, **`gbkLift`**
* `gbkRunH`, `gbkSH`, `gbkSH2`, `gbkRefute`   round-11 toolkit for `gbkAx`
* `gbkP`, `gbkPB`, **`gbkP_coop_iff`**, `gbkP_defect_iff`, `gbkP_total`, `gbkP_unexploitable`,
  **`gbkP_coop_single`**, **`gbkP_coop_of_single`**
* `gbkP_defC`, `gbkP_defD1`, `gbkPc`, `gbkPB_size`, `gbkConDB`
* **`gbkP_DB`**, **`gbkP_CB`**, `gbkPB_self_of`, `gbkThr`, `gbkBig_of`, **`gbkPB_self`**, **`gbkTable_PB`**

Not proved here. The translation is between `S₂⁺` and `S₁⁺`, not from round
11's `S₂` (over `gpbAx`): `S₂`'s sentences mention `S₁`'s searches and boxes, and
`S₁⁺` has no rule about `S₁` (its box is its own provability), so `S₂`-proofs do
not transfer verbatim. Round 13 `GatBoundConFullRefl` instead collapses the
original `S₂` into a new checked extension preserving the old boxes, at linear
overhead. FairBot over `S₁⁺` and the FairBot–PrudentBot cells are not redone.
`GatBoundConFullBare` constructs a bare-query bot over original `S₁` and proves
self-defection for fixed second budget and sufficiently large first budget;
equal-budget self-play remains open. The threshold here is astronomically
large, as in round 11.
-/
import TreeCalculus.GatBoundConSys
import TreeCalculus.GatPrudentBotGames

namespace TreeCalculus
namespace Gat

/-! ## The second level over `S₁⁺`, and its collapse -/

/-- **PrudentBot over `S₁⁺`**: the round-11 tree with the scheme `gbkAx`. -/
def gbkP (k k' K : Nat) : Tree := gpbPBOf gpwSearchT gbkAx k k' K

/-- PrudentBot of the games over `S₁⁺`: both budgets `k`, and `Con_{4k}`. -/
def gbkPB (k : Nat) : Tree := gbkP k k (4 * k)

/-- **`S₂⁺ = S₁⁺ + Con_K`**, as round 11 defines `S₂`. -/
def gbkPrv2 (K n : Nat) (ψ : Tree) : Prop := gpwPrv gbkAx n (gpwImp (gpbCon K) ψ)

theorem gbkSearch2_tt (K k : Nat) (ψ : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwImp (gpbCon K) ψ)) Tree.tt ↔ gbkPrv2 K k ψ := by
  have h := gpwSearchT_tt (Ax := gbkAx) (kN := gpwN k) (s := gpwImp (gpbCon K) ψ)
  rw [gpwVal_N] at h
  exact h

theorem gbkSearch2_ff (K k : Nat) (ψ : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwImp (gpbCon K) ψ)) Tree.ff ↔ ¬ gbkPrv2 K k ψ := by
  have h := gpwSearchT_ff (Ax := gbkAx) (kN := gpwN k) (s := gpwImp (gpbCon K) ψ)
  rw [gpwVal_N] at h
  exact h

/-- `S₂⁺` is sound: `Con_K` is a theorem of `S₁⁺`, hence true. -/
theorem gbkPrv2_sound {K n : Nat} {ψ : Tree} (h : gbkPrv2 K n ψ) : gpwTrue gbkAx ψ :=
  (gbkSound h) (gbkSound (gbkCon_prv K))

/-- **The collapse**: an `S₂⁺`-proof of cost `s` gives an `S₁⁺`-proof of cost
`s + 8510 K + 2 B K + 39049`. -/
theorem gbkCollapse {K s : Nat} {ψ : Tree} (h : gbkPrv2 K s ψ) :
    gpwPrv gbkAx (s + 8510 * K + 2 * gpwB K + 39049) ψ := by
  have c := gbkCon_prv K
  rw [gbkGT_size] at c
  exact gpwPrv_mono (by omega) (gpwPrv_mp h c)

/-- And back: `S₂⁺` contains `S₁⁺`, at cost `|ψ| + B K + 22` more. -/
theorem gbkLift {K n : Nat} {ψ : Tree} (h : gpwPrv gbkAx n ψ) :
    gbkPrv2 K (n + ψ.size + gpwB K + 22) ψ := by
  have w := gpbW_prv (gpbCon K) h
  have e := gpbCon_size K
  have b := gpwN_size K
  exact gpwPrv_mono (by omega) w

/-! ## The round-11 toolkit and PrudentBot, over `S₁⁺` -/

/-- A run, under a hypothesis. -/
theorem gbkRunH {f x v : Tree} {n : Nat} (H : Tree) (h : Tree.EvalC f x v n) :
    gpwPrv gbkAx (n + 2 * f.size + 2 * x.size + v.size + H.size + 21) (gpwImp H (gpwEv f x v)) := by
  have h1 := gpbW_prv H (gpwPrv_run (Ax := gbkAx) h)
  refine gpwPrv_mono ?_ h1
  simp only [gpwEv, Tree.size]
  omega

/-- **The S step under a hypothesis.** -/
theorem gbkSH {H x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gpwPrv gbkAx a (gpwImp H (gpwEv x z xz)))
    (h2 : gpwPrv gbkAx b (gpwImp H (gpwEv y z yz)))
    (h3 : gpwPrv gbkAx c (gpwImp H (gpwEv xz yz r))) :
    gpwPrv gbkAx (a + b + c + 4 * H.size
        + 12 * (x.size + y.size + z.size + xz.size + yz.size + r.size) + 41000)
      (gpwImp H (gpwEv (.fork (.stem x) y) z r)) := by
  have w := gpbW_prv H (gbkAx_R2 x y z xz yz r)
  have c1 := gpbCMP w h1
  have c2 := gpbCMP c1 h2
  have c3 := gpbCMP c2 h3
  refine gpwPrv_mono ?_ c3
  simp only [gfbR2, gpwImp, gpwEv, Tree.size]
  omega

/-- **The S step with two hypotheses**: the first premise under `H₁`, the
second proved, the third under `H₂`. -/
theorem gbkSH2 {H1 H2 x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gpwPrv gbkAx a (gpwImp H1 (gpwEv x z xz)))
    (h2 : gpwPrv gbkAx b (gpwEv y z yz))
    (h3 : gpwPrv gbkAx c (gpwImp H2 (gpwEv xz yz r))) :
    gpwPrv gbkAx (a + b + c + 30 * (H1.size + H2.size)
        + 60 * (x.size + y.size + z.size + xz.size + yz.size + r.size) + 42000)
      (gpwImp H1 (gpwImp H2 (gpwEv (.fork (.stem x) y) z r))) := by
  have w := gpbW_prv H1 (gbkAx_R2 x y z xz yz r)
  have c1 := gpbCMP w h1
  have c2 := gpbCMP c1 (gpbW_prv H1 h2)
  have s := gpbSuf (gpwEv (.fork (.stem x) y) z r) h3
  have t := gpbSyl c2 s
  refine gpwPrv_mono ?_ t
  simp only [gfbR2, gpwImp, gpwEv, Tree.size]
  omega

/-- **`S₂⁺` refutes the box of a refuted claim.** If `S₁⁺` proves `f x ⇓ ff` at
cost `m`, then `S₁ ⊢ Con_K ⇒ (□_j (f x ⇓ tt) ⇒ ⊥)`, for `K` large enough. -/
theorem gbkRefute {f x : Tree} {m j K : Nat} (hm : gpwPrv gbkAx m (gpwEv f x Tree.ff))
    (hK : m + 5 * (f.size + x.size) + 20100 + j + 5 ≤ K) :
    gpwPrv gbkAx (m + 30 * (f.size + x.size) + 60 * gpwB K + 30000)
      (gpwImp (gpbCon K) (gpwImp (gpwBx j (gpwEv f x Tree.tt)) .leaf)) := by
  have r4 := gbkAx_R4 f x .leaf
  have p1 := gpbPerm r4 hm
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = m + 5 * (f.size + x.size) + 20100 := ⟨_, rfl⟩
  have p1' : gpwPrv gbkAx M1 (gpwImp (gpwEv f x Tree.tt) .leaf) :=
    gpwPrv_mono (by simp only [gpwEv, Tree.size, Tree.tt, Tree.ff]; omega) p1
  have p2 := gpwPrv_nec p1' (Nat.le_refl M1)
  have p3 := gpwPrv_dist gbkAx M1 j (gpwEv f x Tree.tt) .leaf
  have p4 := gpwPrv_mp p3 p2
  have p5 := gpwPrv_mono_box gbkAx (a := M1 + j + 5) (b := K) .leaf (by omega)
  have p6 := gpbSyl p4 p5
  have p7 := gpbSuf .leaf p6
  have b1 := gpwN_size M1
  have b2 := gpwN_size j
  have b3 := gpwN_size (M1 + j + 5)
  have b4 := gpwN_size K
  have c1 := gpwB_mono (show M1 ≤ K by omega)
  have c2 := gpwB_mono (show j ≤ K by omega)
  have c3 := gpwB_mono (show M1 + j + 5 ≤ K by omega)
  refine gpwPrv_mono ?_ p7
  simp only [gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

theorem gbkC1_eval (k k' K : Nat) (X r : Tree) :
    Tree.Eval (gpbC1 gpwSearchT gbkAx k k' K) X r ↔
      Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)) r := by
  obtain ⟨_, _, hQ'⟩ := gpbQ1_run gpwSearchT gbkAx k k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbkC2_eval (k' K : Nat) (X r : Tree) :
    Tree.Eval (gpbC2 gpwSearchT gbkAx k' K) X r ↔
      Tree.Eval gpwSearchT (gfbQuery gbkAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) r := by
  obtain ⟨_, _, hQ'⟩ := gpbQ2_run gbkAx k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbkP_run_tt {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gbkAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) Tree.tt) :
    Tree.Eval (gbkP k k' K) X Tree.tt :=
  Tree.Eval.s
    (gfbComp_eval ((gbkC1_eval k k' K X Tree.tt).2 h1) (gpbD_tt gpwSearchT gbkAx k' K).eval)
    (gpbI_run X).eval ((gbkC2_eval k' K X Tree.tt).2 h2)

theorem gbkP_run_ff1 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)) Tree.ff) :
    Tree.Eval (gbkP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbkC1_eval k k' K X Tree.ff).2 h1) (gpbD_ff gpwSearchT gbkAx k' K).eval)
    (gpbI_run X).eval (Tree.Eval.k _ _)

theorem gbkP_run_ff2 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gbkAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) Tree.ff) :
    Tree.Eval (gbkP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbkC1_eval k k' K X Tree.tt).2 h1) (gpbD_tt gpwSearchT gbkAx k' K).eval)
    (gpbI_run X).eval ((gbkC2_eval k' K X Tree.ff).2 h2)

theorem gbkSearch1_tt (k : Nat) (s : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gbkAx k s) Tree.tt ↔ gpwPrv gbkAx k s := by
  have h := gpwSearchT_tt (Ax := gbkAx) (kN := gpwN k) (s := s)
  rw [gpwVal_N] at h
  exact h

theorem gbkSearch1_ff (k : Nat) (s : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gbkAx k s) Tree.ff ↔ ¬ gpwPrv gbkAx k s := by
  have h := gpwSearchT_ff (Ax := gbkAx) (kN := gpwN k) (s := s)
  rw [gpwVal_N] at h
  exact h

/-- **PrudentBot cooperates exactly when `S₁⁺` proves within `k` that the opponent
cooperates with it and `S₂⁺` proves within `k'` that the opponent defects against
DefectBot.** -/
theorem gbkP_coop_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbkP k k' K) X Tree.tt ↔
      gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt) ∧ gbkPrv2 K k' (gpwEv X gfbDB Tree.ff) := by
  constructor
  · intro h
    by_cases p1 : gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)
    · by_cases p2 : gbkPrv2 K k' (gpwEv X gfbDB Tree.ff)
      · exact ⟨p1, p2⟩
      · have hf := gbkP_run_ff2 ((gbkSearch1_tt k _).2 p1) ((gbkSearch2_ff K k' _).2 p2)
        exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
    · have hf := gbkP_run_ff1 (K := K) (k' := k') ((gbkSearch1_ff k _).2 p1)
      exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
  · rintro ⟨p1, p2⟩
    exact gbkP_run_tt ((gbkSearch1_tt k _).2 p1) ((gbkSearch2_tt K k' _).2 p2)

/-- **And defects otherwise.** -/
theorem gbkP_defect_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbkP k k' K) X Tree.ff ↔
      ¬ (gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt) ∧ gbkPrv2 K k' (gpwEv X gfbDB Tree.ff)) := by
  constructor
  · intro h hc
    have ht := (gbkP_coop_iff k k' K X).2 hc
    exact gpbTT_ne_FF (Tree.Eval.det ht h)
  · intro h
    by_cases p1 : gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt)
    · have p2 : ¬ gbkPrv2 K k' (gpwEv X gfbDB Tree.ff) := fun p2 => h ⟨p1, p2⟩
      exact gbkP_run_ff2 ((gbkSearch1_tt k _).2 p1) ((gbkSearch2_ff K k' _).2 p2)
    · exact gbkP_run_ff1 ((gbkSearch1_ff k _).2 p1)

theorem gbkP_total (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbkP k k' K) X Tree.tt ∨ Tree.Eval (gbkP k k' K) X Tree.ff := by
  by_cases h : gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt) ∧ gbkPrv2 K k' (gpwEv X gfbDB Tree.ff)
  · exact Or.inl ((gbkP_coop_iff k k' K X).2 h)
  · exact Or.inr ((gbkP_defect_iff k k' K X).2 h)

/-- **PrudentBot is unexploitable, for every opponent and all budgets.** -/
theorem gbkP_unexploitable (k k' K : Nat) (X : Tree) (h : Tree.Eval (gbkP k k' K) X Tree.tt) :
    Tree.Eval X (gbkP k k' K) Tree.tt := by
  have hp := ((gbkP_coop_iff k k' K X).1 h).1
  have ht : ∃ m, Tree.ap m X (gbkP k k' K) = some Tree.tt := gbkSound hp
  exact Tree.eval_iff_ap.2 ht

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's cooperation clause, a theorem of `S₁⁺`**:
`□_k (Y P ⇓ tt) ⇒ □_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ P Y ⇓ tt`. -/
theorem gbkP_defC (k k' K : Nat) (Y : Tree) :
    gpwPrv gbkAx (1000 * (gbkP k k' K).size + 500 * Y.size + 300000)
      (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt))
        (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff)))
          (gpwEv (gbkP k k' K) Y Tree.tt))) := by
  obtain ⟨n1, hn1, hq1⟩ := gpbQ1_run gpwSearchT gbkAx k k' K Y
  obtain ⟨n2, hn2, hq2⟩ := gpbQ2_run gbkAx k' K Y
  have a : gpwPrv gbkAx _ (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gbkAx k (gpwEv Y (gbkP k k' K) Tree.tt)) Tree.tt)) :=
    gbkAx_R1 (gpwN k) (gpwEv Y (gbkP k k' K) Tree.tt)
  have c := gbkSH (gbkRunH (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) (Tree.EvalC.k gpwSearchT Y))
    (gbkRunH (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) hq1) a
  have d := gbkSH
    (gbkRunH (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) (Tree.EvalC.k (gpbD gpwSearchT gbkAx k' K) Y))
    c (gbkRunH (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) (gpbD_tt gpwSearchT gbkAx k' K))
  have b : gpwPrv gbkAx _ (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff)))
      (gpwEv gpwSearchT (gfbQuery gbkAx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) Tree.tt)) :=
    gbkAx_R1 (gpwN k') (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))
  have e := gbkSH
    (gbkRunH (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) (Tree.EvalC.k gpwSearchT Y))
    (gbkRunH (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) hq2) b
  have f := gbkSH2 d (gpwPrv_run (Ax := gbkAx) (gpbI_run Y)) e
  refine gpwPrv_mono ?_ f
  simp only [gbkP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gbkAx.size = cA
  omega

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's first defection clause, a theorem of `S₁⁺`**:
`(□_k (Y P ⇓ tt) ⇒ ⊥) ⇒ P Y ⇓ ff`, by R3. -/
theorem gbkP_defD1 (k k' K : Nat) (Y : Tree) :
    gpwPrv gbkAx (1000 * (gbkP k k' K).size + 500 * Y.size + 300000)
      (gpwImp (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf)
        (gpwEv (gbkP k k' K) Y Tree.ff)) := by
  obtain ⟨n1, hn1, hq1⟩ := gpbQ1_run gpwSearchT gbkAx k k' K Y
  have a : gpwPrv gbkAx _ (gpwImp (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf)
      (gpwEv gpwSearchT (gfbQuery gbkAx k (gpwEv Y (gbkP k k' K) Tree.tt)) Tree.ff)) :=
    gbkAx_R3 (gpwN k) (gpwEv Y (gbkP k k' K) Tree.tt)
  have c := gbkSH
    (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k gpwSearchT Y))
    (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf) hq1) a
  have d := gbkSH
    (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf)
      (Tree.EvalC.k (gpbD gpwSearchT gbkAx k' K) Y))
    c (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf) (gpbD_ff gpwSearchT gbkAx k' K))
  have f := gbkSH d
    (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf) (gpbI_run Y))
    (gbkRunH (gpwImp (gpwBx k (gpwEv Y (gbkP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k Tree.ff Y))
  refine gpwPrv_mono ?_ f
  simp only [gbkP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gbkAx.size = cA
  omega

/-- The size of PrudentBot without its numerals. -/
def gbkPc : Nat := (gbkP 0 0 0).size - 8 * (gpwN 0).size

/-- **PrudentBot's size** grows only through its numerals: `⌜k⌝` five times
(twice in its query builder, three times inside the selector's second
query) and `⌜4k⌝` three times. -/
theorem gbkPB_size (k : Nat) :
    (gbkPB k).size = gbkPc + 5 * (gpwN k).size + 3 * (gpwN (4 * k)).size := by
  unfold gbkPc gbkPB
  simp only [gbkP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbDB, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gbkAx.size = cA
  omega

/-- **PrudentBot defects against DefectBot, for all budgets.** -/
theorem gbkP_DB (k k' K : Nat) : Tree.Eval (gbkP k k' K) gfbDB Tree.ff := by
  apply (gbkP_defect_iff k k' K gfbDB).2
  rintro ⟨p1, _⟩
  have ht : ∃ m, Tree.ap m gfbDB (gbkP k k' K) = some Tree.tt := gbkSound p1
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **PrudentBot defects against CooperateBot, for all budgets**: `S₂⁺` is
sound, so it does not prove that CooperateBot defects against DefectBot. -/
theorem gbkP_CB (k k' K : Nat) : Tree.Eval (gbkP k k' K) gfbCB Tree.ff := by
  apply (gbkP_defect_iff k k' K gfbCB).2
  rintro ⟨_, p2⟩
  have ht : ∃ m, Tree.ap m gfbCB gfbDB = some Tree.ff := gbkPrv2_sound p2
  obtain ⟨m, hm⟩ := ht
  have e : Tree.ff = Tree.tt := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **From a bot's defection clause against DefectBot, `S₁⁺` proves
`Con_K ⇒ X DB ⇓ ff`**, when `K` exceeds the budget by `6 |X| + 20147`. -/
theorem gbkConDB (X : Tree) {j m K : Nat}
    (hX : gpwPrv gbkAx m
      (gpwImp (gpwImp (gpwBx j (gpwEv gfbDB X Tree.tt)) .leaf) (gpwEv X gfbDB Tree.ff)))
    (hK : 6 * X.size + 20147 + j ≤ K) :
    gpwPrv gbkAx (m + 40 * X.size + 70 * gpwB K + 31000)
      (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff)) := by
  have hr : gpwPrv gbkAx (X.size + 12) (gpwEv gfbDB X Tree.ff) := by
    have h := gpwPrv_run (Ax := gbkAx) (Tree.EvalC.k Tree.ff X)
    exact gpwPrv_mono (by simp only [Tree.size, Tree.ff]; omega) h
  have r := gbkRefute hr (j := j) (K := K) (by simp only [gfbDB, Tree.size, Tree.ff]; omega)
  have s := gpbSyl r hX
  have b1 := gpwN_size j
  have b2 := gpwN_size K
  have c := gpwB_mono (show j ≤ K by omega)
  refine gpwPrv_mono ?_ s
  simp only [gpbCon, gfbDB, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
  try simp only [Nat.mul_add]
  omega

/-- **PrudentBot cooperates with itself**, when `big k`. -/
theorem gbkPB_self_of (k : Nat)
    (hk : 100000 * ((gbkPB k).size + gpwB k) + 100000000 ≤ k) :
    Tree.Eval (gbkPB k) (gbkPB k) Tree.tt := by
  have hP : (gbkPB k).size = (gbkP k k (4 * k)).size := rfl
  have b1 := gpwN_size k
  have b2 := gpwN_size (4 * k)
  have h4 : gpwB (4 * k) = gpwB k + 4 := gpbB_quad (by omega)
  have c := gbkConDB (gbkP k k (4 * k)) (gbkP_defD1 k k (4 * k) gfbDB) (j := k) (K := 4 * k)
    (by omega)
  have c' : gpwPrv gbkAx (1100 * (gbkP k k (4 * k)).size + 70 * gpwB k + 400000)
      (gpwImp (gpbCon (4 * k)) (gpwEv (gbkP k k (4 * k)) gfbDB Tree.ff)) :=
    gpwPrv_mono (by simp only [gfbDB, Tree.size, Tree.ff]; omega) c
  have n := gpwPrv_nec c' (k := k) (by omega)
  have d := gpbPerm (gbkP_defC k k (4 * k) (gbkP k k (4 * k))) n
  obtain ⟨M, hM⟩ : ∃ M, M = 2700 * (gbkP k k (4 * k)).size + 100 * gpwB k + 800000 := ⟨_, rfl⟩
  have d' : gpwPrv gbkAx M (gpwImp (gpwBx k (gpwEv (gbkP k k (4 * k)) (gbkP k k (4 * k)) Tree.tt))
      (gpwEv (gbkP k k (4 * k)) (gbkP k k (4 * k)) Tree.tt)) := by
    rw [hM]
    refine gpwPrv_mono ?_ d
    simp only [gpbCon, gfbDB, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
    omega
  have hG : (gpwEv (gbkP k k (4 * k)) (gbkP k k (4 * k)) Tree.tt).size
      = 2 * (gbkP k k (4 * k)).size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have L := gpwTreeLob d' (by rw [hG]; simp only [Nat.mul_add]; omega)
  have ht : ∃ m, Tree.ap m (gbkP k k (4 * k)) (gbkP k k (4 * k)) = some Tree.tt :=
    gbkSound L
  exact Tree.eval_iff_ap.2 ht

/-! ## PrudentBot's second condition in one system -/

/-- **If PrudentBot over `S₁⁺` cooperates, both conditions are `S₁⁺`-provability**,
the second at the collapsed cost. -/
theorem gbkP_coop_single {k k' K : Nat} {X : Tree} (h : Tree.Eval (gbkP k k' K) X Tree.tt) :
    gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt) ∧
      gpwPrv gbkAx (k' + 8510 * K + 2 * gpwB K + 39049) (gpwEv X gfbDB Tree.ff) := by
  obtain ⟨p1, p2⟩ := (gbkP_coop_iff k k' K X).1 h
  exact ⟨p1, gbkCollapse p2⟩

/-- **And conversely**, from single-system proofs within the budgets. -/
theorem gbkP_coop_of_single {k k' K n : Nat} {X : Tree}
    (h1 : gpwPrv gbkAx k (gpwEv X (gbkP k k' K) Tree.tt))
    (h2 : gpwPrv gbkAx n (gpwEv X gfbDB Tree.ff))
    (hn : n + (gpwEv X gfbDB Tree.ff).size + gpwB K + 22 ≤ k') :
    Tree.Eval (gbkP k k' K) X Tree.tt :=
  (gbkP_coop_iff k k' K X).2 ⟨h1, gpwPrv_mono hn (gbkLift h2)⟩

/-! ## The threshold and the table row -/

/-- **The threshold of the games over `S₁⁺`.** -/
def gbkThr : Nat := 2 * (100000 * (gbkPc + 12) + 100000000) + gfbSqOf 1100000

theorem gbkBig_of (k : Nat) (hk : gbkThr ≤ k) :
    100000 * ((gbkPB k).size + gpwB k) + 100000000 ≤ k := by
  unfold gbkThr at hk
  have hk' : 2 * (100000 * (gbkPc + 12) + 100000000) ≤ k :=
    Nat.le_trans (Nat.le_add_right _ _) hk
  have h3 : 2 * 1100000 * gpwB k ≤ k := gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  clear hk
  have s1 := gbkPB_size k
  have b1 := gpwN_size k
  have b2 := gpwN_size (4 * k)
  revert hk' s1
  generalize gbkPc = cP
  intro hk' s1
  simp only [Nat.mul_add] at hk' ⊢
  have hk1 : 1 ≤ k := by omega
  have h4 := gpbB_quad hk1
  omega

/-- **PrudentBot over `S₁⁺` cooperates with itself for every `k ≥ gbkThr`.** -/
theorem gbkPB_self (k : Nat) (hk : gbkThr ≤ k) : Tree.Eval (gbkPB k) (gbkPB k) Tree.tt :=
  gbkPB_self_of k (gbkBig_of k hk)

/-- **The cells of the table that use the second level**, for PrudentBot over
`S₁⁺` and every `k ≥ gbkThr`: it defects against DefectBot and CooperateBot,
cooperates with itself; DefectBot defects against it and CooperateBot
cooperates with it. -/
theorem gbkTable_PB (k : Nat) (hk : gbkThr ≤ k) :
    Tree.Eval (gbkPB k) gfbDB Tree.ff ∧ Tree.Eval (gbkPB k) gfbCB Tree.ff ∧
      Tree.Eval (gbkPB k) (gbkPB k) Tree.tt ∧
      Tree.Eval gfbDB (gbkPB k) Tree.ff ∧ Tree.Eval gfbCB (gbkPB k) Tree.tt :=
  ⟨gbkP_DB k k (4 * k), gbkP_CB k k (4 * k), gbkPB_self k hk, gpbDB_any _, gpbCB_any _⟩

end Gat
end TreeCalculus
