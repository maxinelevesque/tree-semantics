/-
# Original bare S₁ queries and a converse certificate reduction

The source throughout is literally `gbsBareP k j`, with the original
`gpwChk gpbAx`, `gpwSearchT`, and `gpwTrue gpbAx`. The two queries below
are not own-modality or frozen-extension queries.

`r15Bare_local_to_second_checked` supplies a converse missing from the
round-14 boundary: a fixed checked S₁ certificate turns every certificate
of the local consistency sentence into a second-query certificate, by
the literal tree constructor `gpwPMP`. Both directions have additive
certificate-size overhead, without a change of checker or truth.

Not proved here. The original eventual equal-budget conjecture remains
open. `r15BareDiagonalLocalGap` is a sufficient, stronger proof-length
estimate, not an established hypothesis or a necessity claim. The
converse does not identify self-defection with second-query failure:
the first query may fail even when the second succeeds. Certificate
validation and bot execution costs are supplied in `GatBare15Family`;
no bound on the time to construct the fixed bridge is asserted here.
-/
import TreeCalculus.GatBoundConExecBareDiag
import TreeCalculus.GatPrudentBotGames

namespace TreeCalculus
namespace Gat

/-- Literal first self-query of the original bare bot. -/
def r15BareFirst (k j : Nat) : Tree :=
  gpwEv (gbsBareP k j) (gbsBareP k j) Tree.tt

/-- Literal second self-query of the original bare bot. -/
def r15BareSecond (k j : Nat) : Tree := gpwEv (gbsBareP k j) gfbDB Tree.ff

/-- Local consistency for the first query when the opponent is DB. -/
def r15BareLocalCon (k j : Nat) : Tree :=
  gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf

/-- The original checker's exact certificate encoding, with no cost slack. -/
theorem r15Bare_checked_iff (b : Nat) (s : Tree) :
    gpwPrv gpbAx b s ↔
      ∃ t, gpwChk gpbAx .leaf t = some (s, t.size) ∧ t.size ≤ b := by
  constructor
  · rintro ⟨t, c, ht, hc⟩
    have he := gpwR_size ht rfl
    subst c
    exact ⟨t, gpwChk_of_R ht, hc⟩
  · rintro ⟨t, ht, hb⟩
    exact ⟨t, t.size, gpwR_of_chk _ _ _ _ _ ht, hb⟩

/-- Both actual searches, exposed as exact original-checker obligations. -/
theorem r15Bare_self_coop_checked (k j : Nat) :
    Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.tt ↔
      (∃ p, gpwChk gpbAx .leaf p = some (r15BareFirst k j, p.size) ∧ p.size ≤ k) ∧
      (∃ q, gpwChk gpbAx .leaf q = some (r15BareSecond k j, q.size) ∧ q.size ≤ j) := by
  rw [gbsBareP_coop_iff]
  exact and_congr (r15Bare_checked_iff k _) (r15Bare_checked_iff j _)

/-- The exact two-search obligation, specialized to the literal diagonal. -/
theorem r15Bare_diagonal_iff (k : Nat) :
    Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.tt ↔
      gpwPrv gpbAx k (r15BareFirst k k) ∧ gpwPrv gpbAx k (r15BareSecond k k) :=
  gbsBareP_coop_iff k k (gbsBareP k k)

set_option maxHeartbeats 1000000 in
/-- The original bare source's first defection clause, inside the original S₁. -/
theorem r15Bare_defD1 (k j : Nat) (Y : Tree) :
    gpwPrv gpbAx (1000 * (gbsBareP k j).size + 500 * Y.size + 300000)
      (gpwImp (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
        (gpwEv (gbsBareP k j) Y Tree.ff)) := by
  obtain ⟨n1, hn1, hq1⟩ := gbsBareQ1_run gpwSearchT gpbAx k j Y
  have a : gpwPrv gpbAx _
      (gpwImp (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
        (gpwEv gpwSearchT (gfbQuery gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) Tree.ff)) :=
    gpbAx_R3 (gpwN k) (gpwEv Y (gbsBareP k j) Tree.tt)
  have c := gpbSH
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
      (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf) hq1) a
  have d := gpbSH
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
      (Tree.EvalC.k (gbsBareD gpwSearchT gpbAx j) Y))
    c (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
      (gbsBareD_ff gpwSearchT gpbAx j))
  have f := gpbSH d
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf) (gpbI_run Y))
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gbsBareP k j) Tree.tt)) .leaf)
      (Tree.EvalC.k Tree.ff Y))
  refine gpwPrv_mono ?_ f
  simp only [gbsBareP, gbsBarePBOf, gbsBareP1, gbsBareC1, gbsBareQ1, gbsBareV1,
    gbsBareQ1B, gbsBarePBE, gbsBareD, gbsBareC2, gbsBareQ2, gbsBareQ2B,
    gpbI, gfbComp, gfbSelf, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox,
    Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

/-- Additive overhead for local consistency to literal second-query proofs. -/
def r15BareReverseCost (k j : Nat) : Nat :=
  1000 * (gbsBareP k j).size + 500 * gfbDB.size + 300005

/-- Additive overhead of the established forward transformation. -/
def r15BareForwardCost (k j : Nat) : Nat :=
  10000 * ((gbsBareP k j).size + gfbDB.size) +
    100 * (gpwB k + gpwB j) + 1000000

/-- Explicit forward map, built only from the unchanged K/S/MP certificate
constructors. Its input p and its fixed bridges u and r each occur once. -/
def r15BareForwardTree (B A D u r p : Tree) : Tree :=
  let w := gpwPMP (gpwPK D A) p
  let v := gpwPMP (gpwPMP (gpwPS A D .leaf) r) w
  let z := gpwPMP (gpwPK (gpwImp A .leaf) B) v
  gpwPMP (gpwPMP (gpwPS B A .leaf) z) u

theorem r15Bare_forward_tree_size (B A D u r p : Tree) :
    (r15BareForwardTree B A D u r p).size =
      u.size + r.size + p.size + 4 * A.size + 2 * D.size + 2 * B.size + 52 := by
  simp only [r15BareForwardTree, gpwPMP, gpwPK, gpwPS, gpwImp, Tree.size]
  omega

theorem r15Bare_forward_tree_checked {B A D u r p : Tree}
    (hu : gpwChk gpbAx .leaf u = some (gpwImp B A, u.size))
    (hr : gpwChk gpbAx .leaf r = some (gpwImp A (gpwImp D .leaf), r.size))
    (hp : gpwChk gpbAx .leaf p = some (D, p.size)) :
    gpwChk gpbAx .leaf (r15BareForwardTree B A D u r p) =
      some (gpwImp B .leaf, (r15BareForwardTree B A D u r p).size) := by
  have hU := gpwR_of_chk _ _ _ _ _ hu
  have hR := gpwR_of_chk _ _ _ _ _ hr
  have hP := gpwR_of_chk _ _ _ _ _ hp
  have hW := GpwChkR.mp (GpwChkR.k .leaf D A) hP
  have hV := GpwChkR.mp (GpwChkR.mp (GpwChkR.s .leaf A D .leaf) hR) hW
  have hZ := GpwChkR.mp (GpwChkR.k .leaf (gpwImp A .leaf) B) hV
  have hO := GpwChkR.mp (GpwChkR.mp (GpwChkR.s .leaf B A .leaf) hZ) hU
  have ht : GpwChkR gpbAx .leaf (r15BareForwardTree B A D u r p)
      (gpwImp B .leaf) _ := hO
  simpa only [gpwR_size ht rfl] using gpwChk_of_R ht

/-- Fixed forward bridge certificates and a size bound for every input.
This is the literal certificate map underlying the round-14 reduction. -/
theorem r15Bare_second_to_local_checked (k j : Nat) (hDB : 2 * gfbDB.size + 9 ≤ j) :
    ∃ u r, ∀ p,
      gpwChk gpbAx .leaf p = some (r15BareSecond k j, p.size) →
      let t := r15BareForwardTree
        (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt))
        (gpwEv (gbsBareP k j) gfbDB Tree.tt) (r15BareSecond k j) u r p
      gpwChk gpbAx .leaf t = some (r15BareLocalCon k j, t.size) ∧
        t.size ≤ p.size + r15BareForwardCost k j := by
  have hd0 := gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.ff gfbDB)
  have hd : gpwPrv gpbAx (2 * gfbDB.size + 9) (gpwEv gfbDB gfbDB Tree.ff) :=
    gpwPrv_mono (by change 1 + gfbDB.size + gfbDB.size + 8 ≤ 2 * gfbDB.size + 9; omega) hd0
  have hb := gpwPrv_nec hd hDB
  have hc := gpbPerm (gbsBareP_defC k j gfbDB) hb
  obtain ⟨u, hu, bu⟩ := (r15Bare_checked_iff _ _).1 hc
  obtain ⟨r, hr, br⟩ := (r15Bare_checked_iff _ _).1 (gpbAx_R4 (gbsBareP k j) gfbDB .leaf)
  refine ⟨u, r, ?_⟩
  intro p hp
  refine ⟨r15Bare_forward_tree_checked hu hr hp, ?_⟩
  rw [r15Bare_forward_tree_size]
  have hn := gpwN_size k
  have hj := gpwN_size j
  dsimp only [r15BareForwardCost, r15BareSecond]
  simp only [gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt, Tree.ff] at bu br ⊢
  clear hu hr hp hc hb hd hd0 hDB
  generalize (gbsBareP k j).size = cP at *
  generalize gfbDB.size = cD at *
  omega

/-- A fixed actual bridge and its literal converse certificate transformer.
The input certificate occurs once in `gpwPMP d p`. -/
theorem r15Bare_local_to_second_checked (k j : Nat) :
    ∃ d, gpwChk gpbAx .leaf d =
        some (gpwImp (r15BareLocalCon k j) (r15BareSecond k j), d.size) ∧
      d.size + 5 ≤ r15BareReverseCost k j ∧
      ∀ p, gpwChk gpbAx .leaf p = some (r15BareLocalCon k j, p.size) →
        gpwChk gpbAx .leaf (gpwPMP d p) =
          some (r15BareSecond k j, d.size + p.size + 5) := by
  obtain ⟨d, hd, hb⟩ := (r15Bare_checked_iff _ _).1 (r15Bare_defD1 k j gfbDB)
  refine ⟨d, hd, by dsimp [r15BareReverseCost]; omega, ?_⟩
  intro p hp
  exact gpwChk_of_R (.mp (gpwR_of_chk _ _ _ _ _ hd) (gpwR_of_chk _ _ _ _ _ hp))

/-- The converse at explicit original proof grades. -/
theorem r15Bare_local_to_second {k j m : Nat}
    (hp : gpwPrv gpbAx m (r15BareLocalCon k j)) :
    gpwPrv gpbAx (m + r15BareReverseCost k j) (r15BareSecond k j) := by
  have h := gpwPrv_mp (r15Bare_defD1 k j gfbDB) hp
  exact gpwPrv_mono (by dsimp [r15BareReverseCost]; omega) h

/-- Forward direction, retaining the round-14 encoding and its DB guard. -/
theorem r15Bare_second_to_local {k j m : Nat} (hDB : 2 * gfbDB.size + 9 ≤ j)
    (hp : gpwPrv gpbAx m (r15BareSecond k j)) :
    gpwPrv gpbAx (m + r15BareForwardCost k j) (r15BareLocalCon k j) := by
  simpa only [r15BareForwardCost, r15BareLocalCon, gbe14OldBareLocalCon,
    Nat.add_assoc] using gbe14OldBare_second_localCon hDB hp

/-- Failure of the second search excludes genuinely affordable local
consistency certificates, using the actual converse transformer. -/
theorem r15Bare_second_failure_local_lower {k j m : Nat}
    (hf : ¬ gpwPrv gpbAx j (r15BareSecond k j))
    (hm : m + r15BareReverseCost k j ≤ j) :
    ¬ gpwPrv gpbAx m (r15BareLocalCon k j) := by
  intro hp
  exact hf (gpwPrv_mono hm (r15Bare_local_to_second hp))

/-- An independently encoded global consistency proof also gives a second
certificate, with both the consistency grade shift and proof size charged. -/
theorem r15Bare_global_to_second {k j K m : Nat}
    (hK : 6 * (gbsBareP k j).size + 20147 + k ≤ K)
    (hp : gpwPrv gpbAx m (gpbCon K)) :
    gpwPrv gpbAx
      (m + 1040 * (gbsBareP k j).size + 500 * gfbDB.size +
        70 * gpwB K + 331005) (r15BareSecond k j) := by
  have h := gpbConDB (gbsBareP k j) (r15Bare_defD1 k j gfbDB) hK
  exact gpwPrv_mono (by omega) (gpwPrv_mp h hp)

/-- A local proof-length gap suffices without assuming any bot outcome. -/
theorem r15Bare_self_defect_of_local_gap {k j : Nat}
    (hDB : 2 * gfbDB.size + 9 ≤ j)
    (hgap : ¬ gpwPrv gpbAx (j + r15BareForwardCost k j) (r15BareLocalCon k j)) :
    Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.ff := by
  apply (gbsBareP_defect_iff k j (gbsBareP k j)).2
  rintro ⟨_, hp⟩
  exact hgap (r15Bare_second_to_local hDB hp)

/-- The literal original diagonal conjecture, kept separate from all controls. -/
def r15BareDiagonalEventual : Prop :=
  ∃ k₀, ∀ k, k₀ ≤ k → Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.ff

/-- A specific unresolved sufficient estimate in the original checker:
local consistency requires more than k plus the forward compiler overhead.
This estimate is stronger than the exact two-search residual. -/
def r15BareDiagonalLocalGap : Prop :=
  ∃ k₀, ∀ k, k₀ ≤ k →
    ¬ gpwPrv gpbAx (k + r15BareForwardCost k k) (r15BareLocalCon k k)

theorem r15Bare_diagonal_of_local_gap (h : r15BareDiagonalLocalGap) :
    r15BareDiagonalEventual := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨k₀ + (2 * gfbDB.size + 9), ?_⟩
  intro k hb
  exact r15Bare_self_defect_of_local_gap (by omega) (hk k (by omega))

end Gat
end TreeCalculus
