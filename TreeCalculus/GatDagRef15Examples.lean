/-
# Inhabited near-budget reflection with counted packet validation

UNCOMPILED round-15 checkpoint. For every q >= 2, the family supplies a
literal packet of size <= m = k-k/q, an actual EvalC acceptance with its
separate runtime bound, and a serialized baseline Loeb conclusion. Endpoint
metadata, original witnesses, binary grades and references all count.

Not proved here: the final recursive Loeb certificate's compiled execution,
near-equal refusal by the original S1 bots, or exact equal budgets. The
positive sentence is identity; this proves inhabitation, not a new agent
cooperation/refusal classification. Bottom refusal is proved in Runtime.
-/
import TreeCalculus.GatDagRef15Runtime

namespace TreeCalculus
namespace Gat

/-- A checked packet supplies an actual hypothesis, not a bare arithmetic premise. -/
theorem r15RefLob_of_packet {Ax kN lam phi p q : Tree} {k m : Nat}
    (hp : r15RefPacketB Ax
      (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf) = true)
    (hs : (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf).size ≤ m)
    (hk : m + 1400*phi.size + 1600*gpwB k + 40000 ≤ k) :
    ∃ t, grc14DagTreeCheck Ax t = some phi ∧
      t.size ≤ m + 700*phi.size + 800*gpwB k + 20000 := by
  have hH : grc14DagPrv Ax m (gpwImp (gpwBx k phi) phi) := by
    refine ⟨r15RefExtend kN p q, r15RefPacket_sound hp, ?_⟩
    rw [r15RefExtend_size]
    rw [r15RefPacket_grade] at hs
    omega
  exact grc14DagLob_serialized hH hk

/-- Both resource statements together, without equating their grades. -/
theorem r15RefLob_costed {Ax kN lam phi p q : Tree} {k m : Nat}
    (hp : r15RefPacketB Ax
      (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf) = true)
    (hs : (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf).size ≤ m)
    (hk : m + 1400*phi.size + 1600*gpwB k + 40000 ≤ k) :
    (∃ n, Tree.EvalC r15RefChecker
      (.fork Ax (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf)) Tree.tt n ∧
      n ≤ r15RefRuntime Ax
        (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf)) ∧
    (∃ t, grc14DagTreeCheck Ax t = some phi ∧
      t.size ≤ m + 700*phi.size + 800*gpwB k + 20000) := by
  constructor
  · simpa only [hp, gtBool, Tree.tt] using r15RefPacket_eval Ax
      (r15RefPacket kN lam (gpwImp (gpwBx k phi) phi) p q .leaf .leaf)
  · exact r15RefLob_of_packet hp hs hk

/-- Near-budget rejection of a packet claiming too-cheap bounded consistency.
This checks the supplied witnesses; it never runs the search being discussed. -/
theorem r15RefNearBudgetRefusal {kN lam p q : Tree} {k m : Nat}
    (hs : (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf).size ≤ m)
    (hk : m + 1400*Tree.leaf.size + 1600*gpwB k + 40000 ≤ k) :
    r15RefPacketB gpwAx0
      (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf) = false := by
  cases hp : r15RefPacketB gpwAx0
      (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf) with
  | false => rfl
  | true =>
    obtain ⟨t, ht, hsize⟩ := r15RefLob_of_packet hp hs hk
    obtain ⟨cert, _, hcert⟩ := grc14DagTreeCheck_sound ht
    exact False.elim (grc14DagSound grc14DagAx0_true hcert)

theorem r15RefNearBudgetRefusal_eval {kN lam p q : Tree} {k m : Nat}
    (hs : (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf).size ≤ m)
    (hk : m + 1400*Tree.leaf.size + 1600*gpwB k + 40000 ≤ k) :
    ∃ n, Tree.EvalC r15RefChecker
      (.fork gpwAx0 (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf))
      Tree.ff n ∧ n ≤ r15RefRuntime gpwAx0
        (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf) := by
  have hp := r15RefNearBudgetRefusal hs hk
  simpa only [hp, gtBool, Tree.ff] using r15RefPacket_eval gpwAx0
    (r15RefPacket kN lam (gpwImp (gpwBx k .leaf) .leaf) p q .leaf .leaf)

/-- Explicit old certificate for the true identity axiom. -/
def r15RefIdProof : Tree := gpwPAx (Tree.num 1) .leaf

theorem r15RefId_checked :
    GpwChkR gpwAx0 .leaf r15RefIdProof grc14DagIdentity 14 := by
  have hr : Tree.ap (gpwFuel (Tree.num 1)) gpwAx0 .leaf = some grc14DagIdentity :=
    gpvAp_K1 _ _
  simpa only [r15RefIdProof, Tree.num, Tree.size] using
    (GpwChkR.ax (ctx := .leaf) hr)

def r15RefHyp (k : Nat) : Tree :=
  gpwImp (gpwBx k grc14DagIdentity) grc14DagIdentity

/-- Its original witness is fixed code plus the binary budget, with no search. -/
def r15RefHypProof (k : Nat) : Tree :=
  gpwPMP (gpwPK grc14DagIdentity (gpwBx k grc14DagIdentity)) r15RefIdProof

theorem r15RefHyp_checked (k : Nat) :
    GpwChkR gpwAx0 .leaf (r15RefHypProof k) (r15RefHyp k) ((gpwN k).size + 41) := by
  have h := GpwChkR.mp
    (GpwChkR.k (Ax := gpwAx0) .leaf grc14DagIdentity (gpwBx k grc14DagIdentity))
    r15RefId_checked
  rw [grc14DagIdentityCost] at h
  exact h

theorem r15RefHyp_size (k : Nat) : (r15RefHyp k).size = (gpwN k).size + 22 := by
  simp only [r15RefHyp, grc14DagIdentity, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size]
  omega

theorem r15RefHypProof_size (k : Nat) : (r15RefHypProof k).size = (gpwN k).size + 41 := by
  exact (gpwR_size (r15RefHyp_checked k) rfl).symm

def r15RefExampleTail (m k : Nat) : Tree :=
  gpwPK (r15RefHyp k) (gpwBx m (r15RefHyp k))

def r15RefExamplePacket (m k : Nat) : Tree :=
  r15RefPacket (gpwN m) (r15RefHyp k) (r15RefHyp k)
    (r15RefHypProof k) (r15RefExampleTail m k) .leaf .leaf

/-- No endpoint storage is suppressed by this exact formula. -/
theorem r15RefExamplePacket_size (m k : Nat) :
    (r15RefExamplePacket m k).size = 5*(gpwN k).size + 2*(gpwN m).size + 149 := by
  rw [r15RefExamplePacket, r15RefPacket_grade, r15RefHypProof_size]
  simp only [r15RefExampleTail, gpwPK, gpwBx, gpwQ, gpwBox, Tree.size, r15RefHyp_size]
  omega

theorem r15RefExamplePacket_accept (m k : Nat) (hm : (gpwN k).size + 41 ≤ m) :
    r15RefPacketB gpwAx0 (r15RefExamplePacket m k) = true := by
  apply (r15RefPacket_iff _ _ _ _ _ _).2
  refine ⟨⟨_, r15RefHyp_checked k⟩,
    ⟨(r15RefHyp k).size + (gpwBx m (r15RefHyp k)).size + 3, ?_⟩, ?_⟩
  · exact GpwChkR.k .leaf (r15RefHyp k) (gpwBx m (r15RefHyp k))
  · rw [r15RefHypProof_size, gpwVal_N]
    exact hm

/-- The inherited near-equal window funds the *whole* packet, not only p. -/
theorem r15RefExamplePacket_funded {q k m : Nat} (hq : 2 ≤ q)
    (hm : m = k-k/q)
    (hw : m + 1400*grc14DagIdentity.size + 1600*gpwB k + 40000 ≤ k) :
    (r15RefExamplePacket m k).size ≤ m ∧ (gpwN k).size + 41 ≤ m := by
  have hd := Nat.div_mul_le_self k q
  have hd₂ := Nat.mul_le_mul_left (k/q) hq
  have hmk : m ≤ k := by omega
  have hNk := gpwN_size k
  have hNm := Nat.le_trans (gpwN_size m) (gpwB_mono hmk)
  have hI : grc14DagIdentity.size = 5 := rfl
  rw [hI] at hw
  rw [r15RefExamplePacket_size]
  constructor <;> omega

/-- An inhabited near-equal family with real serialized hypothesis packets,
actual compiled validation, and actual serialized baseline conclusions. -/
theorem r15RefNearEqual (q : Nat) (hq : 2 ≤ q) :
    ∃ k m t n, 0 < k ∧ m = k-k/q ∧ m < k ∧
      (r15RefExamplePacket m k).size ≤ m ∧
      Tree.EvalC r15RefChecker (.fork gpwAx0 (r15RefExamplePacket m k)) Tree.tt n ∧
      n ≤ r15RefRuntime gpwAx0 (r15RefExamplePacket m k) ∧
      grc14DagTreeCheck gpwAx0 t = some grc14DagIdentity ∧
      t.size ≤ m + 700*grc14DagIdentity.size + 800*gpwB k + 20000 := by
  obtain ⟨k, m, hk, hm, hw⟩ := grc14DagWindow_inhabited grc14DagIdentity q (by omega)
  obtain ⟨hs, hb⟩ := r15RefExamplePacket_funded hq hm hw
  have hp := r15RefExamplePacket_accept m k hb
  obtain ⟨⟨n, hn, hcost⟩, t, ht, hsize⟩ := r15RefLob_costed hp hs hw
  exact ⟨k, m, t, n, hk, hm, grc14DagExampleStrict hw, hs, hn, hcost, ht, hsize⟩

/-- Actual positive/adversarial controls at every funded pair of budgets. -/
theorem r15RefExample_controls (m k : Nat) (hm : (gpwN k).size + 41 ≤ m) :
    r15RefPacketB gpwAx0 (r15RefExamplePacket m k) = true ∧
    r15RefPacketB gpwAx0
      (r15RefPacket (gpwN m) (r15RefHyp k) .leaf (r15RefHypProof k)
        (r15RefExampleTail m k) .leaf .leaf) = false ∧
    r15RefPacketB gpwAx0
      (r15RefPacket (gpwN m) (r15RefHyp k) (r15RefHyp k) (r15RefHypProof k)
        (r15RefExampleTail m k) (.stem .leaf) .leaf) = false :=
  ⟨r15RefExamplePacket_accept m k hm, r15RefPacket_refusesBottom _ _ _ _, rfl⟩

end Gat
end TreeCalculus
