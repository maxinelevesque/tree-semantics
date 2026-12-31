/-
# A complete non-identity family for every sufficiently large budget

The positive sentence is an actual execution/safety claim,
with an explicit bounded run certificate. Every fixed q >= 2 has a stated
threshold above which ALL k work, m=k-k/q<k. Full hypothesis packets and
producer inputs fit m; the SAME explicit final t is produced and checked.
Construction and validation have separate explicit allowances.

Not proved here: original-S1 true-proposal refusal near equal budgets,
equal budgets, counted native preparation of the producer input, physical
allocation/output, or polynomial checking for arbitrary old payloads.
-/
import TreeCalculus.GatRefusalPushAssemble
import TreeCalculus.GatRefusalPushBridge

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def grpFamilyHyp (k : Nat) (psi : Tree) : Tree := gpwImp (gpwBx k psi) psi

def grpFamilyHypProof (k : Nat) (psi p : Tree) : Tree :=
  gpwPMP (gpwPK psi (gpwBx k psi)) p

def grpFamilyTail (m k : Nat) (psi : Tree) : Tree :=
  gpwPK (grpFamilyHyp k psi) (gpwBx m (grpFamilyHyp k psi))

def grpFamilyPacket (m k : Nat) (psi p : Tree) : Tree :=
  r15RefPacket (gpwN m) (grpFamilyHyp k psi) (grpFamilyHyp k psi)
    (grpFamilyHypProof k psi p) (grpFamilyTail m k psi) .leaf .leaf

/-- The hypothesis actually consumed by the producer is the packet's shared
extension, with the same supplied old witnesses. -/
def grpFamilyH (m k : Nat) (psi p : Tree) : Tree :=
  grc14DagCode (r15RefExtend (gpwN m) (grpFamilyHypProof k psi p) (grpFamilyTail m k psi))

theorem grpFamilyHyp_size (k : Nat) (psi : Tree) :
    (grpFamilyHyp k psi).size = (gpwN k).size+2*psi.size+12 := by
  simp only [grpFamilyHyp, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size]
  omega

theorem grpFamilyHypProof_size (k : Nat) (psi p : Tree) :
    (grpFamilyHypProof k psi p).size = (gpwN k).size+2*psi.size+p.size+17 := by
  simp only [grpFamilyHypProof, gpwPMP, gpwPK, gpwBx, gpwQ, gpwBox, Tree.size]
  omega

theorem grpFamilyPacket_size (m k : Nat) (psi p : Tree) :
    (grpFamilyPacket m k psi p).size =
      5*(gpwN k).size+2*(gpwN m).size+10*psi.size+p.size+85 := by
  rw [grpFamilyPacket, r15RefPacket_grade, grpFamilyHypProof_size]
  simp only [grpFamilyTail, gpwPK, gpwBx, gpwQ, gpwBox, Tree.size, grpFamilyHyp_size]
  omega

theorem grpFamilyH_size (m k : Nat) (psi p : Tree) :
    (grpFamilyH m k psi p).size =
      3*(gpwN k).size+2*(gpwN m).size+6*psi.size+p.size+60 := by
  change grc14DagSize (r15RefExtend (gpwN m)
    (grpFamilyHypProof k psi p) (grpFamilyTail m k psi)) = _
  rw [r15RefExtend_size, grpFamilyHypProof_size]
  simp only [grpFamilyTail, gpwPK, gpwBx, gpwQ, gpwBox, Tree.size, grpFamilyHyp_size]
  omega

theorem grpFamilyPacket_accept {Ax psi p : Tree} {c : Nat} (m k : Nat)
    (hp : GpwChkR Ax .leaf p psi c)
    (hm : (grpFamilyHypProof k psi p).size ≤ m) :
    r15RefPacketB Ax (grpFamilyPacket m k psi p) = true := by
  apply (r15RefPacket_iff _ _ _ _ _ _).2
  have hh := GpwChkR.mp (GpwChkR.k (Ax := Ax) .leaf psi (gpwBx k psi)) hp
  refine ⟨⟨_, hh⟩, ⟨_, GpwChkR.k .leaf (grpFamilyHyp k psi)
    (gpwBx m (grpFamilyHyp k psi))⟩, ?_⟩
  simpa only [gpwVal_N] using hm

def grpFamilyThreshold (q : Nat) (psi p : Tree) : Nat :=
  2*q*(1400*psi.size+40000+p.size)+64*(1600*q)*(1600*q)

/-- A stated threshold, uniformly for every k beyond it, with full witness
storage added to the reciprocal-slack window. -/
theorem grpFamilyWindow (q k : Nat) (psi p : Tree) (hq : 0 < q)
    (hk : grpFamilyThreshold q psi p ≤ k) :
    (k-k/q)+1400*psi.size+1600*gpwB k+40000+p.size ≤ k := by
  have hl := gpwLogThr (Q := 1600*q) (gpwB_sq k) (by
    unfold grpFamilyThreshold at hk
    omega)
  have he : q*(1400*psi.size+1600*gpwB k+40000+p.size) ≤ k := by
    unfold grpFamilyThreshold at hk
    simp only [Nat.mul_add, Nat.mul_assoc] at *
    rw [Nat.mul_left_comm q 1600 (gpwB k)]
    omega
  have hd : 1400*psi.size+1600*gpwB k+40000+p.size ≤ k/q := by
    exact (Nat.le_div_iff_mul_le hq).2 (by simpa only [Nat.mul_comm] using he)
  have hdiv := Nat.div_le_self k q
  omega

theorem grpLobJ_le {m k : Nat} {psi : Tree}
    (hw : m+1400*psi.size+1600*gpwB k+40000 ≤ k) : grpLobJ m k psi ≤ k := by
  let a := grpLobGrade m k psi
  have ha : a ≤ k := by dsimp [a, grpLobGrade]; omega
  have hb := gpwB_mono ha
  have hn := gpwN_size a
  have hf := grpDiagForward_size a psi
  change a+(grpDiagForward a psi).size+(gpwN a).size+7 ≤ k
  dsimp [a, grpLobGrade] at *
  omega

/-- Complete assembler input funding includes BOTH diagonal witnesses,
the diagonal formula, all three budget numerals and the actual hypothesis. -/
theorem grpLobInput_bound {m k T : Nat} {psi h : Tree}
    (hw : m+1400*psi.size+1600*gpwB k+40000 ≤ k)
    (hh : h.size ≤ 5*gpwB k+6*psi.size+T+60) :
    (grpLobInput m k psi h).size ≤ 612*gpwB k+611*psi.size+T+12267 := by
  let a := grpLobGrade m k psi
  have ha : a ≤ k := by dsimp [a, grpLobGrade]; omega
  have hb := gpwB_mono ha
  have hna := Nat.le_trans (gpwN_size a) hb
  have hnk := gpwN_size k
  have hnj := Nat.le_trans (gpwN_size (grpLobJ m k psi)) (gpwB_mono (grpLobJ_le hw))
  have hf := grpDiagForward_size a psi
  have hback := grpDiagBackward_size a psi
  have hlam := (gpwSys gpwAx0).szDiag a psi
  change (gpwFix a psi).size ≤ 4*psi.size+4*gpwB a+200 at hlam
  change (grpProduceInput (gpwN a) (gpwN k) (gpwN (grpLobJ m k psi))
    (gpwFix a psi) psi h (grpDiagForward a psi) (grpDiagBackward a psi)).size ≤ _
  rw [grpProduceInput_size]
  omega

theorem grpFamily_funded {q k : Nat} {psi p : Tree} (hq : 2 ≤ q)
    (hk : grpFamilyThreshold q psi p ≤ k) :
    let m := k-k/q
    0 < k ∧ m < k ∧
    m+1400*psi.size+1600*gpwB k+40000 ≤ k ∧
    (grpFamilyHypProof k psi p).size ≤ m ∧
    (grpFamilyPacket m k psi p).size ≤ m ∧
    (grpLobInput m k psi (grpFamilyH m k psi p)).size ≤ m := by
  let m := k-k/q
  have hw := grpFamilyWindow q k psi p (by omega) hk
  have hmk : m ≤ k := Nat.sub_le _ _
  have hd := Nat.div_mul_le_self k q
  have hd2 := Nat.mul_le_mul_left (k/q) hq
  have hdiv := Nat.div_le_self k q
  have hfund : 1400*psi.size+1600*gpwB k+40000+p.size ≤ m := by
    dsimp [m] at *
    omega
  have hw0 : m+1400*psi.size+1600*gpwB k+40000 ≤ k := by
    dsimp [m]; omega
  have hNk := gpwN_size k
  have hNm := Nat.le_trans (gpwN_size m) (gpwB_mono hmk)
  have hh : (grpFamilyH m k psi p).size ≤ 5*gpwB k+6*psi.size+p.size+60 := by
    rw [grpFamilyH_size]
    omega
  have hi := grpLobInput_bound hw0 hh
  have hp_size := grpFamilyHypProof_size k psi p
  have hpacket_size := grpFamilyPacket_size m k psi p
  dsimp [m] at *
  exact ⟨by omega, by omega, hw0, by omega, by omega, by omega⟩

/-- All sufficiently large k at each q, with no witness chosen for the output.
The certificate supplied to the producer is the checked full packet's extension. -/
theorem grpFunded_family {Ax psi p : Tree} {c : Nat}
    (hp : GpwChkR Ax .leaf p psi c) (q k : Nat) (hq : 2 ≤ q)
    (hk : grpFamilyThreshold q psi p ≤ k) :
    let m := k-k/q
    let packet := grpFamilyPacket m k psi p
    let h := grpFamilyH m k psi p
    let t := grpLobOutput m k psi h
    0 < k ∧ m < k ∧ packet.size ≤ m ∧ (grpLobInput m k psi h).size ≤ m ∧
    grc14DagTreeCheck Ax t = some psi ∧ t.size ≤ grpLobGrade m k psi ∧
    ∃ nPacket nProducer nCheck,
      Tree.EvalC r15RefChecker (.fork Ax packet) Tree.tt nPacket ∧
      nPacket ≤ r15RefRuntime Ax packet ∧
      Tree.EvalC grpProducer (grpLobInput m k psi h) t nProducer ∧
      nProducer ≤ grpProducerRuntime ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) nCheck ∧
      nCheck ≤ grpRecursiveRuntime Ax t := by
  let m := k-k/q
  obtain ⟨hkpos, hstrict, hw, hhyp, hpkt, hin⟩ := grpFamily_funded hq hk
  have hacc := grpFamilyPacket_accept m k hp hhyp
  have hH : grc14DagTreeCheck Ax (grpFamilyH m k psi p) = some (grpFamilyHyp k psi) :=
    grc14DagTreeCheck_complete (r15RefPacket_sound hacc)
  have hsize : (grpFamilyH m k psi p).size ≤ m := by
    change (grpFamilyPacket m k psi p).size ≤ m at hpkt
    have hsH := grpFamilyH_size m k psi p
    have hsP := grpFamilyPacket_size m k psi p
    omega
  obtain ⟨ht, hts, np, nv, hnp, hbp, hnv, hbv⟩ := grpLob_sameOutput hH hsize hw
  obtain ⟨nc, hnc, hbc⟩ := r15RefPacket_eval Ax (grpFamilyPacket m k psi p)
  rw [hacc] at hnc
  exact ⟨hkpos, hstrict, hpkt, hin, ht, hts, nc, np, nv,
    hnc, hbc, hnp, hbp, hnv, hbv⟩

/-- A genuine safety sentence: the identity successor returns a safe action
on the supplied input. Its proof contains a fixed ten-step run, no search. -/
def grpSafeSentence : Tree := gtiSafe gtiI gtiI Tree.tt

def grpSafeProof : Tree := gpwPRun (Tree.num 10) (gfbComp gtiI gtiI) Tree.tt

theorem grpSafe_run : Tree.EvalC (gfbComp gtiI gtiI) Tree.tt Tree.tt 10 := by
  exact Tree.EvalC.s (Tree.EvalC.k gtiI Tree.tt) (gtiI_run Tree.tt) (gtiI_run Tree.tt)

theorem grpSafe_checked (Ax : Tree) :
    GpwChkR Ax .leaf grpSafeProof grpSafeSentence grpSafeProof.size := by
  have h : Tree.ap (gpwFuel (Tree.num 10)) (gfbComp gtiI gtiI) Tree.tt = some Tree.tt := by
    rw [gpwFuel_num]
    exact grpSafe_run.ap
  have hr : GpwChkR Ax .leaf grpSafeProof grpSafeSentence
      ((Tree.num 10).size+(gfbComp gtiI gtiI).size+Tree.tt.size+7) := .run h
  simpa only [gpwR_size hr rfl] using hr

theorem grpSafe_nonidentity : grpSafeSentence ≠ grc14DagIdentity := by
  intro h
  change Tree.fork (.stem .leaf) _ = Tree.fork .leaf _ at h
  cases h

/-- Explicit specialization at every budget above the displayed threshold.
This is a positive safety family under shared own boxes; it is not refusal
of a true proposal by the original S1 agents. -/
theorem grpSafe_all_large (q k : Nat) (hq : 2 ≤ q)
    (hk : grpFamilyThreshold q grpSafeSentence grpSafeProof ≤ k) :
    let m := k-k/q
    let h := grpFamilyH m k grpSafeSentence grpSafeProof
    let t := grpLobOutput m k grpSafeSentence h
    grc14DagTreeCheck gpwAx0 t = some grpSafeSentence ∧
    t.size ≤ grpLobGrade m k grpSafeSentence ∧
    (grpFamilyPacket m k grpSafeSentence grpSafeProof).size ≤ m ∧
    (grpLobInput m k grpSafeSentence h).size ≤ m ∧
    ∃ np nv,
      Tree.EvalC grpProducer (grpLobInput m k grpSafeSentence h) t np ∧
      np ≤ grpProducerRuntime ∧
      Tree.EvalC r15RefRecursiveChecker (.fork gpwAx0 t) (.stem grpSafeSentence) nv ∧
      nv ≤ grpRecursiveRuntime gpwAx0 t := by
  obtain ⟨_, _, hp, hi, ht, hs, nc, np, nv, _, _, hnp, hbp, hnv, hbv⟩ :=
    grpFunded_family (grpSafe_checked gpwAx0) q k hq hk
  exact ⟨ht, hs, hp, hi, np, nv, hnp, hbp, hnv, hbv⟩

end Gat
end TreeCalculus
