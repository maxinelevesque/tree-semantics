/-
# A checked, scoped frozen-box expansion obstruction

Original boxes mean gpwPrv; shared boxes mean grc14DagPrv.
The literal extension gbs keeps the ORIGINAL meaning. The positive expansion
below preserves the literal sentence only with its charged expanded grade.
The negative result is about this DEFINED expansion under nec. It neither
refutes alternative old proofs nor establishes an all-proof size minimum.

Not proved here: a general translation preserving bounded old boxes, truth
of arbitrary old axioms under new own boxes, original-S1 near-budget refusal,
or exact equal-budget reflection. No new box interpretation is called S1.
-/
import TreeCalculus.GatRefusalPushTotal
import TreeCalculus.GatRefusalCheap

namespace TreeCalculus
namespace Gat

/-- Literal ordinary-tree implementation of the fixed reuse instruction. -/
def grpExpandReuse (kN p q : Tree) : Tree :=
  gpwPMP (gpwPMP q p) (gpwPNec kN p)

theorem grpExpandReuse_size (kN p q : Tree) :
    (grpExpandReuse kN p q).size =
      grc14DagSize (.reuse kN (.old p) (.old q))+p.size+10 :=
  r15RefDuplication_comparison kN p q

/-- Positive bridge for one explicit expansion: old premises and the OLD
prefix grade suffice. The full expanded output grade is charged. -/
theorem grpExpandReuse_checked {Ax kN p q lam psi : Tree} {cp cq : Nat}
    (hp : GpwChkR Ax .leaf p lam cp)
    (hq : GpwChkR Ax .leaf q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) cq)
    (hk : p.size ≤ gpwVal kN) :
    GpwChkR Ax .leaf (grpExpandReuse kN p q) psi
      (grpExpandReuse kN p q).size := by
  have hn := GpwChkR.nec hp (kN := kN) (by rw [gpwR_size hp rfl]; exact hk)
  have h := GpwChkR.mp (GpwChkR.mp hq hp) hn
  simpa only [grpExpandReuse, gpwR_size h rfl] using h

/-- The original checker's nec rejects a literal child that exceeds its box
budget. Its closed-checker grade is computed, not inferred from semantics. -/
theorem grpOldNec_reject {Ax kN p : Tree} (hk : gpwVal kN < p.size) :
    gpwChk Ax .leaf (gpwPNec kN p) = none := by
  cases hc : gpwChk Ax .leaf p with
  | none => simp [gpwPNec, gpwChk, hc, gpwNecC]
  | some v =>
    rcases v with ⟨s, c⟩
    have hs := gpwR_size (gpwR_of_chk Ax .leaf p s c hc) rfl
    have hn : ¬ c ≤ gpwVal kN := by omega
    simp [gpwPNec, gpwChk, hc, gpwNecC, hn]

/-- A concrete same-numeral obstruction, even when both original witnesses
are accepted. The shared enclosing nec succeeds; its specified old expansion
fails. This says nothing about a different proof of the same boxed sentence. -/
theorem grpFrozenExpansion_obstruction {Ax kN p q lam psi : Tree} {cp cq : Nat}
    (hp : GpwChkR Ax .leaf p lam cp)
    (hq : GpwChkR Ax .leaf q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) cq)
    (hk : p.size ≤ gpwVal kN) :
    let d := grc14Dag.reuse kN (.old p) (.old q)
    grc14DagTreeCheck Ax (grc14DagCode (.nec (gpwN (grc14DagSize d)) d)) =
      some (gpwBx (grc14DagSize d) psi) ∧
    gpwChk Ax .leaf
      (gpwPNec (gpwN (grc14DagSize d)) (grpExpandReuse kN p q)) = none ∧
    (grpExpandReuse kN p q).size = grc14DagSize d+p.size+10 := by
  dsimp only
  have hd : grc14DagR Ax (.reuse kN (.old p) (.old q)) psi :=
    .reuse (.old hp) (.old hq) hk
  refine ⟨grc14DagTreeCheck_complete (.nec hd (by rw [gpwVal_N]; exact Nat.le_refl _)), ?_,
    grpExpandReuse_size kN p q⟩
  apply grpOldNec_reject
  rw [gpwVal_N, grpExpandReuse_size]
  omega

/-- Paying the extra prefix and fixed metadata repairs this particular nec;
its budget must change, hence so does its boxed conclusion. -/
theorem grpFrozenExpansion_paid {Ax kN p q lam psi : Tree} {cp cq : Nat}
    (hp : GpwChkR Ax .leaf p lam cp)
    (hq : GpwChkR Ax .leaf q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) cq)
    (hk : p.size ≤ gpwVal kN) :
    ∃ c, GpwChkR Ax .leaf
      (gpwPNec (gpwN (grpExpandReuse kN p q).size) (grpExpandReuse kN p q))
      (gpwBx (grpExpandReuse kN p q).size psi) c := by
  exact ⟨_, .nec (grpExpandReuse_checked hp hq hk) (by rw [gpwVal_N]; exact Nat.le_refl _)⟩

/-- Inhabited obstruction with accepted old certificates, not malformed data. -/
theorem grpFrozenExpansion_inhabited :
    let p := r15RefIdProof
    let q := gpwPK grc14DagIdentity (gpwBx 14 grc14DagIdentity)
    let d := grc14Dag.reuse (gpwN 14) (.old p) (.old q)
    grc14DagTreeCheck gpwAx0 (grc14DagCode (.nec (gpwN (grc14DagSize d)) d)) =
      some (gpwBx (grc14DagSize d) grc14DagIdentity) ∧
    gpwChk gpwAx0 .leaf
      (gpwPNec (gpwN (grc14DagSize d)) (grpExpandReuse (gpwN 14) p q)) = none := by
  have h := grpFrozenExpansion_obstruction r15RefId_checked
    (GpwChkR.k .leaf grc14DagIdentity (gpwBx 14 grc14DagIdentity))
    (by rw [← gpwR_size r15RefId_checked rfl, gpwVal_N]; exact Nat.le_refl _)
  exact ⟨h.1, h.2.1⟩

/-- Reciprocal slack cannot be specialized to equality through the current
positive-overhead window, independently of the truth of the sentence. -/
theorem grpEqualWindow_impossible (psi : Tree) (k : Nat) :
    ¬ k+1400*psi.size+1600*gpwB k+40000 ≤ k := by omega

end Gat
end TreeCalculus
