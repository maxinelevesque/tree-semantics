/-
# Literal degree recurrence of the assembled polynomial clock

**rpu14DegreeClockG** and **rpu14DegreeClockWrap** preserve the earlier
clock's actual step and size degrees. **rpu14DegreeClockFold** increases
each by one, using the literal fold signature. These calculations retain
the safe coefficient one and concern the original checker, rather than
only the operational length of the generated unary clock.

Not proved here. The complete ClockMore table recurrence and the assembled
interpreter degree bound still require signature lookup and prefix proofs.
No resource admission, operational compiler or diagonal is implemented here.
-/
import TreeCalculus.ReflPolyUniformDegreeBase

namespace TreeCalculus
namespace Tree

theorem rpu14DegreeClockG (sigs : List RptSig) (f : Nat) (σ : RptSig)
    (hf : sigs[f]? = some σ) (hc : σ.c = 1) :
    ∃ τ, rptDefSig sigs (.plain (rpc14MachineClockGFO f)) = some τ ∧ τ.c = 1 ∧
      τ.st.deg = σ.st.deg ∧ τ.sz.deg = σ.sz.deg := by
  obtain ⟨st, sz, ha⟩ := rpc14MachineClockG_an sigs f ⟨σ, hf, hc⟩
  have hd : (st.deg, sz.deg) = (σ.st.deg, σ.sz.deg) := by
    have hh := congrArg (Option.map (fun p : RptPoly × RptPoly × List Nat =>
      (p.1.deg, p.2.1.deg))) ha
    simpa [rpc14MachineClockGFO, rptAn, hf, hc, rptZero, rptUnit, rptTl, rptTl2,
      rptVMax, rptVAdd, rptVSmul, rptNb, rptMulC, RptPoly.deg] using hh.symm
  refine ⟨⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 1⟩, ?_, rfl, ?_, ?_⟩
  · simp [rptDefSig, ha, rptSplit]
  · simpa only [RptPoly.deg, Nat.max_zero] using congrArg Prod.fst hd
  · simpa only [rptMulC, ite_true, RptPoly.deg, Nat.max_zero] using congrArg Prod.snd hd

theorem rpu14DegreeClockWrap (sigs : List RptSig) (f : Nat) (σ : RptSig)
    (hf : sigs[f]? = some σ) (hc : σ.c = 1) :
    ∃ τ, rptDefSig sigs (.plain (rpc14MachineClockWrapFO f)) = some τ ∧ τ.c = 1 ∧
      τ.st.deg = σ.st.deg ∧ τ.sz.deg = σ.sz.deg := by
  obtain ⟨st, sz, ha⟩ := rpc14MachineClockWrap_an sigs f ⟨σ, hf, hc⟩
  have hd : (st.deg, sz.deg) = (σ.st.deg, σ.sz.deg) := by
    have hh := congrArg (Option.map (fun p : RptPoly × RptPoly × List Nat =>
      (p.1.deg, p.2.1.deg))) ha
    simpa [rpc14MachineClockWrapFO, rptAn, hf, hc, rptZero, rptUnit,
      rptVAdd, rptVSmul, rptMulC, RptPoly.deg] using hh.symm
  refine ⟨⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 1⟩, ?_, rfl, ?_, ?_⟩
  · simp [rptDefSig, ha, rptSplit]
  · simpa only [RptPoly.deg, Nat.max_zero] using congrArg Prod.fst hd
  · simpa only [rptMulC, ite_true, RptPoly.deg, Nat.max_zero] using congrArg Prod.snd hd

theorem rpu14DegreeClockFold (sigs : List RptSig) (f : Nat) (σ : RptSig)
    (hf : sigs[f]? = some σ) (hc : σ.c = 1) :
    ∃ τ, rptDefSig sigs (.fold f f f .keep .keep .keep) = some τ ∧ τ.c = 1 ∧
      τ.st.deg = σ.st.deg + 1 ∧ τ.sz.deg = σ.sz.deg + 1 := by
  refine ⟨⟨.mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldT σ σ σ),
    .mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldZ σ σ σ), 1⟩, ?_, rfl, ?_, ?_⟩
  · simp [rptDefSig, hf, hc]
  · simp [RptPoly.deg, rptFoldT, Nat.add_comm]
  · simp [RptPoly.deg, rptFoldZ, Nat.add_comm]

end Tree
end TreeCalculus
