/-
# A fixed linear degree majorant for the literal interpreter frontend

**rpu14DegreeQ** depends only on the fixed finite schema rules and actual
component signatures. **rpu14DegreeUBody** derives its `Q*(d+1)` step-degree
bound by the original normal analysis, retaining both conservative case
size multipliers. Clock construction and both backend clock arguments
remain inside the literal analyzed body.

Not proved here. The final plain-definition/table lookup must still connect
this body analysis to the public assembled exponent `rpu14Uq`.
-/
import TreeCalculus.ReflPolyUniformDegreeContext

namespace TreeCalculus
namespace Tree

theorem rpu14Degree_max_mul (a b c : Nat) : max a b * c = max (a * c) (b * c) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_right c h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_right c h)]

theorem rpu14DegreeTerm_frameAt (D : RptSig) (j : Nat) :
    ∀ t, rpu14DegreeTerm D t = (0, 1) →
      rpu14DegreeTerm D (rpu14FrameTermAt j t) = (0, 1) := by
  induction j with
  | zero => intro t ht; simp [rpu14FrameTermAt, rpu14DegreeTerm, ht]
  | succ j ih =>
    intro t ht
    exact ih (.proj .snd t) (by simp [rpu14DegreeTerm, ht])

theorem rpu14DegreeField (D : RptSig) (j : Nat) : rpu14DegreeTerm D (rpu14UField j) = (0, 1) :=
  rpu14DegreeTerm_frameAt D j .input rfl

theorem rpu14DegreeField_an {sigs : List RptSig} {Γ : List RptK} {di i : Nat} {D : RptSig} (hd : sigs[di]? = some D)
    (hi : Γ[i]? = some .nrm) (j : Nat) :
    rpu14DegreeNormal sigs Γ ((rpu14UField j).code di i) 0 1 := by
  simpa only [rpu14DegreeField] using rpu14DegreeTerm_an hd (rpu14UField j) hi

theorem rpu14DegreeRoot_invariant (E D : RptSig) (d : Nat) :
    rpu14DegreePred E D (rpu14URootPred d) = rpu14DegreePred E D (rpu14URootPred 0) := rfl

def rpu14DegreeRootTime : Nat :=
  (rpu14DegreePred rpu14DegreeEqSig rpu14DegreeDecodeSig (rpu14URootPred 0)).1
def rpu14DegreeRootSize : Nat :=
  (rpu14DegreePred rpu14DegreeEqSig rpu14DegreeDecodeSig (rpu14URootPred 0)).2
def rpu14DegreeBackendFactor : Nat := max 1 rpu14DegreeBackendSig.st.deg
def rpu14DegreeCaseFactor (rules : List Rpu14Schema) : Nat := max 1 (rpu14DegreeCheckerSig rules).sz.deg
def rpu14DegreeRootFactor : Nat := max 1 rpu14DegreeRootSize
def rpu14DegreeQ (rules : List Rpu14Schema) : Nat :=
  max (rpu14DegreeCheckerSig rules).st.deg
    (max (rpu14DegreeCaseFactor rules * rpu14DegreeRootTime)
      (rpu14DegreeCaseFactor rules * rpu14DegreeRootFactor * rpu14DegreeBackendFactor))

theorem rpu14DegreeUTime (Vt Vz Rt Rz Bt d : Nat) :
    max Vt (max Rt (max 1 Bt * (d + 1) * max 1 Rz) * max 1 Vz) ≤
      max Vt (max (max 1 Vz * Rt) (max 1 Vz * max 1 Rz * max 1 Bt)) * (d + 1) := by
  rw [rpu14Degree_max_mul Rt (max 1 Bt * (d + 1) * max 1 Rz) (max 1 Vz),
    rpu14Degree_max_mul Vt
      (max (max 1 Vz * Rt) (max 1 Vz * max 1 Rz * max 1 Bt)) (d + 1),
    rpu14Degree_max_mul (max 1 Vz * Rt) (max 1 Vz * max 1 Rz * max 1 Bt) (d + 1)]
  apply rpu14Degree_max_mono
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left Vt (show 1 ≤ d + 1 by omega)
  · apply rpu14Degree_max_mono
    · have h := Nat.mul_le_mul_left (max 1 Vz * Rt) (show 1 ≤ d + 1 by omega)
      simpa only [Nat.mul_one, Nat.mul_comm Rt (max 1 Vz)] using h
    · apply Nat.le_of_eq
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem rpu14DegreeUClock_an {sigs : List RptSig} {Γ : List RptK} {σc : RptSig} {d i : Nat}
    (hc : sigs[rpu14ClockEntry d]? = some σc)
    (hd : sigs[rpu14UBase d + 15]? = some rpu14DegreeDecodeSig)
    (ht : σc.st.deg = d + 1) (hz : σc.sz.deg = d + 1) (hi : Γ[i]? = some .nrm) :
    rpu14DegreeNormal sigs Γ (rpu14UClockFO d i) (d + 1) (d + 1) := by
  simpa [rpu14UClockFO, ht, hz] using
    rpu14DegreeNormal_call hc
      (rpu14DegreeNormal_fork (rpu14DegreeNormal_var hi) (rpu14DegreeField_an hd hi 3))
      (rpu14DegreeNormal_leaf sigs Γ)

theorem rpu14DegreeUBackend_an {sigs : List RptSig} {Γ : List RptK} {rules : List Rpu14Schema} {d i : Nat} (hctx : rpu14DegreeUContext sigs rules d)
    (hi : Γ[i]? = some .nrm) :
    rpu14DegreeNormal sigs Γ (rpu14UBackendFO d i)
      (rpu14DegreeBackendFactor * (d + 1)) (rpu14DegreeBackendSig.sz.deg * (d + 1)) := by
  obtain ⟨σc, hc, hct, hcz, _he, hd, _hv, hb⟩ := hctx
  have hclock := rpu14DegreeUClock_an hc hd hct hcz hi
  have harg := rpu14DegreeNormal_fork hclock
    (rpu14DegreeNormal_fork hclock (rpu14DegreeNormal_fork (rpu14DegreeField_an hd hi 4)
      (rpu14DegreeNormal_fork (rpu14DegreeField_an hd hi 5) (rpu14DegreeNormal_leaf sigs Γ))))
  have harg' := rpu14DegreeNormal_weaken (T' := d + 1) (Z' := d + 1) harg (by omega) (by omega)
  have hcall := rpu14DegreeNormal_call hb harg' (rpu14DegreeNormal_leaf sigs Γ)
  have hb0 : 1 ≤ rpu14DegreeBackendFactor := by unfold rpu14DegreeBackendFactor; omega
  have hb1 : rpu14DegreeBackendSig.st.deg ≤ rpu14DegreeBackendFactor := by
    unfold rpu14DegreeBackendFactor; omega
  have hlinear := Nat.mul_le_mul_right (d + 1) hb1
  have hinput : d + 1 ≤ rpu14DegreeBackendFactor * (d + 1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d + 1) hb0
  exact rpu14DegreeNormal_weaken hcall (by omega) (by omega)

theorem rpu14DegreeUBody {sigs : List RptSig} {Γ : List RptK} {rules : List Rpu14Schema} {d i : Nat} (hctx : rpu14DegreeUContext sigs rules d)
    (hi : Γ[i]? = some .nrm) :
    ∃ Z, rpu14DegreeNormal sigs Γ (rpu14UBodyAt d i) (rpu14DegreeQ rules * (d + 1)) Z := by
  obtain ⟨σc, hc, hct, hcz, he, hd, hv, hb⟩ := hctx
  have hctx' : rpu14DegreeUContext sigs rules d := ⟨σc, hc, hct, hcz, he, hd, hv, hb⟩
  have hcheck : rpu14DegreeNormal sigs Γ (rpu14UCheckFO d i)
      (rpu14DegreeCheckerSig rules).st.deg (rpu14DegreeCheckerSig rules).sz.deg := by
    simpa [rpu14UCheckFO] using rpu14DegreeNormal_call hv
      (rpu14DegreeField_an hd hi 0) (rpu14DegreeNormal_leaf sigs Γ)
  have hi1 : (.nrm :: Γ)[i + 1]? = some .nrm := by simpa using hi
  have hi2 : (.nrm :: .nrm :: Γ)[i + 2]? = some .nrm := by simpa using hi
  have hp := rpu14DegreePred_an he hd (rpu14URootPred d) hi1
  rw [rpu14DegreeRoot_invariant] at hp
  have hinner := rpu14DegreeNormal_case hp (rpu14DegreeNormal_leaf sigs (.nrm :: Γ))
    (rpu14DegreeUBackend_an hctx' hi2)
    (rpu14DegreeNormal_leaf sigs (.nrm :: .nrm :: .nrm :: Γ))
  have hwhole := rpu14DegreeNormal_case hcheck (rpu14DegreeNormal_leaf sigs Γ) hinner
    (rpu14DegreeNormal_leaf sigs (.nrm :: .nrm :: Γ))
  refine ⟨_, rpu14DegreeNormal_weaken hwhole ?_ (Nat.le_refl _)⟩
  simpa only [Nat.max_zero, Nat.zero_mul, Nat.zero_max, rpu14DegreeQ,
    rpu14DegreeCaseFactor, rpu14DegreeRootFactor, rpu14DegreeRootTime,
    rpu14DegreeRootSize, rpu14DegreeBackendFactor] using
      rpu14DegreeUTime (rpu14DegreeCheckerSig rules).st.deg (rpu14DegreeCheckerSig rules).sz.deg
        rpu14DegreeRootTime rpu14DegreeRootSize rpu14DegreeBackendSig.st.deg d

end Tree
end TreeCalculus
