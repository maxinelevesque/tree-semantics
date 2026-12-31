/-
# Noncircular source constants for the own-tier clocks

**`rpu14SourceResource_canonical`** gives every source signature and computed
peak signature a finite canonical degree and coefficient before descriptor
padding. **`rpu14SourceResource_bounds`** charges exact compiler/self-code
sizes, table indices, rule counts, final output and every source intermediate.
The total input length may grow with the certificate and unary coefficient;
the coefficient never has to dominate that padded length.

Not proved here. The finite serialized resource-rule verifier must validate
these source-dependent constants before the fixed interpreter uses them.
-/
import TreeCalculus.ReflPolyUniformPeakComplete
import TreeCalculus.ReflPolyUniformDescriptor
import TreeCalculus.ReflPolyUniformMachineProg

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rpu14SourceGrade (σ : RptSig) (p : Rpu14PeakSig) : Nat :=
  max 1 (max σ.st.deg (max σ.sz.deg p.normal.deg))

def rpu14SourceCoefficient (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) : Nat :=
  (rptW P*σ.st.coef+18)+(σ.sz.coef+σ.c)+
    2*((fxCompile P).size+p.normal.coef+p.safe+1)+
    2*(rpu14CompilerOmega P).size+2*(P.length+1)

def rpu14SourceResource (d C : Nat) (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) : Prop :=
  1≤d ∧ σ.st.deg≤d ∧ σ.sz.deg≤d ∧ p.normal.deg≤d ∧
    rptW P*σ.st.coef+18≤C ∧ σ.sz.coef+σ.c≤C ∧
    2*((fxCompile P).size+p.normal.coef+p.safe+1)≤C ∧
    2*(rpu14CompilerOmega P).size≤C ∧ 2*(P.length+1)≤C

instance (d C : Nat) (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) :
    Decidable (rpu14SourceResource d C P σ p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem rpu14SourceResource_canonical (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) :
    rpu14SourceResource (rpu14SourceGrade σ p) (rpu14SourceCoefficient P σ p) P σ p := by
  simp only [rpu14SourceResource,rpu14SourceGrade,rpu14SourceCoefficient]
  omega

theorem rpu14Poly_envelope {poly : RptPoly} {d x L : Nat} (hd : poly.deg≤d) (hx : x≤L) :
    poly.ev x≤poly.coef*(L+1)^d := by
  have hp : (x+1)^poly.deg≤(L+1)^d :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hd)
  exact Nat.le_trans (RptPoly.ev_le poly x) (Nat.mul_le_mul_left _ hp)

theorem rpu14ConstAdd_scaled (a b c E : Nat) (hE : 1≤E) (hb : b≤c*E) :
    a+b≤(a+c)*E := by
  have ha := Nat.mul_le_mul_left a hE
  simp only [Nat.mul_one] at ha
  rw [Nat.add_mul]
  omega

theorem rpu14SourceResource_bounds {d C : Nat} {P : List FO} {σ : RptSig} {p : Rpu14PeakSig}
    (hr : rpu14SourceResource d C P σ p) (x L : Nat) (hx : x≤L) :
    rptW P*σ.st.ev x+18≤C*(L+1)^d ∧ σ.sz.ev x+σ.c≤C*(L+1)^d ∧
    2*((fxCompile P).size+(p.normal.ev x+p.safe)+1)≤C*(L+1)^d ∧
    2*(rpu14CompilerOmega P).size≤C*(L+1)^d ∧
    2*(P.length+1)≤C*(L+1)^d := by
  rcases hr with ⟨h1,hst,hsz,hpk,hct,hcz,hcp,hcw,hcn⟩
  let E := (L+1)^d
  have hE : 1≤E := RptPoly.one_le_pow L d
  have ht := rpu14Poly_envelope hst hx
  have hz := rpu14Poly_envelope hsz hx
  have hp := rpu14Poly_envelope hpk hx
  have htW : rptW P*σ.st.ev x≤(rptW P*σ.st.coef)*E := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (rptW P) ht
  have ht' := rpu14ConstAdd_scaled 18 (rptW P*σ.st.ev x) (rptW P*σ.st.coef) E hE htW
  have hz' := rpu14ConstAdd_scaled σ.c (σ.sz.ev x) σ.sz.coef E hE hz
  have hp' := rpu14ConstAdd_scaled p.safe (p.normal.ev x) p.normal.coef E hE hp
  have hs := rpu14ConstAdd_scaled ((fxCompile P).size+1)
    (p.normal.ev x+p.safe) (p.normal.coef+p.safe) E hE (by simpa only [Nat.add_comm] using hp')
  have hs' := Nat.mul_le_mul_left 2 hs
  have he : 2*((fxCompile P).size+1+(p.normal.ev x+p.safe))≤
      (2*((fxCompile P).size+p.normal.coef+p.safe+1))*E := by
    simpa only [Nat.mul_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hs'
  have hC : C≤C*E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hE
  have hcw' := Nat.le_trans hcw hC
  have hcn' := Nat.le_trans hcn hC
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Nat.le_trans (by simpa only [Nat.add_comm] using ht') (Nat.mul_le_mul_right E hct)
  · exact Nat.le_trans (by simpa only [Nat.add_comm] using hz') (Nat.mul_le_mul_right E hcz)
  · exact Nat.le_trans (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he)
      (Nat.mul_le_mul_right E hcp)
  · simpa only [Nat.mul_one] using hcw'
  · simpa only [Nat.mul_one] using hcn'

end Tree
end TreeCalculus
