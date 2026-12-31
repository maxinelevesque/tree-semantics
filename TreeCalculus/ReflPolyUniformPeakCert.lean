/-
# Local proof objects for the computed peak analysis

**`Rpu14PeakDerives`** exposes the exact compositional rules used by the
computed peak checker. Normal case binding uses the existing, checked
normal-output bound; safe binding accounts for the entire intermediate
scrutinee. Calls include normal-argument analysis and the foreign peak
signature. **`rpu14PeakCaseN_budget`** and **`rpu14PeakCaseS_budget`** verify
the corresponding complete-environment inequalities.

Not proved here. This relation is an internal proof decomposition, not a
user-supplied semantic oracle. The computed checker must derive it and the
fold/program soundness induction must discharge it before interpretation.
-/
import TreeCalculus.ReflPolyUniformPeakSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rpu14PeakCaseN (pe p0 p1 p2 : Rpu14PeakSig) (ze : RptPoly) : Rpu14PeakSig :=
  ⟨.add (.add (.add (.add pe.normal p0.normal) (.comp p1.normal (rptNb ze)))
    (.comp p2.normal (rptNb ze))) (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
    pe.safe+p0.safe+p1.safe+p2.safe⟩

def rpu14PeakCaseS (pe p0 p1 p2 : Rpu14PeakSig) : Rpu14PeakSig :=
  ⟨.add (.add (.add (.add pe.normal p0.normal) p1.normal) p2.normal)
    (rptMulC (p1.safe+p2.safe) (.add pe.normal (.c 2))),
    pe.safe+p0.safe+(p1.safe+p2.safe)*(pe.safe+1)⟩

def rpu14PeakCall (pn ps pf : Rpu14PeakSig) (zn zs : RptPoly) (cs : List Nat) : Rpu14PeakSig :=
  ⟨.add (.add (.add (.add pn.normal ps.normal) (.comp pf.normal zn))
    (rptMulC pf.safe zs)) (.c 1),pn.safe+ps.safe+pf.safe*rpu14PeakSum cs⟩

inductive Rpu14PeakDerives (sigs : List RptSig) (peaks : List Rpu14PeakSig) :
    List RptK → FO → Rpu14PeakSig → Prop where
  | var (Γ i) : Rpu14PeakDerives sigs peaks Γ (.var i) ⟨.c 0,1⟩
  | leaf (Γ) : Rpu14PeakDerives sigs peaks Γ .leaf ⟨.c 0,1⟩
  | stem {Γ e p} : Rpu14PeakDerives sigs peaks Γ e p →
      Rpu14PeakDerives sigs peaks Γ (.stem e) ⟨.add p.normal (.c 1),p.safe⟩
  | fork {Γ a b p q} : Rpu14PeakDerives sigs peaks Γ a p →
      Rpu14PeakDerives sigs peaks Γ b q →
      Rpu14PeakDerives sigs peaks Γ (.fork a b)
        ⟨.add (.add p.normal q.normal) (.c 1),p.safe+q.safe⟩
  | caseN {Γ e a b c pe p0 p1 p2 st ze ce} :
      rptAn sigs Γ e=some (st,ze,ce) → rptZero ce=true →
      Rpu14PeakDerives sigs peaks Γ e pe → Rpu14PeakDerives sigs peaks Γ a p0 →
      Rpu14PeakDerives sigs peaks (.nrm::Γ) b p1 →
      Rpu14PeakDerives sigs peaks (.nrm::.nrm::Γ) c p2 →
      Rpu14PeakDerives sigs peaks Γ (.case e a b c) (rpu14PeakCaseN pe p0 p1 p2 ze)
  | caseS {Γ e a b c pe p0 p1 p2} :
      Rpu14PeakDerives sigs peaks Γ e pe → Rpu14PeakDerives sigs peaks Γ a p0 →
      Rpu14PeakDerives sigs peaks (.sf::Γ) b p1 →
      Rpu14PeakDerives sigs peaks (.sf::.sf::Γ) c p2 →
      Rpu14PeakDerives sigs peaks Γ (.case e a b c) (rpu14PeakCaseS pe p0 p1 p2)
  | call {Γ f en es pn ps pf sn zn cn ss zs cs} :
      rptAn sigs Γ en=some (sn,zn,cn) → rptZero cn=true →
      rptAn sigs Γ es=some (ss,zs,cs) → peaks[f]?=some pf →
      Rpu14PeakDerives sigs peaks Γ en pn → Rpu14PeakDerives sigs peaks Γ es ps →
      Rpu14PeakDerives sigs peaks Γ (.call f (.fork en es)) (rpu14PeakCall pn ps pf zn zs cs)

def rpu14PeakValue (p : Rpu14PeakSig) (N E : Nat) : Nat := p.normal.ev N+p.safe*E

theorem rpu14PeakCaseN_budget (pe p0 p1 p2 : Rpu14PeakSig) (ze : RptPoly) (N E E1 E2 : Nat)
    (h1 : E1≤E+ze.ev N+1) (h2 : E2≤E+ze.ev N+1) :
    rpu14PeakValue pe N E+rpu14PeakValue p0 N E≤rpu14PeakValue (rpu14PeakCaseN pe p0 p1 p2 ze) N E ∧
    rpu14PeakValue pe N E+rpu14PeakValue p1 ((rptNb ze).ev N) E1≤
      rpu14PeakValue (rpu14PeakCaseN pe p0 p1 p2 ze) N E ∧
    rpu14PeakValue pe N E+rpu14PeakValue p2 ((rptNb ze).ev N) E2≤
      rpu14PeakValue (rpu14PeakCaseN pe p0 p1 p2 ze) N E := by
  have hm1 := Nat.mul_le_mul_left p1.safe h1
  have hm2 := Nat.mul_le_mul_left p2.safe h2
  simp only [rpu14PeakValue,rpu14PeakCaseN,RptPoly.ev,rptMulC_ev,
    Nat.mul_add,Nat.add_mul,Nat.mul_one] at hm1 hm2 ⊢
  omega

theorem rpu14PeakCaseS_budget (pe p0 p1 p2 : Rpu14PeakSig) (N E E1 E2 : Nat)
    (h1 : E1≤E+rpu14PeakValue pe N E+2) (h2 : E2≤E+rpu14PeakValue pe N E+2) :
    rpu14PeakValue pe N E+rpu14PeakValue p0 N E≤rpu14PeakValue (rpu14PeakCaseS pe p0 p1 p2) N E ∧
    rpu14PeakValue pe N E+rpu14PeakValue p1 N E1≤rpu14PeakValue (rpu14PeakCaseS pe p0 p1 p2) N E ∧
    rpu14PeakValue pe N E+rpu14PeakValue p2 N E2≤rpu14PeakValue (rpu14PeakCaseS pe p0 p1 p2) N E := by
  have hm1 := Nat.mul_le_mul_left p1.safe h1
  have hm2 := Nat.mul_le_mul_left p2.safe h2
  simp only [rpu14PeakValue,rpu14PeakCaseS,RptPoly.ev,rptMulC_ev,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at hm1 hm2 ⊢
  omega

end Tree
end TreeCalculus
