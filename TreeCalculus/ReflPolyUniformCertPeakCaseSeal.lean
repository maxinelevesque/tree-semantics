/-
# Canonical independent peak certificates for both case tiers

**`rpu14PeakNormalCaseCertificate`** and **`rpu14PeakSafeCaseCertificate`**
assemble exact accepted peak nodes from the actual original scrutinee
analysis and four authenticated child peaks. All normal substitutions,
safe sums and multiplicative retained-environment terms are generated as
literal source-only child certificates.

Not proved here. Complete structural peak/table generation, compiler and
resource-root assembly and all-source runtime admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PeakNormalCaseCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules)
    (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (e a b c : FO)
    (st ze : RptPoly) (ce : List Nat) (pe p0 p1 p2 : Rpu14PeakSig)
    (ha : rptAn ss Γ e=some (st,ze,ce)) (hz : rptZero ce=true)
    (pce : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ e pe))
    (pc0 : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ a p0))
    (pc1 : Rpu14CertProof rules (rpu14PeakClaim ss ps (.nrm::Γ) b p1))
    (pc2 : Rpu14CertProof rules (rpu14PeakClaim ss ps (.nrm::.nrm::Γ) c p2)) :
    Rpu14CertProof rules (rpu14PeakClaim ss ps Γ (.case e a b c)
      ⟨.add (.add (.add (.add pe.normal p0.normal) (.comp p1.normal (rptNb ze)))
        (.comp p2.normal (rptNb ze))) (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
        pe.safe+p0.safe+p1.safe+p2.safe⟩) := by
  have pan := rpu14AnCertificate K.toRpu14TableKit.toRpu14AnalysisKit e ss Γ st ze ce ha
  have pz := rpu14VectorZeroCertificate K.inspect ce
  rw [hz] at pz
  have pnb := rpu14PolyNbCertificate K.poly ze
  have ps12 := rpu14AddCertificate K.add0 K.add1 p1.safe p2.safe
  have pm := rpu14PolyMulCCertificate K.poly (p1.safe+p2.safe) (.add ze (.c 1))
  have ps0 := rpu14AddCertificate K.add0 K.add1 pe.safe p0.safe
  have ps1 := rpu14AddCertificate K.add0 K.add1 (pe.safe+p0.safe) p1.safe
  have ps2 := rpu14AddCertificate K.add0 K.add1 (pe.safe+p0.safe+p1.safe) p2.safe
  exact rpu14CertSeal (K.peakAnalysis 5 _ rfl)
    [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,
      rpu14PolyCode st,rpu14PolyCode ze,rpu14VectorCode ce,rpu14PolyCode pe.normal,num pe.safe,
      rpu14PolyCode p0.normal,num p0.safe,rpu14PolyCode p1.normal,num p1.safe,rpu14PolyCode p2.normal,num p2.safe,
      rpu14PolyCode (rptNb ze),num (p1.safe+p2.safe),rpu14PolyCode (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
      num (pe.safe+p0.safe),num (pe.safe+p0.safe+p1.safe),num (pe.safe+p0.safe+p1.safe+p2.safe)] rfl
    [rpu14CertPack pan,rpu14CertPack pce,rpu14CertPack pc0,rpu14CertPack pc1,rpu14CertPack pc2,
      rpu14CertPack pz,rpu14CertPack pnb,rpu14CertPack ps12,rpu14CertPack pm,
      rpu14CertPack ps0,rpu14CertPack ps1,rpu14CertPack ps2] rfl

def rpu14PeakSafeCaseCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules)
    (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (e a b c : FO)
    (st ze : RptPoly) (ce : List Nat) (pe p0 p1 p2 : Rpu14PeakSig)
    (ha : rptAn ss Γ e=some (st,ze,ce)) (hz : rptZero ce=false)
    (pce : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ e pe))
    (pc0 : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ a p0))
    (pc1 : Rpu14CertProof rules (rpu14PeakClaim ss ps (.sf::Γ) b p1))
    (pc2 : Rpu14CertProof rules (rpu14PeakClaim ss ps (.sf::.sf::Γ) c p2)) :
    Rpu14CertProof rules (rpu14PeakClaim ss ps Γ (.case e a b c)
      ⟨.add (.add (.add (.add pe.normal p0.normal) p1.normal) p2.normal)
        (rptMulC (p1.safe+p2.safe) (.add pe.normal (.c 2))),
        pe.safe+p0.safe+(p1.safe+p2.safe)*(pe.safe+1)⟩) := by
  have pan := rpu14AnCertificate K.toRpu14TableKit.toRpu14AnalysisKit e ss Γ st ze ce ha
  have pz := rpu14VectorZeroCertificate K.inspect ce
  rw [hz] at pz
  have ps12 := rpu14AddCertificate K.add0 K.add1 p1.safe p2.safe
  have pm := rpu14PolyMulCCertificate K.poly (p1.safe+p2.safe) (.add pe.normal (.c 2))
  have ps0 := rpu14AddCertificate K.add0 K.add1 pe.safe p0.safe
  have pp1 := rpu14AddCertificate K.add0 K.add1 pe.safe 1
  have pprod := rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 (p1.safe+p2.safe) (pe.safe+1)
  have pso := rpu14AddCertificate K.add0 K.add1 (pe.safe+p0.safe) ((p1.safe+p2.safe)*(pe.safe+1))
  exact rpu14CertSeal (K.peakAnalysis 6 _ rfl)
    [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,
      rpu14PolyCode st,rpu14PolyCode ze,rpu14VectorCode ce,rpu14PolyCode pe.normal,num pe.safe,
      rpu14PolyCode p0.normal,num p0.safe,rpu14PolyCode p1.normal,num p1.safe,rpu14PolyCode p2.normal,num p2.safe,
      num (p1.safe+p2.safe),rpu14PolyCode (rptMulC (p1.safe+p2.safe) (.add pe.normal (.c 2))),
      num (pe.safe+p0.safe),num (pe.safe+1),num ((p1.safe+p2.safe)*(pe.safe+1)),
      num (pe.safe+p0.safe+(p1.safe+p2.safe)*(pe.safe+1))] rfl
    [rpu14CertPack pan,rpu14CertPack pce,rpu14CertPack pc0,rpu14CertPack pc1,rpu14CertPack pc2,
      rpu14CertPack pz,rpu14CertPack ps12,rpu14CertPack pm,rpu14CertPack ps0,
      rpu14CertPack pp1,rpu14CertPack pprod,rpu14CertPack pso] rfl

end Tree
end TreeCalculus
