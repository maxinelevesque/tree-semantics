/-
# Canonical finite-rule assembly for both original case analyses

**`rpu14AnNormalCaseCertificate`** and **`rpu14AnSafeCaseCertificate`**
construct exact accepted case-analysis nodes from four child analyses and
the original successful zero/tail tests. Every side certificate is generated
from the source annotations: both tails, three splits, maxima, scalar
operations and the final coefficient vector are literal child nodes.

Not proved here. The complete structural expression generator, whole-table
and peak/compiler/resource certificates, all-source admission and fresh
hierarchy remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AnNormalCaseCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules)
    (ss : List RptSig) (Γ : List RptK) (e a b c : FO)
    (se ze s0 z0 s1 z1 s2 z2 : RptPoly) (ce c0 c1 c2 c1' c2a c2' : List Nat)
    (hz : rptZero ce=true) (ht1 : rptTl c1=some c1')
    (ht2a : rptTl c2=some c2a) (ht2b : rptTl c2a=some c2')
    (pe : Rpu14CertProof rules (rpu14AnClaim ss Γ e se ze ce))
    (p0 : Rpu14CertProof rules (rpu14AnClaim ss Γ a s0 z0 c0))
    (p1 : Rpu14CertProof rules (rpu14AnClaim ss (.nrm::Γ) b s1 z1 c1))
    (p2 : Rpu14CertProof rules (rpu14AnClaim ss (.nrm::.nrm::Γ) c s2 z2 c2)) :
    Rpu14CertProof rules (rpu14AnClaim ss Γ (.case e a b c)
      (.add (.add (.add (.add se (.c 1)) s0) (.comp s1 (rptNb ze))) (.comp s2 (rptNb ze)))
      (.add (.add z0 (.comp z1 (rptNb ze))) (.comp z2 (rptNb ze))) (rptVMax c0 (rptVMax c1' c2'))) := by
  have pz := rpu14VectorZeroCertificate K.inspect ce
  rw [hz] at pz
  have pt1 := rpu14VectorTailCertificate K.inspect c1 c1' ht1
  have pt2a := rpu14VectorTailCertificate K.inspect c2 c2a ht2a
  have pt2b := rpu14VectorTailCertificate K.inspect c2a c2' ht2b
  have pn := rpu14PolyNbCertificate K.poly ze
  have pv12 := rpu14VectorMaxCertificate K.order K.vector c1' c2'
  have pv0 := rpu14VectorMaxCertificate K.order K.vector c0 (rptVMax c1' c2')
  exact rpu14CertSeal (K.analysis 5 _ rfl)
    [rpu14SigsCode ss,rpu14ContextCode Γ,rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,
      rpu14PolyCode se,rpu14PolyCode ze,rpu14VectorCode ce,
      rpu14PolyCode s0,rpu14PolyCode z0,rpu14VectorCode c0,
      rpu14PolyCode s1,rpu14PolyCode z1,rpu14VectorCode c1,
      rpu14PolyCode s2,rpu14PolyCode z2,rpu14VectorCode c2,
      rpu14VectorCode c1',rpu14VectorCode c2',rpu14PolyCode (rptNb ze),
      rpu14VectorCode (rptVMax c1' c2'),rpu14VectorCode (rptVMax c0 (rptVMax c1' c2')),
      rpu14VectorCode c2a] rfl
    [rpu14CertPack pe,rpu14CertPack p0,rpu14CertPack p1,rpu14CertPack p2,rpu14CertPack pz,
      rpu14CertPack pt1,rpu14CertPack pt2a,rpu14CertPack pt2b,rpu14CertPack pn,
      rpu14CertPack pv12,rpu14CertPack pv0] rfl

def rpu14AnSafeCaseCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules)
    (ss : List RptSig) (Γ : List RptK) (e a b c : FO)
    (se ze s0 z0 s1 z1 s2 z2 : RptPoly) (ce c0 c1 c2 : List Nat) (hz : rptZero ce=false)
    (pe : Rpu14CertProof rules (rpu14AnClaim ss Γ e se ze ce))
    (p0 : Rpu14CertProof rules (rpu14AnClaim ss Γ a s0 z0 c0))
    (p1 : Rpu14CertProof rules (rpu14AnClaim ss (.sf::Γ) b s1 z1 c1))
    (p2 : Rpu14CertProof rules (rpu14AnClaim ss (.sf::.sf::Γ) c s2 z2 c2)) :
    Rpu14CertProof rules (rpu14AnClaim ss Γ (.case e a b c)
      (.add (.add (.add (.add se (.c 1)) s0) s1) s2)
      (.add (.add (.add z0 z1) z2) (rptMulC (rptM c1 c2) ze))
      (rptVAdd (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2))
        (rptVSmul (rptM c1 c2) ce))) := by
  have pz := rpu14VectorZeroCertificate K.inspect ce
  rw [hz] at pz
  have ps1 := rpu14VectorSplitCertificate K.inspect c1
  have ps2 := rpu14VectorSplitCertificate K.inspect c2
  have ps22 := rpu14VectorSplitCertificate K.inspect (rptSplit c2).2
  have pmx2 := rpu14MaxCertificate K.order (rptSplit c2).1 (rptSplit (rptSplit c2).2).1
  have pmx1 := rpu14MaxCertificate K.order (rptSplit c1).1
    (max (rptSplit c2).1 (rptSplit (rptSplit c2).2).1)
  have pm := rpu14PolyMulCCertificate K.poly (rptM c1 c2) ze
  have pv12 := rpu14VectorMaxCertificate K.order K.vector (rptSplit c1).2 (rptSplit (rptSplit c2).2).2
  have pv0 := rpu14VectorMaxCertificate K.order K.vector c0
    (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2)
  have pvs := rpu14VectorSmulCertificate K.add0 K.add1 K.mul0 K.mul1 K.vector (rptM c1 c2) ce
  have pva := rpu14VectorAddCertificate K.add0 K.add1 K.vector
    (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2)) (rptVSmul (rptM c1 c2) ce)
  exact rpu14CertSeal (K.analysis 6 _ rfl)
    [rpu14SigsCode ss,rpu14ContextCode Γ,rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,
      rpu14PolyCode se,rpu14PolyCode ze,rpu14VectorCode ce,
      rpu14PolyCode s0,rpu14PolyCode z0,rpu14VectorCode c0,
      rpu14PolyCode s1,rpu14PolyCode z1,rpu14VectorCode c1,
      rpu14PolyCode s2,rpu14PolyCode z2,rpu14VectorCode c2,
      num (rptSplit c1).1,rpu14VectorCode (rptSplit c1).2,
      num (rptSplit c2).1,rpu14VectorCode (rptSplit c2).2,
      num (rptSplit (rptSplit c2).2).1,rpu14VectorCode (rptSplit (rptSplit c2).2).2,
      num (max (rptSplit c2).1 (rptSplit (rptSplit c2).2).1),num (rptM c1 c2),
      rpu14PolyCode (rptMulC (rptM c1 c2) ze),
      rpu14VectorCode (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2),
      rpu14VectorCode (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2)),
      rpu14VectorCode (rptVSmul (rptM c1 c2) ce),
      rpu14VectorCode (rptVAdd (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2))
        (rptVSmul (rptM c1 c2) ce))] rfl
    [rpu14CertPack pe,rpu14CertPack p0,rpu14CertPack p1,rpu14CertPack p2,rpu14CertPack pz,
      rpu14CertPack ps1,rpu14CertPack ps2,rpu14CertPack ps22,rpu14CertPack pmx2,rpu14CertPack pmx1,
      rpu14CertPack pm,rpu14CertPack pv12,rpu14CertPack pv0,rpu14CertPack pvs,rpu14CertPack pva] rfl

end Tree
end TreeCalculus
