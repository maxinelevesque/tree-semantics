/-
# Compositional certificate constructors for original analysis branches

**`rpu14AnStemCertificate`**, **`rpu14AnForkCertificate`** and
**`rpu14AnCallCertificate`** assemble exact accepted analysis nodes from
their child certificates and actual source-only helper computations.
The call constructor includes the real earlier-table lookup and zero test.

Not proved here. The case constructors and complete structural generator,
whole-table/peak/compiler/resource certificates and all-source admission
remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisKit

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AnClaim (ss : List RptSig) (Γ : List RptK) (e : FO) (st sz : RptPoly) (cs : List Nat) : Tree :=
  rpu14Claim 50 [rpu14SigsCode ss,rpu14ContextCode Γ,rpu14FoCode e] (rpu14AnCode st sz cs)

def rpu14AnStemCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules)
    (ss : List RptSig) (Γ : List RptK) (e : FO) (st sz : RptPoly) (cs : List Nat)
    (p : Rpu14CertProof rules (rpu14AnClaim ss Γ e st sz cs)) :
    Rpu14CertProof rules (rpu14AnClaim ss Γ (.stem e) (.add st (.c 1)) (.add sz (.c 1)) cs) :=
  rpu14CertSeal (K.analysis 3 _ rfl)
    [rpu14SigsCode ss,rpu14ContextCode Γ,rpu14FoCode e,rpu14PolyCode st,rpu14PolyCode sz,rpu14VectorCode cs]
    rfl [rpu14CertPack p] rfl

def rpu14AnForkCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules)
    (ss : List RptSig) (Γ : List RptK) (a b : FO) (sa za sb zb : RptPoly) (ca cb : List Nat)
    (pa : Rpu14CertProof rules (rpu14AnClaim ss Γ a sa za ca))
    (pb : Rpu14CertProof rules (rpu14AnClaim ss Γ b sb zb cb)) :
    Rpu14CertProof rules (rpu14AnClaim ss Γ (.fork a b)
      (.add (.add sa sb) (.c 1)) (.add (.add za zb) (.c 1)) (rptVAdd ca cb)) := by
  have pv := rpu14VectorAddCertificate K.add0 K.add1 K.vector ca cb
  exact rpu14CertSeal (K.analysis 4 _ rfl)
    [rpu14SigsCode ss,rpu14ContextCode Γ,rpu14FoCode a,rpu14FoCode b,
      rpu14PolyCode sa,rpu14PolyCode za,rpu14VectorCode ca,rpu14PolyCode sb,rpu14PolyCode zb,
      rpu14VectorCode cb,rpu14VectorCode (rptVAdd ca cb)] rfl
    [rpu14CertPack pa,rpu14CertPack pb,rpu14CertPack pv] rfl

def rpu14AnCallCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules)
    (ss : List RptSig) (Γ : List RptK) (f : Nat) (en es : FO) (σ : RptSig)
    (sn zn sa za : RptPoly) (cn ca : List Nat)
    (hf : ss[f]?=some σ) (hz : rptZero cn=true)
    (pn : Rpu14CertProof rules (rpu14AnClaim ss Γ en sn zn cn))
    (pa : Rpu14CertProof rules (rpu14AnClaim ss Γ es sa za ca)) :
    Rpu14CertProof rules (rpu14AnClaim ss Γ (.call f (.fork en es))
      (.add (.add (.add sn sa) (.c 2)) (.comp σ.st zn))
      (.add (.comp σ.sz zn) (rptMulC σ.c za)) (rptVSmul σ.c ca)) := by
  have hf' : (ss.map rpu14SigCode)[f]?=some (rpu14SigCode σ) := by rw [List.getElem?_map,hf];rfl
  have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f (rpu14SigCode σ) hf'
  have pz := rpu14VectorZeroCertificate K.inspect cn
  rw [hz] at pz
  have pm := rpu14PolyMulCCertificate K.poly σ.c za
  have pv := rpu14VectorSmulCertificate K.add0 K.add1 K.mul0 K.mul1 K.vector σ.c ca
  exact rpu14CertSeal (K.analysis 7 _ rfl)
    [rpu14SigsCode ss,rpu14ContextCode Γ,num f,rpu14FoCode en,rpu14FoCode es,
      rpu14PolyCode σ.st,rpu14PolyCode σ.sz,num σ.c,rpu14PolyCode sn,rpu14PolyCode zn,
      rpu14VectorCode cn,rpu14PolyCode sa,rpu14PolyCode za,rpu14VectorCode ca,
      rpu14PolyCode (rptMulC σ.c za),rpu14VectorCode (rptVSmul σ.c ca)] rfl
    [rpu14CertPack pl,rpu14CertPack pn,rpu14CertPack pa,rpu14CertPack pz,rpu14CertPack pm,rpu14CertPack pv] rfl

end Tree
end TreeCalculus
