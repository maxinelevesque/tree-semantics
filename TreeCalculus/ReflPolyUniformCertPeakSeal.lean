/-
# Canonical constructor and foreign-call peak certificate assembly

**`rpu14PeakStemCertificate`**, **`rpu14PeakForkCertificate`** and
**`rpu14PeakCallCertificate`** build the exact accepted intermediate-bound
nodes with real original analyses, foreign peak lookup, coefficient sums and
all scalar child computations. **`Rpu14PeakKit`** stores only literal rule
positions and their lookup equalities.

Not proved here. Complete peak generation and whole-table/compiler/resource
root assembly for all-source admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertCheckGenerate
import TreeCalculus.ReflPolyUniformCertPeakRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14PeakKit (rules : List Rpu14Schema) extends Rpu14TableKit rules where
  peakAnalysisBase : Nat
  peakAnalysis : ∀ i schema, rpu14PeakAnalysisRules[i]?=some schema → rules[peakAnalysisBase+i]?=some schema

def rpu14PeakClaim (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (e : FO) (p : Rpu14PeakSig) : Tree :=
  rpu14Claim 60 [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,rpu14FoCode e] (rpu14PeakCode p)

def rpu14PeakStemCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules)
    (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (e : FO) (p : Rpu14PeakSig)
    (pc : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ e p)) :
    Rpu14CertProof rules (rpu14PeakClaim ss ps Γ (.stem e) ⟨.add p.normal (.c 1),p.safe⟩) :=
  rpu14CertSeal (K.peakAnalysis 3 _ rfl)
    [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,rpu14FoCode e,rpu14PolyCode p.normal,num p.safe]
    rfl [rpu14CertPack pc] rfl

def rpu14PeakForkCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules)
    (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (a b : FO) (p q : Rpu14PeakSig)
    (pa : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ a p))
    (pb : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ b q)) :
    Rpu14CertProof rules (rpu14PeakClaim ss ps Γ (.fork a b)
      ⟨.add (.add p.normal q.normal) (.c 1),p.safe+q.safe⟩) := by
  have psum := rpu14AddCertificate K.add0 K.add1 p.safe q.safe
  exact rpu14CertSeal (K.peakAnalysis 4 _ rfl)
    [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,rpu14FoCode a,rpu14FoCode b,
      rpu14PolyCode p.normal,num p.safe,rpu14PolyCode q.normal,num q.safe,num (p.safe+q.safe)] rfl
    [rpu14CertPack pa,rpu14CertPack pb,rpu14CertPack psum] rfl

def rpu14PeakCallCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules)
    (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (f : Nat) (en es : FO)
    (sn zn sa za : RptPoly) (cn ca : List Nat) (pn pa pf : Rpu14PeakSig)
    (hn : rptAn ss Γ en=some (sn,zn,cn)) (ha : rptAn ss Γ es=some (sa,za,ca))
    (hf : ps[f]?=some pf) (hz : rptZero cn=true)
    (pcn : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ en pn))
    (pca : Rpu14CertProof rules (rpu14PeakClaim ss ps Γ es pa)) :
    Rpu14CertProof rules (rpu14PeakClaim ss ps Γ (.call f (.fork en es))
      ⟨.add (.add (.add (.add pn.normal pa.normal) (.comp pf.normal zn)) (rptMulC pf.safe za)) (.c 1),
        pn.safe+pa.safe+pf.safe*rpu14PeakSum ca⟩) := by
  have pan := rpu14AnCertificate K.toRpu14TableKit.toRpu14AnalysisKit en ss Γ sn zn cn hn
  have paa := rpu14AnCertificate K.toRpu14TableKit.toRpu14AnalysisKit es ss Γ sa za ca ha
  have hf' : (ps.map rpu14PeakCode)[f]?=some (rpu14PeakCode pf) := by rw [List.getElem?_map,hf];rfl
  have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (ps.map rpu14PeakCode) f (rpu14PeakCode pf) hf'
  have pz := rpu14VectorZeroCertificate K.inspect cn
  rw [hz] at pz
  have pm := rpu14PolyMulCCertificate K.poly pf.safe za
  have pcs := rpu14VectorSumCertificate K.add0 K.add1 K.inspect ca
  have pms := rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 pf.safe (rpu14PeakSum ca)
  have psn := rpu14AddCertificate K.add0 K.add1 pn.safe pa.safe
  have pso := rpu14AddCertificate K.add0 K.add1 (pn.safe+pa.safe) (pf.safe*rpu14PeakSum ca)
  exact rpu14CertSeal (K.peakAnalysis 7 _ rfl)
    [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,num f,rpu14FoCode en,rpu14FoCode es,
      rpu14PolyCode sn,rpu14PolyCode zn,rpu14VectorCode cn,rpu14PolyCode sa,rpu14PolyCode za,rpu14VectorCode ca,
      rpu14PolyCode pn.normal,num pn.safe,rpu14PolyCode pa.normal,num pa.safe,rpu14PolyCode pf.normal,num pf.safe,
      rpu14PolyCode (rptMulC pf.safe za),num (rpu14PeakSum ca),num (pf.safe*rpu14PeakSum ca),
      num (pn.safe+pa.safe),num (pn.safe+pa.safe+pf.safe*rpu14PeakSum ca)] rfl
    [rpu14CertPack pan,rpu14CertPack paa,rpu14CertPack pcn,rpu14CertPack pca,rpu14CertPack pl,
      rpu14CertPack pz,rpu14CertPack pm,rpu14CertPack pcs,rpu14CertPack pms,rpu14CertPack psn,rpu14CertPack pso] rfl

end Tree
end TreeCalculus
