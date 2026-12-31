/-
# Canonical source-only certificates for every sufficiently padded entry

**`rpu14ResourceCertificate`** constructs a complete literal root proof for
any originally checked source and independently computed peak table, selected
entry and sufficient grade/coefficient bounds. It contains every original
checker, lookup, compiler, size and arithmetic subcertificate. Its arguments
contain no normal runtime input and no source execution derivation.

Not proved here. The concrete finite union and its acceptance in the actual
fixed interpreter, and fresh padded-code strictness, remain separate exports.
-/
import TreeCalculus.ReflPolyUniformCertResourceRule
import TreeCalculus.ReflPolyUniformCertNumberGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14ResourceKit (rules : List Rpu14Schema) extends Rpu14NumberKit rules where
  rootTag : Nat
  root : rules[rootTag]?=some rpu14ResourceRootRule

def rpu14ResourceCertificate {rules : List Rpu14Schema} (K : Rpu14ResourceKit rules)
    (ds : List RptDef) (ss : List RptSig) (ps : List Rpu14PeakSig) (f : Nat)
    (σ : RptSig) (p : Rpu14PeakSig) (body : FO) (d C : Nat)
    (hc : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hσ : ss[f]?=some σ) (hpk : ps[f]?=some p) (hb : (rptProg ds)[f]?=some body)
    (hd : rpu14SourceGrade σ p≤d) (hC : rpu14SourceCoefficient (rptProg ds) σ p≤C) :
    Rpu14CertProof rules (rpu14Claim 35
      [rpu14DefsCode ds,num f,num d,num C,fxEntry (rptProg ds) f] (stem leaf)) := by
  have pds := rpu14SyntaxDefsCertificate K.syntaxSlots ds
  have pf := rpu14SyntaxNumCertificate K.syntaxSlots f
  have pd := rpu14SyntaxNumCertificate K.syntaxSlots d
  have pC := rpu14SyntaxNumCertificate K.syntaxSlots C
  have pc := rpu14CheckCertificate K.toRpu14NumberKit.toRpu14StatsKit.toRpu14ProgramKit.toRpu14PeakTableKit.toRpu14PeakKit.toRpu14TableKit ds ss hc
  have pp := rpu14PeakCheckCertificate K.toRpu14NumberKit.toRpu14StatsKit.toRpu14ProgramKit.toRpu14PeakTableKit ds ps hp
  have hs : (ss.map rpu14SigCode)[f]?=some (rpu14SigCode σ) := by rw [List.getElem?_map,hσ];rfl
  have hps : (ps.map rpu14PeakCode)[f]?=some (rpu14PeakCode p) := by rw [List.getElem?_map,hpk];rfl
  have pls := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f (rpu14SigCode σ) hs
  have plp := rpu14LookupCertificate K.lookup0 K.lookup1 (ps.map rpu14PeakCode) f (rpu14PeakCode p) hps
  have pe := rpu14EntryCertificate K.toRpu14NumberKit.toRpu14StatsKit.toRpu14ProgramKit ds f body hb
  have pprog := rpu14ProgramCertificate K.toRpu14NumberKit.toRpu14StatsKit.toRpu14ProgramKit ds
  have pself := rpu14SelfCertificate K.toRpu14NumberKit.toRpu14StatsKit.toRpu14ProgramKit (rptProg ds)
  have pomega := rpu14OmegaCertificate K.toRpu14NumberKit.toRpu14StatsKit (rptProg ds)
  have pst := rpu14PolyStatsCertificate K.toRpu14NumberKit.toRpu14StatsKit σ.st
  have psz := rpu14PolyStatsCertificate K.toRpu14NumberKit.toRpu14StatsKit σ.sz
  have ppn := rpu14PolyStatsCertificate K.toRpu14NumberKit.toRpu14StatsKit p.normal
  have pss := rpu14SizeCertificate K.toRpu14NumberKit.toRpu14StatsKit (fxCompile (rptProg ds))
  have pos := rpu14SizeCertificate K.toRpu14NumberKit.toRpu14StatsKit (rpu14CompilerOmega (rptProg ds))
  have pstat := rpu14ProgramStatsCertificate K.toRpu14NumberKit.toRpu14StatsKit (rptProg ds)
  have hg : rpu14ResourceGradeExpr.Bounded (rpu14ResourceNumbers (rptProg ds) σ p).length := by
    change rpu14ResourceGradeExpr.Bounded 12
    simp [rpu14ResourceGradeExpr,Rpu14Number.Bounded]
  have hco : rpu14ResourceCoefficientExpr.Bounded (rpu14ResourceNumbers (rptProg ds) σ p).length := by
    change rpu14ResourceCoefficientExpr.Bounded 12
    simp [rpu14ResourceCoefficientExpr,Rpu14Number.Bounded]
  have pg := rpu14NumberCertificate K.toRpu14NumberKit (rpu14ResourceNumbers (rptProg ds) σ p) rpu14ResourceGradeExpr hg
  have pco := rpu14NumberCertificate K.toRpu14NumberKit (rpu14ResourceNumbers (rptProg ds) σ p) rpu14ResourceCoefficientExpr hco
  rw [rpu14ResourceGrade_formula] at pg
  rw [rpu14ResourceCoefficient_formula] at pco
  have pgd := rpu14LeCertificate K.order (rpu14SourceGrade σ p) d hd
  have pcoC := rpu14LeCertificate K.order (rpu14SourceCoefficient (rptProg ds) σ p) C hC
  apply rpu14CertSeal K.root
    [rpu14DefsCode ds,num f,num d,num C,fxEntry (rptProg ds) f,rpu14SigsCode ss,rpu14PeaksCode ps,
     rpu14PolyCode σ.st,rpu14PolyCode σ.sz,num σ.c,rpu14PolyCode p.normal,num p.safe,
     rpu14ProgramCode (rptProg ds),fxCompile (rptProg ds),rpu14CompilerOmega (rptProg ds),
     num σ.st.deg,num σ.st.coef,num σ.sz.deg,num σ.sz.coef,num p.normal.deg,num p.normal.coef,
     num (fxCompile (rptProg ds)).size,num (rpu14CompilerOmega (rptProg ds)).size,
     num (rptProg ds).length,num (rptVmax (rptProg ds)),
     num (rpu14SourceGrade σ p),num (rpu14SourceCoefficient (rptProg ds) σ p)] rfl
    [rpu14CertPack pds,rpu14CertPack pf,rpu14CertPack pd,rpu14CertPack pC,
     rpu14CertPack pc,rpu14CertPack pp,rpu14CertPack pls,rpu14CertPack plp,
     rpu14CertPack pe,rpu14CertPack pprog,rpu14CertPack pself,rpu14CertPack pomega,
     rpu14CertPack pst,rpu14CertPack psz,rpu14CertPack ppn,rpu14CertPack pss,rpu14CertPack pos,
     rpu14CertPack pstat,rpu14CertPack pg,rpu14CertPack pco,rpu14CertPack pgd,rpu14CertPack pcoC]
  simp only [rpu14ResourceRootRule,List.map_cons,List.map_nil,rpu14CertPack,
    rpu14ClaimPattern_value,rpu14WellPattern_value,rpu14PatternFrame_value,
    rpu14PatternLiteral_value,rpu14PStatsPair_value,Rpu14Pattern.value,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

end Tree
end TreeCalculus
