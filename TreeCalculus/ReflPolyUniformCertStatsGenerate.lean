/-
# Canonical certificates for the full source resource constants

**`rpu14SizeCertificate`**, **`rpu14PolyStatsCertificate`** and
**`rpu14ProgramStatsCertificate`** compute accepted numeric derivations for
actual tree size, the original polynomial degree/coefficient algorithms and
the complete source variable/table costs. **`rpu14OmegaCertificate`** names
the exact untied wrapper of the actual program selector.

Not proved here. The finite numeric rule soundness and final combined
resource root and general own-tier admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertStatsRules
import TreeCalculus.ReflPolyUniformCertProgramGenerate
import TreeCalculus.ReflPolyUniformCertSyntaxGenerate
import TreeCalculus.ReflPolyUniformCertPowGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14StatsKit (rules : List Rpu14Schema) extends Rpu14ProgramKit rules where
  syntaxBase : Nat
  statsBase : Nat
  syntaxSlots : rpu14SyntaxSlots rules syntaxBase
  pow0 : rules[4]?=some rpu14PowZeroRule
  pow1 : rules[5]?=some rpu14PowSuccRule
  stats : ∀ i schema, rpu14StatsRules[i]?=some schema → rules[statsBase+i]?=some schema

def rpu14SizeCertificate {rules : List Rpu14Schema} (K : Rpu14StatsKit rules) : ∀ t : Tree,
    Rpu14CertProof rules (rpu14Claim 80 [t] (num t.size))
  | leaf => rpu14CertSeal (K.stats 0 _ rfl) [] rfl [] rfl
  | stem t => rpu14CertSeal (K.stats 1 _ rfl) [t,num t.size] rfl
      [rpu14CertPack (rpu14SizeCertificate K t)] rfl
  | fork a b => rpu14CertSeal (K.stats 2 _ rfl)
      [a,b,num a.size,num b.size,num (a.size+b.size)] rfl
      [rpu14CertPack (rpu14SizeCertificate K a),rpu14CertPack (rpu14SizeCertificate K b),
       rpu14CertPack (rpu14AddCertificate K.add0 K.add1 a.size b.size)] rfl

def rpu14PolyStatsCertificate {rules : List Rpu14Schema} (K : Rpu14StatsKit rules) : ∀ p : RptPoly,
    Rpu14CertProof rules (rpu14Claim 81 [rpu14PolyCode p]
      (rpu14StatsPair (num p.deg) (num p.coef)))
  | .c n => rpu14CertSeal (K.stats 3 _ rfl) [num n] rfl
      [rpu14CertPack (rpu14SyntaxNumCertificate K.syntaxSlots n)] rfl
  | .x => rpu14CertSeal (K.stats 4 _ rfl) [] rfl [] rfl
  | .add a b => rpu14CertSeal (K.stats 5 _ rfl)
      [rpu14PolyCode a,rpu14PolyCode b,num a.deg,num a.coef,num b.deg,num b.coef,
       num (max a.deg b.deg),num (a.coef+b.coef)] rfl
      [rpu14CertPack (rpu14PolyStatsCertificate K a),rpu14CertPack (rpu14PolyStatsCertificate K b),
       rpu14CertPack (rpu14MaxCertificate K.order a.deg b.deg),
       rpu14CertPack (rpu14AddCertificate K.add0 K.add1 a.coef b.coef)] rfl
  | .mul a b => rpu14CertSeal (K.stats 6 _ rfl)
      [rpu14PolyCode a,rpu14PolyCode b,num a.deg,num a.coef,num b.deg,num b.coef,
       num (a.deg+b.deg),num (a.coef*b.coef)] rfl
      [rpu14CertPack (rpu14PolyStatsCertificate K a),rpu14CertPack (rpu14PolyStatsCertificate K b),
       rpu14CertPack (rpu14AddCertificate K.add0 K.add1 a.deg b.deg),
       rpu14CertPack (rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 a.coef b.coef)] rfl
  | .comp a b => rpu14CertSeal (K.stats 7 _ rfl)
      [rpu14PolyCode a,rpu14PolyCode b,num a.deg,num a.coef,num b.deg,num b.coef,
       num (a.deg*b.deg),num (a.coef*(b.coef+1)^a.deg),num (b.coef+1),num ((b.coef+1)^a.deg)] rfl
      [rpu14CertPack (rpu14PolyStatsCertificate K a),rpu14CertPack (rpu14PolyStatsCertificate K b),
       rpu14CertPack (rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 a.deg b.deg),
       rpu14CertPack (rpu14AddCertificate K.add0 K.add1 b.coef 1),
       rpu14CertPack (rpu14PowCertificate K.add0 K.add1 K.mul0 K.mul1 K.pow0 K.pow1 (b.coef+1) a.deg),
       rpu14CertPack (rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 a.coef ((b.coef+1)^a.deg))] rfl

def rpu14FoStatsCertificate {rules : List Rpu14Schema} (K : Rpu14StatsKit rules) : ∀ e : FO,
    Rpu14CertProof rules (rpu14Claim 82 [rpu14FoCode e] (num (rptMaxVar e)))
  | .var i => rpu14CertSeal (K.stats 8 _ rfl) [num i] rfl
      [rpu14CertPack (rpu14SyntaxNumCertificate K.syntaxSlots i)] rfl
  | .leaf => rpu14CertSeal (K.stats 9 _ rfl) [] rfl [] rfl
  | .stem e => rpu14CertSeal (K.stats 10 _ rfl) [rpu14FoCode e,num (rptMaxVar e)] rfl
      [rpu14CertPack (rpu14FoStatsCertificate K e)] rfl
  | .fork a b => rpu14CertSeal (K.stats 11 _ rfl)
      [rpu14FoCode a,rpu14FoCode b,num (rptMaxVar a),num (rptMaxVar b),num (max (rptMaxVar a) (rptMaxVar b))] rfl
      [rpu14CertPack (rpu14FoStatsCertificate K a),rpu14CertPack (rpu14FoStatsCertificate K b),
       rpu14CertPack (rpu14MaxCertificate K.order (rptMaxVar a) (rptMaxVar b))] rfl
  | .case e a b c => rpu14CertSeal (K.stats 12 _ rfl)
      [rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,
       num (rptMaxVar e),num (rptMaxVar a),num (rptMaxVar b),num (rptMaxVar c),
       num (max (rptMaxVar e) (rptMaxVar a)),num (max (rptMaxVar b) (rptMaxVar c)),
       num (max (max (rptMaxVar e) (rptMaxVar a)) (max (rptMaxVar b) (rptMaxVar c)))] rfl
      [rpu14CertPack (rpu14FoStatsCertificate K e),rpu14CertPack (rpu14FoStatsCertificate K a),
       rpu14CertPack (rpu14FoStatsCertificate K b),rpu14CertPack (rpu14FoStatsCertificate K c),
       rpu14CertPack (rpu14MaxCertificate K.order (rptMaxVar e) (rptMaxVar a)),
       rpu14CertPack (rpu14MaxCertificate K.order (rptMaxVar b) (rptMaxVar c)),
       rpu14CertPack (rpu14MaxCertificate K.order (max (rptMaxVar e) (rptMaxVar a))
         (max (rptMaxVar b) (rptMaxVar c)))] rfl
  | .call f e => rpu14CertSeal (K.stats 13 _ rfl) [num f,rpu14FoCode e,num (rptMaxVar e)] rfl
      [rpu14CertPack (rpu14SyntaxNumCertificate K.syntaxSlots f),rpu14CertPack (rpu14FoStatsCertificate K e)] rfl

def rpu14ProgramStatsCertificate {rules : List Rpu14Schema} (K : Rpu14StatsKit rules) : ∀ P : List FO,
    Rpu14CertProof rules (rpu14Claim 83 [rpu14ProgramCode P]
      (rpu14StatsPair (num P.length) (num (rptVmax P))))
  | [] => rpu14CertSeal (K.stats 14 _ rfl) [] rfl [] rfl
  | e::P => rpu14CertSeal (K.stats 15 _ rfl)
      [rpu14FoCode e,rpu14ProgramCode P,num (rptMaxVar e),num P.length,num (rptVmax P),
       num (max (rptMaxVar e) (rptVmax P))] rfl
      [rpu14CertPack (rpu14FoStatsCertificate K e),rpu14CertPack (rpu14ProgramStatsCertificate K P),
       rpu14CertPack (rpu14MaxCertificate K.order (rptMaxVar e) (rptVmax P))] rfl

def rpu14OmegaCertificate {rules : List Rpu14Schema} (K : Rpu14StatsKit rules) (P : List FO) :
    Rpu14CertProof rules (rpu14Claim 79 [rpu14ProgramCode P] (rpu14CompilerOmega P)) :=
  rpu14CertSeal (K.stats 16 _ rfl) [rpu14ProgramCode P,sel P] rfl
    [rpu14CertPack (rpu14SelectorCertificate K.toRpu14ProgramKit P)] rfl

end Tree
end TreeCalculus
