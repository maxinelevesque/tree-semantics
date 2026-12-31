/-
# Canonical syntax certificates for every original source table

**`rpu14SyntaxFOCertificate`**, **`rpu14SyntaxDefCertificate`** and
**`rpu14SyntaxDefsCertificate`** construct actual accepted certificate trees
for all original expressions, plain/fold definitions and tables. These
source-only generators cover every original constructor and keep all call
indices literal. They work in any larger theory retaining the fifteen rules.

Not proved here. Syntax alone does not authenticate analysis, compilation or
resource bounds; those additional source-only certificates and the resulting
all-source descriptor admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertSeal
import TreeCalculus.ReflPolyUniformCertSyntax

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14SyntaxSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14SyntaxRules[i]?=some schema → rules[base+i]?=some schema

def rpu14SyntaxNumCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14SyntaxSlots rules base) : ∀ n,
      Rpu14CertProof rules (rpu14Claim 40 [num n] (stem leaf))
  | 0 => by
    have p := rpu14CertSeal (h 0 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxNumZero,rpu14WellPattern_value,Rpu14Pattern.value,num] using p
  | n+1 => by
    have q := rpu14SyntaxNumCertificate h n
    have p := rpu14CertSeal (h 1 _ rfl) [num n] rfl [rpu14CertPack q] rfl
    simpa only [rpu14SyntaxNumSucc,rpu14WellPattern_value,Rpu14Pattern.value,num,
      List.getElem?_cons_zero,Option.getD_some] using p

def rpu14SyntaxModeCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14SyntaxSlots rules base) (m : RptMode) :
    Rpu14CertProof rules (rpu14Claim 41 [rpu14ModeCode m] (stem leaf)) := by
  cases m with
  | keep =>
    have p := rpu14CertSeal (h 2 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxMode,rpu14WellPattern_value,rpu14PatternNum_value,rpu14ModeCode,num] using p
  | fst =>
    have p := rpu14CertSeal (h 3 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxMode,rpu14WellPattern_value,rpu14PatternNum_value,rpu14ModeCode,num] using p
  | snd =>
    have p := rpu14CertSeal (h 4 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxMode,rpu14WellPattern_value,rpu14PatternNum_value,rpu14ModeCode,num] using p

def rpu14SyntaxFOCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14SyntaxSlots rules base) : ∀ e : FO,
    Rpu14CertProof rules (rpu14Claim 42 [rpu14FoCode e] (stem leaf))
  | .var i => by
    have q := rpu14SyntaxNumCertificate h i
    have p := rpu14CertSeal (h 5 _ rfl) [num i] rfl [rpu14CertPack q] rfl
    simpa only [rpu14SyntaxFoVar,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,
      List.getElem?_cons_zero,Option.getD_some,num] using p
  | .leaf => by
    have p := rpu14CertSeal (h 6 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxFoLeaf,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,num] using p
  | .stem e => by
    have q := rpu14SyntaxFOCertificate h e
    have p := rpu14CertSeal (h 7 _ rfl) [rpu14FoCode e] rfl [rpu14CertPack q] rfl
    simpa only [rpu14SyntaxFoStem,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,
      rpu14PatternNum_value,List.getElem?_cons_zero,Option.getD_some] using p
  | .fork a b => by
    have qa := rpu14SyntaxFOCertificate h a
    have qb := rpu14SyntaxFOCertificate h b
    have p := rpu14CertSeal (h 8 _ rfl) [rpu14FoCode a,rpu14FoCode b] rfl
      [rpu14CertPack qa,rpu14CertPack qb] rfl
    simpa only [rpu14SyntaxFoFork,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,
      rpu14PatternNum_value,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p
  | .case e a b c => by
    have qe := rpu14SyntaxFOCertificate h e
    have qa := rpu14SyntaxFOCertificate h a
    have qb := rpu14SyntaxFOCertificate h b
    have qc := rpu14SyntaxFOCertificate h c
    have p := rpu14CertSeal (h 9 _ rfl) [rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c] rfl
      [rpu14CertPack qe,rpu14CertPack qa,rpu14CertPack qb,rpu14CertPack qc] rfl
    simpa only [rpu14SyntaxFoCase,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,
      rpu14PatternNum_value,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p
  | .call f e => by
    have qf := rpu14SyntaxNumCertificate h f
    have qe := rpu14SyntaxFOCertificate h e
    have p := rpu14CertSeal (h 10 _ rfl) [num f,rpu14FoCode e] rfl
      [rpu14CertPack qf,rpu14CertPack qe] rfl
    simpa only [rpu14SyntaxFoCall,rpu14WellPattern_value,rpu14FoCode,Rpu14Pattern.value,
      rpu14PatternNum_value,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p

def rpu14SyntaxDefCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14SyntaxSlots rules base) (defn : RptDef) :
    Rpu14CertProof rules (rpu14Claim 43 [rpu14DefCode defn] (stem leaf)) := by
  cases defn with
  | plain e =>
    have q := rpu14SyntaxFOCertificate h e
    have p := rpu14CertSeal (h 11 _ rfl) [rpu14FoCode e] rfl [rpu14CertPack q] rfl
    simpa only [rpu14SyntaxDefPlain,rpu14WellPattern_value,rpu14DefCode,Rpu14Pattern.value,
      List.getElem?_cons_zero,Option.getD_some] using p
  | fold a b c ms ml mr =>
    have qa := rpu14SyntaxNumCertificate h a
    have qb := rpu14SyntaxNumCertificate h b
    have qc := rpu14SyntaxNumCertificate h c
    have qs := rpu14SyntaxModeCertificate h ms
    have ql := rpu14SyntaxModeCertificate h ml
    have qr := rpu14SyntaxModeCertificate h mr
    have p := rpu14CertSeal (h 12 _ rfl)
      [num a,num b,num c,rpu14ModeCode ms,rpu14ModeCode ml,rpu14ModeCode mr] rfl
      [rpu14CertPack qa,rpu14CertPack qb,rpu14CertPack qc,rpu14CertPack qs,rpu14CertPack ql,rpu14CertPack qr] rfl
    simpa only [rpu14SyntaxDefFold,rpu14WellPattern_value,rpu14DefCode,Rpu14Pattern.value,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p

def rpu14SyntaxDefsCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14SyntaxSlots rules base) : ∀ defs : List RptDef,
    Rpu14CertProof rules (rpu14Claim 44 [rpu14DefsCode defs] (stem leaf))
  | [] => by
    have p := rpu14CertSeal (h 13 _ rfl) [] rfl [] rfl
    simpa only [rpu14SyntaxDefsNil,rpu14WellPattern_value,rpu14DefsCode,Rpu14Pattern.value] using p
  | d::ds => by
    have qd := rpu14SyntaxDefCertificate h d
    have qs := rpu14SyntaxDefsCertificate h ds
    have p := rpu14CertSeal (h 14 _ rfl) [rpu14DefCode d,rpu14DefsCode ds] rfl
      [rpu14CertPack qd,rpu14CertPack qs] rfl
    simpa only [rpu14SyntaxDefsCons,rpu14WellPattern_value,rpu14DefsCode,Rpu14Pattern.value,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p

end Tree
end TreeCalculus
