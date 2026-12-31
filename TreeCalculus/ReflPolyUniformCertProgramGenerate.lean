/-
# Canonical literal source table, finite self-knot and final entry certificates

**`rpu14BodyCertificate`** covers plain and every original fold body at
its actual position. **`rpu14ProgramCertificate`** authenticates the whole
source table. **`rpu14SelfCertificate`** and **`rpu14EntryCertificate`**
emit the actual finite fxCompile wrapper and exact selected fxEntry, with
the real program lookup included as a child certificate.

Not proved here. Numeric time/output/peak/compiler-cost resource roots,
canonical all-source admission and the fresh hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileGenerate
import TreeCalculus.ReflPolyUniformCertProgramRules
import TreeCalculus.ReflPolyUniformCertPeakCheckGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14ProgramKit (rules : List Rpu14Schema) extends Rpu14PeakTableKit rules where
  compileBase : Nat
  bodyCodeBase : Nat
  programBase : Nat
  compile : rpu14CompileSlots rules compileBase
  bodyCode : ∀ i schema, rpu14BodyCodeRules[i]?=some schema → rules[bodyCodeBase+i]?=some schema
  program : ∀ i schema, rpu14ProgramRules[i]?=some schema → rules[programBase+i]?=some schema

def rpu14ModeIndex : RptMode → Nat
  | .keep => 0
  | .fst => 1
  | .snd => 2

theorem rpu14BodyFold_lookup (ms ml mr : RptMode) :
    rpu14BodyCodeRules[1+9*rpu14ModeIndex ms+3*rpu14ModeIndex ml+rpu14ModeIndex mr]?=
      some (rpu14BodyFoldRule ms ml mr) := by cases ms <;> cases ml <;> cases mr <;> rfl

def rpu14BodyCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) (d : RptDef) (f : Nat) :
    Rpu14CertProof rules (rpu14Claim 74 [rpu14DefCode d,num f] (rpu14FoCode (d.body f))) := by
  cases d with
  | plain e => exact rpu14CertSeal (K.bodyCode 0 _ rfl) [rpu14FoCode e,num f] rfl [] rfl
  | fold g0 g1 g2 ms ml mr =>
    let ρ : Nat → Tree := fun i => ([num f,num g0,num g1,num g2][i]?).getD leaf
    have hmap : ∀ i, (rpu14FourPatterns i).value ρ=num (rpu14FourIndices f g0 g1 g2 i) := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i => cases i <;> rfl
    have hvalue := rpu14PFoCode_value rpu14FourPatterns ρ (rpu14FourIndices f g0 g1 g2) hmap
      (rptFoldBody 0 1 2 3 ms ml mr)
    rw [rpu14Fold_template] at hvalue
    have p := rpu14CertSeal (K.bodyCode _ _ (rpu14BodyFold_lookup ms ml mr))
      [num f,num g0,num g1,num g2] rfl [] rfl
    simp only [rpu14BodyFoldRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value,
      rpu14PatternLiteral_value,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at p
    dsimp only [ρ] at hvalue
    rw [hvalue] at p
    exact p

def rpu14BodyClosureCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) (e : FO) :
    Rpu14CertProof rules (rpu14Claim 72 [rpu14FoCode e] (bodyT e)) := by
  have p := rpu14CompCertificate K.compile e
  exact rpu14CertSeal (K.program 0 _ rfl) [rpu14FoCode e,comp e] rfl [rpu14CertPack p] rfl

def rpu14SelectorCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) : ∀ P : List FO,
    Rpu14CertProof rules (rpu14Claim 73 [rpu14ProgramCode P] (sel P))
  | [] => rpu14CertSeal (K.program 1 _ rfl) [] rfl [] rfl
  | e::es => by
    have pb := rpu14BodyClosureCertificate K e
    have pt := rpu14SelectorCertificate K es
    exact rpu14CertSeal (K.program 2 _ rfl) [rpu14FoCode e,rpu14ProgramCode es,bodyT e,sel es]
      rfl [rpu14CertPack pb,rpu14CertPack pt] rfl

def rpu14ProgramAuxCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) :
    ∀ (ds : List RptDef) (i : Nat), Rpu14CertProof rules
      (rpu14Claim 75 [rpu14DefsCode ds,num i] (rpu14ProgramCode (rptProgAux i ds)))
  | [],i => rpu14CertSeal (K.program 3 _ rfl) [num i] rfl [] rfl
  | d::ds,i => by
    have pb := rpu14BodyCertificate K d i
    have pa := rpu14AddCertificate K.add0 K.add1 i 1
    have pt := rpu14ProgramAuxCertificate K ds (i+1)
    exact rpu14CertSeal (K.program 4 _ rfl)
      [rpu14DefCode d,rpu14DefsCode ds,num i,rpu14FoCode (d.body i),num (i+1),
        rpu14ProgramCode (rptProgAux (i+1) ds)] rfl
      [rpu14CertPack pb,rpu14CertPack pa,rpu14CertPack pt] rfl

def rpu14ProgramCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) (ds : List RptDef) :
    Rpu14CertProof rules (rpu14Claim 76 [rpu14DefsCode ds] (rpu14ProgramCode (rptProg ds))) := by
  have p := rpu14ProgramAuxCertificate K ds 0
  exact rpu14CertSeal (K.program 5 _ rfl) [rpu14DefsCode ds,rpu14ProgramCode (rptProg ds)] rfl
    [rpu14CertPack p] rfl

def rpu14SelfCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules) (P : List FO) :
    Rpu14CertProof rules (rpu14Claim 77 [rpu14ProgramCode P] (fxCompile P)) := by
  have p := rpu14SelectorCertificate K P
  exact rpu14CertSeal (K.program 6 _ rfl) [rpu14ProgramCode P,sel P] rfl [rpu14CertPack p] rfl

def rpu14EntryCertificate {rules : List Rpu14Schema} (K : Rpu14ProgramKit rules)
    (ds : List RptDef) (f : Nat) (body : FO) (hf : (rptProg ds)[f]?=some body) :
    Rpu14CertProof rules (rpu14Claim 78 [rpu14DefsCode ds,num f] (fxEntry (rptProg ds) f)) := by
  have pp := rpu14ProgramCertificate K ds
  have ps := rpu14SelfCertificate K (rptProg ds)
  have hf' : ((rptProg ds).map rpu14FoCode)[f]?=some (rpu14FoCode body) := by rw [List.getElem?_map,hf];rfl
  have pl := rpu14LookupCertificate K.lookup0 K.lookup1 ((rptProg ds).map rpu14FoCode) f (rpu14FoCode body) hf'
  have pc := rpu14CompCertificate K.compile body
  rw [fxEntry_eq hf]
  exact rpu14CertSeal (K.program 7 _ rfl)
    [rpu14DefsCode ds,num f,rpu14ProgramCode (rptProg ds),fxCompile (rptProg ds),rpu14FoCode body,comp body]
    rfl [rpu14CertPack pp,rpu14CertPack ps,rpu14CertPack pl,rpu14CertPack pc] rfl

end Tree
end TreeCalculus
