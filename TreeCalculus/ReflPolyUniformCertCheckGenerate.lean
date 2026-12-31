/-
# Canonical certificates for every originally accepted source table

**`rpu14DefCertificate`** generates exact original plain/fold signature
evidence, including actual earlier lookups and fold guards.
**`rpu14CheckCertificate`** constructs an accepted source-only checker
certificate for every successful original rptCheck table, retaining each
literal earlier-table extension and the complete original signature list.

Not proved here. Peak/compiler/resource certificates and their final typed
root assembly are still required for all-source descriptor admission and
the fresh compatible hierarchy.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisGenerate
import TreeCalculus.ReflPolyUniformCertCheckRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14TableKit (rules : List Rpu14Schema) extends Rpu14AnalysisKit rules where
  definitionBase : Nat
  appendBase : Nat
  checkBase : Nat
  definition : ∀ i schema, rpu14DefinitionRules[i]?=some schema → rules[definitionBase+i]?=some schema
  append0 : rules[appendBase]?=some rpu14AppendNilRule
  append1 : rules[appendBase+1]?=some rpu14AppendConsRule
  check : ∀ i schema, rpu14CheckRules[i]?=some schema → rules[checkBase+i]?=some schema

def rpu14DefCertificate {rules : List Rpu14Schema} (K : Rpu14TableKit rules)
    (d : RptDef) (ss : List RptSig) (σ : RptSig) (h : rptDefSig ss d=some σ) :
    Rpu14CertProof rules (rpu14Claim 51 [rpu14SigsCode ss,rpu14DefCode d] (rpu14SigCode σ)) := by
  cases d with
  | plain e =>
    cases ha : rptAn ss [.sf,.nrm,.no] e with
    | none => simp only [rptDefSig,ha] at h;cases h
    | some ann =>
      rcases ann with ⟨st,sz,cs⟩
      simp only [rptDefSig,ha,Option.some.injEq] at h
      subst σ
      have pa := rpu14AnCertificate K.toRpu14AnalysisKit e ss [.sf,.nrm,.no] st sz cs ha
      have ps0 := rpu14VectorSplitCertificate K.inspect cs
      have ps1 := rpu14VectorSplitCertificate K.inspect (rptSplit cs).2
      have ps2 := rpu14VectorSplitCertificate K.inspect (rptSplit (rptSplit cs).2).2
      have psize := rpu14AddCertificate K.add0 K.add1 (rptSplit (rptSplit cs).2).1
        (rptSplit (rptSplit (rptSplit cs).2).2).1
      have pcoef := rpu14AddCertificate K.add0 K.add1 (rptSplit cs).1
        (rptSplit (rptSplit (rptSplit cs).2).2).1
      have pm := rpu14PolyMulCCertificate K.poly
        ((rptSplit (rptSplit cs).2).1+(rptSplit (rptSplit (rptSplit cs).2).2).1) (.add .x (.c 1))
      exact rpu14CertSeal (K.definition 0 _ rfl)
        [rpu14SigsCode ss,rpu14FoCode e,rpu14PolyCode st,rpu14PolyCode sz,rpu14VectorCode cs,
          num (rptSplit cs).1,rpu14VectorCode (rptSplit cs).2,
          num (rptSplit (rptSplit cs).2).1,rpu14VectorCode (rptSplit (rptSplit cs).2).2,
          num (rptSplit (rptSplit (rptSplit cs).2).2).1,rpu14VectorCode (rptSplit (rptSplit (rptSplit cs).2).2).2,
          num ((rptSplit (rptSplit cs).2).1+(rptSplit (rptSplit (rptSplit cs).2).2).1),
          num ((rptSplit cs).1+(rptSplit (rptSplit (rptSplit cs).2).2).1),
          rpu14PolyCode (rptMulC ((rptSplit (rptSplit cs).2).1+
            (rptSplit (rptSplit (rptSplit cs).2).2).1) (.add .x (.c 1)))] rfl
        [rpu14CertPack pa,rpu14CertPack ps0,rpu14CertPack ps1,rpu14CertPack ps2,
          rpu14CertPack psize,rpu14CertPack pcoef,rpu14CertPack pm] rfl
  | fold f0 f1 f2 ms ml mr =>
    cases h0 : ss[f0]? with
    | none => simp only [rptDefSig,h0] at h;cases h
    | some σ0 =>
      cases h1 : ss[f1]? with
      | none => simp only [rptDefSig,h0,h1] at h;cases h
      | some σ1 =>
        cases h2 : ss[f2]? with
        | none => simp only [rptDefSig,h0,h1,h2] at h;cases h
        | some σ2 =>
          by_cases hg : σ0.c≤1 ∧ σ1.c≤1 ∧ σ2.c≤1
          · simp only [rptDefSig,h0,h1,h2,hg,and_self,ite_true,Option.some.injEq] at h
            subst σ
            have h0' : (ss.map rpu14SigCode)[f0]?=some (rpu14SigCode σ0) := by rw [List.getElem?_map,h0];rfl
            have h1' : (ss.map rpu14SigCode)[f1]?=some (rpu14SigCode σ1) := by rw [List.getElem?_map,h1];rfl
            have h2' : (ss.map rpu14SigCode)[f2]?=some (rpu14SigCode σ2) := by rw [List.getElem?_map,h2];rfl
            have pl0 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f0 (rpu14SigCode σ0) h0'
            have pl1 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f1 (rpu14SigCode σ1) h1'
            have pl2 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f2 (rpu14SigCode σ2) h2'
            have pc0 := rpu14LeCertificate K.order σ0.c 1 hg.1
            have pc1 := rpu14LeCertificate K.order σ1.c 1 hg.2.1
            have pc2 := rpu14LeCertificate K.order σ2.c 1 hg.2.2
            exact rpu14CertSeal (K.definition 1 _ rfl)
              [rpu14SigsCode ss,num f0,num f1,num f2,rpu14ModeCode ms,rpu14ModeCode ml,rpu14ModeCode mr,
                rpu14PolyCode σ0.st,rpu14PolyCode σ0.sz,num σ0.c,
                rpu14PolyCode σ1.st,rpu14PolyCode σ1.sz,num σ1.c,
                rpu14PolyCode σ2.st,rpu14PolyCode σ2.sz,num σ2.c] rfl
              [rpu14CertPack pl0,rpu14CertPack pl1,rpu14CertPack pl2,
                rpu14CertPack pc0,rpu14CertPack pc1,rpu14CertPack pc2] rfl
          · simp only [rptDefSig,h0,h1,h2,hg,ite_false] at h
            cases h

def rpu14CheckAuxCertificate {rules : List Rpu14Schema} (K : Rpu14TableKit rules) :
    ∀ (ds : List RptDef) (ss out : List RptSig), rptCheckAux ss ds=some out →
    Rpu14CertProof rules (rpu14Claim 52 [rpu14SigsCode ss,rpu14DefsCode ds] (rpu14SigsCode out))
  | [],ss,out,h => by
    simp only [rptCheckAux,Option.some.injEq] at h
    subst out
    exact rpu14CertSeal (K.check 0 _ rfl) [rpu14SigsCode ss] rfl [] rfl
  | d::ds,ss,out,h => by
    cases hd : rptDefSig ss d with
    | none => simp only [rptCheckAux,hd] at h;cases h
    | some σ =>
      simp only [rptCheckAux,hd] at h
      have pd := rpu14DefCertificate K d ss σ hd
      have pa := rpu14AppendCertificate K.append0 K.append1 (ss.map rpu14SigCode) [rpu14SigCode σ]
      have pa' : Rpu14CertProof rules (rpu14Claim 27 [rpu14SigsCode ss,rpu14FrameList [rpu14SigCode σ]]
          (rpu14SigsCode (ss++[σ]))) := by
        simpa only [rpu14SigsCode,List.map_append,List.map_cons,List.map_nil] using pa
      have pt := rpu14CheckAuxCertificate K ds (ss++[σ]) out h
      exact rpu14CertSeal (K.check 1 _ rfl)
        [rpu14SigsCode ss,rpu14DefCode d,rpu14DefsCode ds,rpu14SigCode σ,rpu14SigsCode (ss++[σ]),rpu14SigsCode out]
        rfl [rpu14CertPack pd,rpu14CertPack pa',rpu14CertPack pt] rfl

def rpu14CheckCertificate {rules : List Rpu14Schema} (K : Rpu14TableKit rules)
    (ds : List RptDef) (out : List RptSig) (h : rptCheck ds=some out) :
    Rpu14CertProof rules (rpu14Claim 53 [rpu14DefsCode ds] (rpu14SigsCode out)) := by
  have p := rpu14CheckAuxCertificate K ds [] out h
  exact rpu14CertSeal (K.check 2 _ rfl) [rpu14DefsCode ds,rpu14SigsCode out] rfl [rpu14CertPack p] rfl

end Tree
end TreeCalculus
