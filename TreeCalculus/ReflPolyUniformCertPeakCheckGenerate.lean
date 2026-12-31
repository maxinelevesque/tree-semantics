/-
# Canonical certificates for complete computed source peak tables

**`rpu14PeakDefCertificate`** generates every successful original plain or
fold definition peak. **`rpu14PeakCheckCertificate`** generates the complete
source-only peak-table derivation, authenticating both original signatures
and computed peaks and their exact earlier-table extensions.

Not proved here. Literal compiler and numeric resource-root certificates,
canonical all-source descriptor admission and the fresh hierarchy remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakGenerate
import TreeCalculus.ReflPolyUniformCertPeakTableRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14PeakTableKit (rules : List Rpu14Schema) extends Rpu14PeakKit rules where
  peakDefinitionBase : Nat
  peakTableBase : Nat
  peakDefinition : ∀ i schema, rpu14PeakDefinitionRules[i]?=some schema → rules[peakDefinitionBase+i]?=some schema
  peakTable : ∀ i schema, rpu14PeakTableRules[i]?=some schema → rules[peakTableBase+i]?=some schema

def rpu14PeakDefCertificate {rules : List Rpu14Schema} (K : Rpu14PeakTableKit rules)
    (d : RptDef) (ss : List RptSig) (ps : List Rpu14PeakSig) (p : Rpu14PeakSig)
    (h : rpu14PeakDef ss ps d=some p) :
    Rpu14CertProof rules (rpu14Claim 61 [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14DefCode d] (rpu14PeakCode p)) := by
  cases d with
  | plain e =>
    cases ha : rpu14PeakAn ss ps [.sf,.nrm,.no] e with
    | none => simp [rpu14PeakDef,ha] at h
    | some q =>
      simp [rpu14PeakDef,ha] at h
      subst p
      have pc := rpu14PeakAnCertificate K.toRpu14PeakKit e ss ps [.sf,.nrm,.no] q ha
      have pm := rpu14PolyMulCCertificate K.poly q.safe (.add (.mul (.c 2) .x) (.c 5))
      have psafe := rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 2 q.safe
      exact rpu14CertSeal (K.peakDefinition 0 _ rfl)
        [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14FoCode e,rpu14PolyCode q.normal,num q.safe,
          rpu14PolyCode (rptMulC q.safe (.add (.mul (.c 2) .x) (.c 5))),num (2*q.safe)] rfl
        [rpu14CertPack pc,rpu14CertPack pm,rpu14CertPack psafe] rfl
  | fold f0 f1 f2 ms ml mr =>
    cases h0 : ss[f0]? with
    | none => simp [rpu14PeakDef,h0] at h
    | some σ0 =>
      cases h1 : ss[f1]? with
      | none => simp [rpu14PeakDef,h0,h1] at h
      | some σ1 =>
        cases h2 : ss[f2]? with
        | none => simp [rpu14PeakDef,h0,h1,h2] at h
        | some σ2 =>
          cases hp0 : ps[f0]? with
          | none => simp [rpu14PeakDef,h0,h1,h2,hp0] at h
          | some p0 =>
            cases hp1 : ps[f1]? with
            | none => simp [rpu14PeakDef,h0,h1,h2,hp0,hp1] at h
            | some p1 =>
              cases hp2 : ps[f2]? with
              | none => simp [rpu14PeakDef,h0,h1,h2,hp0,hp1,hp2] at h
              | some p2 =>
                simp [rpu14PeakDef,h0,h1,h2,hp0,hp1,hp2] at h
                subst p
                have h0' : (ss.map rpu14SigCode)[f0]?=some (rpu14SigCode σ0) := by rw [List.getElem?_map,h0];rfl
                have h1' : (ss.map rpu14SigCode)[f1]?=some (rpu14SigCode σ1) := by rw [List.getElem?_map,h1];rfl
                have h2' : (ss.map rpu14SigCode)[f2]?=some (rpu14SigCode σ2) := by rw [List.getElem?_map,h2];rfl
                have hp0' : (ps.map rpu14PeakCode)[f0]?=some (rpu14PeakCode p0) := by rw [List.getElem?_map,hp0];rfl
                have hp1' : (ps.map rpu14PeakCode)[f1]?=some (rpu14PeakCode p1) := by rw [List.getElem?_map,hp1];rfl
                have hp2' : (ps.map rpu14PeakCode)[f2]?=some (rpu14PeakCode p2) := by rw [List.getElem?_map,hp2];rfl
                have pls0 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f0 (rpu14SigCode σ0) h0'
                have pls1 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f1 (rpu14SigCode σ1) h1'
                have pls2 := rpu14LookupCertificate K.lookup0 K.lookup1 (ss.map rpu14SigCode) f2 (rpu14SigCode σ2) h2'
                have plp0 := rpu14LookupCertificate K.lookup0 K.lookup1 (ps.map rpu14PeakCode) f0 (rpu14PeakCode p0) hp0'
                have plp1 := rpu14LookupCertificate K.lookup0 K.lookup1 (ps.map rpu14PeakCode) f1 (rpu14PeakCode p1) hp1'
                have plp2 := rpu14LookupCertificate K.lookup0 K.lookup1 (ps.map rpu14PeakCode) f2 (rpu14PeakCode p2) hp2'
                have padd01 := rpu14AddCertificate K.add0 K.add1 p0.safe p1.safe
                have padd012 := rpu14AddCertificate K.add0 K.add1 (p0.safe+p1.safe) p2.safe
                have paddD := rpu14AddCertificate K.add0 K.add1 (p0.safe+p1.safe+p2.safe) 10
                exact rpu14CertSeal (K.peakDefinition 1 _ rfl)
                  [rpu14SigsCode ss,rpu14PeaksCode ps,num f0,num f1,num f2,rpu14ModeCode ms,rpu14ModeCode ml,rpu14ModeCode mr,
                    rpu14PolyCode σ0.sz,rpu14PolyCode σ1.sz,rpu14PolyCode σ2.sz,rpu14PolyCode σ0.st,rpu14PolyCode σ1.st,
                    num σ0.c,num σ1.c,rpu14PolyCode σ2.st,rpu14PolyCode p0.normal,num p0.safe,rpu14PolyCode p1.normal,num p1.safe,
                    rpu14PolyCode p2.normal,num p2.safe,num σ2.c,num (p0.safe+p1.safe),num (p0.safe+p1.safe+p2.safe),
                    num (rpu14PeakFoldD p0 p1 p2)] rfl
                  [rpu14CertPack pls0,rpu14CertPack pls1,rpu14CertPack pls2,
                    rpu14CertPack plp0,rpu14CertPack plp1,rpu14CertPack plp2,
                    rpu14CertPack padd01,rpu14CertPack padd012,rpu14CertPack paddD] rfl

def rpu14PeakCheckAuxCertificate {rules : List Rpu14Schema} (K : Rpu14PeakTableKit rules) :
    ∀ (ds : List RptDef) (ss : List RptSig) (ps out : List Rpu14PeakSig), rpu14PeakCheckAux ss ps ds=some out →
    Rpu14CertProof rules (rpu14Claim 62 [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14DefsCode ds] (rpu14PeaksCode out))
  | [],ss,ps,out,h => by
    simp only [rpu14PeakCheckAux,Option.some.injEq] at h
    subst out
    exact rpu14CertSeal (K.peakTable 0 _ rfl) [rpu14SigsCode ss,rpu14PeaksCode ps] rfl [] rfl
  | d::ds,ss,ps,out,h => by
    cases hd : rptDefSig ss d with
    | none => simp [rpu14PeakCheckAux,hd] at h
    | some σ =>
      cases hp : rpu14PeakDef ss ps d with
      | none => simp [rpu14PeakCheckAux,hd,hp] at h
      | some p =>
        simp only [rpu14PeakCheckAux,hd,hp] at h
        have pd := rpu14DefCertificate K.toRpu14PeakKit.toRpu14TableKit d ss σ hd
        have pp := rpu14PeakDefCertificate K d ss ps p hp
        have pas := rpu14AppendCertificate K.append0 K.append1 (ss.map rpu14SigCode) [rpu14SigCode σ]
        have pap := rpu14AppendCertificate K.append0 K.append1 (ps.map rpu14PeakCode) [rpu14PeakCode p]
        have pas' : Rpu14CertProof rules (rpu14Claim 27 [rpu14SigsCode ss,rpu14FrameList [rpu14SigCode σ]]
            (rpu14SigsCode (ss++[σ]))) := by
          simpa only [rpu14SigsCode,List.map_append,List.map_cons,List.map_nil] using pas
        have pap' : Rpu14CertProof rules (rpu14Claim 27 [rpu14PeaksCode ps,rpu14FrameList [rpu14PeakCode p]]
            (rpu14PeaksCode (ps++[p]))) := by
          simpa only [rpu14PeaksCode,List.map_append,List.map_cons,List.map_nil] using pap
        have pt := rpu14PeakCheckAuxCertificate K ds (ss++[σ]) (ps++[p]) out h
        exact rpu14CertSeal (K.peakTable 1 _ rfl)
          [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14DefCode d,rpu14DefsCode ds,rpu14SigCode σ,rpu14PeakCode p,
            rpu14SigsCode (ss++[σ]),rpu14PeaksCode (ps++[p]),rpu14PeaksCode out] rfl
          [rpu14CertPack pd,rpu14CertPack pp,rpu14CertPack pas',rpu14CertPack pap',rpu14CertPack pt] rfl

def rpu14PeakCheckCertificate {rules : List Rpu14Schema} (K : Rpu14PeakTableKit rules)
    (ds : List RptDef) (out : List Rpu14PeakSig) (h : rpu14PeakCheck ds=some out) :
    Rpu14CertProof rules (rpu14Claim 63 [rpu14DefsCode ds] (rpu14PeaksCode out)) := by
  have p := rpu14PeakCheckAuxCertificate K ds [] [] out h
  exact rpu14CertSeal (K.peakTable 2 _ rfl) [rpu14DefsCode ds,rpu14PeaksCode out] rfl [rpu14CertPack p] rfl

end Tree
end TreeCalculus
