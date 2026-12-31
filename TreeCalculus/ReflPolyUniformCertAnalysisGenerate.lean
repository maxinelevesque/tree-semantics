/-
# Canonical source-only certificates for every successful original analysis

**`rpu14AnCertificate`** computes an accepted certificate from every
successful original rptAn result, by recursion on the actual FO expression.
Every original constructor, both case tiers, foreign lookup and all side
operations are included. Option/Bool computations select the emitted branch;
host equalities occur only in erased proof fields, never in runtime code.

Not proved here. Whole-table and peak/compiler/resource-root certificates,
canonical all-source descriptors and the fresh hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisCaseSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AnCertificate {rules : List Rpu14Schema} (K : Rpu14AnalysisKit rules) :
    ∀ (e : FO) (ss : List RptSig) (Γ : List RptK) (st sz : RptPoly) (cs : List Nat),
    rptAn ss Γ e=some (st,sz,cs) → Rpu14CertProof rules (rpu14AnClaim ss Γ e st sz cs)
  | .var i,ss,Γ,st,sz,cs,h => by
    cases hi : Γ[i]? with
    | none => simp only [rptAn,hi] at h;cases h
    | some k =>
      cases k with
      | no => simp only [rptAn,hi] at h;cases h
      | nrm =>
        simp only [rptAn,hi,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        have hi' : (Γ.map rpu14KindCode)[i]?=some (rpu14KindCode .nrm) := by
          rw [List.getElem?_map,hi];rfl
        have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (Γ.map rpu14KindCode) i (rpu14KindCode .nrm) hi'
        exact rpu14CertSeal (K.analysis 0 _ rfl)
          [rpu14SigsCode ss,rpu14ContextCode Γ,num i] rfl [rpu14CertPack pl] rfl
      | sf =>
        simp only [rptAn,hi,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        have hi' : (Γ.map rpu14KindCode)[i]?=some (rpu14KindCode .sf) := by
          rw [List.getElem?_map,hi];rfl
        have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (Γ.map rpu14KindCode) i (rpu14KindCode .sf) hi'
        have pu := rpu14VectorUnitCertificate K.inspect i
        exact rpu14CertSeal (K.analysis 1 _ rfl)
          [rpu14SigsCode ss,rpu14ContextCode Γ,num i,rpu14VectorCode (rptUnit i)] rfl
          [rpu14CertPack pl,rpu14CertPack pu] rfl
  | .leaf,ss,Γ,st,sz,cs,h => by
    simp only [rptAn,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact rpu14CertSeal (K.analysis 2 _ rfl) [rpu14SigsCode ss,rpu14ContextCode Γ] rfl [] rfl
  | .stem e,ss,Γ,st,sz,cs,h => by
    cases he : rptAn ss Γ e with
    | none => simp only [rptAn,he] at h;cases h
    | some ann =>
      rcases ann with ⟨se,ze,ce⟩
      simp only [rptAn,he,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      exact rpu14AnStemCertificate K ss Γ e se ze ce (rpu14AnCertificate K e ss Γ se ze ce he)
  | .fork a b,ss,Γ,st,sz,cs,h => by
    cases ha : rptAn ss Γ a with
    | none => simp only [rptAn,ha] at h;cases h
    | some annA =>
      rcases annA with ⟨sa,za,ca⟩
      cases hb : rptAn ss Γ b with
      | none => simp only [rptAn,ha,hb] at h;cases h
      | some annB =>
        rcases annB with ⟨sb,zb,cb⟩
        simp only [rptAn,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        exact rpu14AnForkCertificate K ss Γ a b sa za sb zb ca cb
          (rpu14AnCertificate K a ss Γ sa za ca ha) (rpu14AnCertificate K b ss Γ sb zb cb hb)
  | .call f (.fork en es),ss,Γ,st,sz,cs,h => by
    cases hf : ss[f]? with
    | none => simp only [rptAn,hf] at h;cases h
    | some σ =>
      cases hn : rptAn ss Γ en with
      | none => simp only [rptAn,hf,hn] at h;cases h
      | some annN =>
        rcases annN with ⟨sn,zn,cn⟩
        cases ha : rptAn ss Γ es with
        | none => simp only [rptAn,hf,hn,ha] at h;cases h
        | some annA =>
          rcases annA with ⟨sa,za,ca⟩
          cases hz : rptZero cn with
          | false => simp only [rptAn,hf,hn,ha,hz] at h;cases h
          | true =>
            simp only [rptAn,hf,hn,ha,hz,ite_true,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl,rfl⟩
            exact rpu14AnCallCertificate K ss Γ f en es σ sn zn sa za cn ca hf hz
              (rpu14AnCertificate K en ss Γ sn zn cn hn) (rpu14AnCertificate K es ss Γ sa za ca ha)
  | .call _ (.var _),_,_,_,_,_,h => False.elim (by cases h)
  | .call _ .leaf,_,_,_,_,_,h => False.elim (by cases h)
  | .call _ (.stem _),_,_,_,_,_,h => False.elim (by cases h)
  | .call _ (.case _ _ _ _),_,_,_,_,_,h => False.elim (by cases h)
  | .call _ (.call _ _),_,_,_,_,_,h => False.elim (by cases h)
  | .case e a b c,ss,Γ,st,sz,cs,h => by
    cases he : rptAn ss Γ e with
    | none => simp only [rptAn,he] at h;cases h
    | some annE =>
      rcases annE with ⟨se,ze,ce⟩
      cases hz : rptZero ce with
      | false =>
        cases h0 : rptAn ss Γ a with
        | none => simp only [rptAn,he,hz,h0] at h;cases h
        | some ann0 =>
          rcases ann0 with ⟨s0,z0,c0⟩
          cases h1 : rptAn ss (.sf::Γ) b with
          | none => simp only [rptAn,he,hz,h0,h1] at h;cases h
          | some ann1 =>
            rcases ann1 with ⟨s1,z1,c1⟩
            cases h2 : rptAn ss (.sf::.sf::Γ) c with
            | none => simp only [rptAn,he,hz,h0,h1,h2] at h;cases h
            | some ann2 =>
              rcases ann2 with ⟨s2,z2,c2⟩
              simp only [rptAn,he,hz,h0,h1,h2] at h
              rcases h with ⟨rfl,rfl,rfl⟩
              exact rpu14AnSafeCaseCertificate K ss Γ e a b c se ze s0 z0 s1 z1 s2 z2 ce c0 c1 c2 hz
                (rpu14AnCertificate K e ss Γ se ze ce he) (rpu14AnCertificate K a ss Γ s0 z0 c0 h0)
                (rpu14AnCertificate K b ss (.sf::Γ) s1 z1 c1 h1)
                (rpu14AnCertificate K c ss (.sf::.sf::Γ) s2 z2 c2 h2)
      | true =>
        cases h0 : rptAn ss Γ a with
        | none => simp only [rptAn,he,hz,ite_true,h0] at h;cases h
        | some ann0 =>
          rcases ann0 with ⟨s0,z0,c0⟩
          cases h1 : rptAn ss (.nrm::Γ) b with
          | none => simp only [rptAn,he,hz,ite_true,h0,h1] at h;cases h
          | some ann1 =>
            rcases ann1 with ⟨s1,z1,c1⟩
            cases h2 : rptAn ss (.nrm::.nrm::Γ) c with
            | none => simp only [rptAn,he,hz,ite_true,h0,h1,h2] at h;cases h
            | some ann2 =>
              rcases ann2 with ⟨s2,z2,c2⟩
              cases ht1 : rptTl c1 with
              | none => simp only [rptAn,he,hz,ite_true,h0,h1,h2,ht1] at h;cases h
              | some c1' =>
                cases ht2a : rptTl c2 with
                | none => simp only [rptAn,he,hz,ite_true,h0,h1,h2,ht1,rptTl2,ht2a] at h;cases h
                | some c2a =>
                  cases ht2b : rptTl c2a with
                  | none => simp only [rptAn,he,hz,ite_true,h0,h1,h2,ht1,rptTl2,ht2a,ht2b] at h;cases h
                  | some c2' =>
                    simp only [rptAn,he,hz,ite_true,h0,h1,h2,ht1,rptTl2,ht2a,ht2b,
                      Option.some.injEq,Prod.mk.injEq] at h
                    rcases h with ⟨rfl,rfl,rfl⟩
                    exact rpu14AnNormalCaseCertificate K ss Γ e a b c se ze s0 z0 s1 z1 s2 z2
                      ce c0 c1 c2 c1' c2a c2' hz ht1 ht2a ht2b
                      (rpu14AnCertificate K e ss Γ se ze ce he) (rpu14AnCertificate K a ss Γ s0 z0 c0 h0)
                      (rpu14AnCertificate K b ss (.nrm::Γ) s1 z1 c1 h1)
                      (rpu14AnCertificate K c ss (.nrm::.nrm::Γ) s2 z2 c2 h2)

end Tree
end TreeCalculus
