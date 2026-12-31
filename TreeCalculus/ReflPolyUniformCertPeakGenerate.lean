/-
# Canonical certificates for every successful independent expression peak

**`rpu14PeakAnCertificate`** computes an accepted source-only certificate
for every successful original peak-expression computation. It recurses over
the actual FO syntax, includes all strict language constructs, retains both
case tiers and authenticates real original annotations and foreign peaks.
Only actual Option/Bool data choose branches; proofs are erased from code.

Not proved here. Whole-table peak, compiler/resource-root certificates,
full all-source descriptors and the fresh hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakCaseSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PeakAnCertificate {rules : List Rpu14Schema} (K : Rpu14PeakKit rules) :
    ∀ (e : FO) (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (p : Rpu14PeakSig),
    rpu14PeakAn ss ps Γ e=some p → Rpu14CertProof rules (rpu14PeakClaim ss ps Γ e p)
  | .var i,ss,ps,Γ,p,h => by
    cases hi : Γ[i]? with
    | none => simp [rpu14PeakAn,hi] at h
    | some k =>
      cases k with
      | no => simp [rpu14PeakAn,hi] at h
      | nrm =>
        simp only [rpu14PeakAn,hi,Option.some.injEq] at h
        subst p
        have hi' : (Γ.map rpu14KindCode)[i]?=some (rpu14KindCode .nrm) := by rw [List.getElem?_map,hi];rfl
        have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (Γ.map rpu14KindCode) i (rpu14KindCode .nrm) hi'
        exact rpu14CertSeal (K.peakAnalysis 0 _ rfl)
          [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,num i] rfl [rpu14CertPack pl] rfl
      | sf =>
        simp only [rpu14PeakAn,hi,Option.some.injEq] at h
        subst p
        have hi' : (Γ.map rpu14KindCode)[i]?=some (rpu14KindCode .sf) := by rw [List.getElem?_map,hi];rfl
        have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (Γ.map rpu14KindCode) i (rpu14KindCode .sf) hi'
        exact rpu14CertSeal (K.peakAnalysis 1 _ rfl)
          [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ,num i] rfl [rpu14CertPack pl] rfl
  | .leaf,ss,ps,Γ,p,h => by
    simp only [rpu14PeakAn,Option.some.injEq] at h
    subst p
    exact rpu14CertSeal (K.peakAnalysis 2 _ rfl) [rpu14SigsCode ss,rpu14PeaksCode ps,rpu14ContextCode Γ] rfl [] rfl
  | .stem e,ss,ps,Γ,p,h => by
    cases he : rpu14PeakAn ss ps Γ e with
    | none => simp [rpu14PeakAn,he] at h
    | some q =>
      simp [rpu14PeakAn,he] at h
      subst p
      exact rpu14PeakStemCertificate K ss ps Γ e q (rpu14PeakAnCertificate K e ss ps Γ q he)
  | .fork a b,ss,ps,Γ,p,h => by
    cases ha : rpu14PeakAn ss ps Γ a with
    | none => simp [rpu14PeakAn,ha] at h
    | some pa =>
      cases hb : rpu14PeakAn ss ps Γ b with
      | none => simp [rpu14PeakAn,ha,hb] at h
      | some pb =>
        simp [rpu14PeakAn,ha,hb] at h
        subst p
        exact rpu14PeakForkCertificate K ss ps Γ a b pa pb
          (rpu14PeakAnCertificate K a ss ps Γ pa ha) (rpu14PeakAnCertificate K b ss ps Γ pb hb)
  | .call f (.fork en es),ss,ps,Γ,p,h => by
    cases hn : rptAn ss Γ en with
    | none => simp [rpu14PeakAn,hn] at h
    | some annN =>
      rcases annN with ⟨sn,zn,cn⟩
      cases ha : rptAn ss Γ es with
      | none => simp [rpu14PeakAn,hn,ha] at h
      | some annA =>
        rcases annA with ⟨sa,za,ca⟩
        cases hpn : rpu14PeakAn ss ps Γ en with
        | none => simp [rpu14PeakAn,hn,ha,hpn] at h
        | some pn =>
          cases hpa : rpu14PeakAn ss ps Γ es with
          | none => simp [rpu14PeakAn,hn,ha,hpn,hpa] at h
          | some pa =>
            cases hf : ps[f]? with
            | none => simp [rpu14PeakAn,hn,ha,hpn,hpa,hf] at h
            | some pf =>
              cases hz : rptZero cn with
              | false => simp [rpu14PeakAn,hn,ha,hpn,hpa,hf,hz] at h
              | true =>
                simp [rpu14PeakAn,hn,ha,hpn,hpa,hf,hz] at h
                subst p
                exact rpu14PeakCallCertificate K ss ps Γ f en es sn zn sa za cn ca pn pa pf hn ha hf hz
                  (rpu14PeakAnCertificate K en ss ps Γ pn hpn) (rpu14PeakAnCertificate K es ss ps Γ pa hpa)
  | .call _ (.var _),_,_,_,_,h => False.elim (by cases h)
  | .call _ .leaf,_,_,_,_,h => False.elim (by cases h)
  | .call _ (.stem _),_,_,_,_,h => False.elim (by cases h)
  | .call _ (.case _ _ _ _),_,_,_,_,h => False.elim (by cases h)
  | .call _ (.call _ _),_,_,_,_,h => False.elim (by cases h)
  | .case e a b c,ss,ps,Γ,p,h => by
    cases ha : rptAn ss Γ e with
    | none => simp [rpu14PeakAn,ha] at h
    | some annE =>
      rcases annE with ⟨st,ze,ce⟩
      cases he : rpu14PeakAn ss ps Γ e with
      | none => simp [rpu14PeakAn,ha,he] at h
      | some pe =>
        cases h0 : rpu14PeakAn ss ps Γ a with
        | none => simp [rpu14PeakAn,ha,he,h0] at h
        | some p0 =>
          cases hz : rptZero ce with
          | false =>
            cases h1 : rpu14PeakAn ss ps (.sf::Γ) b with
            | none => simp [rpu14PeakAn,ha,he,h0,hz,h1] at h
            | some p1 =>
              cases h2 : rpu14PeakAn ss ps (.sf::.sf::Γ) c with
              | none => simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
              | some p2 =>
                simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
                subst p
                exact rpu14PeakSafeCaseCertificate K ss ps Γ e a b c st ze ce pe p0 p1 p2 ha hz
                  (rpu14PeakAnCertificate K e ss ps Γ pe he) (rpu14PeakAnCertificate K a ss ps Γ p0 h0)
                  (rpu14PeakAnCertificate K b ss ps (.sf::Γ) p1 h1)
                  (rpu14PeakAnCertificate K c ss ps (.sf::.sf::Γ) p2 h2)
          | true =>
            cases h1 : rpu14PeakAn ss ps (.nrm::Γ) b with
            | none => simp [rpu14PeakAn,ha,he,h0,hz,h1] at h
            | some p1 =>
              cases h2 : rpu14PeakAn ss ps (.nrm::.nrm::Γ) c with
              | none => simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
              | some p2 =>
                simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
                subst p
                exact rpu14PeakNormalCaseCertificate K ss ps Γ e a b c st ze ce pe p0 p1 p2 ha hz
                  (rpu14PeakAnCertificate K e ss ps Γ pe he) (rpu14PeakAnCertificate K a ss ps Γ p0 h0)
                  (rpu14PeakAnCertificate K b ss ps (.nrm::Γ) p1 h1)
                  (rpu14PeakAnCertificate K c ss ps (.nrm::.nrm::Γ) p2 h2)

end Tree
end TreeCalculus
