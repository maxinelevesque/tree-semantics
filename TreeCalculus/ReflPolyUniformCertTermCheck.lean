/-
# The finite-constraint compiler preserves checked normal data

**`rpu14CertTerm_an`** and **`rpu14CertPred_an`** prove that every finite
field expression and constraint compiled by the validator has an accepted
original analysis with no safe-variable coefficients. Fixed equality and
decoder signatures are looked up in the actual earlier function table.

Not proved here. The concrete resource-rule grammar and its semantic
soundness are separate from acceptance of the finite-constraint compiler.
-/
import TreeCalculus.ReflPolyUniformCertTerm

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14Literal_an (sigs : List RptSig) (Γ : List RptK) (t : Tree) :
    ∃ st sz, rptAn sigs Γ (rpu14LiteralFO t)=some (st,sz,[]) := by
  induction t with
  | leaf => exact ⟨_,_,rfl⟩
  | stem t ih =>
    obtain ⟨st,sz,h⟩ := ih
    exact ⟨_,_,by simp only [rpu14LiteralFO,rptAn,h];rfl⟩
  | fork u v ihu ihv =>
    obtain ⟨stu,szu,hu⟩ := ihu
    obtain ⟨stv,szv,hv⟩ := ihv
    exact ⟨_,_,by simp only [rpu14LiteralFO,rptAn,hu,hv,rptVAdd];rfl⟩

theorem rpu14CertTerm_an {sigs : List RptSig} {decodeIndex : Nat} {σd : RptSig}
    (hd : sigs[decodeIndex]?=some σd) (e : Rpu14CertTerm) :
    ∀ {Γ i}, Γ[i]?=some .nrm → ∃ st sz,
      rptAn sigs Γ (e.code decodeIndex i)=some (st,sz,[]) := by
  induction e with
  | input => intro Γ i hi;exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptAn,hi];rfl⟩
  | literal t => intro Γ i hi;exact rpu14Literal_an sigs Γ t
  | stem e ih =>
    intro Γ i hi
    obtain ⟨st,sz,h⟩ := ih hi
    exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptAn,h];rfl⟩
  | fork a b iha ihb =>
    intro Γ i hi
    obtain ⟨sta,sza,ha⟩ := iha hi
    obtain ⟨stb,szb,hb⟩ := ihb hi
    exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptAn,ha,hb,rptVAdd];rfl⟩
  | proj m e ih =>
    intro Γ i hi
    obtain ⟨st,sz,h⟩ := ih hi
    cases m with
    | keep => exact ⟨st,sz,h⟩
    | fst => exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptDesc,rptAn,h,rptZero,
        List.getElem?_cons_zero,List.getElem?_cons_succ,rptTl,rptTl2,rptVMax,ite_true];rfl⟩
    | snd => exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptDesc,rptAn,h,rptZero,
        List.getElem?_cons_zero,rptTl,rptTl2,rptVMax,ite_true];rfl⟩
  | decode e ih =>
    intro Γ i hi
    obtain ⟨st,sz,h⟩ := ih hi
    exact ⟨_,_,by simp only [Rpu14CertTerm.code,rptAn,hd,h,rptZero,rptVSmul,List.map_nil,ite_true];rfl⟩

theorem rpu14CertPred_an {sigs : List RptSig} {eqIndex decodeIndex : Nat} {σe σd : RptSig}
    (he : sigs[eqIndex]?=some σe) (hd : sigs[decodeIndex]?=some σd) (p : Rpu14CertPred) :
    ∀ {Γ i}, Γ[i]?=some .nrm → ∃ st sz,
      rptAn sigs Γ (p.code eqIndex decodeIndex i)=some (st,sz,[]) := by
  induction p with
  | equal a b =>
    intro Γ i hi
    obtain ⟨sta,sza,ha⟩ := rpu14CertTerm_an hd a hi
    obtain ⟨stb,szb,hb⟩ := rpu14CertTerm_an hd b hi
    exact ⟨_,_,by simp only [Rpu14CertPred.code,rptAn,he,ha,hb,rptZero,rptVAdd,
      rptVSmul,List.map_nil,ite_true];rfl⟩
  | conj p q ihp ihq =>
    intro Γ i hi
    obtain ⟨stp,szp,hp⟩ := ihp hi
    obtain ⟨stq,szq,hq⟩ := ihq (Γ:=.nrm::Γ) (i:=i+1) (by simpa using hi)
    exact ⟨_,_,by simp only [Rpu14CertPred.code,rptAn,hp,hq,rptZero,rptTl,rptTl2,rptVMax,ite_true];rfl⟩
  | disj p q ihp ihq =>
    intro Γ i hi
    obtain ⟨stp,szp,hp⟩ := ihp hi
    obtain ⟨stq,szq,hq⟩ := ihq hi
    exact ⟨_,_,by simp only [Rpu14CertPred.code,rptAn,hp,hq,rptZero,rptTl,rptTl2,rptVMax,ite_true];rfl⟩
  | neg p ih =>
    intro Γ i hi
    obtain ⟨stp,szp,hp⟩ := ih hi
    exact ⟨_,_,by simp only [Rpu14CertPred.code,rptAn,hp,rptZero,rptTl,rptTl2,rptVMax,ite_true];rfl⟩

end Tree
end TreeCalculus
