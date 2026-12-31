/-
# Checked normal expressions for the fixed interpreter frontend

**`rpu14Normal_call`** and **`rpu14Normal_case`** preserve accepted analysis
with zero safe coefficients through actual calls and triage. These lemmas
assemble the runtime validator, unary clock and all-rule backend in one
checked original program; they introduce no unchecked evaluating operation.

Not proved here. The concrete assembled U_d and its input/output theorem
are separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertTermCheck

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14Normal (sigs : List RptSig) (Γ : List RptK) (e : FO) : Prop :=
  ∃ st sz, rptAn sigs Γ e=some (st,sz,[])

theorem rpu14Normal_var {sigs Γ i} (hi : Γ[i]?=some .nrm) : rpu14Normal sigs Γ (.var i) :=
  ⟨.c 1,.x,by simp only [rptAn,hi]⟩

theorem rpu14Normal_leaf (sigs : List RptSig) (Γ : List RptK) : rpu14Normal sigs Γ .leaf :=
  ⟨.c 1,.c 1,rfl⟩

theorem rpu14Normal_stem {sigs Γ e} (h : rpu14Normal sigs Γ e) : rpu14Normal sigs Γ (.stem e) := by
  obtain ⟨st,sz,he⟩ := h
  exact ⟨.add st (.c 1),.add sz (.c 1),by simp only [rptAn,he]⟩

theorem rpu14Normal_fork {sigs Γ a b} (ha : rpu14Normal sigs Γ a) (hb : rpu14Normal sigs Γ b) :
    rpu14Normal sigs Γ (.fork a b) := by
  obtain ⟨sta,sza,ha⟩ := ha
  obtain ⟨stb,szb,hb⟩ := hb
  exact ⟨.add (.add sta stb) (.c 1),.add (.add sza szb) (.c 1),by simp only [rptAn,ha,hb,rptVAdd]⟩

theorem rpu14Normal_call {sigs Γ f en es σ} (hf : sigs[f]?=some σ)
    (hn : rpu14Normal sigs Γ en) (hs : rpu14Normal sigs Γ es) :
    rpu14Normal sigs Γ (.call f (.fork en es)) := by
  obtain ⟨sn,zn,hn⟩ := hn
  obtain ⟨ss,zs,hs⟩ := hs
  exact ⟨.add (.add (.add sn ss) (.c 2)) (.comp σ.st zn),
    .add (.comp σ.sz zn) (rptMulC σ.c zs),
    by simp only [rptAn,hf,hn,hs,rptZero,ite_true,rptVSmul,List.map_nil]⟩

theorem rpu14Normal_case {sigs Γ e a b c}
    (he : rpu14Normal sigs Γ e) (ha : rpu14Normal sigs Γ a)
    (hb : rpu14Normal sigs (.nrm::Γ) b) (hc : rpu14Normal sigs (.nrm::.nrm::Γ) c) :
    rpu14Normal sigs Γ (.case e a b c) := by
  obtain ⟨se,ze,he⟩ := he
  obtain ⟨sa,za,ha⟩ := ha
  obtain ⟨sb,zb,hb⟩ := hb
  obtain ⟨sc,zc,hc⟩ := hc
  exact ⟨.add (.add (.add (.add se (.c 1)) sa) (.comp sb (rptNb ze))) (.comp sc (rptNb ze)),
    .add (.add za (.comp zb (rptNb ze))) (.comp zc (rptNb ze)),
    by simp only [rptAn,he,ha,hb,hc,rptZero,ite_true,rptTl,rptTl2,rptVMax]⟩

theorem rpu14Normal_sig {sigs : List RptSig} {e : FO}
    (he : rpu14Normal sigs [.sf,.nrm,.no] e) : ∃ σ,
    rptDefSig sigs (.plain e)=some σ ∧ σ.c=0 := by
  obtain ⟨st,sz,he⟩ := he
  exact ⟨⟨.add st (.c 2),.add sz (rptMulC 0 (.add .x (.c 1))),0⟩,
    by simp only [rptDefSig,he,rptSplit,Nat.zero_add],rfl⟩

end Tree
end TreeCalculus
