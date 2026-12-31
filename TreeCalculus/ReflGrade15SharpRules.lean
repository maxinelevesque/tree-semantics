/-
# Separate normal time, output and independent peak degree rules

Normal-only source analysis is paired with an independently computed peak
analysis. Calls retain distinct output and peak factors; normal cases pay
only the scrutinee output factor. No allocation or physical-memory claim.

Not proved here. Concrete clock, component and frontend bounds are separate.
-/
import TreeCalculus.ReflGrade15SharpReloc

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def r15GradeSharpP (ss : List RptSig) (ps : List Rpu14PeakSig)
    (Γ : List RptK) (e : FO) (P : Nat) : Prop :=
  ∃ p, rpu14PeakAn ss ps Γ e=some p ∧ p.normal.deg≤P

def r15GradeSharpN (ss : List RptSig) (ps : List Rpu14PeakSig)
    (Γ : List RptK) (e : FO) (T Z P : Nat) : Prop :=
  rpu14DegreeNormal ss Γ e T Z ∧ r15GradeSharpP ss ps Γ e P

theorem r15GradeSharp_p_weaken {ss ps Γ e P Q}
    (h : r15GradeSharpP ss ps Γ e P) (hPQ : P≤Q) : r15GradeSharpP ss ps Γ e Q := by
  obtain ⟨p,hp,hd⟩ := h;exact ⟨p,hp,Nat.le_trans hd hPQ⟩

theorem r15GradeSharp_n_weaken {ss ps Γ e T Z P T' Z' P'}
    (h : r15GradeSharpN ss ps Γ e T Z P) (ht : T≤T') (hz : Z≤Z') (hp : P≤P') :
    r15GradeSharpN ss ps Γ e T' Z' P' :=
  ⟨rpu14DegreeNormal_weaken h.1 ht hz,r15GradeSharp_p_weaken h.2 hp⟩

theorem r15GradeSharp_p_var {ss ps Γ} {i : Nat} (hi : Γ[i]?=some .nrm ∨ Γ[i]?=some .sf) :
    r15GradeSharpP ss ps Γ (.var i) 0 := by
  rcases hi with hi | hi <;> exact ⟨⟨.c 0,1⟩,by simp [rpu14PeakAn,hi],Nat.le_refl _⟩

theorem r15GradeSharp_n_var {ss ps Γ} {i : Nat} (hi : Γ[i]?=some .nrm) :
    r15GradeSharpN ss ps Γ (.var i) 0 1 0 :=
  ⟨rpu14DegreeNormal_var hi,r15GradeSharp_p_var (Or.inl hi)⟩

theorem r15GradeSharp_n_leaf (ss ps Γ) : r15GradeSharpN ss ps Γ .leaf 0 0 0 :=
  ⟨rpu14DegreeNormal_leaf ss Γ,⟨⟨.c 0,1⟩,rfl,Nat.le_refl _⟩⟩

theorem r15GradeSharp_n_stem {ss ps Γ e T Z P}
    (h : r15GradeSharpN ss ps Γ e T Z P) : r15GradeSharpN ss ps Γ (.stem e) T Z P := by
  obtain ⟨p,hp,hd⟩ := h.2
  exact ⟨rpu14DegreeNormal_stem h.1,⟨⟨.add p.normal (.c 1),p.safe⟩,
    by simp [rpu14PeakAn,hp],by simpa [RptPoly.deg] using hd⟩⟩

theorem r15GradeSharp_n_fork {ss ps Γ a b Ta Za Pa Tb Zb Pb}
    (ha : r15GradeSharpN ss ps Γ a Ta Za Pa) (hb : r15GradeSharpN ss ps Γ b Tb Zb Pb) :
    r15GradeSharpN ss ps Γ (.fork a b) (max Ta Tb) (max Za Zb) (max Pa Pb) := by
  obtain ⟨p,hp,hd⟩ := ha.2;obtain ⟨q,hq,he⟩ := hb.2
  refine ⟨rpu14DegreeNormal_fork ha.1 hb.1,⟨⟨.add (.add p.normal q.normal) (.c 1),p.safe+q.safe⟩,
    by simp [rpu14PeakAn,hp,hq],?_⟩⟩
  simp only [RptPoly.deg,Nat.max_zero];omega

theorem r15GradeSharp_n_literal (ss ps Γ) (t : Tree) :
    r15GradeSharpN ss ps Γ (rpu14LiteralFO t) 0 0 0 := by
  induction t with
  | leaf => exact r15GradeSharp_n_leaf ss ps Γ
  | stem t ih => exact r15GradeSharp_n_stem ih
  | fork a b ia ib => simpa only [rpu14LiteralFO,Nat.max_self] using r15GradeSharp_n_fork ia ib

/-- Peak call rule also supports a genuinely safe argument (clock helper). -/
theorem r15GradeSharp_p_call {ss ps Γ en es sn zn ssafe zs cs pf Pn Ps Zn Zs} {f : Nat}
    (hn : rptAn ss Γ en=some (sn,zn,[]))
    (hs : rptAn ss Γ es=some (ssafe,zs,cs)) (hf : ps[f]?=some pf)
    (hzn : zn.deg≤Zn) (hzs : zs.deg≤Zs)
    (hpn : r15GradeSharpP ss ps Γ en Pn) (hps : r15GradeSharpP ss ps Γ es Ps) :
    r15GradeSharpP ss ps Γ (.call f (.fork en es))
      (max Pn (max Ps (max (pf.normal.deg*Zn) Zs))) := by
  obtain ⟨pn,hpn,ipn⟩ := hpn;obtain ⟨pq,hpq,ipq⟩ := hps
  refine ⟨rpu14PeakCall pn pq pf zn zs cs,?_,?_⟩
  · simp [rpu14PeakAn,hn,hs,hpn,hpq,hf,rptZero,rpu14PeakCall]
  · have hm := rpu14Degree_mulC pf.safe zs
    have hc := Nat.mul_le_mul_left pf.normal.deg hzn
    simp only [rpu14PeakCall,RptPoly.deg,Nat.max_zero];omega

theorem r15GradeSharp_n_call {ss ps Γ en es σ pf Tn Zn Pn Ts Zs Ps} {f : Nat}
    (hf : ss[f]?=some σ) (hfp : ps[f]?=some pf)
    (hn : r15GradeSharpN ss ps Γ en Tn Zn Pn)
    (hs : r15GradeSharpN ss ps Γ es Ts Zs Ps) :
    r15GradeSharpN ss ps Γ (.call f (.fork en es))
      (max (max Tn Ts) (σ.st.deg*Zn)) (max (σ.sz.deg*Zn) Zs)
      (max Pn (max Ps (max (pf.normal.deg*Zn) Zs))) := by
  obtain ⟨sn,zn,han,htn,hzn⟩ := hn.1
  obtain ⟨st,zs,has,hts,hzs⟩ := hs.1
  exact ⟨rpu14DegreeNormal_call hf hn.1 hs.1,
    r15GradeSharp_p_call han has hfp hzn hzs hn.2 hs.2⟩

theorem r15GradeSharp_p_case {ss ps Γ e a b c T Z Pe Pa Pb Pc}
    (hs : rpu14DegreeNormal ss Γ e T Z)
    (he : r15GradeSharpP ss ps Γ e Pe) (ha : r15GradeSharpP ss ps Γ a Pa)
    (hb : r15GradeSharpP ss ps (.nrm::Γ) b Pb)
    (hc : r15GradeSharpP ss ps (.nrm::.nrm::Γ) c Pc) :
    r15GradeSharpP ss ps Γ (.case e a b c)
      (max (max Pe Pa) (max (Pb*max 1 Z) (max (Pc*max 1 Z) Z))) := by
  obtain ⟨st,ze,han,ht,hz⟩ := hs
  obtain ⟨p,hp,ip⟩ := he;obtain ⟨p0,h0,i0⟩ := ha
  obtain ⟨p1,h1,i1⟩ := hb;obtain ⟨p2,h2,i2⟩ := hc
  refine ⟨rpu14PeakCaseN p p0 p1 p2 ze,?_,?_⟩
  · simp [rpu14PeakAn,han,hp,h0,h1,h2,rptZero,rpu14PeakCaseN]
  · have hn : max 1 ze.deg≤max 1 Z := by omega
    have hb := Nat.mul_le_mul i1 hn
    have hc := Nat.mul_le_mul i2 hn
    have hm := rpu14Degree_mulC (p1.safe+p2.safe) (.add ze (.c 1))
    simp only [RptPoly.deg,Nat.max_zero] at hm
    simp only [rpu14PeakCaseN,RptPoly.deg,rpu14Degree_nb];omega

/-- Fixed scrutinee factor A multiplies a branch envelope B once. -/
theorem r15GradeSharp_n_case_uniform {ss ps Γ e a b c A B}
    (hA : 1≤A) (hB : 1≤B)
    (he : r15GradeSharpN ss ps Γ e A A A) (ha : r15GradeSharpN ss ps Γ a B B B)
    (hb : r15GradeSharpN ss ps (.nrm::Γ) b B B B)
    (hc : r15GradeSharpN ss ps (.nrm::.nrm::Γ) c B B B) :
    r15GradeSharpN ss ps Γ (.case e a b c) (A*B) (A*B) (A*B) := by
  have hAB : A≤A*B := by simpa using Nat.mul_le_mul_left A hB
  have hBA : B≤A*B := by simpa using Nat.mul_le_mul_right B hA
  have hsrc := rpu14DegreeNormal_case he.1 ha.1 hb.1 hc.1
  have hpk := r15GradeSharp_p_case he.1 he.2 ha.2 hb.2 hc.2
  refine ⟨rpu14DegreeNormal_weaken hsrc ?_ ?_,r15GradeSharp_p_weaken hpk ?_⟩
  all_goals (simp only [Nat.max_eq_right hA,Nat.mul_comm B A] <;> omega)

theorem r15GradeSharp_n_proj {ss ps Γ e T Z P}
    (h : r15GradeSharpN ss ps Γ e T Z P) (m : RptMode) :
    r15GradeSharpN ss ps Γ (rptDesc m e) T (max 1 Z) (max P Z) := by
  refine ⟨rpu14DegreeNormal_proj h.1 m,?_⟩
  cases m with
  | keep => exact r15GradeSharp_p_weaken h.2 (by omega)
  | fst =>
    have hh := r15GradeSharp_p_case h.1 h.2 (r15GradeSharp_n_leaf ss ps Γ).2
      (r15GradeSharp_n_var (i:=0) rfl).2 (r15GradeSharp_n_var (i:=1) rfl).2
    simpa [rptDesc] using hh
  | snd =>
    have hh := r15GradeSharp_p_case h.1 h.2 (r15GradeSharp_n_leaf ss ps Γ).2
      (r15GradeSharp_n_var (i:=0) rfl).2 (r15GradeSharp_n_var (i:=0) rfl).2
    simpa [rptDesc] using hh

/-- A plain entry retains its input, independently of its result. -/
theorem r15GradeSharp_plain {ss ps e T Z P} (h : r15GradeSharpN ss ps [.sf,.nrm,.no] e T Z P) :
    ∃ σ p, rptDefSig ss (.plain e)=some σ ∧ rpu14PeakDef ss ps (.plain e)=some p ∧
      σ.c=0 ∧ σ.st.deg≤T ∧ σ.sz.deg≤Z ∧ p.normal.deg≤max P 1 := by
  obtain ⟨σ,hs,hc,ht,hz⟩ := rpu14DegreeNormal_sig h.1
  obtain ⟨p,hp,hd⟩ := h.2
  refine ⟨σ,⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩,
    hs,by simp [rpu14PeakDef,hp],hc,ht,hz,?_⟩
  have hm := rpu14Degree_mulC p.safe (.add (.mul (.c 2) .x) (.c 5))
  simp only [RptPoly.deg] at hm
  simp only [RptPoly.deg];omega

/-- Peak-only plain rule also covers clock helpers that use safe variables. -/
theorem r15GradeSharp_p_plain {ss ps e P} (h : r15GradeSharpP ss ps [.sf,.nrm,.no] e P) :
    ∃ p, rpu14PeakDef ss ps (.plain e)=some p ∧ p.normal.deg≤max P 1 := by
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩,
    by simp [rpu14PeakDef,hp],?_⟩
  have hm := rpu14Degree_mulC p.safe (.add (.mul (.c 2) .x) (.c 5))
  simp only [RptPoly.deg] at hm
  simp only [RptPoly.deg];omega

end Tree
end TreeCalculus
