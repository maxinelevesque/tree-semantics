/-
# Affine independent peak recurrence for the actual polynomial clock

Each literal G/fold/wrapper stage retains the previous peak, adds one to
source output degree, and pays the degree-one retained-input reserve.
No worst-prefix degree is substituted for a fixed foreign lookup.

Not proved here. Fixed seed bounds and the actual diagonal are assembled later.
-/
import TreeCalculus.ReflGrade15SharpRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem r15GradeSharp_clock_g {ss ps p} {f : Nat} (hp : ps[f]?=some p) :
    ∃ q, rpu14PeakDef ss ps (.plain (rpc14MachineClockGFO f))=some q ∧
      q.normal.deg≤max p.normal.deg 1 := by
  have hcall : r15GradeSharpP ss ps [.nrm,.nrm,.sf,.nrm,.no]
      (.call f (.fork (.var 0) (.var 2))) p.normal.deg := by
    have hh := r15GradeSharp_p_call
      (ss:=ss) (ps:=ps) (Γ:=[.nrm,.nrm,.sf,.nrm,.no]) (f:=f)
      (en:=.var 0) (es:=.var 2) (sn:=.c 1) (zn:=.x)
      (ssafe:=.c 1) (zs:=.c 0) (cs:=rptUnit 2) (Zn:=1) (Zs:=0)
      rfl rfl hp (Nat.le_refl _) (Nat.le_refl _)
      (r15GradeSharp_p_var (Or.inl rfl)) (r15GradeSharp_p_var (Or.inr rfl))
    simpa using hh
  have hh := r15GradeSharp_p_case
    (rpu14DegreeNormal_var (Γ:=[.sf,.nrm,.no]) (i:=1) rfl)
    (r15GradeSharp_p_var (Or.inl rfl))
    (r15GradeSharp_n_leaf ss ps [.sf,.nrm,.no]).2
    (r15GradeSharp_n_leaf ss ps [.nrm,.sf,.nrm,.no]).2 hcall
  have hbody : r15GradeSharpP ss ps [.sf,.nrm,.no] (rpc14MachineClockGFO f)
      (max p.normal.deg 1) := by simpa [rpc14MachineClockGFO] using hh
  obtain ⟨q,hq,hdeg⟩ := r15GradeSharp_p_plain hbody
  exact ⟨q,hq,by omega⟩

theorem r15GradeSharp_clock_fold {ss ps σ p} {f : Nat}
    (hs : ss[f]?=some σ) (hp : ps[f]?=some p) :
    ∃ q, rpu14PeakDef ss ps (.fold f f f .keep .keep .keep)=some q ∧
      q.normal.deg≤max p.normal.deg (max (σ.sz.deg+1) 1) := by
  refine ⟨rpu14PeakFoldSig σ σ σ p p p,?_,?_⟩
  · simp [rpu14PeakDef,hs,hp,rpu14PeakFoldSig]
  · simp only [rpu14PeakFoldSig,rpu14PeakFoldA,rptFoldZ,RptPoly.deg,Nat.max_self,
      Nat.max_zero,Nat.zero_add]
    omega

theorem r15GradeSharp_clock_wrap {ss ps p} {f : Nat} (hp : ps[f]?=some p) :
    ∃ q, rpu14PeakDef ss ps (.plain (rpc14MachineClockWrapFO f))=some q ∧
      q.normal.deg≤max p.normal.deg 1 := by
  have hn := r15GradeSharp_n_fork
    (r15GradeSharp_n_var (ss:=ss) (ps:=ps) (Γ:=[.sf,.nrm,.no]) (i:=1) rfl)
    (r15GradeSharp_n_var (ss:=ss) (ps:=ps) (Γ:=[.sf,.nrm,.no]) (i:=1) rfl)
  obtain ⟨st,zn,han,ht,hz⟩ := hn.1
  have hh := r15GradeSharp_p_call han
    (show rptAn ss [.sf,.nrm,.no] (.var 0)=some (.c 1,.c 0,rptUnit 0) from rfl)
    hp hz (show (RptPoly.c 0).deg≤0 from Nat.le_refl _) hn.2
    (r15GradeSharp_p_var (Or.inr rfl))
  have hbody : r15GradeSharpP ss ps [.sf,.nrm,.no] (rpc14MachineClockWrapFO f) p.normal.deg := by
    simpa [rpc14MachineClockWrapFO] using hh
  exact r15GradeSharp_p_plain hbody

/-- Exact successful source/peak table extensions and both final lookups. -/
theorem r15GradeSharp_clock_more (ds : List RptDef) (ss : List RptSig)
    (ps : List Rpu14PeakSig) (σ : RptSig) (p : Rpu14PeakSig)
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hf : ss[ds.length-1]?=some σ) (hpf : ps[ds.length-1]?=some p) (hσ : σ.c=1) :
    ∃ out pout τ q, rptCheck (rpc14MachineClockMore ds)=some out ∧
      rpu14PeakCheck (rpc14MachineClockMore ds)=some pout ∧
      out[(rpc14MachineClockMore ds).length-1]?=some τ ∧
      pout[(rpc14MachineClockMore ds).length-1]?=some q ∧ τ.c=1 ∧
      τ.st.deg=σ.st.deg+1 ∧ τ.sz.deg=σ.sz.deg+1 ∧
      q.normal.deg≤max p.normal.deg (max (σ.sz.deg+1) 1) := by
  have hlen : ss.length=ds.length := (rptCheck_spec hs).1
  have hplen : ps.length=ds.length := (rpu14PeakCheck_spec hs hp).1
  obtain ⟨σg,hg,hgc,hgt,hgz⟩ := rpu14DegreeClockG ss (ds.length-1) σ hf hσ
  obtain ⟨pg,hpg,hpgd⟩ := r15GradeSharp_clock_g hpf
  let G := RptDef.plain (rpc14MachineClockGFO (ds.length-1))
  have hG := r15GradeSharp_append hs hp hg hpg
  have hgi : (ss++[σg])[ds.length]?=some σg := by
    rw [←hlen];simpa using rpu14Reloc_get ss [σg] 0
  have hpgi : (ps++[pg])[ds.length]?=some pg := by
    rw [←hplen];simpa using rpu14Reloc_get ps [pg] 0
  obtain ⟨σf,hfold,hfc,hft,hfz⟩ := rpu14DegreeClockFold (ss++[σg]) ds.length σg hgi hgc
  obtain ⟨pf,hpfold,hpfd⟩ := r15GradeSharp_clock_fold hgi hpgi
  let F := RptDef.fold ds.length ds.length ds.length .keep .keep .keep
  have hF := r15GradeSharp_append hG.1 hG.2 hfold hpfold
  have hfi : ((ss++[σg])++[σf])[ds.length+1]?=some σf := by
    have he : (ss++[σg]).length=ds.length+1 := by simp [hlen]
    rw [←he];simpa using rpu14Reloc_get (ss++[σg]) [σf] 0
  have hpfi : ((ps++[pg])++[pf])[ds.length+1]?=some pf := by
    have he : (ps++[pg]).length=ds.length+1 := by simp [hplen]
    rw [←he];simpa using rpu14Reloc_get (ps++[pg]) [pf] 0
  obtain ⟨σw,hw,hwc,hwt,hwz⟩ := rpu14DegreeClockWrap ((ss++[σg])++[σf]) (ds.length+1) σf hfi hfc
  obtain ⟨pw,hpw,hpwd⟩ := r15GradeSharp_clock_wrap hpfi
  have hW := r15GradeSharp_append hF.1 hF.2 hw hpw
  refine ⟨((ss++[σg])++[σf])++[σw],((ps++[pg])++[pf])++[pw],σw,pw,
    hW.1,hW.2,?_,?_,hwc,?_,?_,?_⟩
  · have he : ((ss++[σg])++[σf]).length=(rpc14MachineClockMore ds).length-1 := by
      simp [rpc14MachineClockMore,hlen] <;> omega
    rw [←he];simpa using rpu14Reloc_get ((ss++[σg])++[σf]) [σw] 0
  · have he : ((ps++[pg])++[pf]).length=(rpc14MachineClockMore ds).length-1 := by
      simp [rpc14MachineClockMore,hplen] <;> omega
    rw [←he];simpa using rpu14Reloc_get ((ps++[pg])++[pf]) [pw] 0
  · omega
  · omega
  · omega

end Tree
end TreeCalculus
