/-
# Exact independent peak lookups through append and relocation

The source and independent peak tables are transported together. Relocated
foreign peak calls retain their fixed signatures despite a growing prefix.

Not proved here. Clock and frontend degree recurrences are separate modules.
-/
import TreeCalculus.ReflGrade15Examples

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem r15GradeSharp_peak_append_eq (ds more : List RptDef) :
    ∀ ss ps, rpu14PeakCheckAux ss ps (ds++more)=
      (rpu14PeakCheckAux ss ps ds).bind (fun out =>
        (rptCheckAux ss ds).bind (fun sout => rpu14PeakCheckAux sout out more)) := by
  induction ds with
  | nil => intro ss ps;rfl
  | cons d ds ih =>
    intro ss ps
    cases hs : rptDefSig ss d <;> cases hp : rpu14PeakDef ss ps d <;>
      simp [rpu14PeakCheckAux,rptCheckAux,hs,hp,ih]

/-- Append one literal definition to both actual analyses. -/
theorem r15GradeSharp_append {ds ss ps d σ p}
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hd : rptDefSig ss d=some σ) (hpd : rpu14PeakDef ss ps d=some p) :
    rptCheck (ds++[d])=some (ss++[σ]) ∧
    rpu14PeakCheck (ds++[d])=some (ps++[p]) := by
  refine ⟨rptCheckAux_append ds d [] ss σ hs hd,?_⟩
  unfold rpu14PeakCheck at *
  rw [r15GradeSharp_peak_append_eq,hp]
  change ((rptCheck ds).bind (fun sout => rpu14PeakCheckAux sout ps [d]))=some (ps++[p])
  simp [hs,rpu14PeakCheckAux,hd,hpd]

/-- Existing actual peaks survive any successful checked suffix. -/
theorem r15GradeSharp_peak_lookup_append {ds more ss ps out pout p} {f : Nat}
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hf : ps[f]?=some p) (hfull : rptCheck (ds++more)=some out)
    (hpfull : rpu14PeakCheck (ds++more)=some pout) : pout[f]?=some p := by
  have he := r15GradeSharp_peak_append_eq ds more [] []
  change rpu14PeakCheck (ds++more)=
    (rpu14PeakCheck ds).bind (fun peaks => (rptCheck ds).bind
      (fun sigs => rpu14PeakCheckAux sigs peaks more)) at he
  rw [hpfull,hp,hs] at he
  have hrest : rpu14PeakCheckAux ss ps more=some pout := by simpa using he.symm
  have hsrest : rptCheckAux ss more=some out := by
    have hh := rpc14MachineCheck_append_eq ds more []
    change rptCheck (ds++more)=(rptCheck ds).bind (fun s => rptCheckAux s more) at hh
    simpa [hs,hfull] using hh.symm
  obtain ⟨sr,pr,_,hpe,_,_,_⟩ := rpu14PeakCheckAux_spec more ss ps out pout hsrest hrest
  rw [hpe,List.getElem?_append_left (rpu14DegreeLookup_lt hf)]
  exact hf

theorem r15GradeSharp_peak_lookup_extends {ds full ss ps out pout p} {f : Nat}
    (he : rpc14MachineExtends ds full) (hs : rptCheck ds=some ss)
    (hp : rpu14PeakCheck ds=some ps) (hf : ps[f]?=some p)
    (hfull : rptCheck full=some out) (hpfull : rpu14PeakCheck full=some pout) :
    pout[f]?=some p := by
  obtain ⟨more,rfl⟩ := he
  exact r15GradeSharp_peak_lookup_append hs hp hf hfull hpfull

/-- Full peak-polynomial equality, including foreign calls and safe coefficients. -/
theorem r15GradeSharp_peak_reloc_an (pre ss : List RptSig)
    (pp ps : List Rpu14PeakSig) (hlen : pp.length=pre.length) :
    ∀ (e : FO) (Γ : List RptK),
    rpu14PeakAn (pre++ss) (pp++ps) Γ (rpu14RelocFO pre.length e)=rpu14PeakAn ss ps Γ e
  | .var i,Γ => rfl
  | .leaf,Γ => rfl
  | .stem e,Γ => by simp [rpu14RelocFO,rpu14PeakAn,r15GradeSharp_peak_reloc_an pre ss pp ps hlen e Γ]
  | .fork a b,Γ => by simp [rpu14RelocFO,rpu14PeakAn,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen a Γ,r15GradeSharp_peak_reloc_an pre ss pp ps hlen b Γ]
  | .case e a b c,Γ => by
    simp only [rpu14RelocFO,rpu14PeakAn,rpu14Reloc_an,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen e Γ,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen a Γ,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen b (.nrm::Γ),
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen c (.nrm::.nrm::Γ),
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen b (.sf::Γ),
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen c (.sf::.sf::Γ)]
  | .call f (.fork en es),Γ => by
    have hh : (pp++ps)[pre.length+f]?=ps[f]? := by rw [←hlen,rpu14Reloc_get]
    simp only [rpu14RelocFO,rpu14PeakAn,rpu14Reloc_an,hh,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen en Γ,
      r15GradeSharp_peak_reloc_an pre ss pp ps hlen es Γ]
  | .call _ (.var _),Γ => rfl
  | .call _ .leaf,Γ => rfl
  | .call _ (.stem _),Γ => rfl
  | .call _ (.case _ _ _ _),Γ => rfl
  | .call _ (.call _ _),Γ => rfl

theorem r15GradeSharp_peak_reloc_def (pre ss : List RptSig)
    (pp ps : List Rpu14PeakSig) (hlen : pp.length=pre.length) (d : RptDef) :
    rpu14PeakDef (pre++ss) (pp++ps) (rpu14RelocDef pre.length d)=rpu14PeakDef ss ps d := by
  cases d with
  | plain e => simp only [rpu14RelocDef,rpu14PeakDef,r15GradeSharp_peak_reloc_an pre ss pp ps hlen]
  | fold a b c ms ml mr =>
    have ha : (pp++ps)[pre.length+a]?=ps[a]? := by rw [←hlen,rpu14Reloc_get]
    have hb : (pp++ps)[pre.length+b]?=ps[b]? := by rw [←hlen,rpu14Reloc_get]
    have hc : (pp++ps)[pre.length+c]?=ps[c]? := by rw [←hlen,rpu14Reloc_get]
    simp only [rpu14RelocDef,rpu14PeakDef,rpu14Reloc_get,ha,hb,hc]

theorem r15GradeSharp_peak_reloc_aux (pre : List RptSig) (pp : List Rpu14PeakSig)
    (hlen : pp.length=pre.length) : ∀ ds ss ps out,
    rpu14PeakCheckAux ss ps ds=some out →
    rpu14PeakCheckAux (pre++ss) (pp++ps) (rpu14RelocDefs pre.length ds)=some (pp++out)
  | [],ss,ps,out,h => by
    simp only [rpu14PeakCheckAux,Option.some.injEq] at h
    subst out;rfl
  | d::ds,ss,ps,out,h => by
    cases hd : rptDefSig ss d with
    | none => simp [rpu14PeakCheckAux,hd] at h
    | some σ =>
      cases hp : rpu14PeakDef ss ps d with
      | none => simp [rpu14PeakCheckAux,hd,hp] at h
      | some p =>
        have ht : rpu14PeakCheckAux (ss++[σ]) (ps++[p]) ds=some out := by
          simpa [rpu14PeakCheckAux,hd,hp] using h
        have ih := r15GradeSharp_peak_reloc_aux pre pp hlen ds (ss++[σ]) (ps++[p]) out ht
        simpa [rpu14RelocDefs,rpu14PeakCheckAux,rpu14Reloc_defSig,
          r15GradeSharp_peak_reloc_def pre ss pp ps hlen,hd,hp,List.append_assoc] using ih

/-- Relocated validator peaks are exactly the fixed table's peaks. -/
theorem r15GradeSharp_peak_reloc_checked {base ds bs ss bp ps}
    (hb : rptCheck base=some bs) (hbp : rpu14PeakCheck base=some bp)
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps) :
    rpu14PeakCheck (base++rpu14RelocDefs base.length ds)=some (bp++ps) := by
  have hlen : bp.length=bs.length := by
    have h1 := (rpu14PeakCheck_spec hb hbp).1
    have h2 := (rptCheck_spec hb).1
    omega
  have ha := r15GradeSharp_peak_reloc_aux bs bp hlen ds [] [] ps hp
  simp only [List.append_nil] at ha
  rw [(rptCheck_spec hb).1] at ha
  unfold rpu14PeakCheck at hbp ⊢
  rw [r15GradeSharp_peak_append_eq,hbp]
  change ((rptCheck base).bind (fun sigs =>
    rpu14PeakCheckAux sigs bp (rpu14RelocDefs base.length ds)))=some (bp++ps)
  simpa [hb] using ha

end Tree
end TreeCalculus
