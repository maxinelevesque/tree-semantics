/-
# Whole-table extraction for the computed peak checker

**`rpu14PeakCheck_spec`** extracts the actual original and intermediate
signatures of every definition, each checked against exactly its earlier
prefix. There is no input-dependent execution certificate in this checker;
its output depends only on the source table.

Not proved here. The semantic strong induction over this extracted table
and the runtime validation of its serialized certificate are separate
obligations.
-/
import TreeCalculus.ReflPolyUniformPeakFoldSem

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakCheckAux_spec : ∀ (defs : List RptDef) (sacc : List RptSig)
    (pacc : List Rpu14PeakSig) (sout : List RptSig) (pout : List Rpu14PeakSig),
    rptCheckAux sacc defs=some sout → rpu14PeakCheckAux sacc pacc defs=some pout →
    ∃ sr pr, sout=sacc++sr ∧ pout=pacc++pr ∧ sr.length=defs.length ∧ pr.length=defs.length ∧
      ∀ j d, defs[j]?=some d → ∃ σ p, sr[j]?=some σ ∧ pr[j]?=some p ∧
        rptDefSig (sacc++sr.take j) d=some σ ∧
        rpu14PeakDef (sacc++sr.take j) (pacc++pr.take j) d=some p
  | [],sacc,pacc,sout,pout,hs,hp => by
    simp only [rptCheckAux,Option.some.injEq] at hs
    simp only [rpu14PeakCheckAux,Option.some.injEq] at hp
    subst sout
    subst pout
    refine ⟨[],[],by simp,by simp,rfl,rfl,?_⟩
    intro j d hd
    simp at hd
  | d::ds,sacc,pacc,sout,pout,hs,hp => by
    cases hd : rptDefSig sacc d with
    | none => simp [rptCheckAux,hd] at hs
    | some σ =>
      cases hpd : rpu14PeakDef sacc pacc d with
      | none => simp [rpu14PeakCheckAux,hd,hpd] at hp
      | some p =>
        simp only [rptCheckAux,hd] at hs
        simp only [rpu14PeakCheckAux,hd,hpd,] at hp
        obtain ⟨sr,pr,hse,hpe,hsl,hpl,hlocal⟩ :=
          rpu14PeakCheckAux_spec ds (sacc++[σ]) (pacc++[p]) sout pout hs hp
        refine ⟨σ::sr,p::pr,?_,?_,by simp only [List.length_cons,hsl],by simp only [List.length_cons,hpl],?_⟩
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hse
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpe
        · intro j d' hd'
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq] at hd'
            subst d'
            exact ⟨σ,p,rfl,rfl,by simpa only [List.take_zero,List.append_nil] using hd,by simpa only [List.take_zero,List.append_nil] using hpd⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hd'
            obtain ⟨σ',p',hσ',hp',hs',hpk'⟩ := hlocal j d' hd'
            refine ⟨σ',p',by simpa only [List.getElem?_cons_succ] using hσ',by simpa only [List.getElem?_cons_succ] using hp',?_,?_⟩
            · simpa only [List.take_succ_cons,List.append_assoc,List.cons_append,List.nil_append] using hs'
            · simpa only [List.take_succ_cons,List.append_assoc,List.cons_append,List.nil_append] using hpk'

theorem rpu14PeakCheck_spec {defs : List RptDef} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    (hs : rptCheck defs=some sigs) (hp : rpu14PeakCheck defs=some peaks) :
    peaks.length=defs.length ∧ ∀ f d, defs[f]?=some d → ∃ σ p,
      sigs[f]?=some σ ∧ peaks[f]?=some p ∧ rptDefSig (sigs.take f) d=some σ ∧
      rpu14PeakDef (sigs.take f) (peaks.take f) d=some p := by
  obtain ⟨sr,pr,hse,hpe,hsl,hpl,hlocal⟩ := rpu14PeakCheckAux_spec defs [] [] sigs peaks hs hp
  simp only [List.nil_append] at hse hpe hlocal
  subst sigs
  subst peaks
  exact ⟨hpl,hlocal⟩

end Tree
end TreeCalculus
