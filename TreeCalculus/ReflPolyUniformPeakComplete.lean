/-
# Canonical intermediate analysis for every accepted program

**`rpu14PeakCheck_total`** proves that every original `rptCheck`-accepted
table has a canonically computed complete intermediate-signature table.
Together with **`rpu14PeakCheck_sound`**, this gives a syntax-derived peak
grade to every accepted source program, without equating that grade with
its old entry-only time/output degree.

Not proved here. The charged serialized validator and fixed interpreter
must still check these certificates and discharge their own runtime bounds.
-/
import TreeCalculus.ReflPolyUniformPeakTotal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakDef_total (sigs : List RptSig) (peaks : List Rpu14PeakSig)
    (hlen : peaks.length=sigs.length) (d : RptDef) (σ : RptSig) (hd : rptDefSig sigs d=some σ) :
    ∃ p, rpu14PeakDef sigs peaks d=some p := by
  cases d with
  | plain e =>
    cases he : rptAn sigs [.sf,.nrm,.no] e with
    | none => simp [rptDefSig,he] at hd
    | some an =>
      obtain ⟨st,sz,cs⟩ := an
      obtain ⟨p,hp⟩ := rpu14PeakAn_total sigs peaks hlen e [.sf,.nrm,.no] st sz cs he
      exact ⟨⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩,
        by simp [rpu14PeakDef,hp]⟩
  | fold f0 f1 f2 ms ml mr =>
    cases h0 : sigs[f0]? with
    | none => simp [rptDefSig,h0] at hd
    | some σ0 =>
      cases h1 : sigs[f1]? with
      | none => simp [rptDefSig,h0,h1] at hd
      | some σ1 =>
        cases h2 : sigs[f2]? with
        | none => simp [rptDefSig,h0,h1,h2] at hd
        | some σ2 =>
          have hl0 : f0<peaks.length := by have hh:=(List.getElem?_eq_some_iff.mp h0).1;omega
          have hl1 : f1<peaks.length := by have hh:=(List.getElem?_eq_some_iff.mp h1).1;omega
          have hl2 : f2<peaks.length := by have hh:=(List.getElem?_eq_some_iff.mp h2).1;omega
          have hp0 : peaks[f0]?=some peaks[f0] := List.getElem?_eq_getElem hl0
          have hp1 : peaks[f1]?=some peaks[f1] := List.getElem?_eq_getElem hl1
          have hp2 : peaks[f2]?=some peaks[f2] := List.getElem?_eq_getElem hl2
          exact ⟨rpu14PeakFoldSig σ0 σ1 σ2 peaks[f0] peaks[f1] peaks[f2],
            by simp [rpu14PeakDef,h0,h1,h2,hp0,hp1,hp2,rpu14PeakFoldSig]⟩

theorem rpu14PeakCheckAux_total : ∀ (defs : List RptDef) (sacc : List RptSig)
    (pacc : List Rpu14PeakSig) (sout : List RptSig), pacc.length=sacc.length →
    rptCheckAux sacc defs=some sout → ∃ pout,
      rpu14PeakCheckAux sacc pacc defs=some pout ∧ pout.length=sout.length
  | [],sacc,pacc,sout,hlen,hs => by
    simp only [rptCheckAux,Option.some.injEq] at hs
    subst sout
    exact ⟨pacc,rfl,hlen⟩
  | d::ds,sacc,pacc,sout,hlen,hs => by
    cases hd : rptDefSig sacc d with
    | none => simp [rptCheckAux,hd] at hs
    | some σ =>
      simp only [rptCheckAux,hd] at hs
      obtain ⟨p,hp⟩ := rpu14PeakDef_total sacc pacc hlen d σ hd
      have hlen' : (pacc++[p]).length=(sacc++[σ]).length := by simp only [List.length_append,List.length_singleton,hlen]
      obtain ⟨pout,hout,hlenout⟩ := rpu14PeakCheckAux_total ds (sacc++[σ]) (pacc++[p]) sout hlen' hs
      exact ⟨pout,by simpa [rpu14PeakCheckAux,hd,hp] using hout,hlenout⟩

theorem rpu14PeakCheck_total {defs : List RptDef} {sigs : List RptSig}
    (hs : rptCheck defs=some sigs) : ∃ peaks,
      rpu14PeakCheck defs=some peaks ∧ peaks.length=sigs.length :=
  rpu14PeakCheckAux_total defs [] [] sigs rfl hs

end Tree
end TreeCalculus
