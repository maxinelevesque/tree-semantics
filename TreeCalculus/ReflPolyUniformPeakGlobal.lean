/-
# Simultaneous source-program peak soundness

**`rpu14PeakCheck_sound`** proves every computed intermediate signature
sound for every actual weighted source run of its function. The proof is
by strict earlier-function induction; plain expressions and all structural
fold modes use the previously derived operational lemmas.

Not proved here. Canonical analysis completeness and a checked serialized
certificate validator still must connect this source theorem to the fixed
own-tier interpreter and compatible diagonal.
-/
import TreeCalculus.ReflPolyUniformPeakProgram

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakCheck_sound {defs : List RptDef} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    (hs : rptCheck defs=some sigs) (hp : rpu14PeakCheck defs=some peaks) :
    ∀ f p, peaks[f]?=some p → rpu14PeakSem (rptProg defs) f p := by
  have hlen := (rpu14PeakCheck_spec hs hp).1
  have hlocal := (rpu14PeakCheck_spec hs hp).2
  have hσ := rptCheck_sound hs
  have main : ∀ M f p, f<M → peaks[f]?=some p → rpu14PeakSem (rptProg defs) f p := by
    intro M
    induction M with
    | zero => intro f p hf;omega
    | succ M ih =>
      intro f p hf hpf
      have hfl : f<defs.length := by
        rw [← hlen]
        apply Nat.lt_of_not_le
        intro hc
        rw [List.getElem?_eq_none hc] at hpf
        cases hpf
      obtain ⟨d,hd⟩ : ∃ d, defs[f]?=some d := ⟨defs[f],List.getElem?_eq_getElem hfl⟩
      obtain ⟨σ,p',hσf,hp'f,hds,hdp⟩ := hlocal f d hd
      rw [hpf] at hp'f
      cases hp'f
      have hS : ∀ g σg, (sigs.take f)[g]?=some σg → rptFnSem (rptProg defs) g σg := by
        intro g σg hg
        exact hσ g σg (rptTake_get sigs f g σg hg).2
      have hP : ∀ g pg, (peaks.take f)[g]?=some pg → rpu14PeakSem (rptProg defs) g pg := by
        intro g pg hg
        have hh := rptTake_get peaks f g pg hg
        exact ih g pg (by omega) hh.2
      have hbody := rptProg_get hd
      cases d with
      | plain e =>
        cases he : rpu14PeakAn (sigs.take f) (peaks.take f) [.sf,.nrm,.no] e with
        | none => simp [rpu14PeakDef,he] at hdp
        | some pe =>
          simp only [rpu14PeakDef,he] at hdp
          cases hdp
          exact rpu14PeakPlain_sound hS hP hbody he
      | fold g0 g1 g2 ms ml mr =>
        cases hs0 : (sigs.take f)[g0]? with
        | none => simp [rptDefSig,hs0] at hds
        | some σ0 =>
          cases hs1 : (sigs.take f)[g1]? with
          | none => simp [rptDefSig,hs0,hs1] at hds
          | some σ1 =>
            cases hs2 : (sigs.take f)[g2]? with
            | none => simp [rptDefSig,hs0,hs1,hs2] at hds
            | some σ2 =>
              by_cases hc : σ0.c≤1 ∧ σ1.c≤1 ∧ σ2.c≤1
              · cases hp0 : (peaks.take f)[g0]? with
                | none => simp [rpu14PeakDef,hs0,hs1,hs2,hp0] at hdp
                | some p0 =>
                  cases hp1 : (peaks.take f)[g1]? with
                  | none => simp [rpu14PeakDef,hs0,hs1,hs2,hp0,hp1] at hdp
                  | some p1 =>
                    cases hp2 : (peaks.take f)[g2]? with
                    | none => simp [rpu14PeakDef,hs0,hs1,hs2,hp0,hp1,hp2] at hdp
                    | some p2 =>
                      simp only [rpu14PeakDef,hs0,hs1,hs2,hp0,hp1,hp2] at hdp
                      cases hdp
                      exact rpu14PeakFold_sound hbody (hS g0 σ0 hs0) (hS g1 σ1 hs1) (hS g2 σ2 hs2)
                        (hP g0 p0 hp0) (hP g1 p1 hp1) (hP g2 p2 hp2) hc.1 hc.2.1 hc.2.2
              · simp [rptDefSig,hs0,hs1,hs2,hc] at hds
  intro f p hf
  exact main (f+1) f p (by omega) hf

end Tree
end TreeCalculus
