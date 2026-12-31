/-
# Canonical analysis completeness

**`rpu14PeakAn_total`** proves that every expression accepted by the
original analysis receives a computed intermediate signature whenever the
earlier peak table has the corresponding length. This makes peak analysis
a derived resource grade, rather than an unchecked restriction on accepted
source syntax.

Not proved here. Definition-table completeness and runtime certificate
validation are separate steps; the new grade is not claimed equal to the
original entry-only degree.
-/
import TreeCalculus.ReflPolyUniformPeakGlobal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakAn_total (sigs : List RptSig) (peaks : List Rpu14PeakSig)
    (hlen : peaks.length=sigs.length) : ∀ (e : FO) (Γ : List RptK) (st sz : RptPoly) (cs : List Nat),
    rptAn sigs Γ e=some (st,sz,cs) → ∃ p, rpu14PeakAn sigs peaks Γ e=some p
  | .var i,Γ,st,sz,cs,h => by
    cases hi : Γ[i]? with
    | none => simp [rptAn,hi] at h
    | some kd =>
      cases kd <;> simp [rptAn,hi] at h
      all_goals exact ⟨⟨.c 0,1⟩,by simp [rpu14PeakAn,hi]⟩
  | .leaf,Γ,st,sz,cs,h => ⟨⟨.c 0,1⟩,rfl⟩
  | .stem e,Γ,st,sz,cs,h => by
    cases he : rptAn sigs Γ e with
    | none => simp [rptAn,he] at h
    | some an =>
      obtain ⟨ste,sze,cse⟩ := an
      obtain ⟨p,hp⟩ := rpu14PeakAn_total sigs peaks hlen e Γ ste sze cse he
      exact ⟨⟨.add p.normal (.c 1),p.safe⟩,by simp [rpu14PeakAn,hp]⟩
  | .fork a b,Γ,st,sz,cs,h => by
    cases ha : rptAn sigs Γ a with
    | none => simp [rptAn,ha] at h
    | some an =>
      obtain ⟨sta,sza,csa⟩ := an
      cases hb : rptAn sigs Γ b with
      | none => simp [rptAn,ha,hb] at h
      | some an =>
        obtain ⟨stb,szb,csb⟩ := an
        obtain ⟨pa,hpa⟩ := rpu14PeakAn_total sigs peaks hlen a Γ sta sza csa ha
        obtain ⟨pb,hpb⟩ := rpu14PeakAn_total sigs peaks hlen b Γ stb szb csb hb
        exact ⟨⟨.add (.add pa.normal pb.normal) (.c 1),pa.safe+pb.safe⟩,by simp [rpu14PeakAn,hpa,hpb]⟩
  | .case e a b c,Γ,st,sz,cs,h => by
    cases he : rptAn sigs Γ e with
    | none => simp [rptAn,he] at h
    | some an =>
      obtain ⟨ste,ze,ce⟩ := an
      cases h0 : rptAn sigs Γ a with
      | none => simp [rptAn,he,h0] at h
      | some an =>
        obtain ⟨st0,sz0,cs0⟩ := an
        obtain ⟨pe,hpe⟩ := rpu14PeakAn_total sigs peaks hlen e Γ ste ze ce he
        obtain ⟨p0,hp0⟩ := rpu14PeakAn_total sigs peaks hlen a Γ st0 sz0 cs0 h0
        by_cases hz : rptZero ce=true
        · cases h1 : rptAn sigs (.nrm::Γ) b with
          | none => simp [rptAn,he,h0,hz,h1] at h
          | some an =>
            obtain ⟨st1,sz1,cs1⟩ := an
            cases h2 : rptAn sigs (.nrm::.nrm::Γ) c with
            | none => simp [rptAn,he,h0,hz,h1,h2] at h
            | some an =>
              obtain ⟨st2,sz2,cs2⟩ := an
              obtain ⟨p1,hp1⟩ := rpu14PeakAn_total sigs peaks hlen b (.nrm::Γ) st1 sz1 cs1 h1
              obtain ⟨p2,hp2⟩ := rpu14PeakAn_total sigs peaks hlen c (.nrm::.nrm::Γ) st2 sz2 cs2 h2
              exact ⟨⟨.add (.add (.add (.add pe.normal p0.normal)
                (.comp p1.normal (rptNb ze))) (.comp p2.normal (rptNb ze)))
                (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
                pe.safe+p0.safe+p1.safe+p2.safe⟩,
                by simp [rpu14PeakAn,he,hpe,hp0,hz,hp1,hp2]⟩
        · cases h1 : rptAn sigs (.sf::Γ) b with
          | none => simp [rptAn,he,h0,hz,h1] at h
          | some an =>
            obtain ⟨st1,sz1,cs1⟩ := an
            cases h2 : rptAn sigs (.sf::.sf::Γ) c with
            | none => simp [rptAn,he,h0,hz,h1,h2] at h
            | some an =>
              obtain ⟨st2,sz2,cs2⟩ := an
              obtain ⟨p1,hp1⟩ := rpu14PeakAn_total sigs peaks hlen b (.sf::Γ) st1 sz1 cs1 h1
              obtain ⟨p2,hp2⟩ := rpu14PeakAn_total sigs peaks hlen c (.sf::.sf::Γ) st2 sz2 cs2 h2
              exact ⟨⟨.add (.add (.add (.add pe.normal p0.normal) p1.normal) p2.normal)
                (rptMulC (p1.safe+p2.safe) (.add pe.normal (.c 2))),
                pe.safe+p0.safe+(p1.safe+p2.safe)*(pe.safe+1)⟩,
                by simp [rpu14PeakAn,he,hpe,hp0,hz,hp1,hp2]⟩
  | .call f (.fork en es),Γ,st,sz,cs,h => by
    cases hg : sigs[f]? with
    | none => simp [rptAn,hg] at h
    | some σ =>
      cases hn : rptAn sigs Γ en with
      | none => simp [rptAn,hg,hn] at h
      | some an =>
        obtain ⟨sn,zn,cn⟩ := an
        cases hs : rptAn sigs Γ es with
        | none => simp [rptAn,hg,hn,hs] at h
        | some an =>
          obtain ⟨ss,zs,css⟩ := an
          by_cases hz : rptZero cn=true
          · obtain ⟨pn,hpn⟩ := rpu14PeakAn_total sigs peaks hlen en Γ sn zn cn hn
            obtain ⟨ps,hps⟩ := rpu14PeakAn_total sigs peaks hlen es Γ ss zs css hs
            have hfl : f<sigs.length := (List.getElem?_eq_some_iff.mp hg).1
            have hfp : f<peaks.length := by omega
            have hpf : peaks[f]?=some peaks[f] := List.getElem?_eq_getElem hfp
            exact ⟨⟨.add (.add (.add (.add pn.normal ps.normal) (.comp peaks[f].normal zn))
              (rptMulC peaks[f].safe zs)) (.c 1),pn.safe+ps.safe+peaks[f].safe*rpu14PeakSum css⟩,
              by simp [rpu14PeakAn,hn,hs,hpn,hps,hpf,hz]⟩
          · simp [rptAn,hg,hn,hs,hz] at h
  | .call _ (.var _),Γ,st,sz,cs,h => by simp [rptAn] at h
  | .call _ .leaf,Γ,st,sz,cs,h => by simp [rptAn] at h
  | .call _ (.stem _),Γ,st,sz,cs,h => by simp [rptAn] at h
  | .call _ (.case _ _ _ _),Γ,st,sz,cs,h => by simp [rptAn] at h
  | .call _ (.call _ _),Γ,st,sz,cs,h => by simp [rptAn] at h

end Tree
end TreeCalculus
