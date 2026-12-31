/-
# Computed extraction of every local peak rule

**`rpu14PeakAn_derives`** extracts the exact local derivation from the
computable analysis, with no host-supplied analysis proof in its input.
**`rpu14PeakAn_sound`** combines extraction with the local semantic theorem
to cover every actual intermediate source value and retained environment.

Not proved here. The global induction for structural folds and whole
checked tables must still provide the foreign-function peak signatures.
-/
import TreeCalculus.ReflPolyUniformPeakExpr

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14PeakAn_derives (sigs : List RptSig) (peaks : List Rpu14PeakSig) :
    ∀ (e : FO) (Γ : List RptK) (p : Rpu14PeakSig),
    rpu14PeakAn sigs peaks Γ e=some p → Rpu14PeakDerives sigs peaks Γ e p
  | .var i,Γ,p,h => by
    cases hi : Γ[i]? with
    | none => simp [rpu14PeakAn,hi] at h
    | some kd =>
      cases kd <;> simp [rpu14PeakAn,hi] at h
      all_goals cases h;exact .var Γ i
  | .leaf,Γ,p,h => by
    simp only [rpu14PeakAn,Option.some.injEq] at h
    cases h
    exact .leaf Γ
  | .stem e,Γ,p,h => by
    cases he : rpu14PeakAn sigs peaks Γ e with
    | none => simp [rpu14PeakAn,he] at h
    | some pe =>
      simp [rpu14PeakAn,he] at h
      cases h
      exact .stem (rpu14PeakAn_derives sigs peaks e Γ pe he)
  | .fork a b,Γ,p,h => by
    cases ha : rpu14PeakAn sigs peaks Γ a with
    | none => simp [rpu14PeakAn,ha] at h
    | some pa =>
      cases hb : rpu14PeakAn sigs peaks Γ b with
      | none => simp [rpu14PeakAn,ha,hb] at h
      | some pb =>
        simp [rpu14PeakAn,ha,hb] at h
        cases h
        exact .fork (rpu14PeakAn_derives sigs peaks a Γ pa ha)
          (rpu14PeakAn_derives sigs peaks b Γ pb hb)
  | .case e a b c,Γ,p,h => by
    cases ha : rptAn sigs Γ e with
    | none => simp [rpu14PeakAn,ha] at h
    | some an =>
      obtain ⟨st,ze,ce⟩ := an
      cases he : rpu14PeakAn sigs peaks Γ e with
      | none => simp [rpu14PeakAn,ha,he] at h
      | some pe =>
        cases h0 : rpu14PeakAn sigs peaks Γ a with
        | none => simp [rpu14PeakAn,ha,he,h0] at h
        | some p0 =>
          by_cases hz : rptZero ce=true
          · cases h1 : rpu14PeakAn sigs peaks (.nrm::Γ) b with
            | none => simp [rpu14PeakAn,ha,he,h0,hz,h1] at h
            | some p1 =>
              cases h2 : rpu14PeakAn sigs peaks (.nrm::.nrm::Γ) c with
              | none => simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
              | some p2 =>
                simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
                cases h
                exact .caseN ha hz (rpu14PeakAn_derives sigs peaks e Γ pe he)
                  (rpu14PeakAn_derives sigs peaks a Γ p0 h0)
                  (rpu14PeakAn_derives sigs peaks b (.nrm::Γ) p1 h1)
                  (rpu14PeakAn_derives sigs peaks c (.nrm::.nrm::Γ) p2 h2)
          · cases h1 : rpu14PeakAn sigs peaks (.sf::Γ) b with
            | none => simp [rpu14PeakAn,ha,he,h0,hz,h1] at h
            | some p1 =>
              cases h2 : rpu14PeakAn sigs peaks (.sf::.sf::Γ) c with
              | none => simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
              | some p2 =>
                simp [rpu14PeakAn,ha,he,h0,hz,h1,h2] at h
                cases h
                exact .caseS (rpu14PeakAn_derives sigs peaks e Γ pe he)
                  (rpu14PeakAn_derives sigs peaks a Γ p0 h0)
                  (rpu14PeakAn_derives sigs peaks b (.sf::Γ) p1 h1)
                  (rpu14PeakAn_derives sigs peaks c (.sf::.sf::Γ) p2 h2)
  | .call f (.fork en es),Γ,p,h => by
    cases hn : rptAn sigs Γ en with
    | none => simp [rpu14PeakAn,hn] at h
    | some an =>
      obtain ⟨sn,zn,cn⟩ := an
      cases hs : rptAn sigs Γ es with
      | none => simp [rpu14PeakAn,hn,hs] at h
      | some an =>
        obtain ⟨ss,zs,cs⟩ := an
        cases hpn : rpu14PeakAn sigs peaks Γ en with
        | none => simp [rpu14PeakAn,hn,hs,hpn] at h
        | some pn =>
          cases hps : rpu14PeakAn sigs peaks Γ es with
          | none => simp [rpu14PeakAn,hn,hs,hpn,hps] at h
          | some ps =>
            cases hpf : peaks[f]? with
            | none => simp [rpu14PeakAn,hn,hs,hpn,hps,hpf] at h
            | some pf =>
              by_cases hz : rptZero cn=true
              · simp [rpu14PeakAn,hn,hs,hpn,hps,hpf,hz] at h
                cases h
                exact .call hn hz hs hpf (rpu14PeakAn_derives sigs peaks en Γ pn hpn)
                  (rpu14PeakAn_derives sigs peaks es Γ ps hps)
              · simp [rpu14PeakAn,hn,hs,hpn,hps,hpf,hz] at h
  | .call _ (.var _),Γ,p,h => by simp [rpu14PeakAn] at h
  | .call _ .leaf,Γ,p,h => by simp [rpu14PeakAn] at h
  | .call _ (.stem _),Γ,p,h => by simp [rpu14PeakAn] at h
  | .call _ (.case _ _ _ _),Γ,p,h => by simp [rpu14PeakAn] at h
  | .call _ (.call _ _),Γ,p,h => by simp [rpu14PeakAn] at h

theorem rpu14PeakAn_sound {P : List FO} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    (hσ : ∀ f σ, sigs[f]?=some σ → rptFnSem P f σ)
    (hτ : ∀ f p, peaks[f]?=some p → rpu14PeakSem P f p)
    {Γ : List RptK} {e : FO} {p : Rpu14PeakSig}
    (hp : rpu14PeakAn sigs peaks Γ e=some p) {N : Nat} {env : List Tree}
    (hE : rptEnvOK Γ N env) {r k w} (h : gcRunC P env e r k w) :
    rpu14SourceCovered h (rpu14PeakValue p N (encEnv env).size) :=
  rpu14PeakDerives_sound hσ hτ (rpu14PeakAn_derives sigs peaks e Γ p hp) N env hE r k w h

end Tree
end TreeCalculus
