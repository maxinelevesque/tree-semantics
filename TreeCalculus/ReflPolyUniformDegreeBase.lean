/-
# Compositional degrees for the literal original normal analysis

**rpu14DegreeNormal** bounds both degrees returned by actual `rptAn`,
retaining its zero safe coefficients. **rpu14DegreeNormal_case** records
the conservative size multipliers of normal case analysis explicitly;
**rpu14DegreeNormal_call** records actual signature composition.

Not proved here. These local degree lemmas do not yet bound the assembled
interpreter signature or establish resource admission, execution or a
hierarchy theorem. In particular a Boolean predicate's semantic result
does not justify discarding its analyzed size polynomial.
-/
import TreeCalculus.ReflPolyUniformCertNormal

namespace TreeCalculus
namespace Tree

theorem rpu14Degree_max_mono {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) :
    max a c ≤ max b d := by omega

theorem rpu14Degree_nb (z : RptPoly) : (rptNb z).deg = max 1 z.deg := by
  unfold rptNb
  split
  · subst z
    rfl
  · rfl

theorem rpu14Degree_mulC (c : Nat) (z : RptPoly) : (rptMulC c z).deg ≤ z.deg := by
  unfold rptMulC
  split
  · exact Nat.zero_le _
  · simp only [RptPoly.deg, Nat.zero_add, Nat.le_refl]

def rpu14DegreeNormal (sigs : List RptSig) (Γ : List RptK) (e : FO) (T Z : Nat) : Prop :=
  ∃ st sz, rptAn sigs Γ e = some (st, sz, []) ∧ st.deg ≤ T ∧ sz.deg ≤ Z

theorem rpu14DegreeNormal_weaken {sigs Γ e T Z T' Z'}
    (h : rpu14DegreeNormal sigs Γ e T Z) (ht : T ≤ T') (hz : Z ≤ Z') :
    rpu14DegreeNormal sigs Γ e T' Z' := by
  obtain ⟨st, sz, ha, hs, hz'⟩ := h
  exact ⟨st, sz, ha, Nat.le_trans hs ht, Nat.le_trans hz' hz⟩

theorem rpu14DegreeNormal_var {sigs Γ i} (hi : Γ[i]? = some .nrm) :
    rpu14DegreeNormal sigs Γ (.var i) 0 1 :=
  ⟨.c 1, .x, by simp only [rptAn, hi], Nat.le_refl _, Nat.le_refl _⟩

theorem rpu14DegreeNormal_leaf (sigs Γ) : rpu14DegreeNormal sigs Γ .leaf 0 0 :=
  ⟨.c 1, .c 1, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem rpu14DegreeNormal_stem {sigs Γ e T Z} (h : rpu14DegreeNormal sigs Γ e T Z) :
    rpu14DegreeNormal sigs Γ (.stem e) T Z := by
  obtain ⟨st, sz, ha, ht, hz⟩ := h
  refine ⟨.add st (.c 1), .add sz (.c 1), by simp only [rptAn, ha], ?_, ?_⟩
  · simpa only [RptPoly.deg, Nat.max_zero] using ht
  · simpa only [RptPoly.deg, Nat.max_zero] using hz

theorem rpu14DegreeNormal_fork {sigs Γ a b Ta Za Tb Zb}
    (ha : rpu14DegreeNormal sigs Γ a Ta Za) (hb : rpu14DegreeNormal sigs Γ b Tb Zb) :
    rpu14DegreeNormal sigs Γ (.fork a b) (max Ta Tb) (max Za Zb) := by
  obtain ⟨sa, za, ha, hta, hza⟩ := ha
  obtain ⟨sb, zb, hb, htb, hzb⟩ := hb
  refine ⟨.add (.add sa sb) (.c 1), .add (.add za zb) (.c 1), ?_, ?_, ?_⟩
  · simp [rptAn, ha, hb, rptVAdd]
  · simpa only [RptPoly.deg, Nat.max_zero] using rpu14Degree_max_mono hta htb
  · simpa only [RptPoly.deg, Nat.max_zero] using rpu14Degree_max_mono hza hzb

theorem rpu14DegreeNormal_literal (sigs Γ) (t : Tree) :
    rpu14DegreeNormal sigs Γ (rpu14LiteralFO t) 0 0 := by
  induction t with
  | leaf => exact rpu14DegreeNormal_leaf sigs Γ
  | stem t ih => exact rpu14DegreeNormal_stem ih
  | fork a b iha ihb => exact rpu14DegreeNormal_fork iha ihb

theorem rpu14DegreeNormal_case {sigs Γ e a b c Te Ze Ta Za Tb Zb Tc Zc}
    (he : rpu14DegreeNormal sigs Γ e Te Ze)
    (ha : rpu14DegreeNormal sigs Γ a Ta Za)
    (hb : rpu14DegreeNormal sigs (.nrm :: Γ) b Tb Zb)
    (hc : rpu14DegreeNormal sigs (.nrm :: .nrm :: Γ) c Tc Zc) :
    rpu14DegreeNormal sigs Γ (.case e a b c)
      (max (max (max Te Ta) (Tb * max 1 Ze)) (Tc * max 1 Ze))
      (max (max Za (Zb * max 1 Ze)) (Zc * max 1 Ze)) := by
  obtain ⟨se, ze, he, hte, hze⟩ := he
  obtain ⟨sa, za, ha, hta, hza⟩ := ha
  obtain ⟨sb, zb, hb, htb, hzb⟩ := hb
  obtain ⟨sc, zc, hc, htc, hzc⟩ := hc
  refine ⟨.add (.add (.add (.add se (.c 1)) sa) (.comp sb (rptNb ze))) (.comp sc (rptNb ze)),
    .add (.add za (.comp zb (rptNb ze))) (.comp zc (rptNb ze)), ?_, ?_, ?_⟩
  · simp [rptAn, he, ha, hb, hc, rptZero, rptTl, rptTl2, rptVMax]
  · have hb' := Nat.mul_le_mul htb (rpu14Degree_max_mono (Nat.le_refl 1) hze)
    have hc' := Nat.mul_le_mul htc (rpu14Degree_max_mono (Nat.le_refl 1) hze)
    simp only [RptPoly.deg, rpu14Degree_nb, Nat.max_zero]
    exact rpu14Degree_max_mono (rpu14Degree_max_mono (rpu14Degree_max_mono hte hta) hb') hc'
  · have hb' := Nat.mul_le_mul hzb (rpu14Degree_max_mono (Nat.le_refl 1) hze)
    have hc' := Nat.mul_le_mul hzc (rpu14Degree_max_mono (Nat.le_refl 1) hze)
    simp only [RptPoly.deg, rpu14Degree_nb]
    exact rpu14Degree_max_mono (rpu14Degree_max_mono hza hb') hc'

theorem rpu14DegreeNormal_call {sigs Γ f σ en es Tn Zn Ts Zs}
    (hf : sigs[f]? = some σ)
    (hn : rpu14DegreeNormal sigs Γ en Tn Zn)
    (hs : rpu14DegreeNormal sigs Γ es Ts Zs) :
    rpu14DegreeNormal sigs Γ (.call f (.fork en es))
      (max (max Tn Ts) (σ.st.deg * Zn)) (max (σ.sz.deg * Zn) Zs) := by
  obtain ⟨sn, zn, hn, htn, hzn⟩ := hn
  obtain ⟨ss, zs, hs, hts, hzs⟩ := hs
  refine ⟨.add (.add (.add sn ss) (.c 2)) (.comp σ.st zn),
    .add (.comp σ.sz zn) (rptMulC σ.c zs), ?_, ?_, ?_⟩
  · simp [rptAn, hf, hn, hs, rptZero, rptVSmul]
  · have hc := Nat.mul_le_mul_left σ.st.deg hzn
    simpa only [RptPoly.deg, Nat.max_zero] using
      rpu14Degree_max_mono (rpu14Degree_max_mono htn hts) hc
  · have hc := Nat.mul_le_mul_left σ.sz.deg hzn
    have hz := Nat.le_trans (rpu14Degree_mulC σ.c zs) hzs
    exact rpu14Degree_max_mono hc hz

theorem rpu14DegreeNormal_sig {sigs e T Z} (he : rpu14DegreeNormal sigs [.sf, .nrm, .no] e T Z) :
    ∃ σ, rptDefSig sigs (.plain e) = some σ ∧ σ.c = 0 ∧ σ.st.deg ≤ T ∧ σ.sz.deg ≤ Z := by
  obtain ⟨st, sz, ha, ht, hz⟩ := he
  refine ⟨⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 0⟩, ?_, rfl, ?_, ?_⟩
  · simp [rptDefSig, ha, rptSplit]
  · simpa only [RptPoly.deg, Nat.max_zero] using ht
  · simpa only [rptMulC, ite_true, RptPoly.deg, Nat.max_zero] using hz

end Tree
end TreeCalculus
