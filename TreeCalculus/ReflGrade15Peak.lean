/-
# Independent peak-checker and full-table degree recurrences

`r15Grade_peak` derives a syntax envelope from the actual peak derivation.
`r15Grade_table` combines source and peak steps without a peak assumption.

Not proved here. The fixed interpreter's syntax constants and explicit
hierarchy are in ReflGrade15Bound.
-/
import TreeCalculus.ReflGrade15Source

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def r15GradePeakPrefix (ps : List Rpu14PeakSig) (B : Nat) : Prop :=
  ∀ (f : Nat) (p : Rpu14PeakSig), ps[f]?=some p → p.normal.deg≤B

/-- This bound uses the independent peak rules, not the final output degree. -/
theorem r15Grade_peak_derives {ss ps Γ e p B} (hB : 2≤B)
    (hss : r15GradeSourcePrefix ss B) (hpeaks : r15GradePeakPrefix ps B)
    (hd : Rpu14PeakDerives ss ps Γ e p) : p.normal.deg≤r15GradeE B e := by
  induction hd with
  | var Γ i => exact Nat.zero_le _
  | leaf Γ => exact Nat.zero_le _
  | stem hd ih => simpa only [RptPoly.deg,Nat.max_zero,r15GradeE,r15GradeRank] using ih
  | @fork Γ a b p q ha hb ia ib =>
    have hh := r15Grade_fork hB a b
    simp only [RptPoly.deg,Nat.max_zero]
    omega
  | @caseN Γ e a b c pe p0 p1 p2 st ze ce ha hz he h0 h1 h2 ie i0 i1 i2 =>
    have hez := (r15Grade_an ss B hB hss e Γ st ze ce ha).2
    have ho := r15Grade_one hB e
    have hh := r15Grade_case hB e a b c
    have hn : max 1 ze.deg≤r15GradeE B e := by omega
    have hb := Nat.le_trans (Nat.mul_le_mul i1 hn) hh.2.2.2.2.1
    have hc := Nat.le_trans (Nat.mul_le_mul i2 hn) hh.2.2.2.2.2
    have hm := rpu14Degree_mulC (p1.safe+p2.safe) (.add ze (.c 1))
    simp only [RptPoly.deg,Nat.max_zero] at hm
    simp only [rpu14PeakCaseN,RptPoly.deg,rpu14Degree_nb]
    omega
  | @caseS Γ e a b c pe p0 p1 p2 he h0 h1 h2 ie i0 i1 i2 =>
    have hh := r15Grade_case hB e a b c
    have hm := rpu14Degree_mulC (p1.safe+p2.safe) (.add pe.normal (.c 2))
    simp only [RptPoly.deg,Nat.max_zero] at hm
    simp only [rpu14PeakCaseS,RptPoly.deg]
    omega
  | @call Γ f en es pn ps pf sn zn cn s z cs hn hz hs hf hpn hps ipn ips =>
    have hzn := (r15Grade_an ss B hB hss en Γ sn zn cn hn).2
    have hzs := (r15Grade_an ss B hB hss es Γ s z cs hs).2
    have hforeign : pf.normal.deg≤B := hpeaks f pf hf
    have hh := r15Grade_call hB f en es
    have ht := Nat.le_trans (Nat.mul_le_mul hforeign hzn) hh.2.2
    have hm := rpu14Degree_mulC pf.safe z
    simp only [rpu14PeakCall,RptPoly.deg,Nat.max_zero]
    omega

theorem r15Grade_peak {ss ps Γ e p B} (hB : 2≤B)
    (hss : r15GradeSourcePrefix ss B) (hps : r15GradePeakPrefix ps B)
    (hp : rpu14PeakAn ss ps Γ e=some p) : p.normal.deg≤r15GradeE B e :=
  r15Grade_peak_derives hB hss hps (rpu14PeakAn_derives ss ps e Γ p hp)

/-- One successful original definition step, with a uniform prefix envelope. -/
theorem r15Grade_source_step {ss σ B} (hB : 2≤B)
    (hss : r15GradeSourcePrefix ss B) (d : RptDef)
    (h : rptDefSig ss d=some σ) :
    σ.st.deg≤B^r15GradeDefRank d ∧ σ.sz.deg≤B^r15GradeDefRank d := by
  cases d with
  | plain e =>
    cases ha : rptAn ss [.sf,.nrm,.no] e with
    | none => simp [rptDefSig,ha] at h
    | some v =>
      obtain ⟨st,sz,cs⟩ := v
      have hh := r15Grade_an ss B hB hss e _ st sz cs ha
      have ho := r15Grade_one hB e
      have hm := rpu14Degree_mulC
        ((rptSplit (rptSplit cs).2).1+(rptSplit (rptSplit (rptSplit cs).2).2).1) (.add .x (.c 1))
      simp only [RptPoly.deg] at hm
      simp only [rptDefSig,ha,Option.some.injEq] at h
      subst σ
      simp only [RptPoly.deg,Nat.max_zero,r15GradeDefRank]
      change _≤r15GradeE B e ∧ _≤r15GradeE B e
      omega
  | fold f0 f1 f2 ms ml mr =>
    cases h0 : ss[f0]? with
    | none => simp [rptDefSig,h0] at h
    | some σ0 =>
      cases h1 : ss[f1]? with
      | none => simp [rptDefSig,h0,h1] at h
      | some σ1 =>
        cases h2 : ss[f2]? with
        | none => simp [rptDefSig,h0,h1,h2] at h
        | some σ2 =>
          simp only [rptDefSig,h0,h1,h2] at h
          split at h
          next hc =>
            simp only [Option.some.injEq] at h
            subst σ
            have a := hss f0 σ0 h0
            have b := hss f1 σ1 h1
            have c := hss f2 σ2 h2
            have hsq : B+1≤B^2 := by
              have hm := Nat.mul_le_mul_left B hB
              simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
              omega
            simp only [r15GradeDefRank,rptFoldT,rptFoldZ,RptPoly.deg,Nat.zero_add,Nat.max_zero]
            omega
          next hc => simp_all []

/-- The separate fold peak step adds a traversal degree to helper output;
helper peaks are retained independently. -/
theorem r15Grade_peak_step {ss ps p B} (hB : 2≤B)
    (hss : r15GradeSourcePrefix ss B) (hps : r15GradePeakPrefix ps B)
    (d : RptDef) (h : rpu14PeakDef ss ps d=some p) :
    p.normal.deg≤B^r15GradeDefRank d := by
  cases d with
  | plain e =>
    cases hp : rpu14PeakAn ss ps [.sf,.nrm,.no] e with
    | none => simp [rpu14PeakDef,hp] at h
    | some pe =>
      have ih := r15Grade_peak hB hss hps hp
      have ho := r15Grade_one hB e
      have hm := rpu14Degree_mulC pe.safe (.add (.mul (.c 2) .x) (.c 5))
      simp only [RptPoly.deg] at hm
      simp [rpu14PeakDef,hp] at h
      subst p
      simp only [r15GradeDefRank,RptPoly.deg]
      change max pe.normal.deg _≤r15GradeE B e
      omega
  | fold f0 f1 f2 ms ml mr =>
    cases h0 : ss[f0]? with
    | none => simp [rpu14PeakDef,h0] at h
    | some σ0 =>
      cases h1 : ss[f1]? with
      | none => simp [rpu14PeakDef,h0,h1] at h
      | some σ1 =>
        cases h2 : ss[f2]? with
        | none => simp [rpu14PeakDef,h0,h1,h2] at h
        | some σ2 =>
          cases hp0 : ps[f0]? with
          | none => simp [rpu14PeakDef,h0,h1,h2,hp0] at h
          | some p0 =>
            cases hp1 : ps[f1]? with
            | none => simp [rpu14PeakDef,h0,h1,h2,hp0,hp1] at h
            | some p1 =>
              cases hp2 : ps[f2]? with
              | none => simp [rpu14PeakDef,h0,h1,h2,hp0,hp1,hp2] at h
              | some p2 =>
                have a := (hss f0 σ0 h0).2
                have b := (hss f1 σ1 h1).2
                have c := (hss f2 σ2 h2).2
                have pa := hps f0 p0 hp0
                have pb := hps f1 p1 hp1
                have pc := hps f2 p2 hp2
                have hsq : B+1≤B^2 := by
                  have hm := Nat.mul_le_mul_left B hB
                  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
                  omega
                simp [rpu14PeakDef,h0,h1,h2,hp0,hp1,hp2] at h
                subst p
                simp only [r15GradeDefRank,rpu14PeakFoldA,rptFoldZ,RptPoly.deg,
                  Nat.zero_add,Nat.max_zero]
                omega

theorem r15Grade_pow_ge {B n : Nat} (hB : 2≤B) (hn : 1≤n) : B≤B^n := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 1≤B by omega) hn

/-- Closed arithmetic recurrence: after n definitions of rank ≤ K, all
source and independent peak degrees are at most B^(K^n). -/
theorem r15Grade_table_aux (K B : Nat) (hK : 2≤K) (hB : 2≤B) :
    ∀ (ds : List RptDef) (ss out : List RptSig) (ps pout : List Rpu14PeakSig),
    (∀ d, d∈ds → r15GradeDefRank d≤K) →
    r15GradeSourcePrefix ss B → r15GradePeakPrefix ps B →
    rptCheckAux ss ds=some out → rpu14PeakCheckAux ss ps ds=some pout →
    r15GradeSourcePrefix out (B^(K^ds.length)) ∧
      r15GradePeakPrefix pout (B^(K^ds.length))
  | [],ss,out,ps,pout,hr,hs,hp,hc,hpk => by
    simp only [rptCheckAux,Option.some.injEq] at hc
    simp only [rpu14PeakCheckAux,Option.some.injEq] at hpk
    subst out pout
    simpa using And.intro hs hp
  | d::ds,ss,out,ps,pout,hr,hs,hp,hc,hpk => by
    cases hd : rptDefSig ss d with
    | none => simp [rptCheckAux,hd] at hc
    | some σ =>
      cases hpd : rpu14PeakDef ss ps d with
      | none => simp [rpu14PeakCheckAux,hd,hpd] at hpk
      | some p =>
        have hdK := hr d (List.mem_cons_self)
        have hstep := r15Grade_source_step hB hs d hd
        have hpstep := r15Grade_peak_step hB hs hp d hpd
        have hpow : B^r15GradeDefRank d≤B^K := Nat.pow_le_pow_right (by omega) hdK
        have hBB : B≤B^K := r15Grade_pow_ge hB (by omega)
        have hs' : r15GradeSourcePrefix (ss++[σ]) (B^K) := by
          intro f τ hf
          by_cases hi : f<ss.length
          · rw [List.getElem?_append_left hi] at hf
            have hh := hs f τ hf
            exact ⟨Nat.le_trans hh.1 hBB,Nat.le_trans hh.2 hBB⟩
          · rw [List.getElem?_append_right (by omega)] at hf
            have he : τ=σ := by
              cases hj : f-ss.length with
              | zero => simpa [hj] using hf.symm
              | succ j => simp [hj] at hf
            subst τ
            exact ⟨Nat.le_trans hstep.1 hpow,Nat.le_trans hstep.2 hpow⟩
        have hp' : r15GradePeakPrefix (ps++[p]) (B^K) := by
          intro f q hf
          by_cases hi : f<ps.length
          · rw [List.getElem?_append_left hi] at hf
            exact Nat.le_trans (hp f q hf) hBB
          · rw [List.getElem?_append_right (by omega)] at hf
            have he : q=p := by
              cases hj : f-ps.length with
              | zero => simpa [hj] using hf.symm
              | succ j => simp [hj] at hf
            subst q
            exact Nat.le_trans hpstep hpow
        simp only [rptCheckAux,hd] at hc
        simp only [rpu14PeakCheckAux,hd,hpd] at hpk
        have ih := r15Grade_table_aux K (B^K) hK (by omega) ds (ss++[σ]) out (ps++[p]) pout
          (fun d hd => hr d (List.mem_cons_of_mem _ hd)) hs' hp' hc hpk
        have he : (B^K)^(K^ds.length)=B^(K^(d::ds).length) := by
          rw [←Nat.pow_mul]
          simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]
        rw [he] at ih
        exact ih

theorem r15Grade_table {ds ss ps K} (hK : 2≤K)
    (hr : ∀ d, d∈ds → r15GradeDefRank d≤K)
    (hc : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps) :
    r15GradeSourcePrefix ss (2^(K^ds.length)) ∧
      r15GradePeakPrefix ps (2^(K^ds.length)) := by
  exact r15Grade_table_aux K 2 hK (by omega) ds [] ss [] ps hr
    (by intro f σ h;simp at h) (by intro f p h;simp at h) hc hp

end Tree
end TreeCalculus
