/-
# Fixed source-syntax envelopes for actual normal terms and predicates

The equality/decoder source and peak signatures are bounded independently.
Their callers use the fixed syntax envelope, even in a prefix containing a
higher-degree clock. Field projection and six-field repacking retain output
degree one, independently of descriptor sizes and the original input size.

Not proved here. Actual U_d and diagonal composition follows separately.
-/
import TreeCalculus.ReflGrade15SharpComponents

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem r15GradeSharp_pow_one {B : Nat} (hB : 1≤B) (n : Nat) : 1≤B^n := by
  have h := Nat.pow_le_pow_right hB (Nat.zero_le n)
  simpa only [Nat.pow_zero] using h

/-- A call to a fixed entry: only the normal output Z composes with its degree. -/
theorem r15GradeSharp_call0 {ss ps Γ en σ p B T Z P Q} {f : Nat}
    (hf : ss[f]?=some σ) (hp : ps[f]?=some p)
    (ht : σ.st.deg≤B) (hz : σ.sz.deg≤B) (hpk : p.normal.deg≤B)
    (hn : r15GradeSharpN ss ps Γ en T Z P)
    (hT : T≤Q) (hP : P≤Q) (hZ : B*Z≤Q) :
    r15GradeSharpN ss ps Γ (.call f (.fork en .leaf)) Q Q Q := by
  have hh := r15GradeSharp_n_call hf hp hn (r15GradeSharp_n_leaf ss ps Γ)
  have hmt := Nat.le_trans (Nat.mul_le_mul_right Z ht) hZ
  have hmz := Nat.le_trans (Nat.mul_le_mul_right Z hz) hZ
  have hmp := Nat.le_trans (Nat.mul_le_mul_right Z hpk) hZ
  apply r15GradeSharp_n_weaken hh <;> simp only [Nat.max_zero,Nat.zero_max] <;> omega

/-- Fixed-signature term bound, with no bound assumed on other prefix entries. -/
theorem r15GradeSharp_term {ss ps D DP B} {di : Nat} (hB : 2≤B)
    (hd : ss[di]?=some D) (hdp : ps[di]?=some DP)
    (ht : D.st.deg≤B) (hz : D.sz.deg≤B) (hp : DP.normal.deg≤B)
    (t : Rpu14CertTerm) : ∀ {Γ} {i : Nat}, Γ[i]?=some .nrm →
    r15GradeSharpN ss ps Γ (t.code di i)
      (B^r15GradeTermRank t) (B^r15GradeTermRank t) (B^r15GradeTermRank t) := by
  induction t with
  | input =>
    intro Γ i hi
    apply r15GradeSharp_n_weaken (r15GradeSharp_n_var hi) <;>
      simp only [r15GradeTermRank,Nat.pow_one] <;> omega
  | literal t =>
    intro Γ i hi
    apply r15GradeSharp_n_weaken (r15GradeSharp_n_literal ss ps Γ t) <;> exact Nat.zero_le _
  | stem t ih => intro Γ i hi;exact r15GradeSharp_n_stem (ih hi)
  | fork a b ia ib =>
    intro Γ i hi
    have h1 : B^r15GradeTermRank a≤B^r15GradeTermRank (.fork a b) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : B^r15GradeTermRank b≤B^r15GradeTermRank (.fork a b) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    apply r15GradeSharp_n_weaken (r15GradeSharp_n_fork (ia hi) (ib hi)) <;> omega
  | proj m t ih =>
    intro Γ i hi
    have hh := r15GradeSharp_n_proj (ih hi) m
    have hone := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradeTermRank t)
    have hm : B^r15GradeTermRank t≤B^r15GradeTermRank (.proj m t) := by
      apply Nat.pow_le_pow_right (by omega)
      cases m <;> simp only [r15GradeTermRank] <;> omega
    apply r15GradeSharp_n_weaken hh <;> omega
  | decode t ih =>
    intro Γ i hi
    have hbase : B^r15GradeTermRank t≤B*(B^r15GradeTermRank t) := by
      simpa using Nat.mul_le_mul_right (B^r15GradeTermRank t) (show 1≤B by omega)
    have hh := r15GradeSharp_call0 hd hdp ht hz hp (ih hi) hbase hbase (Nat.le_refl _)
    have hpow : B*(B^r15GradeTermRank t)≤B^r15GradeTermRank (.decode t) := by
      rw [Nat.mul_comm,←Nat.pow_succ]
      apply Nat.pow_le_pow_right (by omega)
      simp only [r15GradeTermRank];omega
    exact r15GradeSharp_n_weaken hh hpow hpow hpow

/-- Predicate envelopes use only fixed equality and decoder foreign lookups. -/
theorem r15GradeSharp_pred {ss ps E D EP DP B} {ei di : Nat} (hB : 2≤B)
    (he : ss[ei]?=some E) (hd : ss[di]?=some D)
    (hep : ps[ei]?=some EP) (hdp : ps[di]?=some DP)
    (het : E.st.deg≤B) (hez : E.sz.deg≤B) (hepk : EP.normal.deg≤B)
    (hdt : D.st.deg≤B) (hdz : D.sz.deg≤B) (hdpk : DP.normal.deg≤B)
    (p : Rpu14CertPred) : ∀ {Γ} {i : Nat}, Γ[i]?=some .nrm →
    r15GradeSharpN ss ps Γ (p.code ei di i)
      (B^r15GradePredRank p) (B^r15GradePredRank p) (B^r15GradePredRank p) := by
  induction p with
  | equal a b =>
    intro Γ i hi
    let U := B^(max (max (r15GradeTermRank a) (r15GradeTermRank b)) 1)
    have ha := r15GradeSharp_term hB hd hdp hdt hdz hdpk a hi
    have hb := r15GradeSharp_term hB hd hdp hdt hdz hdpk b hi
    have hpa : B^r15GradeTermRank a≤U := Nat.pow_le_pow_right (by omega) (by omega)
    have hpb : B^r15GradeTermRank b≤U := Nat.pow_le_pow_right (by omega) (by omega)
    have harg : r15GradeSharpN ss ps Γ
        (.fork (a.code di i) (b.code di i)) U U U := by
      apply r15GradeSharp_n_weaken (r15GradeSharp_n_fork ha hb) <;> omega
    have hU : U≤B*U := by simpa using Nat.mul_le_mul_right U (show 1≤B by omega)
    have hh := r15GradeSharp_call0 he hep het hez hepk harg hU hU (Nat.le_refl _)
    simpa only [Rpu14CertPred.code,r15GradePredRank,U,Nat.pow_succ,Nat.mul_comm] using hh
  | conj p q ip iq =>
    intro Γ i hi
    have hp := ip hi
    have hq := iq (Γ:=.nrm::Γ) (i:=i+1) (by simpa using hi)
    have hone := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradePredRank p)
    have htwo := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradePredRank q)
    have hl0 := r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps Γ)
      (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q))
    have hl2 := r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps (.nrm::.nrm::Γ))
      (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q))
    have hh := r15GradeSharp_n_case_uniform hone htwo hp hl0 hq hl2
    have hpow : (B^r15GradePredRank p)*(B^r15GradePredRank q)≤B^r15GradePredRank (.conj p q) := by
      rw [←Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      simp only [r15GradePredRank];omega
    exact r15GradeSharp_n_weaken hh hpow hpow hpow
  | disj p q ip iq =>
    intro Γ i hi
    have hp := ip hi;have hq := iq hi
    have hone := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradePredRank p)
    have htwo := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradePredRank q)
    have hl1 := r15GradeSharp_n_weaken
      (r15GradeSharp_n_stem (r15GradeSharp_n_leaf ss ps (.nrm::Γ)))
      (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q))
    have hl2 := r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps (.nrm::.nrm::Γ))
      (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q)) (Nat.zero_le (B^r15GradePredRank q))
    have hh := r15GradeSharp_n_case_uniform hone htwo hp hq hl1 hl2
    have hpow : (B^r15GradePredRank p)*(B^r15GradePredRank q)≤B^r15GradePredRank (.disj p q) := by
      rw [←Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      simp only [r15GradePredRank];omega
    exact r15GradeSharp_n_weaken hh hpow hpow hpow
  | neg p ip =>
    intro Γ i hi
    have hone := r15GradeSharp_pow_one (show 1≤B by omega) (r15GradePredRank p)
    have hl0 := r15GradeSharp_n_weaken
      (r15GradeSharp_n_stem (r15GradeSharp_n_leaf ss ps Γ))
      (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
    have hl1 := r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps (.nrm::Γ))
      (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
    have hl2 := r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps (.nrm::.nrm::Γ))
      (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
    have hh := r15GradeSharp_n_case_uniform hone (show 1≤B by omega) (ip hi) hl0 hl1 hl2
    simpa only [Rpu14CertPred.code,r15GradePredRank,Nat.pow_succ] using hh

/-- Pure projections are degree one even in a high-degree foreign table. -/
theorem r15GradeSharp_frameAt {ss ps Γ} {di i : Nat} (j : Nat) : ∀ t,
    r15GradeSharpN ss ps Γ (Rpu14CertTerm.code di i t) 0 1 1 →
    r15GradeSharpN ss ps Γ ((rpu14FrameTermAt j t).code di i) 0 1 1 := by
  induction j with
  | zero =>
    intro t ht
    simpa [rpu14FrameTermAt,Rpu14CertTerm.code] using
      r15GradeSharp_n_proj (r15GradeSharp_n_proj ht .fst) .snd
  | succ j ih =>
    intro t ht
    apply ih (.proj .snd t)
    simpa [Rpu14CertTerm.code] using r15GradeSharp_n_proj ht .snd

theorem r15GradeSharp_field {ss ps Γ} {di i : Nat} (hi : Γ[i]?=some .nrm) (j : Nat) :
    r15GradeSharpN ss ps Γ ((rpu14UField j).code di i) 0 1 1 := by
  apply r15GradeSharp_frameAt j .input
  exact r15GradeSharp_n_weaken (r15GradeSharp_n_var hi) (Nat.le_refl _) (Nat.le_refl _) (by omega)

theorem r15GradeSharp_frame {ss ps Γ} {di i : Nat} : ∀ ts : List Rpu14CertTerm,
    (∀ t, t∈ts → r15GradeSharpN ss ps Γ (t.code di i) 0 1 1) →
    r15GradeSharpN ss ps Γ ((rpu14FrameTerm ts).code di i) 0 1 1
  | [],h => r15GradeSharp_n_weaken (r15GradeSharp_n_literal ss ps Γ leaf)
      (Nat.le_refl _) (by omega) (by omega)
  | t::ts,h => by
    have ht := h t (List.mem_cons_self)
    have hts := r15GradeSharp_frame ts (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simpa [rpu14FrameTerm,Rpu14CertTerm.code] using
      r15GradeSharp_n_fork (r15GradeSharp_n_fork (r15GradeSharp_n_literal ss ps Γ leaf) ht) hts

theorem r15GradeSharp_repack {ss ps Γ} {di i : Nat} (hi : Γ[i]?=some .nrm) :
    r15GradeSharpN ss ps Γ (rpu14DiagonalRepackTerm.code di i) 0 1 1 := by
  apply r15GradeSharp_frame
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact r15GradeSharp_field hi 0
  · exact r15GradeSharp_field hi 1
  · exact r15GradeSharp_field hi 2
  · exact r15GradeSharp_field hi 3
  · exact r15GradeSharp_field hi 4
  · exact r15GradeSharp_n_weaken (r15GradeSharp_n_var hi) (Nat.le_refl _) (Nat.le_refl _) (by omega)

end Tree
end TreeCalculus
