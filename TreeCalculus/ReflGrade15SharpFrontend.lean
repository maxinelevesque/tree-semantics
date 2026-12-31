/-
# Affine full-degree composition for the actual interpreter frontend

Only fixed validator/root output factors occur as case scrutinees. The
clock's output degree d+1 and independent affine peak feed the fixed backend
without multiplying two variable factors. Fixed source-syntax reserves bound
all foreign time/output and independent peak signatures separately.

Not proved here. Final repacking diagonal and strictness are in SharpBound.
-/
import TreeCalculus.ReflGrade15SharpTerms

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- Fixed root syntax, with the fixed decoder/equality reserve. -/
noncomputable def r15GradeSharpR : Nat := r15GradeSharpB ^ r15GradePredRank (rpu14URootPred 0)

/-- Fixed explicit source-only affine coefficient; no checker is evaluated. -/
noncomputable def r15GradeSharpC : Nat := r15GradeSharpB*r15GradeSharpR*r15GradeSharpB

noncomputable def r15GradeSharpG (d : Nat) : Nat := r15GradeSharpC*(d+1)

/-- Generic algebra, proved before specializing to the fixed large constants. -/
theorem r15GradeSharp_product_power (B S : Nat) : B*(B^S)*B=B^(S+2) := by
  simp only [Nat.pow_succ]
  ac_rfl

theorem r15GradeSharp_closed_symbolic (K C S : Nat) :
    (2^(K^C))*((2^(K^C))^S)*(2^(K^C))=2^((K^C)*(S+2)) := by
  rw [r15GradeSharp_product_power,←Nat.pow_mul]

theorem r15GradeSharp_closed_reserve (K C S B : Nat) (hB : B=2^(K^C)) :
    B*(B^S)*B=2^((K^C)*(S+2)) :=
  (congrArg (fun b : Nat => b*(b^S)*b) hB).trans
    (r15GradeSharp_closed_symbolic K C S)

/-- Completely arithmetic form: K and the root rank contain only fixed syntax. -/
theorem r15GradeSharpC_closed : r15GradeSharpC=
    2^((r15GradeK^35)*(r15GradePredRank (rpu14URootPred 0)+2)) := by
  have h := r15GradeSharp_closed_reserve r15GradeK r15GradeC
    (r15GradePredRank (rpu14URootPred 0)) r15GradeSharpB r15GradeSharp_B_def
  exact h.trans (congrArg
    (fun c => 2^((r15GradeK^c)*(r15GradePredRank (rpu14URootPred 0)+2))) r15Grade_C_exact)

theorem r15GradeSharp_positive : 1≤r15GradeSharpR ∧ 1≤r15GradeSharpC := by
  have hB : 1≤r15GradeSharpB := Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two
  have hR : 1≤r15GradeSharpR := r15GradeSharp_pow_one hB _
  exact ⟨hR,r15GradeSharp_one_product (r15GradeSharp_one_product hB hR) hB⟩

theorem r15GradeSharp_succ_one (d : Nat) : 1≤d+1 := Nat.succ_le_succ (Nat.zero_le d)

theorem r15GradeSharp_G_one (d : Nat) : 1≤r15GradeSharpG d :=
  r15GradeSharp_one_product r15GradeSharp_positive.2 (r15GradeSharp_succ_one d)

theorem r15GradeSharp_same_bound {ss ps Γ e A B}
    (h : r15GradeSharpN ss ps Γ e A A A) (he : A=B) : r15GradeSharpN ss ps Γ e B B B :=
  he ▸ h

theorem r15GradeSharp_clock_arith (t z p n Q : Nat)
    (ht : t=n) (hz : z=n) (hQ : 1≤Q) (hp : p≤Q) :
    max (max (max 0 0) 0) (t*max 1 1)≤n ∧ max (z*max 1 1) 0≤n ∧
    max (max 0 1) (max 0 (max (p*max 1 1) 0))≤Q := by
  simp only [Nat.max_self,Nat.max_zero,Nat.zero_max,Nat.mul_one,ht,hz]
  omega

theorem r15GradeSharp_argument_arith (n Q : Nat) (hn : 1≤n) (hQ : 1≤Q) :
    max n (max n (max 0 (max 0 0)))≤n ∧
    max n (max n (max 1 (max 1 0)))≤n ∧
    max Q (max Q (max 1 (max 1 0)))≤Q := by omega

theorem r15GradeSharp_input_product (B n : Nat) (hB : 1≤B) : n≤B*n := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hB

theorem r15GradeSharp_body_associate (B R n : Nat) : B*(R*(B*n))=B*R*B*n := by ac_rfl

theorem r15GradeSharp_leaf_bound (ss ps Γ Q) : r15GradeSharpN ss ps Γ .leaf Q Q Q :=
  r15GradeSharp_n_weaken (r15GradeSharp_n_leaf ss ps Γ) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem r15GradeSharp_clock_n {ss ps Γ d} {i : Nat} (hctx : r15GradeSharpCtx ss ps d)
    (hi : Γ[i]?=some .nrm) : r15GradeSharpN ss ps Γ (rpu14UClockFO d i)
      (d+1) (d+1) (r15GradeSharpB*(d+1)) := by
  obtain ⟨σc,hc,hct,hcz,he,hd,hv,hb⟩ := hctx.1
  obtain ⟨pc,hpc,hpcd,hpe,hpd,hpv,hpb⟩ := hctx.2
  have harg := r15GradeSharp_n_fork (ss:=ss) (ps:=ps) (r15GradeSharp_n_var hi)
    (r15GradeSharp_field (di:=rpu14UBase d+15) hi 3)
  have hh := r15GradeSharp_n_call hc hpc harg (r15GradeSharp_n_leaf ss ps Γ)
  have hB : 1≤r15GradeSharpB := Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two
  have hpos := r15GradeSharp_one_product hB (r15GradeSharp_succ_one d)
  have ha := r15GradeSharp_clock_arith _ _ _ (d+1) (r15GradeSharpB*(d+1)) hct hcz hpos hpcd
  exact r15GradeSharp_n_weaken hh ha.1 ha.2.1 ha.2.2

theorem r15GradeSharp_backend_n {ss ps Γ d} {i : Nat} (hctx : r15GradeSharpCtx ss ps d)
    (hi : Γ[i]?=some .nrm) : r15GradeSharpN ss ps Γ (rpu14UBackendFO d i)
      (r15GradeSharpB*(d+1)) (r15GradeSharpB*(d+1)) (r15GradeSharpB*(d+1)) := by
  obtain ⟨σc,hc,hct,hcz,he,hd,hv,hb⟩ := hctx.1
  obtain ⟨pc,hpc,hpcd,hpe,hpd,hpv,hpb⟩ := hctx.2
  rcases r15GradeSharp_fixed_degrees with ⟨eT,eZ,dT,dZ,vT,vZ,bT,bZ,pe,pd,pv,pb⟩
  have hclock := r15GradeSharp_clock_n hctx hi
  have harg := r15GradeSharp_n_fork hclock (r15GradeSharp_n_fork hclock
    (r15GradeSharp_n_fork (r15GradeSharp_field (di:=rpu14UBase d+15) hi 4)
      (r15GradeSharp_n_fork (r15GradeSharp_field (di:=rpu14UBase d+15) hi 5)
        (r15GradeSharp_n_leaf ss ps Γ))))
  have hB : 1≤r15GradeSharpB := Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two
  have hone := r15GradeSharp_one_product hB (r15GradeSharp_succ_one d)
  have hinput := r15GradeSharp_input_product r15GradeSharpB (d+1) hB
  have ha := r15GradeSharp_argument_arith (d+1) (r15GradeSharpB*(d+1))
    (r15GradeSharp_succ_one d) hone
  have harg' := r15GradeSharp_n_weaken harg ha.1 ha.2.1 ha.2.2
  exact r15GradeSharp_call0 hb hpb bT bZ pb harg' hinput (Nat.le_refl _) (Nat.le_refl _)

theorem r15GradeSharp_check_n {ss ps Γ d} {i : Nat} (hctx : r15GradeSharpCtx ss ps d)
    (hi : Γ[i]?=some .nrm) : r15GradeSharpN ss ps Γ (rpu14UCheckFO d i)
      r15GradeSharpB r15GradeSharpB r15GradeSharpB := by
  obtain ⟨σc,hc,hct,hcz,he,hd,hv,hb⟩ := hctx.1
  obtain ⟨pc,hpc,hpcd,hpe,hpd,hpv,hpb⟩ := hctx.2
  rcases r15GradeSharp_fixed_degrees with ⟨eT,eZ,dT,dZ,vT,vZ,bT,bZ,pe,pd,pv,pb⟩
  have hB : 1≤r15GradeSharpB := Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two
  exact r15GradeSharp_call0 hv hpv vT vZ pv
    (r15GradeSharp_field (di:=rpu14UBase d+15) hi 0) (Nat.zero_le _) hB
    (Nat.le_of_eq (Nat.mul_one _))

theorem r15GradeSharp_root_n {ss ps Γ d} {i : Nat} (hctx : r15GradeSharpCtx ss ps d)
    (hi : Γ[i]?=some .nrm) :
    r15GradeSharpN ss ps Γ ((rpu14URootPred d).code (rpu14UBase d+7) (rpu14UBase d+15) i)
      r15GradeSharpR r15GradeSharpR r15GradeSharpR := by
  obtain ⟨σc,hc,hct,hcz,he,hd,hv,hb⟩ := hctx.1
  obtain ⟨pc,hpc,hpcd,hpe,hpd,hpv,hpb⟩ := hctx.2
  rcases r15GradeSharp_fixed_degrees with ⟨eT,eZ,dT,dZ,vT,vZ,bT,bZ,pe,pd,pv,pb⟩
  have hh := r15GradeSharp_pred r15GradeSharp_B_two he hd hpe hpd
    eT eZ pe dT dZ pd (rpu14URootPred d) hi
  exact r15GradeSharp_same_bound hh (congrArg
    (fun n => r15GradeSharpB^n) (r15Grade_root_rank d))

/-- Affine in all three degrees, not just in the source time exponent. -/
theorem r15GradeSharp_body_n {ss ps Γ d} {i : Nat} (hctx : r15GradeSharpCtx ss ps d)
    (hi : Γ[i]?=some .nrm) : r15GradeSharpN ss ps Γ (rpu14UBodyAt d i)
      (r15GradeSharpG d) (r15GradeSharpG d) (r15GradeSharpG d) := by
  have hB : 1≤r15GradeSharpB := Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two
  have hR := r15GradeSharp_positive.1
  have hBE := r15GradeSharp_one_product hB (r15GradeSharp_succ_one d)
  have hRBE := r15GradeSharp_one_product hR hBE
  have hi1 : (.nrm::Γ)[i+1]?=some .nrm := by simpa using hi
  have hi2 : (.nrm::.nrm::Γ)[i+2]?=some .nrm := by simpa using hi
  have hinner := r15GradeSharp_n_case_uniform hR hBE (r15GradeSharp_root_n hctx hi1)
    (r15GradeSharp_leaf_bound ss ps (.nrm::Γ) (r15GradeSharpB*(d+1)))
    (r15GradeSharp_backend_n hctx hi2)
    (r15GradeSharp_leaf_bound ss ps (.nrm::.nrm::.nrm::Γ) (r15GradeSharpB*(d+1)))
  have hwhole := r15GradeSharp_n_case_uniform hB hRBE
    (r15GradeSharp_check_n hctx hi)
    (r15GradeSharp_leaf_bound ss ps Γ (r15GradeSharpR*(r15GradeSharpB*(d+1)))) hinner
    (r15GradeSharp_leaf_bound ss ps (.nrm::.nrm::Γ) (r15GradeSharpR*(r15GradeSharpB*(d+1))))
  exact r15GradeSharp_same_bound hwhole
    (r15GradeSharp_body_associate r15GradeSharpB r15GradeSharpR (d+1))

/-- Actual complete table and actual U-entry lookups, including retained input. -/
theorem r15GradeSharp_uniform (d : Nat) : ∃ ss ps σ p,
    rptCheck (rpu14UDefs rpu14AllRules d)=some ss ∧
    rpu14PeakCheck (rpu14UDefs rpu14AllRules d)=some ps ∧
    ss[rpu14UEntry rpu14AllRules d]?=some σ ∧ ps[rpu14UEntry rpu14AllRules d]?=some p ∧
    σ.st.deg≤r15GradeSharpG d ∧ σ.sz.deg≤r15GradeSharpG d ∧ p.normal.deg≤r15GradeSharpG d := by
  obtain ⟨ss,ps,hs,hp,hctx⟩ := r15GradeSharp_core d
  have hbody := r15GradeSharp_body_n hctx (Γ:=[.sf,.nrm,.no]) (i:=1) rfl
  obtain ⟨σ,p,hσ,hpdef,hc,ht,hz,hpk⟩ := r15GradeSharp_plain hbody
  have ha := r15GradeSharp_append hs hp hσ hpdef
  have hlen : ss.length=(rpu14UCore rpu14AllRules d).length := (rptCheck_spec hs).1
  have hplen : ps.length=(rpu14UCore rpu14AllRules d).length := (rpu14PeakCheck_spec hs hp).1
  refine ⟨ss++[σ],ps++[p],σ,p,ha.1,ha.2,?_,?_,ht,hz,?_⟩
  · change (ss++[σ])[(rpu14UCore rpu14AllRules d).length]?=some σ
    rw [←hlen];simpa using rpu14Reloc_get ss [σ] 0
  · change (ps++[p])[(rpu14UCore rpu14AllRules d).length]?=some p
    rw [←hplen];simpa using rpu14Reloc_get ps [p] 0
  · exact Nat.le_trans hpk (Nat.max_le.mpr ⟨Nat.le_refl _,r15GradeSharp_G_one d⟩)

end Tree
end TreeCalculus
