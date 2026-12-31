/-
# A fixed source-only affine upper grade for the same accepted diagonal

`r15GradeSharp_affine` bounds the actual time/output/independent source-peak
grade by C*(d+1), with explicit fixed syntax constants. The strict hierarchy
uses the unchanged repacking diagonal and original checked function classes.
The previous copying/folding, discard and compact-doubling controls remain.

Not proved here. No uniform source runtime coefficient, allocation or physical-memory
bound, optimal overhead, or aggregate integration result is claimed. The fixed
affine degree coefficient is proved; runtime value coefficients are separate.
-/
import TreeCalculus.ReflGrade15SharpFrontend

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- Same actual descriptor/repacking/stem diagonal, including all three grades. -/
theorem r15GradeSharp_bound (d : Nat) : rpu14DiagonalGrade d≤r15GradeSharpG d := by
  obtain ⟨ss,ps,σ,p,hs,hp,hf,hpf,ht,hz,hpk⟩ := r15GradeSharp_uniform d
  have hone := r15GradeSharp_G_one d
  have hrep := r15GradeSharp_repack (ss:=ss) (ps:=ps) (Γ:=[.sf,.nrm,.no])
    (di:=rpu14UBase d+15) (i:=1) rfl
  have hcall := r15GradeSharp_call0 hf hpf ht hz hpk hrep
    (show 0≤r15GradeSharpG d from Nat.zero_le _) hone (Nat.le_of_eq (Nat.mul_one _))
  have hbody : r15GradeSharpN ss ps [.sf,.nrm,.no] (rpu14DiagonalFO d 1)
      (r15GradeSharpG d) (r15GradeSharpG d) (r15GradeSharpG d) := r15GradeSharp_n_stem hcall
  obtain ⟨τ,q,hτ,hq,hτc,hτt,hτz,hqd⟩ := r15GradeSharp_plain hbody
  have ha := r15GradeSharp_append hs hp hτ hq
  have hlen : ss.length=(rpu14UDefs rpu14AllRules d).length := (rptCheck_spec hs).1
  have hplen : ps.length=(rpu14UDefs rpu14AllRules d).length := (rpu14PeakCheck_spec hs hp).1
  have hτi : (ss++[τ])[rpu14DiagonalEntry d]?=some τ := by
    change (ss++[τ])[(rpu14UDefs rpu14AllRules d).length]?=some τ
    rw [←hlen];simpa using rpu14Reloc_get ss [τ] 0
  have hqi : (ps++[q])[rpu14DiagonalEntry d]?=some q := by
    change (ps++[q])[(rpu14UDefs rpu14AllRules d).length]?=some q
    rw [←hplen];simpa using rpu14Reloc_get ps [q] 0
  have hss : rpu14DiagonalSigs d=ss++[τ] :=
    Option.some.inj ((rpu14Diagonal_analysis d).1.symm.trans ha.1)
  have hps : rpu14DiagonalPeaks d=ps++[q] :=
    Option.some.inj ((rpu14Diagonal_peak_analysis d).1.symm.trans ha.2)
  have hsig : rpu14DiagonalSig d=τ := by
    have hh := (rpu14Diagonal_analysis d).2
    rw [hss] at hh
    exact Option.some.inj (hh.symm.trans hτi)
  have hpeak : rpu14DiagonalPeak d=q := by
    have hh := (rpu14Diagonal_peak_analysis d).2
    rw [hps] at hh
    exact Option.some.inj (hh.symm.trans hqi)
  unfold rpu14DiagonalGrade rpu14SourceGrade
  rw [hsig,hpeak]
  exact Nat.max_le.mpr ⟨hone,Nat.max_le.mpr ⟨hτt,Nat.max_le.mpr ⟨hτz,
    Nat.le_trans hqd (Nat.max_le.mpr ⟨Nat.le_refl _,hone⟩)⟩⟩⟩

/-- Explicit fixed, checker-independent coefficient multiplying d+1. -/
theorem r15GradeSharp_affine (d : Nat) :
    rpu14DiagonalGrade d≤r15GradeSharpC*(d+1) := r15GradeSharp_bound d

theorem r15GradeSharp_hierarchy_strict (d : Nat) :
    d<r15GradeSharpG d ∧
    (∀ F, rpu14FunctionClass d F → rpu14FunctionClass (r15GradeSharpG d) F) ∧
    ∃ F, rpu14FunctionClass (r15GradeSharpG d) F ∧ ¬rpu14FunctionClass d F := by
  have hu := rpu14FunctionClass_mono (r15GradeSharp_bound d) (rpu14Hierarchy_upper d)
  have hn := rpu14Hierarchy_not_lower d
  have hd : d<r15GradeSharpG d := by
    apply Nat.lt_of_not_ge
    intro h
    exact hn (rpu14FunctionClass_mono h hu)
  exact ⟨hd,fun _ hf => rpu14FunctionClass_mono (Nat.le_of_lt hd) hf,
    rpu14DiagonalGraph d,hu,hn⟩

/-- The affine tier contains the same actual copying and structural fold graphs. -/
theorem r15GradeSharp_copy_fold (d : Nat) :
    rpu14FunctionClass (r15GradeSharpG d) (fun x r => r=fork x x) ∧
    rpu14FunctionClass (r15GradeSharpG d) (fun x r => r=num x.size) := by
  have hg := r15GradeSharp_G_one d
  rcases rpu14Vertical_resources with ⟨hc,hf,hp,hpf,hσ,hσf,hpk,hpkf,hr,hrf⟩
  have hcopy : rpu14FunctionClass 1 (fun x r => r=fork x x) := by
    refine ⟨rpu14VerticalCopyDefs,rpu14VerticalCopySigs,rpu14VerticalCopyPeaks,0,
      rpu14VerticalCopySig,rpu14VerticalCopyPeak,hc,hp,hσ,hpk,rpu14Resource_grade_le hr,?_⟩
    intro x r
    have he := (rpt_eval_iff hc
      (show rpu14VerticalCopyDefs[0]?=some (.plain (.fork (.var 1) (.var 1))) from rfl)
      (fork x leaf) (fork x x)).1 (rpu14VerticalCopy_run x leaf)
    exact ⟨fun hh => hh.symm ▸ he,fun hh => hh.det he⟩
  have hfold : rpu14FunctionClass 1 (fun x r => r=num x.size) := by
    refine ⟨rpu14VerticalFoldDefs,rpu14VerticalFoldSigs,rpu14VerticalFoldPeaks,2,
      rpu14VerticalFoldSig,rpu14VerticalFoldPeak,hf,hpf,hσf,hpkf,rpu14Resource_grade_le hrf,?_⟩
    intro x r
    have he := (rpt_eval_iff hf
      (show rpu14VerticalFoldDefs[2]?=some (.plain rpu14VerticalFoldOut) from rfl)
      (fork x leaf) (num x.size)).1 (rpu14VerticalFold_run x leaf)
    exact ⟨fun hh => hh.symm ▸ he,fun hh => hh.det he⟩
  exact ⟨rpu14FunctionClass_mono hg hcopy,rpu14FunctionClass_mono hg hfold⟩

/-- Comparison arithmetic is proved with a genuinely variable affine coefficient. -/
theorem r15GradeSharp_compare_symbolic (K C A d : Nat) (hK : 2≤K) (hC : A≤d+1) :
    A*(d+1)<2^(K^(3*d+C)) := by
  have hlin : A*(d+1)≤(d+1)*(d+1) := Nat.mul_le_mul_right (d+1) hC
  have hp := rpu14Two_pow d
  have hsq : (d+1)*(d+1)≤2^(2*d) := by
    have hh := Nat.mul_le_mul hp hp
    have he : d+d=2*d := by omega
    simpa only [←Nat.pow_add,he] using hh
  have hwidth : 2*d+1≤K^(3*d+C) := by
    have h1 := rpu14Two_pow (3*d+C)
    have h2 : 2^(3*d+C)≤K^(3*d+C) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  have hstep : 2^(2*d)<2^(2*d+1) := by
    have hpos : 0<2^(2*d) := Nat.pow_pos (by omega)
    simp only [Nat.pow_succ];omega
  exact Nat.lt_of_le_of_lt hlin (Nat.lt_of_le_of_lt hsq
    (Nat.lt_of_lt_of_le hstep (Nat.pow_le_pow_right (by omega) hwidth)))


/-- A nonvacuous explicit improvement comparison for sufficiently large d. -/
theorem r15GradeSharp_improves (d : Nat) (hC : r15GradeSharpC≤d+1) :
    r15GradeSharpG d<r15GradeG d :=
  r15GradeSharp_compare_symbolic r15GradeK r15GradeC r15GradeSharpC d
    (Nat.le_trans (by decide : 2≤3) r15Grade_K_large) hC

/-- Explicit inhabited threshold for comparison with the previous huge bound. -/
theorem r15GradeSharp_improvement_witness :
    r15GradeSharpG r15GradeSharpC<r15GradeG r15GradeSharpC :=
  r15GradeSharp_improves r15GradeSharpC (Nat.le_succ _)

end Tree
end TreeCalculus
