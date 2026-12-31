/-
# Controls for the closed full-grade hierarchy

The same accepted interpreter still copies and folds. Compact programs with
time/output degree zero retain their exponential output/allowance obstruction. The discard
control evaluates a duplicate normal scrutinee and returns leaf: its actual
output degree is zero while its independently checked peak degree is one.

Not proved here. No uniform coefficient claim or sharp interpreter overhead
is asserted.
-/
import TreeCalculus.ReflGrade15Bound
import TreeCalculus.ReflPolyUniformCertAllExamples
import TreeCalculus.ReflPolyUniformObstruction

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- A literal checked source whose evaluated duplicate is then discarded. -/
def r15GradeDiscardFO : FO := .case (.fork (.var 1) (.var 1)) .leaf .leaf .leaf

def r15GradeDiscardDefs : List RptDef := [.plain r15GradeDiscardFO]

/-- Exact source/peak checker comparison, not a semantic output estimate. -/
theorem r15Grade_discard_degrees :
    (rptDefSig [] (.plain r15GradeDiscardFO)).map (fun σ => σ.sz.deg)=some 0 ∧
    (rpu14PeakDef [] [] (.plain r15GradeDiscardFO)).map (fun p => p.normal.deg)=some 1 := by
  decide +kernel

/-- The duplicate is genuinely evaluated before leaf is returned. -/
theorem r15Grade_discard_trace (P : List FO) (n s : Tree) :
    gcRunC P [s,n,fork n s] r15GradeDiscardFO leaf 5 505 :=
  .caseFork (.fork (.var rfl) (.var rfl)) .leaf

/-- Expanded temporary output is charged even though the final output is leaf. -/
theorem r15Grade_discard_copy (P : List FO) (n s : Tree) :
    gcRunC P [s,n,fork n s] (.fork (.var 1) (.var 1)) (fork n n) 3 79 ∧
    (fork n n).size=2*n.size+1 := by
  constructor
  · exact .fork (.var rfl) (.var rfl)
  · simp only [size];omega

/-- A constant output cannot fund the retained nonconstant input environment. -/
theorem r15Grade_discard_not_output_bound (n s : Tree) :
    ¬rpu14SourceCovered (r15Grade_discard_trace [] n s) leaf.size := by
  intro h
  have he := rpu14BoundedRun_env h
  simp only [encEnv,size] at he
  omega

/-- Nonvacuity at the closed upper tier: both distinct copying/folding codes
are in the same tier used by the explicit hierarchy above. -/
theorem r15Grade_copy_fold_upper (d : Nat) :
    rpu14FunctionClass (r15GradeG d) (fun x r => r=fork x x) ∧
    rpu14FunctionClass (r15GradeG d) (fun x r => r=num x.size) := by
  have hg : 1≤r15GradeG d := by
    have hh := (r15Grade_hierarchy_strict d).1
    omega
  rcases rpu14Vertical_resources with ⟨hc,hf,hp,hpf,hσ,hσf,hpk,hpkf,hr,hrf⟩
  have hcopy : rpu14FunctionClass 1 (fun x r => r=fork x x) := by
    refine ⟨rpu14VerticalCopyDefs,rpu14VerticalCopySigs,rpu14VerticalCopyPeaks,0,
      rpu14VerticalCopySig,rpu14VerticalCopyPeak,hc,hp,hσ,hpk,rpu14Resource_grade_le hr,?_⟩
    intro x r
    have he := (rpt_eval_iff hc
      (show rpu14VerticalCopyDefs[0]?=some (.plain (.fork (.var 1) (.var 1))) from rfl)
      (fork x leaf) (fork x x)).1
      (rpu14VerticalCopy_run x leaf)
    exact ⟨fun hh => hh.symm ▸ he,fun hh => hh.det he⟩
  have hfold : rpu14FunctionClass 1 (fun x r => r=num x.size) := by
    refine ⟨rpu14VerticalFoldDefs,rpu14VerticalFoldSigs,rpu14VerticalFoldPeaks,2,
      rpu14VerticalFoldSig,rpu14VerticalFoldPeak,hf,hpf,hσf,hpkf,rpu14Resource_grade_le hrf,?_⟩
    intro x r
    have he := (rpt_eval_iff hf
      (show rpu14VerticalFoldDefs[2]?=some (.plain rpu14VerticalFoldOut) from rfl)
      (fork x leaf) (num x.size)).1
      (rpu14VerticalFold_run x leaf)
    exact ⟨fun hh => hh.symm ▸ he,fun hh => hh.det he⟩
  exact ⟨rpu14FunctionClass_mono hg hcopy,rpu14FunctionClass_mono hg hfold⟩

/-- Constant degree does not control coefficients or expanded output. -/
theorem r15Grade_doubling_control (A k : Nat) :
    (∀ n, (rpu14DoubleSig n).st.deg=0 ∧ (rpu14DoubleSig n).sz.deg=0) ∧
    (∀ n, (rpu14DoubleOutput n).size+1=2^(n+1)) ∧
    ∃ n, A*((rpu14DefsCode (rpu14DoubleDefs n)).size+1)^k<(rpu14DoubleOutput n).size :=
  ⟨fun n => ⟨(rpu14Double_degree n).1,(rpu14Double_degree n).2.1⟩,
    rpu14Double_output_size,rpu14Source_obstruction A k⟩

/-- Descriptor allowance padding remains necessary at every proposed tier. -/
theorem r15Grade_doubling_reject (i C d : Nat) (certificate F x : Tree)
    (hC : C<rptW (rptProg (rpu14DoubleDefs i))*rpu14DoubleStep i+18) :
    rpu14UAccept rpu14AllRules (r15GradeG d)
      (rpu14VerticalInput certificate (rpu14DefsCode (rpu14DoubleDefs i))
        (num i) (num C) F x)=false :=
  rpu14All_double_small i C (r15GradeG d) certificate F x hC

end Tree
end TreeCalculus
