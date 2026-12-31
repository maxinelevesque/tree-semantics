/-
# Actual source composition of descriptor production and certified execution

The generated entry constructs its descriptor with `rppEmitFO`, then calls
the actual original interpreter entry in the same source table. Source and
independent peak analyses are derived for this concrete appended body.
`rppReflect_grade` shows that emitting any fixed descriptor prefix adds no
full-grade overhead above that interpreter, including its retained peak.

Not proved here. The host compiler/certificate constructor is not a uniform
runtime source-taking compiler. Runtime value coefficients may depend on all
expanded literal fields. No optimal interpreter tier or physical-memory
bound is asserted. Quantitative composition is in ReflPolyPushReflectCost.
-/
import TreeCalculus.ReflPolyPushMachineCertificate
import TreeCalculus.ReflGrade15SharpBound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def rppReflectFO (fields : List Tree) (d : Nat) : FO :=
  .call (rpu14UEntry rpu14AllRules d) (.fork (rppEmitFO fields) .leaf)

def rppReflectDefs (fields : List Tree) (d : Nat) : List RptDef :=
  rpu14UDefs rpu14AllRules d ++ [.plain (rppReflectFO fields d)]

def rppReflectEntry (d : Nat) : Nat := (rpu14UDefs rpu14AllRules d).length

def rppReflectTree (fields : List Tree) (d : Nat) : Tree :=
  fxEntry (rptProg (rppReflectDefs fields d)) (rppReflectEntry d)

def rppUniformPeak (d : Nat) : Rpu14PeakSig :=
  r15GradeSharpPeak (rpu14UDefs rpu14AllRules d) (rpu14UEntry rpu14AllRules d)

def rppUniformGrade (d : Nat) : Nat :=
  rpu14SourceGrade (rpu14USig rpu14AllRules d) (rppUniformPeak d)

theorem rppReflect_emit_normal (ss : List RptSig) (ps : List Rpu14PeakSig) (fields : List Tree) :
    r15GradeSharpN ss ps [.sf, .nrm, .no] (rppEmitFO fields) 0 1 0 := by
  induction fields with
  | nil =>
    exact r15GradeSharp_n_fork
      (r15GradeSharp_n_fork (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
        (r15GradeSharp_n_var (i := 1) rfl))
      (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
  | cons t ts ih =>
    exact r15GradeSharp_n_fork
      (r15GradeSharp_n_fork (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
        (r15GradeSharp_n_literal ss ps [.sf, .nrm, .no] t)) ih

theorem rppUniform_peak (d : Nat) :
    rpu14PeakCheck (rpu14UDefs rpu14AllRules d) =
        some (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d)) ∧
      (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d))[rpu14UEntry rpu14AllRules d]? =
        some (rppUniformPeak d) :=
  ⟨r15GradeSharp_peaks_checked (rpu14U_analysis rpu14AllRules d).1,
    r15GradeSharp_peak_entry (rpu14U_analysis rpu14AllRules d).1 (rpu14U_analysis rpu14AllRules d).2⟩

theorem rppReflect_body_analysis (fields : List Tree) (d : Nat) :
    r15GradeSharpN (rpu14USigs rpu14AllRules d)
      (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d)) [.sf, .nrm, .no]
      (rppReflectFO fields d) (rpu14USig rpu14AllRules d).st.deg
      (rpu14USig rpu14AllRules d).sz.deg (rppUniformPeak d).normal.deg := by
  have hh := r15GradeSharp_n_call (rpu14U_analysis rpu14AllRules d).2 (rppUniform_peak d).2
    (rppReflect_emit_normal (rpu14USigs rpu14AllRules d)
      (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d)) fields)
    (r15GradeSharp_n_leaf (rpu14USigs rpu14AllRules d)
      (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d)) [.sf, .nrm, .no])
  simpa only [rppReflectFO, Nat.max_self, Nat.zero_max, Nat.max_zero, Nat.mul_one] using hh

theorem rppReflect_analysis (fields : List Tree) (d : Nat) : ∃ σ p,
    rptCheck (rppReflectDefs fields d) = some (rpu14USigs rpu14AllRules d ++ [σ]) ∧
      rpu14PeakCheck (rppReflectDefs fields d) =
        some (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d) ++ [p]) ∧
      rpu14SourceGrade σ p ≤ rppUniformGrade d := by
  obtain ⟨σ, p, hs, hp, _, ht, hz, hpk⟩ := r15GradeSharp_plain (rppReflect_body_analysis fields d)
  have ha := r15GradeSharp_append (rpu14U_analysis rpu14AllRules d).1 (rppUniform_peak d).1 hs hp
  refine ⟨σ, p, ha.1, ha.2, ?_⟩
  simp only [rppUniformGrade, rpu14SourceGrade]
  omega

def rppReflectSigs (fields : List Tree) (d : Nat) : List RptSig :=
  (rptCheck (rppReflectDefs fields d)).getD []

def rppReflectPeaks (fields : List Tree) (d : Nat) : List Rpu14PeakSig :=
  (rpu14PeakCheck (rppReflectDefs fields d)).getD []

def rppReflectSig (fields : List Tree) (d : Nat) : RptSig :=
  ((rppReflectSigs fields d)[rppReflectEntry d]?).getD ⟨.c 0, .c 0, 0⟩

def rppReflectPeak (fields : List Tree) (d : Nat) : Rpu14PeakSig :=
  ((rppReflectPeaks fields d)[rppReflectEntry d]?).getD ⟨.c 0, 0⟩

/-- Actual computed tables and both selected signatures, with no checker premise. -/
theorem rppReflect_checked (fields : List Tree) (d : Nat) :
    rptCheck (rppReflectDefs fields d) = some (rppReflectSigs fields d) ∧
      rpu14PeakCheck (rppReflectDefs fields d) = some (rppReflectPeaks fields d) ∧
      (rppReflectSigs fields d)[rppReflectEntry d]? = some (rppReflectSig fields d) ∧
      (rppReflectPeaks fields d)[rppReflectEntry d]? = some (rppReflectPeak fields d) ∧
      rpu14SourceGrade (rppReflectSig fields d) (rppReflectPeak fields d) ≤ rppUniformGrade d := by
  obtain ⟨σ, p, hs, hp, hg⟩ := rppReflect_analysis fields d
  have hsl := (rptCheck_spec (rpu14U_analysis rpu14AllRules d).1).1
  have hpl := (rpu14PeakCheck_spec (rpu14U_analysis rpu14AllRules d).1 (rppUniform_peak d).1).1
  have hσ : (rpu14USigs rpu14AllRules d ++ [σ])[rppReflectEntry d]? = some σ := by
    unfold rppReflectEntry
    rw [←hsl]
    simp
  have hpk : (r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d) ++ [p])[rppReflectEntry d]? = some p := by
    unfold rppReflectEntry
    rw [←hpl]
    simp
  have hss : rppReflectSigs fields d = rpu14USigs rpu14AllRules d ++ [σ] := by
    simp only [rppReflectSigs, hs, Option.getD_some]
  have hps : rppReflectPeaks fields d = r15GradeSharpPeaks (rpu14UDefs rpu14AllRules d) ++ [p] := by
    simp only [rppReflectPeaks, hp, Option.getD_some]
  have hse : rppReflectSig fields d = σ := by simp only [rppReflectSig, hss, hσ, Option.getD_some]
  have hpe : rppReflectPeak fields d = p := by simp only [rppReflectPeak, hps, hpk, Option.getD_some]
  rw [hss, hps, hse, hpe]
  exact ⟨hs, hp, hσ, hpk, hg⟩

theorem rppReflect_grade (fields : List Tree) (d : Nat) :
    rpu14SourceGrade (rppReflectSig fields d) (rppReflectPeak fields d) ≤ rppUniformGrade d :=
  (rppReflect_checked fields d).2.2.2.2

theorem rppUniform_grade_affine (d : Nat) : rppUniformGrade d ≤ r15GradeSharpG d := by
  obtain ⟨ss, ps, σ, p, hs, hp, hσ, hpk, ht, hz, hpeak⟩ := r15GradeSharp_uniform d
  have he := Option.some.inj ((rpu14U_analysis rpu14AllRules d).1.symm.trans hs)
  have hpe := Option.some.inj ((rppUniform_peak d).1.symm.trans hp)
  rw [←he] at hσ
  rw [←hpe] at hpk
  have hσe := Option.some.inj ((rpu14U_analysis rpu14AllRules d).2.symm.trans hσ)
  have hpke := Option.some.inj ((rppUniform_peak d).2.symm.trans hpk)
  rw [←hσe] at ht hz
  rw [←hpke] at hpeak
  have hone := r15GradeSharp_G_one d
  simp only [rppUniformGrade, rpu14SourceGrade]
  omega

theorem rppReflect_grade_affine (fields : List Tree) (d : Nat) :
    rpu14SourceGrade (rppReflectSig fields d) (rppReflectPeak fields d) ≤ r15GradeSharpG d :=
  Nat.le_trans (rppReflect_grade fields d) (rppUniform_grade_affine d)

theorem rppReflect_body_lookup (fields : List Tree) (d : Nat) :
    (rppReflectDefs fields d)[rppReflectEntry d]? = some (.plain (rppReflectFO fields d)) := by
  unfold rppReflectDefs rppReflectEntry
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem rppReflect_from_interpreter (fields : List Tree) (d : Nat) (x s r : Tree)
    (hu : Eval (rpu14Uniform d) (fork (rppEmitValue fields x) leaf) r) :
    Eval (rppReflectTree fields d) (fork x s) r := by
  have hb := (rpt_eval_iff (rpu14U_analysis rpu14AllRules d).1 (rpu14U_entry_lookup rpu14AllRules d)
    (fork (rppEmitValue fields x) leaf) r).2 hu
  have hb' := rpc14MachineRun_prefix [.plain (rppReflectFO fields d)] hb
  have hf := rpc14MachineProg_prefix [.plain (rppReflectFO fields d)]
    (rptProg_get (rpu14U_entry_lookup rpu14AllRules d))
  have he := rptRunC_run (rppEmit_trace (rptProg (rppReflectDefs fields d))
    [s, x, fork x s] fields x rfl)
  have hr : Run (rptProg (rppReflectDefs fields d)) [fork x s]
      ((RptDef.plain (rppReflectFO fields d)).body (rppReflectEntry d)) r :=
    .caseFork (.var rfl) (.call (.fork he .leaf) hf hb')
  exact (rpt_eval_iff (rppReflect_checked fields d).1 (rppReflect_body_lookup fields d) _ _).1 hr

/-- The emitted descriptor is the descriptor consumed by the literal U entry. -/
theorem rppReflect_eval_iff (fields : List Tree) (d : Nat) (x s r : Tree) :
    Eval (rppReflectTree fields d) (fork x s) r ↔
      Eval (rpu14Uniform d) (fork (rppEmitValue fields x) leaf) r := by
  constructor
  · intro h
    obtain ⟨r0, hu⟩ := rpt_total (rpu14U_analysis rpu14AllRules d).1
      (rpu14U_analysis rpu14AllRules d).2 (rppEmitValue fields x) leaf
    have he := h.det (rppReflect_from_interpreter fields d x s r0 hu)
    exact he.symm ▸ hu
  · exact rppReflect_from_interpreter fields d x s r

def rppMachineReflectTree (M : Rpc14WordMachine) (C d : Nat) : Tree :=
  rppReflectTree (rppMachineFields M C d) (rppMachineGrade M C d)

theorem rppMachine_reflect_iff (M : Rpc14WordMachine) (C d : Nat) (x s r : Tree) :
    Eval (rppMachineReflectTree M C d) (fork x s) r ↔
      Eval (rpc14MachineTree M C d) (fork x leaf) r :=
  (rppReflect_eval_iff (rppMachineFields M C d) (rppMachineGrade M C d) x s r).trans
    (rppMachine_interpret_iff M C d x leaf r)

theorem rppMachine_reflect_word (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w v : List Bool) (hv : rpc14MachineWordEval M w v) (s : Tree) :
    Eval (rppMachineReflectTree M C d) (fork (rpcEncode w leaf) s) (rpcEncode v leaf) := by
  obtain ⟨m, he, _⟩ := rpc14MachineClocked_spec M C d h w v hv
  exact (rppMachine_reflect_iff M C d (rpcEncode w leaf) s (rpcEncode v leaf)).mpr he.eval

end Tree
end TreeCalculus
