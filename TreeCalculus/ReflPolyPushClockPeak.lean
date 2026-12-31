/-
# A local peak improvement for the unchanged interpreter clock

The previous clock proof used the enormous reserve for all fixed interpreter
components as its peak seed. The clock seed itself consists of four helpers
which never call the preceding evaluator. Analyze those four helpers in an
empty prefix, then transport their exact peaks into the actual seed table.

`rppClock_full_grade` states that the SAME accepted variable-coefficient clock
has combined grade d+1. Time and output have degree d+1.
This module bounds the peak degree above by d+1. ReflPolyPushPeakExact
proves equality because the peak must cover the output. Its peak no
longer needs the global fixed-table reserve. This is a clock bottleneck result;
it does not change the interpreter, the diagonal or any accepted checker.

Not proved here. An improved complete interpreter/diagonal coefficient, d+1
strictness, runtime value coefficients and physical space bounds are separate.
-/
import TreeCalculus.ReflGrade15SharpComponents

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def rppClockSeedDefs : List RptDef :=
  [.plain (.var 0), .plain (.stem (.var 0)), .fold 0 1 1 .keep .keep .keep,
    .plain (.case (.var 1) (.var 0) (.var 1)
      (.call 2 (.fork (.fork (.var 0) .leaf) (.var 2))))]

def rppClockSeedSigs : List RptSig := (rptCheck rppClockSeedDefs).getD []
def rppClockSeedPeaks : List Rpu14PeakSig := (rpu14PeakCheck rppClockSeedDefs).getD []
def rppClockSeedPeak : Rpu14PeakSig := (rppClockSeedPeaks[3]?).getD ⟨.c 0, 0⟩

theorem rppClock_seed_small :
    rptCheck rppClockSeedDefs = some rppClockSeedSigs ∧
      rpu14PeakCheck rppClockSeedDefs = some rppClockSeedPeaks ∧
      rppClockSeedPeaks[3]? = some rppClockSeedPeak ∧ rppClockSeedPeak.normal.deg = 1 := by
  decide +kernel

/-- Literal source equality: no replacement clock or new analysis. -/
theorem rppClock_seed_source :
    rpu14ClockBaseDefs = rpu14FullDefs ++ rpu14RelocDefs rpu14FullDefs.length rppClockSeedDefs := by
  rfl

theorem rppClock_seed_peak : (r15GradeSharpPeak rpu14ClockBaseDefs 13).normal.deg = 1 := by
  have hf := rpu14Full_checked
  have hfp := r15GradeSharp_peaks_checked hf
  have hseed := rppClock_seed_small
  have hcombined := r15GradeSharp_peak_reloc_checked hf hfp hseed.1 hseed.2.1
  rw [←rppClock_seed_source] at hcombined
  have hlen : (r15GradeSharpPeaks rpu14FullDefs).length = 10 := by
    have hh := (rpu14PeakCheck_spec hf hfp).1
    exact hh
  have hlookup : (r15GradeSharpPeaks rpu14FullDefs ++ rppClockSeedPeaks)[13]? =
      some rppClockSeedPeak := by
    have he : 13 = (r15GradeSharpPeaks rpu14FullDefs).length + 3 := by omega
    rw [he, rpu14Reloc_get]
    exact hseed.2.2.1
  have hactual := r15GradeSharp_peaks_checked rpu14ClockBase_checked.1
  have htables := Option.some.inj (hactual.symm.trans hcombined)
  have hentry := r15GradeSharp_peak_entry rpu14ClockBase_checked.1 rpu14DegreeClockSeed.1
  change (r15GradeSharpPeaks rpu14ClockBaseDefs)[13]? =
    some (r15GradeSharpPeak rpu14ClockBaseDefs 13) at hentry
  rw [htables] at hentry
  have he := Option.some.inj (hentry.symm.trans hlookup)
  rw [he]
  exact hseed.2.2.2

/-- Both actual computed tables and the exact source degrees are retained. -/
theorem rppClock_peak (d : Nat) : ∃ ss ps σ p,
    rptCheck (rpu14ClockDefs d) = some ss ∧ rpu14PeakCheck (rpu14ClockDefs d) = some ps ∧
      ss[rpu14ClockEntry d]? = some σ ∧ ps[rpu14ClockEntry d]? = some p ∧
      σ.c = 1 ∧ σ.st.deg = d+1 ∧ σ.sz.deg = d+1 ∧ p.normal.deg ≤ d+1 := by
  induction d with
  | zero =>
    refine ⟨rpc14MachineSigs rpu14ClockBaseDefs, r15GradeSharpPeaks rpu14ClockBaseDefs,
      rpu14DegreeClockSeedSig, r15GradeSharpPeak rpu14ClockBaseDefs 13,
      rpu14ClockBase_checked.1, r15GradeSharp_peaks_checked rpu14ClockBase_checked.1,
      rpu14DegreeClockSeed.1,
      r15GradeSharp_peak_entry rpu14ClockBase_checked.1 rpu14DegreeClockSeed.1,
      rpu14DegreeClockSeed.2.1, rpu14DegreeClockSeed.2.2.1, rpu14DegreeClockSeed.2.2.2, ?_⟩
    exact Nat.le_of_eq rppClock_seed_peak
  | succ d ih =>
    obtain ⟨ss, ps, σ, p, hs, hp, hf, hpf, hc, ht, hz, hpk⟩ := ih
    obtain ⟨out, pout, τ, q, hout, hpout, hτ, hq, hτc, hτt, hτz, hqd⟩ :=
      r15GradeSharp_clock_more (rpu14ClockDefs d) ss ps σ p hs hp hf hpf hc
    refine ⟨out, pout, τ, q, hout, hpout, hτ, hq, hτc, ?_, ?_, ?_⟩
    · exact hτt.trans (congrArg (fun n => n+1) ht)
    · exact hτz.trans (congrArg (fun n => n+1) hz)
    · omega

theorem rppClock_full_grade (d : Nat) : ∃ ss ps σ p,
    rptCheck (rpu14ClockDefs d) = some ss ∧ rpu14PeakCheck (rpu14ClockDefs d) = some ps ∧
      ss[rpu14ClockEntry d]? = some σ ∧ ps[rpu14ClockEntry d]? = some p ∧
      rpu14SourceGrade σ p = d+1 := by
  obtain ⟨ss, ps, σ, p, hs, hp, hf, hpf, hc, ht, hz, hpk⟩ := rppClock_peak d
  refine ⟨ss, ps, σ, p, hs, hp, hf, hpf, ?_⟩
  simp only [rpu14SourceGrade, ht, hz]
  omega

end Tree
end TreeCalculus
