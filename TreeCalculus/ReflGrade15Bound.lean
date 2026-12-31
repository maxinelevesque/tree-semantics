/-
# A closed upper grade for the accepted repacking diagonal

`r15GradeG d = 2^(K^(3*d+C))` uses fixed source-syntax constants K and C,
never a checker result. `r15Grade_bound` includes time, output and independent
peak grades; `r15Grade_hierarchy_strict` uses the actual accepted diagonal.

Not proved here. This coarse bound does not sharpen the separately established
linear runtime exponent, bound coefficients uniformly, or change the resource
model.
-/
import TreeCalculus.ReflGrade15Peak

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem r15Grade_literal_rank (t : Tree) : r15GradeRank (rpu14LiteralFO t)=1 := by
  induction t <;> simp_all [rpu14LiteralFO,r15GradeRank]

/-- Indices and literal sizes have no effect on compositional degree rank. -/
def r15GradeTermRank : Rpu14CertTerm → Nat
  | .input | .literal _ => 1
  | .stem e => r15GradeTermRank e
  | .fork a b => max (r15GradeTermRank a) (r15GradeTermRank b)
  | .proj .keep e => r15GradeTermRank e
  | .proj .fst e | .proj .snd e => r15GradeTermRank e+1
  | .decode e => max (r15GradeTermRank e) 1+1

theorem r15Grade_term_rank (e : Rpu14CertTerm) (di i : Nat) :
    r15GradeRank (e.code di i)=r15GradeTermRank e := by
  induction e with
  | input => rfl
  | literal t => exact r15Grade_literal_rank t
  | stem e ih => simpa [Rpu14CertTerm.code,r15GradeRank,r15GradeTermRank] using ih
  | fork a b ia ib => simp [Rpu14CertTerm.code,r15GradeRank,r15GradeTermRank,ia,ib]
  | proj m e ih => cases m <;> simp [Rpu14CertTerm.code,rptDesc,r15GradeRank,r15GradeTermRank,ih]
  | decode e ih => simp [Rpu14CertTerm.code,r15GradeRank,r15GradeTermRank,ih]

def r15GradePredRank : Rpu14CertPred → Nat
  | .equal a b => max (max (r15GradeTermRank a) (r15GradeTermRank b)) 1+1
  | .conj p q => r15GradePredRank p+max 1 (max (r15GradePredRank q) 1)
  | .disj p q => r15GradePredRank p+max (r15GradePredRank q) 1
  | .neg p => r15GradePredRank p+1

theorem r15Grade_pred_rank (p : Rpu14CertPred) (ei di i : Nat) :
    r15GradeRank (p.code ei di i)=r15GradePredRank p := by
  induction p generalizing i with
  | equal a b => simp [Rpu14CertPred.code,r15GradeRank,r15GradePredRank,r15Grade_term_rank]
  | conj p q ip iq => simp [Rpu14CertPred.code,r15GradeRank,r15GradePredRank,ip,iq]
  | disj p q ip iq => simp [Rpu14CertPred.code,r15GradeRank,r15GradePredRank,ip,iq]
  | neg p ip => simp [Rpu14CertPred.code,r15GradeRank,r15GradePredRank,ip]

theorem r15Grade_root_rank (d : Nat) :
    r15GradePredRank (rpu14URootPred d)=r15GradePredRank (rpu14URootPred 0) := by
  simp [rpu14URootPred,rpu14PredAll,rpu14CertIsNode,rpu14CertConclusionTerm,
    rpu14UClaimTerm,rpu14UField,rpu14FrameTerm,rpu14FrameTermAt,
    r15GradePredRank,r15GradeTermRank,List.range_succ]

theorem r15Grade_body_rank (d i : Nat) :
    r15GradeRank (rpu14UBodyAt d i)=r15GradeRank (rpu14UBodyAt 0 1) := by
  simp only [rpu14UBodyAt,rpu14UCheckFO,rpu14UBackendFO,rpu14UClockFO,
    r15GradeRank,r15Grade_term_rank,r15Grade_pred_rank,r15Grade_root_rank]

theorem r15Grade_diagonal_rank (d : Nat) :
    r15GradeRank (rpu14DiagonalFO d 1)=r15GradeRank (rpu14DiagonalFO 0 1) := by
  simp only [rpu14DiagonalFO,r15GradeRank,r15Grade_term_rank]

/-- Sum of syntax ranks; only applied to fixed source tables in K. -/
def r15GradeRankSum : List RptDef → Nat
  | [] => 0
  | d::ds => r15GradeDefRank d+r15GradeRankSum ds

theorem r15Grade_rank_mem {ds : List RptDef} {d : RptDef} (h : d∈ds) :
    r15GradeDefRank d≤r15GradeRankSum ds := by
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    simp only [List.mem_cons] at h
    simp only [r15GradeRankSum]
    rcases h with rfl | h
    · omega
    · have hh := ih h;omega

/-- Fixed literal source syntax, not signatures or checker values. -/
def r15GradeFixed : List RptDef :=
  rpu14ClockBaseDefs++rpu14CertDefs (rpu14Schemas_pred rpu14AllRules)

/-- A readable conservative constant computed from fixed syntax alone. -/
def r15GradeK : Nat := 3+r15GradeRankSum r15GradeFixed+
  r15GradeRank (rpu14UBodyAt 0 1)+r15GradeRank (rpu14DiagonalFO 0 1)

def r15GradeC : Nat := r15GradeFixed.length+2

theorem r15Grade_C_exact : r15GradeC=35 := by rfl

/-- Closed arithmetic upper bound, with fixed, source-only constants. -/
def r15GradeG (d : Nat) : Nat := 2^(r15GradeK^(3*d+r15GradeC))

theorem r15Grade_K_large : 3≤r15GradeK := by unfold r15GradeK;omega

theorem r15Grade_reloc_rank (base : Nat) (e : FO) :
    r15GradeRank (rpu14RelocFO base e)=r15GradeRank e := by
  induction e <;> simp_all [rpu14RelocFO,r15GradeRank]

theorem r15Grade_reloc_def_rank (base : Nat) (d : RptDef) :
    r15GradeDefRank (rpu14RelocDef base d)=r15GradeDefRank d := by
  cases d <;> simp [rpu14RelocDef,r15GradeDefRank,r15Grade_reloc_rank]

theorem r15Grade_clock_ranks (d : Nat) :
    ∀ a, a∈rpu14ClockDefs d → r15GradeDefRank a≤r15GradeK := by
  induction d with
  | zero =>
    intro a ha
    have hm : a∈r15GradeFixed := List.mem_append_left _ ha
    have hh := r15Grade_rank_mem hm
    unfold r15GradeK
    omega
  | succ d ih =>
    intro a ha
    simp only [rpu14ClockDefs,rpc14MachineClockMore,List.mem_append,List.mem_singleton] at ha
    rcases ha with ((ha | rfl) | rfl) | rfl
    · exact ih a ha
    · have hk := r15Grade_K_large
      simpa [r15GradeDefRank,rpc14MachineClockGFO,r15GradeRank] using hk
    · have hk := r15Grade_K_large
      simp only [r15GradeDefRank]
      omega
    · have hk := r15Grade_K_large
      simp only [r15GradeDefRank,rpc14MachineClockWrapFO,r15GradeRank,Nat.max_self]
      omega

theorem r15Grade_diagonal_ranks (d : Nat) :
    ∀ a, a∈rpu14DiagonalDefs d → r15GradeDefRank a≤r15GradeK := by
  intro a ha
  simp only [rpu14DiagonalDefs,rpu14UDefs,rpu14UCore,List.mem_append,List.mem_singleton] at ha
  rcases ha with ((ha | ha) | rfl) | rfl
  · exact r15Grade_clock_ranks d a ha
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [r15Grade_reloc_def_rank]
    have hm : b∈r15GradeFixed := List.mem_append_right _ hb
    have hh := r15Grade_rank_mem hm
    unfold r15GradeK
    omega
  · simp only [r15GradeDefRank,r15Grade_body_rank]
    unfold r15GradeK
    omega
  · simp only [r15GradeDefRank,r15Grade_diagonal_rank]
    unfold r15GradeK
    omega

theorem r15Grade_clock_length (d : Nat) :
    (rpu14ClockDefs d).length=3*d+rpu14ClockBaseDefs.length := by
  induction d with
  | zero => simp [rpu14ClockDefs]
  | succ d ih =>
    simp only [rpu14ClockDefs,rpc14MachineClockMore,List.length_append,List.length_singleton,ih]
    omega

theorem r15Grade_diagonal_length (d : Nat) :
    (rpu14DiagonalDefs d).length=3*d+r15GradeC := by
  simp only [rpu14DiagonalDefs,rpu14UDefs,rpu14UCore,rpu14RelocDefs,
    List.length_append,List.length_singleton,List.length_map,r15Grade_clock_length,
    r15GradeC,r15GradeFixed]
  omega

/-- Actual computed full grade, including the independent peak signature. -/
theorem r15Grade_bound (d : Nat) : rpu14DiagonalGrade d≤r15GradeG d := by
  have ht := r15Grade_table (K := r15GradeK) (by have h := r15Grade_K_large;omega)
    (r15Grade_diagonal_ranks d) (rpu14Diagonal_analysis d).1 (rpu14Diagonal_peak_analysis d).1
  have hs := ht.1 _ _ (rpu14Diagonal_analysis d).2
  have hp := ht.2 _ _ (rpu14Diagonal_peak_analysis d).2
  have hone : 1≤2^(r15GradeK^(rpu14DiagonalDefs d).length) := by
    have h := Nat.pow_le_pow_right (show 1≤2 by omega)
      (Nat.zero_le (r15GradeK^(rpu14DiagonalDefs d).length))
    simpa only [Nat.pow_zero] using h
  unfold rpu14DiagonalGrade rpu14SourceGrade
  unfold r15GradeG
  rw [←r15Grade_diagonal_length]
  change max 1 (max _ (max _ _))≤2^(r15GradeK^(rpu14DiagonalDefs d).length)
  omega

/-- Explicit strict hierarchy at the closed upper grade. -/
theorem r15Grade_hierarchy_strict (d : Nat) :
    d<r15GradeG d ∧
    (∀ F, rpu14FunctionClass d F → rpu14FunctionClass (r15GradeG d) F) ∧
    ∃ F, rpu14FunctionClass (r15GradeG d) F ∧ ¬rpu14FunctionClass d F := by
  have hu := rpu14FunctionClass_mono (r15Grade_bound d) (rpu14Hierarchy_upper d)
  have hn := rpu14Hierarchy_not_lower d
  have hd : d<r15GradeG d := by
    apply Nat.lt_of_not_ge
    intro h
    exact hn (rpu14FunctionClass_mono h hu)
  exact ⟨hd,fun _ hf => rpu14FunctionClass_mono (Nat.le_of_lt hd) hf,
    rpu14DiagonalGraph d,hu,hn⟩

end Tree
end TreeCalculus
