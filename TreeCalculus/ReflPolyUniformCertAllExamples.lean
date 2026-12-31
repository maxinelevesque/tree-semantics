/-
# Nonvacuity of the same complete all-source interpreter

**`rpu14Uniform_copy`** and **`rpu14Uniform_fold`** supply source-only
canonical certificates for two unrelated copying/folding codes at the same
actual U_1 on every normal input. **`rpu14All_double_admitted`** covers the
entire compact doubling family at its computed full grade and every
sufficient larger allowance. **`rpu14All_small_allowance_rejected`** rejects
all purported certificates below the actual selected source time constant.
**`rpu14Uniform_runtime_linear`** exposes the proved actual runtime degree.

Not proved here. The linear runtime majorant does not simplify the separate
full time/output/peak grade of the fresh diagonal in ReflPolyUniformHierarchy.
-/
import TreeCalculus.ReflPolyUniformCertAllAdmission
import TreeCalculus.ReflPolyUniformFamily
import TreeCalculus.ReflPolyUniformDegree

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Resource_grade_le {d C : Nat} {P : List FO} {σ : RptSig} {p : Rpu14PeakSig}
    (h : rpu14SourceResource d C P σ p) : rpu14SourceGrade σ p≤d := by
  rcases h with ⟨h1,hst,hsz,hpk,hrest⟩
  simp only [rpu14SourceGrade,Nat.max_le]
  exact ⟨h1,hst,hsz,hpk⟩

theorem rpu14Uniform_copy : ∃ certificate, ∀ x s,
    rpu14UAccept rpu14AllRules 1 (rpu14VerticalInput certificate
      (rpu14DefsCode rpu14VerticalCopyDefs) (num 0)
      (num (rpu14SourceCoefficient (rptProg rpu14VerticalCopyDefs) rpu14VerticalCopySig rpu14VerticalCopyPeak))
      (fxEntry (rptProg rpu14VerticalCopyDefs) 0) x)=true ∧
    Eval (rpu14Uniform 1) (fork (rpu14VerticalInput certificate
      (rpu14DefsCode rpu14VerticalCopyDefs) (num 0)
      (num (rpu14SourceCoefficient (rptProg rpu14VerticalCopyDefs) rpu14VerticalCopySig rpu14VerticalCopyPeak))
      (fxEntry (rptProg rpu14VerticalCopyDefs) 0) x) s) (fork x x) := by
  rcases rpu14Vertical_resources with ⟨hc,hf,hp,hpf,hσ,hσf,hpk,hpkf,hr,hrf⟩
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted hc hp hσ hpk (rpu14Resource_grade_le hr) (Nat.le_refl _)
  refine ⟨certificate,?_⟩
  intro x s
  refine ⟨(ha x s).1,((ha x s).2 (fork x x)).mpr ?_⟩
  exact (rpt_eval_iff hc (show rpu14VerticalCopyDefs[0]?=some (.plain (.fork (.var 1) (.var 1))) from rfl) _ _).1
    (rpu14VerticalCopy_run x leaf)

theorem rpu14Uniform_fold : ∃ certificate, ∀ x s,
    rpu14UAccept rpu14AllRules 1 (rpu14VerticalInput certificate
      (rpu14DefsCode rpu14VerticalFoldDefs) (num 2)
      (num (rpu14SourceCoefficient (rptProg rpu14VerticalFoldDefs) rpu14VerticalFoldSig rpu14VerticalFoldPeak))
      (fxEntry (rptProg rpu14VerticalFoldDefs) 2) x)=true ∧
    Eval (rpu14Uniform 1) (fork (rpu14VerticalInput certificate
      (rpu14DefsCode rpu14VerticalFoldDefs) (num 2)
      (num (rpu14SourceCoefficient (rptProg rpu14VerticalFoldDefs) rpu14VerticalFoldSig rpu14VerticalFoldPeak))
      (fxEntry (rptProg rpu14VerticalFoldDefs) 2) x) s) (num x.size) := by
  rcases rpu14Vertical_resources with ⟨hc,hf,hp,hpf,hσ,hσf,hpk,hpkf,hr,hrf⟩
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted hf hpf hσf hpkf (rpu14Resource_grade_le hrf) (Nat.le_refl _)
  refine ⟨certificate,?_⟩
  intro x s
  refine ⟨(ha x s).1,((ha x s).2 (num x.size)).mpr ?_⟩
  exact (rpt_eval_iff hf (show rpu14VerticalFoldDefs[2]?=some (.plain rpu14VerticalFoldOut) from rfl) _ _).1
    (rpu14VerticalFold_run x leaf)

theorem rpu14All_allowance_increase {ds : List RptDef} {ss : List RptSig} {ps : List Rpu14PeakSig}
    {f d C C' : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hc : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hσ : ss[f]?=some σ) (hpk : ps[f]?=some p)
    (hd : rpu14SourceGrade σ p≤d) (hC : rpu14SourceCoefficient (rptProg ds) σ p≤C) (hCC : C≤C') :
    ∃ certificate : Tree, ∀ x, rpu14UAccept rpu14AllRules d
      (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f) (num C') (fxEntry (rptProg ds) f) x)=true := by
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted hc hp hσ hpk hd (Nat.le_trans hC hCC)
  exact ⟨certificate,fun x => (ha x leaf).1⟩

theorem rpu14All_small_allowance_rejected {ds : List RptDef} {ss : List RptSig} {f C : Nat} {σ : RptSig}
    (hc : rptCheck ds=some ss) (hσ : ss[f]?=some σ)
    (hsmall : C<rptW (rptProg ds)*σ.st.coef+18) (d : Nat) (certificate F x : Tree) :
    rpu14UAccept rpu14AllRules d
      (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f) (num C) F x)=false := by
  cases ha : rpu14UAccept rpu14AllRules d
      (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f) (num C) F x) with
  | false => rfl
  | true =>
    obtain ⟨⟨ds',f',d',C',ss',ps',σ',p'⟩,hds,hf,hd,hC,hF,hcheck,hpeak,hsig,hpk,hres⟩ :=
      rpu14All_admission_sound d _ ha
    change rpu14DefsCode ds=rpu14DefsCode ds' at hds
    change num f=num f' at hf
    change num C=num C' at hC
    have hds' := rpu14Codec_injective _ _ rpu14DefsDecode_code hds
    have hf' := num_injective _ _ hf
    have hC' := num_injective _ _ hC
    subst ds' f' C'
    have hss : ss'=ss := Option.some.inj (hcheck.symm.trans hc)
    subst ss'
    have hsig' : σ'=σ := Option.some.inj (hsig.symm.trans hσ)
    subst σ'
    have htime := hres.2.2.2.2.1
    change rptW (rptProg ds)*σ.st.coef+18≤C at htime
    omega

theorem rpu14All_double_small (i C d : Nat) (certificate F x : Tree)
    (hsmall : C<rptW (rptProg (rpu14DoubleDefs i))*rpu14DoubleStep i+18) :
    rpu14UAccept rpu14AllRules d
      (rpu14VerticalInput certificate (rpu14DefsCode (rpu14DoubleDefs i)) (num i) (num C) F x)=false := by
  apply rpu14All_small_allowance_rejected (rpu14Double_check i) (rpu14DoubleSigs_last i) _ d certificate F x
  rwa [(rpu14Double_step_coefficient i).1]

theorem rpu14All_double_admitted (i : Nat) : ∃ ps p,
    rpu14PeakCheck (rpu14DoubleDefs i)=some ps ∧ ps[i]?=some p ∧
    ∀ d C, rpu14SourceGrade (rpu14DoubleSig i) p≤d →
      rpu14SourceCoefficient (rptProg (rpu14DoubleDefs i)) (rpu14DoubleSig i) p≤C →
      ∃ certificate, ∀ x s,
        rpu14UAccept rpu14AllRules d (rpu14VerticalInput certificate
          (rpu14DefsCode (rpu14DoubleDefs i)) (num i) (num C) (fxEntry (rptProg (rpu14DoubleDefs i)) i) x)=true ∧
        Eval (rpu14Uniform d) (fork (rpu14VerticalInput certificate
          (rpu14DefsCode (rpu14DoubleDefs i)) (num i) (num C) (fxEntry (rptProg (rpu14DoubleDefs i)) i) x) s)
          (rpu14DoubleOutput i) := by
  obtain ⟨ps,hp,hlen⟩ := rpu14PeakCheck_total (rpu14Double_check i)
  have hil : i<ps.length := by rw [hlen,rpu14DoubleSigs_length];omega
  have hpk : ps[i]?=some ps[i] := List.getElem?_eq_getElem hil
  refine ⟨ps,ps[i],hp,hpk,?_⟩
  intro d C hd hC
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted (rpu14Double_check i) hp
    (rpu14DoubleSigs_last i) hpk hd hC
  exact ⟨certificate,fun x s => ⟨(ha x s).1,((ha x s).2 _).mpr (rpu14Double_eval i x leaf)⟩⟩

theorem rpu14Uniform_invalid {d : Nat} {n : Tree}
    (ha : rpu14UAccept rpu14AllRules d n=false) (s : Tree) : Eval (rpu14Uniform d) (fork n s) leaf :=
  rpu14U_invalid_eval rpu14AllRules d ha s

theorem rpu14Uniform_runtime_linear (d : Nat) (n s : Tree) : ∃ r m,
    EvalC (rpu14Uniform d) (fork n s) r m ∧
      m≤rpu14UC rpu14AllRules d*(n.size+1)^(rpu14DegreeQ rpu14AllRules*(d+1))+18 :=
  rpu14U_runtime_degree_linear rpu14AllRules d n s

end Tree
end TreeCalculus
