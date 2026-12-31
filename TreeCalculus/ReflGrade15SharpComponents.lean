/-
# Fixed syntax reserves and affine clock/core peak lookups

A fixed source-syntax envelope bounds both finite base tables. Actual peaks
are intermediate proof objects only: the public reserve contains no checker.
The clock and relocated validator retain distinct exact foreign lookups.

Not proved here. Frontend and final diagonal composition follow separately.
-/
import TreeCalculus.ReflGrade15SharpClock

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- An exact-value wrapper prevents eager kernel evaluation of enormous closed powers.
The witness is the given number itself; its specification adds no assumption. -/
noncomputable def r15GradeSharpHoldNat (n : Nat) : Nat :=
  Classical.choose (show ∃ m : Nat, m=n from ⟨n,rfl⟩)

theorem r15GradeSharp_holdNat_eq (n : Nat) : r15GradeSharpHoldNat n=n :=
  Classical.choose_spec (show ∃ m : Nat, m=n from ⟨n,rfl⟩)

/-- Fixed syntax only; exactly the original arithmetic reserve. Noncomputability
is solely a representation barrier, not a resource or computability hypothesis. -/
noncomputable def r15GradeSharpB : Nat := r15GradeSharpHoldNat (2^(r15GradeK^r15GradeC))

def r15GradeSharpPeaks (ds : List RptDef) : List Rpu14PeakSig :=
  (rpu14PeakCheck ds).getD []

def r15GradeSharpPeak (ds : List RptDef) (f : Nat) : Rpu14PeakSig :=
  ((r15GradeSharpPeaks ds)[f]?).getD ⟨.c 0,0⟩

theorem r15GradeSharp_peaks_checked {ds ss} (hs : rptCheck ds=some ss) :
    rpu14PeakCheck ds=some (r15GradeSharpPeaks ds) := by
  obtain ⟨ps,hp,_⟩ := rpu14PeakCheck_total hs
  simp [r15GradeSharpPeaks,hp]

theorem r15GradeSharp_peak_entry {ds ss σ} {f : Nat} (hs : rptCheck ds=some ss)
    (hf : ss[f]?=some σ) : (r15GradeSharpPeaks ds)[f]?=some (r15GradeSharpPeak ds f) := by
  have hp := r15GradeSharp_peaks_checked hs
  have hslen := (rptCheck_spec hs).1
  have hplen := (rpu14PeakCheck_spec hs hp).1
  have hfl := rpu14DegreeLookup_lt hf
  have hfi : f<(r15GradeSharpPeaks ds).length := by omega
  have hh := List.getElem?_eq_getElem hfi
  simpa [r15GradeSharpPeak,hh] using hh

/-- Proof construction stays symbolic even when the eventual reserve is enormous. -/
theorem r15GradeSharp_reserve_two (K C : Nat) (hK : 2≤K) : 2≤2^(K^C) := by
  have h1 : 1≤K := Nat.le_trans (by decide : 1≤2) hK
  have he : 1≤K^C := by
    simpa only [Nat.pow_zero] using Nat.pow_le_pow_right h1 (Nat.zero_le C)
  exact r15Grade_pow_ge (B:=2) (n:=K^C) (by decide) he

theorem r15GradeSharp_B_def : r15GradeSharpB=2^(r15GradeK^r15GradeC) :=
  r15GradeSharp_holdNat_eq _

theorem r15GradeSharp_B_two : 2≤r15GradeSharpB :=
  Eq.mpr (congrArg (fun B : Nat => 2≤B) r15GradeSharp_B_def)
    (r15GradeSharp_reserve_two r15GradeK r15GradeC
      (Nat.le_trans (by decide : 2≤3) r15Grade_K_large))

theorem r15GradeSharp_rank_fixed {a : RptDef} (ha : a∈r15GradeFixed) :
    r15GradeDefRank a≤r15GradeK := by
  have hh := r15Grade_rank_mem ha
  unfold r15GradeK
  omega

/-- Generic finite-table envelope: no reflection on a closed huge power. -/
theorem r15GradeSharp_table_envelope (K C : Nat) {ds ss ps}
    (hK : 2≤K) (hr : ∀ a, a∈ds → r15GradeDefRank a≤K) (hl : ds.length≤C)
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps) :
    r15GradeSourcePrefix ss (2^(K^C)) ∧ r15GradePeakPrefix ps (2^(K^C)) := by
  have ht := r15Grade_table hK hr hs hp
  have h1 : 1≤K := Nat.le_trans (by decide : 1≤2) hK
  have hpow : 2^(K^ds.length)≤2^(K^C) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h1 hl)
  constructor
  · intro f σ hf
    have hh := ht.1 f σ hf
    exact ⟨Nat.le_trans hh.1 hpow,Nat.le_trans hh.2 hpow⟩
  · intro f p hf
    exact Nat.le_trans (ht.2 f p hf) hpow

theorem r15GradeSharp_fixed_bounds {ds ss ps}
    (hm : ∀ a, a∈ds → a∈r15GradeFixed) (hl : ds.length≤r15GradeC)
    (hs : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps) :
    r15GradeSourcePrefix ss r15GradeSharpB ∧ r15GradePeakPrefix ps r15GradeSharpB :=
  Eq.mpr (congrArg (fun B : Nat => r15GradeSourcePrefix ss B ∧ r15GradePeakPrefix ps B)
    r15GradeSharp_B_def)
    (r15GradeSharp_table_envelope r15GradeK r15GradeC
      (Nat.le_trans (by decide : 2≤3) r15Grade_K_large)
      (fun a ha => r15GradeSharp_rank_fixed (hm a ha)) hl hs hp)

/-- Arithmetic helpers are universally quantified over the reserve. -/
theorem r15GradeSharp_clock_successor (B d p z q : Nat)
    (hp : p≤max B (d+1)) (hz : z=d+1)
    (hq : q≤max p (max (z+1) 1)) : q≤max B ((d+1)+1) := by omega

theorem r15GradeSharp_max_linear (B d : Nat) (hB : 1≤B) :
    max B (d+1)≤B*(d+1) := by
  refine Nat.max_le.mpr ⟨?_,?_⟩
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left B (show 1≤d+1 by omega)
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d+1) hB

theorem r15GradeSharp_one_product {a b : Nat} (ha : 1≤a) (hb : 1≤b) : 1≤a*b :=
  Nat.mul_le_mul ha hb

/-- All finite base entries have a fixed source-only reserve. -/
theorem r15GradeSharp_base_bounds :
    r15GradeSourcePrefix (rpc14MachineSigs rpu14ClockBaseDefs) r15GradeSharpB ∧
    r15GradePeakPrefix (r15GradeSharpPeaks rpu14ClockBaseDefs) r15GradeSharpB := by
  apply r15GradeSharp_fixed_bounds
    (fun a ha => List.mem_append_left _ ha) _ rpu14ClockBase_checked.1
    (r15GradeSharp_peaks_checked rpu14ClockBase_checked.1)
  simp only [r15GradeC,r15GradeFixed,List.length_append];omega

theorem r15GradeSharp_cert_bounds :
    r15GradeSourcePrefix (rpu14DegreeCertSigs rpu14AllRules) r15GradeSharpB ∧
    r15GradePeakPrefix (r15GradeSharpPeaks (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules))) r15GradeSharpB := by
  apply r15GradeSharp_fixed_bounds
    (fun a ha => List.mem_append_right _ ha) _ (rpu14DegreeCert_analysis rpu14AllRules).1
    (r15GradeSharp_peaks_checked (rpu14DegreeCert_analysis rpu14AllRules).1)
  simp only [r15GradeC,r15GradeFixed,List.length_append];omega

def r15GradeSharpCertPeak (f : Nat) : Rpu14PeakSig :=
  r15GradeSharpPeak (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules)) f

def r15GradeSharpBackendPeak : Rpu14PeakSig := r15GradeSharpPeak rpu14ClockBaseDefs 9

theorem r15GradeSharp_backend_source :
    (rpc14MachineSigs rpu14ClockBaseDefs)[9]?=some rpu14DegreeBackendSig :=
  rpu14DegreeLookup_append rpu14Full_checked rpu14DegreeFixed_indices.2.2 rpu14ClockBase_checked.1

theorem r15GradeSharp_cert_peaks :
    (r15GradeSharpPeaks (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules)))[7]?=some (r15GradeSharpCertPeak 7) ∧
    (r15GradeSharpPeaks (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules)))[15]?=some (r15GradeSharpCertPeak 15) ∧
    (r15GradeSharpPeaks (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules)))[18]?=some (r15GradeSharpCertPeak 18) :=
  ⟨r15GradeSharp_peak_entry (rpu14DegreeCert_analysis rpu14AllRules).1 (rpu14DegreeCert_fixed rpu14AllRules).1,
    r15GradeSharp_peak_entry (rpu14DegreeCert_analysis rpu14AllRules).1 (rpu14DegreeCert_fixed rpu14AllRules).2,
    r15GradeSharp_peak_entry (rpu14DegreeCert_analysis rpu14AllRules).1 (rpu14DegreeCert_analysis rpu14AllRules).2⟩

theorem r15GradeSharp_fixed_degrees :
    rpu14DegreeEqSig.st.deg≤r15GradeSharpB ∧ rpu14DegreeEqSig.sz.deg≤r15GradeSharpB ∧
    rpu14DegreeDecodeSig.st.deg≤r15GradeSharpB ∧ rpu14DegreeDecodeSig.sz.deg≤r15GradeSharpB ∧
    (rpu14DegreeCheckerSig rpu14AllRules).st.deg≤r15GradeSharpB ∧
    (rpu14DegreeCheckerSig rpu14AllRules).sz.deg≤r15GradeSharpB ∧
    rpu14DegreeBackendSig.st.deg≤r15GradeSharpB ∧ rpu14DegreeBackendSig.sz.deg≤r15GradeSharpB ∧
    (r15GradeSharpCertPeak 7).normal.deg≤r15GradeSharpB ∧
    (r15GradeSharpCertPeak 15).normal.deg≤r15GradeSharpB ∧
    (r15GradeSharpCertPeak 18).normal.deg≤r15GradeSharpB ∧
    r15GradeSharpBackendPeak.normal.deg≤r15GradeSharpB := by
  have he := r15GradeSharp_cert_bounds.1 _ _ (rpu14DegreeCert_fixed rpu14AllRules).1
  have hd := r15GradeSharp_cert_bounds.1 _ _ (rpu14DegreeCert_fixed rpu14AllRules).2
  have hv := r15GradeSharp_cert_bounds.1 _ _ (rpu14DegreeCert_analysis rpu14AllRules).2
  have hb := r15GradeSharp_base_bounds.1 _ _ r15GradeSharp_backend_source
  have pe := r15GradeSharp_cert_bounds.2 _ _ r15GradeSharp_cert_peaks.1
  have pd := r15GradeSharp_cert_bounds.2 _ _ r15GradeSharp_cert_peaks.2.1
  have pv := r15GradeSharp_cert_bounds.2 _ _ r15GradeSharp_cert_peaks.2.2
  have pb := r15GradeSharp_base_bounds.2 _ _
    (r15GradeSharp_peak_entry rpu14ClockBase_checked.1 r15GradeSharp_backend_source)
  exact ⟨he.1,he.2,hd.1,hd.2,hv.1,hv.2,hb.1,hb.2,pe,pd,pv,pb⟩

/-- The exact source degrees are d+1; only the peak seed reserve persists. -/
theorem r15GradeSharp_clock (d : Nat) :
    ∃ ss ps σ p, rptCheck (rpu14ClockDefs d)=some ss ∧
      rpu14PeakCheck (rpu14ClockDefs d)=some ps ∧
      ss[rpu14ClockEntry d]?=some σ ∧ ps[rpu14ClockEntry d]?=some p ∧
      σ.c=1 ∧ σ.st.deg=d+1 ∧ σ.sz.deg=d+1 ∧
      p.normal.deg≤max r15GradeSharpB (d+1) := by
  induction d with
  | zero =>
    have hs := rpu14ClockBase_checked.1
    have hp := r15GradeSharp_peaks_checked hs
    have hf := rpu14DegreeClockSeed.1
    have hpf := r15GradeSharp_peak_entry hs hf
    have hb := r15GradeSharp_base_bounds.2 _ _ hpf
    refine ⟨rpc14MachineSigs rpu14ClockBaseDefs,r15GradeSharpPeaks rpu14ClockBaseDefs,
      rpu14DegreeClockSeedSig,r15GradeSharpPeak rpu14ClockBaseDefs 13,
      hs,hp,hf,hpf,rpu14DegreeClockSeed.2.1,rpu14DegreeClockSeed.2.2.1,
      rpu14DegreeClockSeed.2.2.2,Nat.le_trans hb (Nat.le_max_left _ _)⟩
  | succ d ih =>
    obtain ⟨ss,ps,σ,p,hs,hp,hf,hpf,hc,ht,hz,hpk⟩ := ih
    obtain ⟨out,pout,τ,q,hout,hpout,hτ,hq,hτc,hτt,hτz,hqd⟩ :=
      r15GradeSharp_clock_more (rpu14ClockDefs d) ss ps σ p hs hp hf hpf hc
    refine ⟨out,pout,τ,q,hout,hpout,hτ,hq,hτc,?_,?_,?_⟩
    · exact hτt.trans (congrArg (fun n => n+1) ht)
    · exact hτz.trans (congrArg (fun n => n+1) hz)
    · exact r15GradeSharp_clock_successor r15GradeSharpB d _ _ _ hpk hz hqd

theorem r15GradeSharp_clock_extends (d : Nat) :
    rpc14MachineExtends rpu14ClockBaseDefs (rpu14ClockDefs d) := by
  induction d with
  | zero => exact ⟨[],by simp [rpu14ClockDefs]⟩
  | succ d ih =>
    apply rpc14MachineExtends_trans ih
    refine ⟨[.plain (rpc14MachineClockGFO ((rpu14ClockDefs d).length-1)),
      .fold (rpu14ClockDefs d).length (rpu14ClockDefs d).length (rpu14ClockDefs d).length .keep .keep .keep,
      .plain (rpc14MachineClockWrapFO ((rpu14ClockDefs d).length+1))],?_⟩
    simp only [rpu14ClockDefs,rpc14MachineClockMore,List.append_assoc,List.cons_append,List.nil_append]

/-- Actual lookup context, derived below, not a user-assumed peak bound. -/
def r15GradeSharpCtx (ss : List RptSig) (ps : List Rpu14PeakSig) (d : Nat) : Prop :=
  rpu14DegreeUContext ss rpu14AllRules d ∧
  ∃ pc, ps[rpu14ClockEntry d]?=some pc ∧ pc.normal.deg≤r15GradeSharpB*(d+1) ∧
    ps[rpu14UBase d+7]?=some (r15GradeSharpCertPeak 7) ∧
    ps[rpu14UBase d+15]?=some (r15GradeSharpCertPeak 15) ∧
    ps[rpu14UBase d+18]?=some (r15GradeSharpCertPeak 18) ∧
    ps[9]?=some r15GradeSharpBackendPeak

theorem r15GradeSharp_core (d : Nat) : ∃ ss ps,
    rptCheck (rpu14UCore rpu14AllRules d)=some ss ∧
    rpu14PeakCheck (rpu14UCore rpu14AllRules d)=some ps ∧ r15GradeSharpCtx ss ps d := by
  obtain ⟨cs,cp,σc,pc,hc,hcp,hf,hpf,hσc,hct,hcz,hpc⟩ := r15GradeSharp_clock d
  let vs := rpu14DegreeCertSigs rpu14AllRules
  let vp := r15GradeSharpPeaks (rpu14CertDefs (rpu14Schemas_pred rpu14AllRules))
  have hv := (rpu14DegreeCert_analysis rpu14AllRules).1
  have hvp := r15GradeSharp_peaks_checked hv
  have hs : rptCheck (rpu14UCore rpu14AllRules d)=some (cs++vs) := rpu14Reloc_checked hc hv
  have hp : rpu14PeakCheck (rpu14UCore rpu14AllRules d)=some (cp++vp) :=
    r15GradeSharp_peak_reloc_checked hc hcp hv hvp
  obtain ⟨actual,ha,hctx⟩ := rpu14DegreeUCore rpu14AllRules d
  have he : actual=cs++vs := Option.some.inj (ha.symm.trans hs)
  rw [he] at hctx
  have hlen : cp.length=(rpu14ClockDefs d).length := (rpu14PeakCheck_spec hc hcp).1
  have hbpk := r15GradeSharp_peak_lookup_extends (r15GradeSharp_clock_extends d)
    rpu14ClockBase_checked.1 (r15GradeSharp_peaks_checked rpu14ClockBase_checked.1)
    (r15GradeSharp_peak_entry rpu14ClockBase_checked.1 r15GradeSharp_backend_source) hc hcp
  refine ⟨cs++vs,cp++vp,hs,hp,hctx,pc,?_,?_,?_,?_,?_,?_⟩
  · rw [List.getElem?_append_left (rpu14DegreeLookup_lt hpf)];exact hpf
  · exact Nat.le_trans hpc (r15GradeSharp_max_linear r15GradeSharpB d
      (Nat.le_trans (by decide : 1≤2) r15GradeSharp_B_two))
  · change (cp++vp)[(rpu14ClockDefs d).length+7]?=some _
    rw [←hlen,rpu14Reloc_get];exact r15GradeSharp_cert_peaks.1
  · change (cp++vp)[(rpu14ClockDefs d).length+15]?=some _
    rw [←hlen,rpu14Reloc_get];exact r15GradeSharp_cert_peaks.2.1
  · change (cp++vp)[(rpu14ClockDefs d).length+18]?=some _
    rw [←hlen,rpu14Reloc_get];exact r15GradeSharp_cert_peaks.2.2
  · rw [List.getElem?_append_left (rpu14DegreeLookup_lt hbpk)];exact hbpk

end Tree
end TreeCalculus
