/-
# Fresh strictness over explicitly padded checked-source function classes

**`rpu14Hierarchy_not_lower`** separates the actual accepted repacking/stem
program from every source of the specified lower time/output/peak grade by
its own source-only certified five-field descriptor. The full descriptor is
then also the normal input; its certificate contains no such input field.
**`rpu14Hierarchy_strict`** proves strict inclusion into the actual computed
upper grade of that accepted program. **`rpu14FunctionClass_total`** proves
these relations are total single-valued function graphs.

Not proved here. The computed upper grade is not simplified to a closed
formula. The separately proved linear interpreter runtime exponent does not
by itself identify the independent peak degree of this diagonal.
-/
import TreeCalculus.ReflPolyUniformDiagonalCode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14FunctionClass (d : Nat) (F : Tree → Tree → Prop) : Prop :=
  ∃ (defs : List RptDef) (sigs : List RptSig) (peaks : List Rpu14PeakSig)
    (f : Nat) (σ : RptSig) (p : Rpu14PeakSig),
    rptCheck defs=some sigs ∧ rpu14PeakCheck defs=some peaks ∧ sigs[f]?=some σ ∧
    peaks[f]?=some p ∧ rpu14SourceGrade σ p≤d ∧
    ∀ x r, F x r ↔ Eval (fxEntry (rptProg defs) f) (fork x leaf) r

def rpu14DiagonalGraph (d : Nat) (x r : Tree) : Prop := Eval (rpu14DiagonalTree d) (fork x leaf) r

theorem rpu14FunctionClass_mono {d e : Nat} (h : d≤e) {F : Tree → Tree → Prop}
    (hf : rpu14FunctionClass d F) : rpu14FunctionClass e F := by
  obtain ⟨defs,sigs,peaks,f,σ,p,hc,hp,hσ,hpk,hg,he⟩ := hf
  exact ⟨defs,sigs,peaks,f,σ,p,hc,hp,hσ,hpk,Nat.le_trans hg h,he⟩

theorem rpu14FunctionClass_total {d : Nat} {F : Tree → Tree → Prop}
    (hf : rpu14FunctionClass d F) (x : Tree) : ∃ r, F x r ∧ ∀ s, F x s → s=r := by
  obtain ⟨defs,sigs,peaks,f,σ,p,hc,hp,hσ,hpk,hg,he⟩ := hf
  obtain ⟨r,hr⟩ := rpt_total hc hσ x leaf
  exact ⟨r,(he x r).mpr hr,fun s hs => ((he x s).mp hs).det hr⟩

theorem rpu14Hierarchy_upper (d : Nat) :
    rpu14FunctionClass (rpu14DiagonalGrade d) (rpu14DiagonalGraph d) :=
  ⟨rpu14DiagonalDefs d,rpu14DiagonalSigs d,rpu14DiagonalPeaks d,rpu14DiagonalEntry d,
    rpu14DiagonalSig d,rpu14DiagonalPeak d,(rpu14Diagonal_analysis d).1,
    (rpu14Diagonal_peak_analysis d).1,(rpu14Diagonal_analysis d).2,
    (rpu14Diagonal_peak_analysis d).2,Nat.le_refl _,fun _ _ => Iff.rfl⟩

theorem rpu14Hierarchy_not_lower (d : Nat) :
    ¬rpu14FunctionClass d (rpu14DiagonalGraph d) := by
  intro h
  obtain ⟨defs,sigs,peaks,f,σ,p,hc,hp,hσ,hpk,hg,he⟩ := h
  let C := rpu14SourceCoefficient (rptProg defs) σ p
  obtain ⟨certificate,hnode,haccept⟩ := rpu14All_source_admitted hc hp hσ hpk hg (Nat.le_refl C)
  let z := rpu14FrameList [certificate,rpu14DefsCode defs,num f,num C,fxEntry (rptProg defs) f]
  have hpack : rpu14DiagonalRepack z=
      rpu14VerticalInput certificate (rpu14DefsCode defs) (num f) (num C) (fxEntry (rptProg defs) f) z := by rfl
  have ha := (haccept z leaf).1
  obtain ⟨r,hu,hf,hz⟩ := rpu14All_valid_eval ha leaf
  have hu' : Eval (rpu14Uniform d) (fork (rpu14DiagonalRepack z) leaf) r := by rw [hpack];exact hu
  have hdiag := rpu14Diagonal_step d z leaf r hu'
  have hlower := (he z (stem r)).mp hdiag
  have hf' : Eval (fxEntry (rptProg defs) f) (fork z leaf) r := hf
  have hsame := hf'.det hlower
  have hsize := congrArg Tree.size hsame
  simp only [size] at hsize
  omega

theorem rpu14Hierarchy_strict (d : Nat) :
    d<rpu14DiagonalGrade d ∧
    (∀ F, rpu14FunctionClass d F → rpu14FunctionClass (rpu14DiagonalGrade d) F) ∧
    ∃ F, rpu14FunctionClass (rpu14DiagonalGrade d) F ∧ ¬rpu14FunctionClass d F := by
  have hnot := rpu14Hierarchy_not_lower d
  have hu := rpu14Hierarchy_upper d
  have hlt : d<rpu14DiagonalGrade d := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hnot (rpu14FunctionClass_mono hle hu)
  exact ⟨hlt,fun _ hf => rpu14FunctionClass_mono (Nat.le_of_lt hlt) hf,
    rpu14DiagonalGraph d,hu,hnot⟩

theorem rpu14Diagonal_invalid (d : Nat) (x s : Tree)
    (ha : rpu14UAccept rpu14AllRules d (rpu14DiagonalRepack x)=false) :
    Eval (rpu14DiagonalTree d) (fork x s) (stem leaf) :=
  rpu14Diagonal_step d x s leaf (rpu14U_invalid_eval rpu14AllRules d ha leaf)

end Tree
end TreeCalculus
