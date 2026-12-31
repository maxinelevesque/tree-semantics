/-
# An actually checked descriptor-repacking diagonal program

**`rpu14Diagonal_checked`** accepts the real original source table obtained
by appending one normal-only wrapper to the complete all-source interpreter.
**`rpu14Diagonal_step`** proves its actual compiled output is the stem of
the fixed interpreter on the five descriptor fields and the entire input
as the sixth field. **`rpu14Diagonal_analysis`** and
**`rpu14Diagonal_peak_analysis`** expose the computed complete upper grade.

Not proved here. The self-descriptor separation and strict function-class
inclusion remain separate obligations; a runtime-only degree bound is not
identified with the complete time/output/peak grade.
-/
import TreeCalculus.ReflPolyUniformCertAllAdmission

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14DiagonalRepackTerm : Rpu14CertTerm :=
  rpu14FrameTerm [rpu14UField 0,rpu14UField 1,rpu14UField 2,rpu14UField 3,rpu14UField 4,.input]
def rpu14DiagonalRepack (x : Tree) : Tree := rpu14DiagonalRepackTerm.value x

def rpu14DiagonalFO (d i : Nat) : FO :=
  .stem (.call (rpu14UEntry rpu14AllRules d)
    (.fork (rpu14DiagonalRepackTerm.code (rpu14UBase d+15) i) .leaf))
def rpu14DiagonalDefs (d : Nat) : List RptDef :=
  rpu14UDefs rpu14AllRules d++[.plain (rpu14DiagonalFO d 1)]
def rpu14DiagonalEntry (d : Nat) : Nat := (rpu14UDefs rpu14AllRules d).length
def rpu14DiagonalTree (d : Nat) : Tree := fxEntry (rptProg (rpu14DiagonalDefs d)) (rpu14DiagonalEntry d)

theorem rpu14Diagonal_checked (d : Nat) : ∃ sigs σ,
    rptCheck (rpu14DiagonalDefs d)=some sigs ∧ sigs[rpu14DiagonalEntry d]?=some σ := by
  have hU := rpu14U_analysis rpu14AllRules d
  have hn := rpu14CertTerm_an hU.2 rpu14DiagonalRepackTerm (Γ:=[.sf,.nrm,.no]) (i:=1) rfl
  have hbody := rpu14Normal_stem
    (rpu14Normal_call hU.2 hn (rpu14Normal_leaf _ _))
  change rpu14Normal (rpu14USigs rpu14AllRules d) [.sf,.nrm,.no] (rpu14DiagonalFO d 1) at hbody
  obtain ⟨σ,hσ,hzero⟩ := rpu14Normal_sig hbody
  have hc := rptCheckAux_append (rpu14UDefs rpu14AllRules d) (.plain (rpu14DiagonalFO d 1))
    [] (rpu14USigs rpu14AllRules d) σ hU.1 hσ
  refine ⟨rpu14USigs rpu14AllRules d++[σ],σ,hc,?_⟩
  have hlen := (rptCheck_spec hU.1).1
  change (rpu14USigs rpu14AllRules d++[σ])[(rpu14UDefs rpu14AllRules d).length]?=some σ
  rw [←hlen]
  simpa only [Nat.add_zero,List.getElem?_cons_zero] using rpu14Reloc_get (rpu14USigs rpu14AllRules d) [σ] 0

def rpu14DiagonalSigs (d : Nat) : List RptSig := (rptCheck (rpu14DiagonalDefs d)).getD []
def rpu14DiagonalSig (d : Nat) : RptSig :=
  ((rpu14DiagonalSigs d)[rpu14DiagonalEntry d]?).getD ⟨.c 0,.c 0,0⟩

theorem rpu14Diagonal_analysis (d : Nat) :
    rptCheck (rpu14DiagonalDefs d)=some (rpu14DiagonalSigs d) ∧
      (rpu14DiagonalSigs d)[rpu14DiagonalEntry d]?=some (rpu14DiagonalSig d) := by
  obtain ⟨ss,σ,hc,hσ⟩ := rpu14Diagonal_checked d
  have hs : rpu14DiagonalSigs d=ss := by simp only [rpu14DiagonalSigs,hc,Option.getD_some]
  have hsig : rpu14DiagonalSig d=σ := by simp only [rpu14DiagonalSig,hs,hσ,Option.getD_some]
  rw [hs,hsig]
  exact ⟨hc,hσ⟩

def rpu14DiagonalPeaks (d : Nat) : List Rpu14PeakSig := (rpu14PeakCheck (rpu14DiagonalDefs d)).getD []
def rpu14DiagonalPeak (d : Nat) : Rpu14PeakSig :=
  ((rpu14DiagonalPeaks d)[rpu14DiagonalEntry d]?).getD ⟨.c 0,0⟩

theorem rpu14Diagonal_peak_analysis (d : Nat) :
    rpu14PeakCheck (rpu14DiagonalDefs d)=some (rpu14DiagonalPeaks d) ∧
      (rpu14DiagonalPeaks d)[rpu14DiagonalEntry d]?=some (rpu14DiagonalPeak d) := by
  have hcheck := rpu14Diagonal_analysis d
  obtain ⟨ps,hp,hlen⟩ := rpu14PeakCheck_total hcheck.1
  have hf := (List.getElem?_eq_some_iff.mp hcheck.2).1
  have hfl : rpu14DiagonalEntry d<ps.length := by omega
  have hpf : ps[rpu14DiagonalEntry d]?=some ps[rpu14DiagonalEntry d] := List.getElem?_eq_getElem hfl
  have hs : rpu14DiagonalPeaks d=ps := by simp only [rpu14DiagonalPeaks,hp,Option.getD_some]
  have hsig : rpu14DiagonalPeak d=ps[rpu14DiagonalEntry d] := by
    simp only [rpu14DiagonalPeak,hs,hpf,Option.getD_some]
  rw [hs,hsig]
  exact ⟨hp,hpf⟩

def rpu14DiagonalGrade (d : Nat) : Nat := rpu14SourceGrade (rpu14DiagonalSig d) (rpu14DiagonalPeak d)

theorem rpu14Diagonal_entry_lookup (d : Nat) :
    (rpu14DiagonalDefs d)[rpu14DiagonalEntry d]?=some (.plain (rpu14DiagonalFO d 1)) := by
  unfold rpu14DiagonalDefs rpu14DiagonalEntry
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self,List.getElem?_cons_zero]

theorem rpu14Diagonal_step (d : Nat) (x s r : Tree)
    (hu : Eval (rpu14Uniform d) (fork (rpu14DiagonalRepack x) leaf) r) :
    Eval (rpu14DiagonalTree d) (fork x s) (stem r) := by
  have hU := rpu14U_analysis rpu14AllRules d
  have hRun := (rpt_eval_iff hU.1 (rpu14U_entry_lookup rpu14AllRules d) _ _).2 hu
  have hRun' := rpc14MachineRun_prefix [.plain (rpu14DiagonalFO d 1)] hRun
  have hlookup := rpc14MachineProg_prefix [.plain (rpu14DiagonalFO d 1)]
    (rptProg_get (rpu14U_entry_lookup rpu14AllRules d))
  have hRepack := rpc14MachineRun_prefix [.plain (rpu14DiagonalFO d 1)]
    (rpu14U_terms rpu14AllRules d rpu14DiagonalRepackTerm (env:=[s,x,fork x s]) (i:=1) rfl)
  have hBody : Run (rptProg (rpu14DiagonalDefs d)) [s,x,fork x s]
      (rpu14DiagonalFO d 1) (stem r) := .stem (.call (.fork hRepack .leaf) hlookup hRun')
  apply (rpt_eval_iff (rpu14Diagonal_analysis d).1 (rpu14Diagonal_entry_lookup d) _ _).1
  exact .caseFork (.var rfl) hBody

end Tree
end TreeCalculus
