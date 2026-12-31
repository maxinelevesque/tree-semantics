/-
# Explicit padded source codes for the fresh uniform hierarchy

**`rpu14PaddedCode_repack`** gives the exact five-field source descriptor
and its six-field interpreter input with that entire descriptor as normal
input. **`rpu14PaddedCode_charge`** charges the complete unary allowance.
**`rpu14PaddedCode_admitted`** supplies canonical source-only certificates
for this self-input packaging. **`rpu14Diagonal_leaf_default`** gives the
actual accepted diagonal's specified output on an invalid leaf descriptor.

Not proved here. The computed strict upper grade is not given a closed
arithmetic formula; the separate linear bound concerns actual runtime.
-/
import TreeCalculus.ReflPolyUniformHierarchy
import TreeCalculus.ReflPolyUniformCertBoundary
import TreeCalculus.ReflPolyUniformCertArithmeticExamples
import TreeCalculus.ReflPolyUniformCertSyntaxMeaning
import TreeCalculus.ReflPolyUniformObstruction

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PaddedCode (certificate : Tree) (defs : List RptDef) (f C : Nat) : Tree :=
  rpu14FrameList [certificate,rpu14DefsCode defs,num f,num C,fxEntry (rptProg defs) f]

theorem rpu14PaddedCode_repack (certificate : Tree) (defs : List RptDef) (f C : Nat) :
    rpu14DiagonalRepack (rpu14PaddedCode certificate defs f C)=
      rpu14VerticalInput certificate (rpu14DefsCode defs) (num f) (num C) (fxEntry (rptProg defs) f)
        (rpu14PaddedCode certificate defs f C) := by rfl

theorem rpu14PaddedCode_charge (certificate : Tree) (defs : List RptDef) (f C : Nat) :
    C+1≤(rpu14PaddedCode certificate defs f C).size := by
  have h := rpu14Subtree_size (rpu14FrameAt_subtree 3 (rpu14PaddedCode certificate defs f C))
  change (num C).size≤(rpu14PaddedCode certificate defs f C).size at h
  rwa [rpu14Num_size] at h

theorem rpu14PaddedCode_admitted {defs : List RptDef} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    {f d C : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hc : rptCheck defs=some sigs) (hp : rpu14PeakCheck defs=some peaks)
    (hσ : sigs[f]?=some σ) (hpk : peaks[f]?=some p)
    (hd : rpu14SourceGrade σ p≤d) (hC : rpu14SourceCoefficient (rptProg defs) σ p≤C) :
    ∃ certificate, ∀ s r,
      Eval (rpu14Uniform d) (fork (rpu14DiagonalRepack (rpu14PaddedCode certificate defs f C)) s) r ↔
        Eval (fxEntry (rptProg defs) f) (fork (rpu14PaddedCode certificate defs f C) leaf) r := by
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted hc hp hσ hpk hd hC
  refine ⟨certificate,?_⟩
  intro s r
  rw [rpu14PaddedCode_repack]
  exact (ha (rpu14PaddedCode certificate defs f C) s).2 r

theorem rpu14Diagonal_leaf_default (d : Nat) (s : Tree) :
    Eval (rpu14DiagonalTree d) (fork leaf s) (stem leaf) := by
  have hr : (rpu14URootPred d).value (rpu14DiagonalRepack leaf)=false := by
    cases he : (rpu14URootPred d).value (rpu14DiagonalRepack leaf) with
    | false => rfl
    | true =>
      obtain ⟨payload,hp⟩ := ((rpu14URoot_binding d (rpu14DiagonalRepack leaf)).mp he).2.1
      change leaf=fork rpu14ProofMarker payload at hp
      cases hp
  have ha : rpu14UAccept rpu14AllRules d (rpu14DiagonalRepack leaf)=false := by
    simp only [rpu14UAccept,hr,Bool.and_false]
  exact rpu14Diagonal_invalid d leaf s ha

end Tree
end TreeCalculus
