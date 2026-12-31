/-
# Two actual copying source programs for one own-tier interpreter slice

**`rpu14VerticalCopy_run`** duplicates every normal input.
**`rpu14VerticalStep_trace`** constructs and inspects the actual duplicate
normal pair before incrementing the safe accumulator; the copy is evaluated.
**`rpu14VerticalFold_run`** executes a genuine structural fold and returns
the unary size of every normal input. **`rpu14Vertical_resources`** checks
both original analyses, complete peak analyses and exact source constants
at degree one with the shared symbolic allowance `2^20`.

Not proved here. These are admitted source candidates; the same fixed U_1
must still validate their serialized certificates and run both compiled codes.
-/
import TreeCalculus.ReflPolyUniformSourceBound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14VerticalCopyDefs : List RptDef := [.plain (.fork (.var 1) (.var 1))]
def rpu14VerticalStep : FO := .case (.fork (.var 1) (.var 1)) .leaf .leaf (.stem (.var 2))
def rpu14VerticalFoldOut : FO := .call 1 (.fork (.fork (.var 1) .leaf) .leaf)
def rpu14VerticalFoldDefs : List RptDef :=
  [.plain rpu14VerticalStep,.fold 0 0 0 .keep .keep .keep,.plain rpu14VerticalFoldOut]

def rpu14VerticalCopySigs : List RptSig := (rptCheck rpu14VerticalCopyDefs).getD []
def rpu14VerticalFoldSigs : List RptSig := (rptCheck rpu14VerticalFoldDefs).getD []
def rpu14VerticalCopyPeaks : List Rpu14PeakSig := (rpu14PeakCheck rpu14VerticalCopyDefs).getD []
def rpu14VerticalFoldPeaks : List Rpu14PeakSig := (rpu14PeakCheck rpu14VerticalFoldDefs).getD []
def rpu14VerticalCopySig : RptSig := (rpu14VerticalCopySigs[0]?).getD ⟨.c 0,.c 0,0⟩
def rpu14VerticalFoldSig : RptSig := (rpu14VerticalFoldSigs[2]?).getD ⟨.c 0,.c 0,0⟩
def rpu14VerticalCopyPeak : Rpu14PeakSig := (rpu14VerticalCopyPeaks[0]?).getD ⟨.c 0,0⟩
def rpu14VerticalFoldPeak : Rpu14PeakSig := (rpu14VerticalFoldPeaks[2]?).getD ⟨.c 0,0⟩

theorem rpu14Vertical_resources :
    rptCheck rpu14VerticalCopyDefs=some rpu14VerticalCopySigs ∧
    rptCheck rpu14VerticalFoldDefs=some rpu14VerticalFoldSigs ∧
    rpu14PeakCheck rpu14VerticalCopyDefs=some rpu14VerticalCopyPeaks ∧
    rpu14PeakCheck rpu14VerticalFoldDefs=some rpu14VerticalFoldPeaks ∧
    rpu14VerticalCopySigs[0]?=some rpu14VerticalCopySig ∧
    rpu14VerticalFoldSigs[2]?=some rpu14VerticalFoldSig ∧
    rpu14VerticalCopyPeaks[0]?=some rpu14VerticalCopyPeak ∧
    rpu14VerticalFoldPeaks[2]?=some rpu14VerticalFoldPeak ∧
    rpu14SourceResource 1 (2^20) (rptProg rpu14VerticalCopyDefs) rpu14VerticalCopySig rpu14VerticalCopyPeak ∧
    rpu14SourceResource 1 (2^20) (rptProg rpu14VerticalFoldDefs) rpu14VerticalFoldSig rpu14VerticalFoldPeak := by
  decide +kernel

theorem rpu14VerticalCopy_run (n s : Tree) :
    Run (rptProg rpu14VerticalCopyDefs) [fork n s]
      ((RptDef.plain (.fork (.var 1) (.var 1))).body 0) (fork n n) := by
  repeat rpt_step

/-- The duplicate pair is the scrutinee of the actual case trace. -/
theorem rpu14VerticalStep_trace (P : List FO) (n s : Tree) :
    gcRunC P [s,n,fork n s] rpu14VerticalStep (stem s)
      (1+1+1+(1+1)+1) ((31+31+17)+(45+9)+425) :=
  .caseFork (k:=3) (k':=2) (n:=79) (n':=54)
    (.fork (k1:=1) (k2:=1) (n1:=31) (n2:=31) (.var rfl) (.var rfl)) (.stem (.var rfl))

theorem rpu14VerticalStep_run (n s : Tree) :
    Run (rptProg rpu14VerticalFoldDefs) [fork n s]
      ((RptDef.plain rpu14VerticalStep).body 0) (stem s) :=
  .caseFork (.var rfl) (rptRunC_run (rpu14VerticalStep_trace _ n s))

theorem rpu14VerticalFold_body : ∀ x p s,
    Run (rptProg rpu14VerticalFoldDefs) [fork (fork x p) s]
      (rptFoldBody 1 0 0 0 .keep .keep .keep) (rptStems x.size s)
  | leaf,p,s => by
    have hs := rpu14VerticalStep_run (fork leaf p) s
    repeat rpt_step
  | stem x,p,s => by
    have ih := rpu14VerticalFold_body x p s
    have hs := rpu14VerticalStep_run (fork (stem x) p) (rptStems x.size s)
    repeat rpt_step
  | fork x y,p,s => by
    have hx := rpu14VerticalFold_body x p s
    have hy := rpu14VerticalFold_body y p (rptStems x.size s)
    have hs := rpu14VerticalStep_run (fork (fork x y) p) (rptStems y.size (rptStems x.size s))
    have he : Run (rptProg rpu14VerticalFoldDefs) [fork (fork (fork x y) p) s]
        (rptFoldBody 1 0 0 0 .keep .keep .keep)
        (stem (rptStems y.size (rptStems x.size s))) := by repeat rpt_step
    change Run (rptProg rpu14VerticalFoldDefs) [fork (fork (fork x y) p) s]
      (rptFoldBody 1 0 0 0 .keep .keep .keep) (stem (rptStems (x.size+y.size) s))
    rw [rptStems_add] at he
    exact he

theorem rpu14VerticalFold_run (n s : Tree) :
    Run (rptProg rpu14VerticalFoldDefs) [fork n s]
      ((RptDef.plain rpu14VerticalFoldOut).body 2) (num n.size) := by
  have hf := rpu14VerticalFold_body n leaf leaf
  rw [rptStems_num] at hf
  repeat rpt_step

end Tree
end TreeCalculus
