/-
# A genuine adaptive two-probe compiled controller

**`gac14Example_fast`** exhibits an initial success and result-dependent
answer. **`gac14Example_second`** exhibits an initial timeout followed by
success at the larger budget 4, returning tt after testing the observed
cost 4. **`gac14Example_second_other`** reaches that same second probe with
cost 3 and takes the other cost-test branch. All three are actual compiled
`EvalC` runs, with explicit source charges and numerical runtime ceilings.

Not proved here. The numerical ceilings use the proved conservative simulator
bound, not measured running times. These deterministic examples do not claim
self-cooperation or escape the proved grounding dilemma.
-/
import TreeCalculus.GatAdaptiveCompile

namespace TreeCalculus
namespace Gat

/-- A finite observation-data test of a unary cost against a literal threshold. -/
def gac14LeData : {n : Nat} → Nat → gac14Data n → gac14Data n
  | _, 0, d => .split d (.lit Tree.tt) (.lit Tree.ff) (.lit Tree.ff)
  | _, k+1, d => .split d (.lit Tree.tt) (gac14LeData k (.var 0)) (.lit Tree.ff)

/-- The finite threshold test reads the decoded exact cost, not remaining fuel. -/
theorem gac14LeData_eval : ∀ k {n : Nat} (d : gac14Data n) (s : Fin n → Tree) (j : Nat),
    gac14DataEval d s = Tree.num j →
      gac14DataEval (gac14LeData k d) s = gtBool (decide (j ≤ k))
  | 0, _, d, s, 0, h => by simp [gac14LeData,gac14DataEval,h,Tree.num,gtBool,Tree.tt,Tree.ff]
  | 0, _, d, s, j+1, h => by simp [gac14LeData,gac14DataEval,h,Tree.num,gtBool,Tree.tt,Tree.ff]
  | k+1, _, d, s, 0, h => by simp [gac14LeData,gac14DataEval,h,Tree.num,gtBool,Tree.tt,Tree.ff]
  | k+1, _, d, s, j+1, h => by
    have hi := gac14LeData_eval k (.var 0) (gac14Push (Tree.num j) s) j rfl
    simpa only [gac14LeData,gac14DataEval,h,Tree.num,Nat.succ_le_succ_iff] using hi

def gac14Answer {n : Nat} (r : Tree) : gac14Ctl n := .ret (.lit r)

/-- On a successful second probe, inspect its decoded exact cost. -/
def gac14Second (n : Nat) : gac14Ctl (n+1) :=
  .split (.var 0) (gac14Answer Tree.ff) (gac14Answer Tree.ff)
    (.split (gac14LeData 3 (.var 0)) (gac14Answer Tree.tt)
      (gac14Answer Tree.ff) (gac14Answer Tree.ff))

/-- Initial success inspects result; timeout selects the larger second budget. -/
def gac14AfterFirst : gac14Ctl 1 :=
  .split (.var 0)
    (.probe 4 (gac14Second 1))
    (gac14Answer Tree.ff)
    (.split (.var 1) (gac14Answer Tree.ff) (gac14Answer Tree.tt) (gac14Answer Tree.ff))

def gac14Example : gac14Ctl 0 := .probe 1 gac14AfterFirst

theorem gac14I_timeout (A : Tree) : ∀ r j, Tree.EvalC garI A r j → 1 < j := by
  intro r j h
  have he := (Tree.EvalC.det h (garI_run A)).2
  omega

theorem gac14Example_trace_fast :
    gac14Exec (gac14Compile gac14Example) gfbCB gac14Example gac14Empty
      [some (Tree.tt,1)] Tree.tt 2 := by
  apply gac14Exec.hit (c := 0) (Tree.EvalC.k Tree.tt _) (by decide)
  apply gac14Exec.splitFork rfl
  apply gac14Exec.splitStem rfl
  exact .ret _ _

theorem gac14Example_trace_defect :
    gac14Exec (gac14Compile gac14Example) gfbDB gac14Example gac14Empty
      [some (Tree.ff,1)] Tree.ff 2 := by
  apply gac14Exec.hit (c := 0) (Tree.EvalC.k Tree.ff _) (by decide)
  apply gac14Exec.splitFork rfl
  apply gac14Exec.splitLeaf rfl
  exact .ret _ _

theorem gac14Example_trace_second :
    gac14Exec (gac14Compile gac14Example) garI gac14Example gac14Empty
      [none,some (gac14Compile gac14Example,4)] Tree.tt 7 := by
  apply gac14Exec.timeout (c := 5) (gac14I_timeout _)
  apply gac14Exec.splitLeaf rfl
  apply gac14Exec.hit (c := 0) (garI_run _) (by decide)
  apply gac14Exec.splitFork rfl
  apply gac14Exec.splitLeaf rfl
  exact .ret _ _

/-- An opponent taking exactly three steps on any final-self-shaped input. -/
def gac14Three : Tree := .fork (.fork .leaf .leaf) (.fork .leaf gfbDB)

theorem gac14Three_run (W : Tree) : Tree.EvalC gac14Three (gfbSelf W) Tree.ff 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k _ _) (Tree.EvalC.k _ _)

theorem gac14Three_timeout (W : Tree) :
    ∀ r j, Tree.EvalC gac14Three (gfbSelf W) r j → 1 < j := by
  intro r j h
  have he := (Tree.EvalC.det h (gac14Three_run W)).2
  omega

theorem gac14Example_trace_second_other :
    gac14Exec (gac14Compile gac14Example) gac14Three gac14Example gac14Empty
      [none,some (Tree.ff,3)] Tree.ff 6 := by
  apply gac14Exec.timeout (c := 4) (gac14Three_timeout _)
  apply gac14Exec.splitLeaf rfl
  apply gac14Exec.hit (c := 0) (gac14Three_run _) (by decide)
  apply gac14Exec.splitFork rfl
  apply gac14Exec.splitStem rfl
  exact .ret _ _

theorem gac14Example_fast : ∃ n, Tree.EvalC (gac14Compile gac14Example) gfbCB Tree.tt n ∧
    727 ≤ n ∧ n ≤ 7650 := by
  obtain ⟨n,hn,hl,hu⟩ := gac14Forward gac14Example_trace_fast
  have he : gac14Upper gac14Example gac14Empty [some (Tree.tt,1)] + 725 = 7650 := rfl
  exact ⟨n,hn,hl,by rw [he] at hu; exact hu⟩

theorem gac14Example_second : ∃ n, Tree.EvalC (gac14Compile gac14Example) garI Tree.tt n ∧
    732 ≤ n ∧ n ≤ 29319 := by
  obtain ⟨n,hn,hl,hu⟩ := gac14Forward gac14Example_trace_second
  have he : gac14Upper gac14Example gac14Empty
      [none,some (gac14Compile gac14Example,4)] + 725 = 29319 := rfl
  exact ⟨n,hn,hl,by rw [he] at hu; exact hu⟩

theorem gac14Example_second_other : ∃ n,
    Tree.EvalC (gac14Compile gac14Example) gac14Three Tree.ff n ∧ 731 ≤ n ∧ n ≤ 26315 := by
  obtain ⟨n,hn,hl,hu⟩ := gac14Forward gac14Example_trace_second_other
  have he : gac14Upper gac14Example gac14Empty [none,some (Tree.ff,3)] + 725 = 26315 := rfl
  exact ⟨n,hn,hl,by rw [he] at hu; exact hu⟩

theorem gac14Example_realizes :
    gadRealizes (gac14Compile gac14Example) (gac14Policy gac14Example gac14Empty) :=
  gac14Realizes gac14Example

theorem gac14Example_not_both :
    ¬ (Tree.Eval (gac14Compile gac14Example) (gac14Compile gac14Example) Tree.tt ∧
      ∀ Y, Tree.Eval (gac14Compile gac14Example) Y Tree.tt →
        Tree.Eval Y (gac14Compile gac14Example) Tree.tt) := gac14NotBoth gac14Example

end Gat
end TreeCalculus
