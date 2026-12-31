/-
# A nonempty paid-comparison region and arbitrary surplus horizons

These are complete closed runs from the internally constructed zero store.
Both entries stop at the first K certificate at grade five. Arbitrarily many
additional scheduled rounds preserve the same reached workload and exact costs.
The general component-ledger comparison is in `GatSearchPushCompare`; this
family proves its quantitative region is inhabited, including real early exit.

Not proved here: growing-horizon asymptotic separation, a universal speedup,
strategic-agent equivalence, or physical allocation bounds. Remote check pending.
-/
import TreeCalculus.GatSearchPushCompare

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem gspK_row0 : gspWitness .leaf r15SearchKTarget 0=none := by
  simp [gspWitness,gsc14Sized] <;> decide +kernel
theorem gspK_row1 : gspWitness .leaf r15SearchKTarget 1=none := by
  simp [gspWitness,gsc14Sized] <;> decide +kernel
theorem gspK_row2 : gspWitness .leaf r15SearchKTarget 2=none := by
  simp [gspWitness,gsc14Sized,gsc14Split] <;> decide +kernel
theorem gspK_row3 : gspWitness .leaf r15SearchKTarget 3=none := by
  simp [gspWitness,gsc14Sized,gsc14Split] <;> decide +kernel
theorem gspK_row4 : gspWitness .leaf r15SearchKTarget 4=none := by
  simp [gspWitness,gsc14Sized,gsc14Split] <;> decide +kernel
theorem gspK_row5 : gspWitness .leaf r15SearchKTarget 5=some (gpwPK .leaf .leaf) := by
  simp [gspWitness,gsc14Sized,gsc14Split] <;> decide +kernel

def gspKOutput : Tree := r15SearchControllerOutput (5,some (gpwPK .leaf .leaf))

theorem gspK_weighted :
    Tree.gcFOW gspProgram 200 [gspInput .leaf r15SearchKTarget 6] gspEntryF =
      some (gspKOutput,3215,374321) := by
  simp [gspKOutput,r15SearchControllerOutput,r15SearchStateTree,r15SearchRows,
    gsc14Sized,gsc14Split] <;> decide +kernel

theorem gspK_cold_weighted :
    Tree.gcFOW gspColdProgram 200 [gspInput .leaf r15SearchKTarget 6] gspColdEntryF =
      some (gspKOutput,5867,667258) := by
  simp [gspKOutput,r15SearchControllerOutput,r15SearchStateTree,r15SearchRows,
    gsc14Sized,gsc14Split] <;> decide +kernel

theorem gspK_paid :
    Tree.EvalC gspControllerT (gspInput .leaf r15SearchKTarget 6) gspKOutput 374339 := by
  have h := Tree.gcFOW_sound gspProgram 200 [gspInput .leaf r15SearchKTarget 6]
    gspEntryF gspKOutput 3215 374321 gspK_weighted
  exact gcEntry_sim (P := gspProgram) (f := 32) (body := gspEntryF) rfl h

theorem gspK_cold_paid :
    Tree.EvalC gspColdControllerT (gspInput .leaf r15SearchKTarget 6) gspKOutput 667276 := by
  have h := Tree.gcFOW_sound gspColdProgram 200 [gspInput .leaf r15SearchKTarget 6]
    gspColdEntryF gspKOutput 5867 667258 gspK_cold_weighted
  exact gcEntry_sim (P := gspColdProgram) (f := 34) (body := gspColdEntryF) rfl h

/-- The general comparison condition is established from actual executions. -/
theorem gspComparison_inhabited :
    gspRetentionWork .leaf .leaf r15SearchKTarget 0 6 <
      gspSavedWork .leaf .leaf r15SearchKTarget 0 6+2 := by
  have h := (gspComparison_ledger gspK_paid gspK_cold_paid).2
  omega

theorem gspK_spec_surplus (d : Nat) :
    gspSpec .leaf r15SearchKTarget 0 (d+6)=(5,some (gpwPK .leaf .leaf)) := by
  simp only [gspSpec,Nat.reduceAdd,gspK_row0,gspK_row1,gspK_row2,gspK_row3,gspK_row4,gspK_row5]

theorem gspK_weight_surplus (d : Nat) :
    gspLoopWeight .leaf .leaf r15SearchKTarget 0 (d+6) =
      gspLoopWeight .leaf .leaf r15SearchKTarget 0 6 := by
  simp only [gspLoopWeight,Nat.reduceAdd,gspK_row0,gspK_row1,gspK_row2,gspK_row3,gspK_row4,gspK_row5]

theorem gspK_cold_weight_surplus (d : Nat) :
    gspColdLoopWeight .leaf .leaf r15SearchKTarget 0 (d+6) =
      gspColdLoopWeight .leaf .leaf r15SearchKTarget 0 6 := by
  simp only [gspColdLoopWeight,Nat.reduceAdd,gspK_row0,gspK_row1,gspK_row2,gspK_row3,gspK_row4,gspK_row5]

/-- An infinite nonempty family of actual comparisons, with identical outputs
and arbitrary surplus schedule. The reached proof grade remains five. -/
theorem gspK_paid_family (d : Nat) :
    Tree.EvalC gspControllerT (gspInput .leaf r15SearchKTarget (d+6)) gspKOutput 374339 ∧
    Tree.EvalC gspColdControllerT (gspInput .leaf r15SearchKTarget (d+6)) gspKOutput 667276 ∧
    374339+292937=667276 := by
  have ha := gspController_paid .leaf r15SearchKTarget (d+6)
  have hb := gspColdController_paid .leaf r15SearchKTarget (d+6)
  have he := (gspController_count_eq gspK_paid).2
  have hf := (Tree.EvalC.det gspK_cold_paid (gspColdController_paid .leaf r15SearchKTarget 6)).2
  rw [gspK_spec_surplus,gspK_weight_surplus,← he] at ha
  rw [gspK_spec_surplus,gspK_cold_weight_surplus,← hf] at hb
  exact ⟨ha,hb,by decide⟩

def gspColdChecked (Ax s : Tree) (n : Nat) : Nat → List Tree
  | 0 => gspVisited (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n))
  | d+1 => gspVisited (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n)) ++
      match gspWitness Ax s n with
      | none => gspColdChecked Ax s (n+1) d
      | some _ => []

/-- Root-check multiplicity is distinct from the rule-count saving above. -/
theorem gspK_check_multiplicity (d : Nat) :
    (gspChecked .leaf r15SearchKTarget 0 (d+6)).length=17 ∧
    (gspColdChecked .leaf r15SearchKTarget 0 (d+6)).length=32 ∧
    (gspChecked .leaf r15SearchKTarget 0 (d+6)).Nodup := by
  refine ⟨?_,?_,gspChecked_nodup _ _ _ _⟩
  · simp only [gspChecked,Nat.reduceAdd,gspK_row0,gspK_row1,gspK_row2,gspK_row3,gspK_row4,gspK_row5,
      List.append_nil]
    simp [gspVisited,gsc14Sized,gsc14Split] <;> decide +kernel
  · simp only [gspColdChecked,Nat.reduceAdd,gspK_row0,gspK_row1,gspK_row2,gspK_row3,gspK_row4,gspK_row5,
      List.append_nil]
    simp [gspVisited,r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

end Gat
end TreeCalculus
