/-
# Paid compiler-weight ledgers at every actual source-machine cut

The existing closed service run supplies the total weight. At any finite cut,
the machine's actual returned control supplies the continuation input; spent
weight plus its actual completion weight equals that same total. The concrete
mixed-history example has total compiler weight483697 (tree entry adds18),
for every cutoff. No suspended-state correctness or cost endpoint is assumed.

Not proved here: physical cost per source transition, physical lookup/space,
individual compiled tree-rule suspension, external checkpoint authentication,
or persistent strategic-agent state. Source-only pending a separate grant.
-/
import TreeCalculus.GatSearchPushSuspend

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem gspResume_ledger (Ax : Tree) (rs : List (Option (Tree × Tree))) (cut : Nat) :
    let p := gspSmallRun gspServiceProgram cut (gspServiceControl Ax rs)
    ∃ extra remaining total,
      gspSmallRun gspServiceProgram extra p.1=
        (.value (gspServiceOutput Ax rs) .done,remaining) ∧
      p.2+remaining=total ∧ extra≤3*(gspServiceBudget Ax 0 rs+1000) ∧
      Tree.EvalC gspServiceT (gspServiceInput Ax rs) (gspServiceOutput Ax rs) (total+18) ∧
      total≤437*(gspServiceBudget Ax 0 rs+1000) := by
  obtain ⟨t,w,hr,hb,hc⟩ := gspService_suspendible Ax rs
  have hf := gspSmallRun_finished hr cut
  have he : t+cut=cut+t := by omega
  rw [he,gspSmallRun_resume] at hf
  let p := gspSmallRun gspServiceProgram cut (gspServiceControl Ax rs)
  let q := gspSmallRun gspServiceProgram t p.1
  have hq : (q.1,p.2+q.2)=(.value (gspServiceOutput Ax rs) .done,w) := hf
  have hv := congrArg Prod.fst hq
  have hw := congrArg Prod.snd hq
  obtain ⟨m,hm,hu⟩ := gspService_tree Ax rs
  have hn := (Tree.EvalC.det hc hm).2
  exact ⟨t,q.2,w,Prod.ext hv rfl,hw,hb,hc,by omega⟩

theorem gspResume_spent_bound (Ax : Tree) (rs : List (Option (Tree × Tree))) (cut : Nat) :
    (gspSmallRun gspServiceProgram cut (gspServiceControl Ax rs)).2≤
      437*(gspServiceBudget Ax 0 rs+1000) := by
  obtain ⟨extra,remaining,total,_,hw,_,_,hu⟩ := gspResume_ledger Ax rs cut
  omega

/-- Correctness is derived for actual returned cuts, not accepted as a
property of arbitrary incoming continuation records. -/
theorem gspResume_valid (Ax : Tree) (rs : List (Option (Tree × Tree))) (cut : Nat) :
    (gspSmallRun gspServiceProgram cut (gspServiceControl Ax rs)).1≠.invalid := by
  intro hi
  obtain ⟨extra,remaining,total,hq,_,_,_,_⟩ := gspResume_ledger Ax rs cut
  rw [hi,gspSmallRun_stuck gspServiceProgram .invalid rfl extra] at hq
  have he := congrArg Prod.fst hq
  cases he

/-- An arbitrary-cut family of the SAME concrete mixed growth/query workload,
with the exact compiler weight established by its already checked execution. -/
theorem gspResume_example (cut : Nat) :
    let p := gspSmallRun gspServiceProgram cut
      (gspServiceControl .leaf gspServiceExampleRequests)
    ∃ extra remaining,
      gspSmallRun gspServiceProgram extra p.1=(.value gspServiceExampleOutput .done,remaining) ∧
      p.2+remaining=483697 ∧ extra≤3*(gspServiceBudget .leaf 0 gspServiceExampleRequests+1000) := by
  obtain ⟨extra,remaining,total,hq,hw,hb,hc,_⟩ :=
    gspResume_ledger .leaf gspServiceExampleRequests cut
  have he : gspServiceOutput .leaf gspServiceExampleRequests=gspServiceExampleOutput := by
    simp only [gspServiceOutput,gspService_example_spec,gspServiceExampleOutput]
  rw [he] at hq hc
  have hn := (Tree.EvalC.det hc gspService_example_exact_paid).2
  exact ⟨extra,remaining,hq,by omega,hb⟩

end Gat
end TreeCalculus
