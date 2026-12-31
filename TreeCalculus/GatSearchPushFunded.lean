/-
# A nonempty paid region for the actual new intensional agent

At positive proof grade five the actual incremental search examines a nonempty
prefix, but no certificate proves an evaluation sentence. Its weighted execution
is uniform over the literal Ax and the two programs inside that sentence: this
is computed from the actual source, not postulated target independence. Together
with the literal self-query theorem it funds the named new FairBot against the
actual grounded simulator, with success/default branches of the same source.

Not proved here: improved cooperation, a comparative old/new agent speedup,
all proof grades/arena budgets, persistent state between opponent calls, theory
transport, or physical memory bounds. Source-only until separately validated.
-/
import TreeCalculus.GatSearchPushBot

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- The target class is literally `Ev Y Z tt`. The checker never needs to
inspect the arbitrary programs Y/Z at this grade; that fact is paid/proved here. -/
theorem gspSearch_eval5_weighted (Ax Y Z : Tree) :
    Tree.gcFOW gspSearchProgram 200 [.fork Ax (.fork (gpwN 5) (gpwEv Y Z Tree.tt))]
      gspSearchF = some (Tree.ff,3268,377094) := by
  rfl

theorem gspSearch_eval5_paid (Ax Y Z : Tree) :
    Tree.EvalC gspSearchT (.fork Ax (.fork (gpwN 5) (gpwEv Y Z Tree.tt))) Tree.ff 377112 := by
  have h := Tree.gcFOW_sound gspSearchProgram 200
    [.fork Ax (.fork (gpwN 5) (gpwEv Y Z Tree.tt))] gspSearchF Tree.ff 3268 377094
    (gspSearch_eval5_weighted Ax Y Z)
  exact gcEntry_sim (P := gspSearchProgram) (f := 35) (body := gspSearchF) rfl h

theorem gspSearch_eval5_exhausted (Ax Y Z : Tree) : ¬gpwPrv Ax 5 (gpwEv Y Z Tree.tt) := by
  intro hp
  have ht := (gspSearch_tt (Ax := Ax) (kN := gpwN 5) (s := gpwEv Y Z Tree.tt)).2
    (by simpa only [gpwVal_N] using hp)
  have he := Tree.Eval.det ht (gspSearch_eval5_paid Ax Y Z).eval
  cases he

def gspFairBot5Time : Nat := gfbNQ gspSearchT gspBotAx 5+377114

theorem gspFairBot5_paid (Y : Tree) :
    Tree.EvalC (gspFairBot 5) Y Tree.ff gspFairBot5Time := by
  have hq := gspFairBot_query 5 Y
  have hs := gspSearch_eval5_paid gspBotAx Y (gspFairBot 5)
  have ht : Tree.EvalC (gspFairBot 5) Y Tree.ff
      (1+gfbNQ gspSearchT gspBotAx 5+377112+1) := .s (.k _ _) hq hs
  exact ht.cast (by unfold gspFairBot5Time; omega)

theorem gspFairBot5Time_bound : gspFairBot5Time ≤ 377334 := by
  exact Nat.add_le_add_right (gfbNQ_le gspSearchT gspBotAx 5) 377114

/-- An inhabited positive-grade region for this actual self-naming agent and
simulator. Both sides return ff; no strategic improvement is inferred. -/
theorem gspFairBot5_funded (default : Tree) (b : Nat) (hb : 377334 ≤ b) : ∃ m,
    Tree.EvalC (gspFairBot 5) (garGS default b) Tree.ff gspFairBot5Time ∧
    Tree.EvalC (garGS default b) (gspFairBot 5) Tree.ff m ∧
    gspFairBot5Time ≤ b ∧ gspFairBot5Time < m ∧ m ≤ 4000*gspFairBot5Time+2855 := by
  have ha := gspFairBot5_paid (garGS default b)
  have hp : gspFairBot5Time ≤ b := Nat.le_trans gspFairBot5Time_bound hb
  obtain ⟨m,hm,hl,hu⟩ := garGS_copy ha hp
  exact ⟨m,ha,hm,hp,hl,hu⟩

/-- Below the exact same run's cost, the simulator takes its actual default. -/
theorem gspFairBot5_insufficient (default : Tree) (b : Nat) (hb : b < gspFairBot5Time) :
    Tree.Eval (garGS default b) (gspFairBot 5) default := by
  have ha := gspFairBot5_paid (garGS default b)
  obtain ⟨m,hm,_,_⟩ := garGS_default (d := default) (b := b) (by
    intro r j hj
    have he := (Tree.EvalC.det hj ha).2
    rw [he]
    exact hb)
  exact hm.eval

theorem gspFairBot5_inhabited : ∃ m,
    Tree.EvalC (gspFairBot 5) (garGS Tree.tt 377334) Tree.ff gspFairBot5Time ∧
    Tree.EvalC (garGS Tree.tt 377334) (gspFairBot 5) Tree.ff m := by
  obtain ⟨m,ha,hb,_,_,_⟩ := gspFairBot5_funded Tree.tt 377334 (Nat.le_refl _)
  exact ⟨m,ha,hb⟩

end Gat
end TreeCalculus
