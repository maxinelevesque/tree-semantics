/-
# Native defining evidence and paid self-cooperation for the actual new agent

The literal search replacement changes both the agent and its axiom source.
The defining evidence is derived for that actual source, using paid axiom/query
construction and the original native checker. Bounded Loeb and the new Ax's
proved truth then yield an inhabited self-cooperation family. A separate paid
execution theorem binds that behavior to the actual incremental code.

Not proved here: improved cooperation relative to an old agent, comparative
agent speedup, a cooperative grounded-simulator region, between-call retained
state in the agent, or physical implementation bounds. The proved grade5
simulator region is separate. Source-only until separately remotely checked.
-/
import TreeCalculus.GatSearchPushFunded

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Generic in S so arithmetic proofs do not normalize a large closed code. -/
theorem gspGenericR1_ap (S kN s : Tree) :
    Tree.ap 421 (gfbAxOf S) (.stem (.fork kN s))=some (gfbR1 S (gfbAxOf S) kN s) := by
  have h := gfbAx_run_stem S (.fork kN s)
  refine Tree.ap_mono_le ?_ h.ap
  simp only [gfbB1,gfbImpE,gfbQE,gfbEvE,gfbFstE,gfbSndE,gfbSelfE,gfbStemE,gpvMkF,
    gfbAbsCost,Tree.Expr.abs,Tree.Expr.overhead,gfbFstC,gfbSndC] <;> omega

theorem gspGenericR2_ap (S x y z xz yz r : Tree) :
    Tree.ap 2719 (gfbAxOf S) (.fork (.fork x y) (.fork z (.fork xz (.fork yz r))))=
      some (gfbR2 x y z xz yz r) := by
  have h := gfbAx_run_fork S (.fork x y) (.fork z (.fork xz (.fork yz r)))
  refine Tree.ap_mono_le ?_ h.ap
  simp only [gfbB2,gfbB2Cost,gfbImpE,gfbEvE,gfbFstE,gfbSndE,gfbSNodeE,gfbStemE,gpvMkF,
    gfbAbsCost,Tree.Expr.abs,Tree.Expr.overhead,gfbFstC,gfbSndC,gfbSnd] <;> omega

def gspDefC0 : Nat := 3600

/-- Native certificates of the defining fact name this S and this literal FOf.
No agreement with any other agent or search tree is assumed. -/
theorem gspGenericDef (S : Tree) (k : Nat) (Y : Tree) :
    gpwPrv (gfbAxOf S) (16 * (gfbFOf S (gfbAxOf S) k).size + 12 * Y.size + gspDefC0)
      (gpwImp (gpwBx k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt)) (gpwEv (gfbFOf S (gfbAxOf S) k) Y Tree.tt)) := by
  -- R1: the box gives the search's answer
  have PR1 : gpwPrv (gfbAxOf S) (421 + (Tree.stem (.fork (gpwN k) (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt))).size + 12)
      (gpwImp (gpwBx k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt))
        (gpwEv S (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt)) Tree.tt)) :=
    gpwPrv_ax (gspGenericR1_ap S (gpwN k) (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt))
  -- the two known sub-runs
  have PE1 : gpwPrv (gfbAxOf S) (1 + (Tree.fork .leaf S).size + Y.size + 8)
      (gpwEv (.fork .leaf S) Y S) :=
    gpwPrv_run (Tree.EvalC.k S Y)
  have PE2 : gpwPrv (gfbAxOf S) (gfbNQ S (gfbAxOf S) k + (gfbQ S (gfbAxOf S) k).size + Y.size + 8)
      (gpwEv (gfbQ S (gfbAxOf S) k) Y (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt))) :=
    gpwPrv_run (gfbQ_run S (gfbAxOf S) k Y)
  -- R2: the S step of FairBot's run
  have PR2 : gpwPrv (gfbAxOf S) (2719 + (Tree.fork (.fork (.fork .leaf S) (gfbQ S (gfbAxOf S) k))
        (.fork Y (.fork S (.fork (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt))
          Tree.tt)))).size + 12)
      (gpwImp (gpwEv (.fork .leaf S) Y S)
        (gpwImp (gpwEv (gfbQ S (gfbAxOf S) k) Y (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt)))
          (gpwImp (gpwEv S (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt)) Tree.tt)
            (gpwEv (gfbFOf S (gfbAxOf S) k) Y Tree.tt)))) :=
    gpwPrv_ax (gspGenericR2_ap S (.fork .leaf S) (gfbQ S (gfbAxOf S) k) Y S
      (gfbQuery (gfbAxOf S) k (gpwEv Y (gfbFOf S (gfbAxOf S) k) Tree.tt)) Tree.tt)
  have M1 := gpwPrv_mp PR2 PE1
  have M2 := gpwPrv_mp M1 PE2
  have P5 := gpwSyl (gpwProp (gfbAxOf S)) PR1 M2
  simp only [gpwProp] at P5
  have hF := gfbFOf_size S (gfbAxOf S) k
  have hQ := gfbQ_size_ge S (gfbAxOf S) k
  have hN := gfbNQ_le S (gfbAxOf S) k
  have hF' : (gfbFOf S (gfbAxOf S) k).size = S.size + (gfbQ S (gfbAxOf S) k).size + 4 := hF
  refine gpwPrv_mono ?_ P5
  simp only [gspDefC0, gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

def gspGenericBotConst (S : Tree) : Nat :=
  (gfbFOf S (gfbAxOf S) 0).size-2*(gpwN 0).size

theorem gspGenericBot_size (S : Tree) (k : Nat) :
    (gfbFOf S (gfbAxOf S) k).size=gspGenericBotConst S+2*(gpwN k).size := by
  unfold gspGenericBotConst
  simp only [gfbFOf,gfbComp,gfbQ,gfbSelf,gfbV,gfbBF,gfbEvE,gfbSelfE,gfbStemE,gpvMkF,
    Tree.Expr.abs,Tree.Expr.lam,Tree.size,Tree.tt] <;> omega

def gspSelfThreshold (S : Tree) : Nat :=
  2*(3456*gspGenericBotConst S+2*gspDefC0+3203900)+gfbSqOf 8712

theorem gspGenericSelf_of (S : Tree) (hAx : GpwAxTrue (gfbAxOf S)) (k : Nat)
    (hk : 3456*(gfbFOf S (gfbAxOf S) k).size+2*gspDefC0+3203900+1800*gpwB k≤k) :
    Tree.Eval (gfbFOf S (gfbAxOf S) k) (gfbFOf S (gfbAxOf S) k) Tree.tt := by
  have hh := gspGenericDef S k (gfbFOf S (gfbAxOf S) k)
  have hp := gpwTreeLob hh (by simp only [gpwEv,Tree.size,Tree.tt]; omega)
  exact Tree.eval_iff_ap.2 (gpwSound_prv hAx hp)

theorem gspGenericSelf (S : Tree) (hAx : GpwAxTrue (gfbAxOf S)) (k : Nat)
    (hk : gspSelfThreshold S≤k) :
    Tree.Eval (gfbFOf S (gfbAxOf S) k) (gfbFOf S (gfbAxOf S) k) Tree.tt := by
  apply gspGenericSelf_of S hAx k
  have h1 := gspGenericBot_size S k
  have h2 := gpwN_size k
  unfold gspSelfThreshold at hk
  have hk' : 2*(3456*gspGenericBotConst S+2*gspDefC0+3203900)≤k :=
    Nat.le_trans (Nat.le_add_right _ _) hk
  have h3 : 2*8712*gpwB k≤k := gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  clear hk
  revert h1 h2 hk' h3
  generalize gspGenericBotConst S=F
  generalize gspDefC0=C
  generalize (gfbFOf S (gfbAxOf S) k).size=s
  generalize (gpwN k).size=v
  generalize gpwB k=b
  intro h1 h2 hk' h3
  have he : 3456*s+2*C+3203900+1800*b≤(3456*F+2*C+3203900)+8712*b := by
    clear hk' h3
    subst h1
    omega
  have hh : 2*(8712*b)≤k := by rw [← Nat.mul_assoc]; exact h3
  exact Nat.le_trans he (gfbHalf hk' hh)

/-- Specialization to the actual new search, actual new Ax, and own self-code. -/
theorem gspSelfCoop (k : Nat) (hk : gspSelfThreshold gspSearchT≤k) :
    Tree.Eval (gspFairBot k) (gspFairBot k) Tree.tt :=
  gspGenericSelf gspSearchT gspBotAx_true k hk

/-- The same source's paid run; the search cost is not inferred from proof
existence alone, but from its separately compiled execution theorem. -/
theorem gspSelfCoop_paid (k : Nat) (hk : gspSelfThreshold gspSearchT≤k) : ∃ m,
    Tree.EvalC (gspFairBot k) (gspFairBot k) Tree.tt m ∧
      m≤gspFairBotBudget k (gspFairBot k) := by
  obtain ⟨m,hm,hb⟩ := gspFairBot_tree k (gspFairBot k)
  have he := Tree.Eval.det hm.eval (gspSelfCoop k hk)
  rw [he] at hm
  exact ⟨m,hm,hb⟩

theorem gspSelfCoop_inhabited : ∃ k m,
    Tree.EvalC (gspFairBot k) (gspFairBot k) Tree.tt m ∧
      m≤gspFairBotBudget k (gspFairBot k) := by
  obtain ⟨m,hm,hb⟩ := gspSelfCoop_paid (gspSelfThreshold gspSearchT) (Nat.le_refl _)
  exact ⟨_,m,hm,hb⟩

end Gat
end TreeCalculus
