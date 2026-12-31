/-
# A computable finite adaptive-controller compiler with actual adequacy

**`gac14Forward`** turns every source trace into an actual `EvalC` run,
with source charge plus 725 at most runtime, and runtime at most the explicit
source upper recurrence plus 725. **`gac14Reverse`** reconstructs a source
trace from every actual run, preserving its result and both bounds.
**`gac14SelfLiteral`** proves the primitive reconstructs the same final
compiled bot used by every probe. **`gac14Realizes`** proves the existing
semantic adequacy relation, so **`gac14NotBoth`** is a compiler corollary.

The compiler is an explicit FO program table, `fxEntry`, and a literal
self-application wrapper. Controller data expressions cannot inspect the
private opponent/self suffix. Only the trusted probe primitive reads it.

Not proved here. This is a finite structural controller language with literal
budgets selected by control flow, not every computable policy. No loops,
parallel/memoized simulation, randomization or raw-code inspection are added.
These are operational metatheorems, not object-checker proofs.
-/
import TreeCalculus.GatAdaptiveCompileCore

namespace TreeCalculus
namespace Gat

def gac14SelfFO (w : Tree.FO) : Tree.FO := .fork (.stem w) (.fork .leaf w)

/-- Input is Y paired with W. Reconstruct final self, then start the controller
with empty public data and private suffix [self,W,Y,input]. -/
def gac14Main (p : gac14Ctl 0) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.stem (gac14SelfFO (.var 0))) .leaf (gac14CtlFO p) .leaf)

def gac14Prog (p : gac14Ctl 0) : List Tree.FO := gac14ObsProg ++ [gac14Main p]

def gac14Entry (p : gac14Ctl 0) : Tree := Tree.fxEntry (gac14Prog p) 6

/-- Curried Y,W entry; every tree is explicitly computed without choice. -/
def gac14XB (F : Tree) : Tree.Expr (Option (Option Empty)) :=
  .app (.const F) (gpvMkF (.var (some none)) (.var none))

def gac14W (F : Tree) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gac14XB F))

def gac14Compile (p : gac14Ctl 0) : Tree := gfbSelf (gac14W (gac14Entry p))

/-- Actual computation of the literal self expression, not an extensional stand-in. -/
theorem gac14Self_run (P : List Tree.FO) (W Y input : Tree) :
    ∃ k, Tree.gcRunC P [W,Y,input] (gac14SelfFO (.var 0)) (gfbSelf W) k 78 :=
  garMk (by repeat gar_nav) (by rfl)

theorem gac14SelfLiteral (p : gac14Ctl 0) (Y : Tree) :
    ∃ k, Tree.gcRunC (gac14Prog p)
      [gac14W (gac14Entry p),Y,.fork Y (gac14W (gac14Entry p))]
      (gac14SelfFO (.var 0)) (gac14Compile p) k 78 :=
  gac14Self_run _ _ _ _

/-- The closed self wrapper adds exactly 66 to the FO weight. -/
theorem gac14Engine_run {F Y r : Tree} {N : Nat}
    (hF : Tree.EvalC F (.fork Y (gac14W F)) r (N+18)) :
    Tree.EvalC (gfbSelf (gac14W F)) Y r (N+66) := by
  have h1 : Tree.EvalC (gac14W F) Y
      (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gac14XB F))
      (gfbAbsCost (gac14XB F) + Tree.Expr.overhead (Tree.Expr.abs (gac14XB F))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 Y) (gac14XB F))
  have hb : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gac14W F))
      (gac14XB F) r (0+(0+0+2)+(N+18)) :=
    Tree.Expr.EvC.app (Tree.Expr.EvC.const F)
      (gpvMkF_ev (Tree.Expr.EvC.var (some none)) (Tree.Expr.EvC.var none)) hF
  exact (gfbSelf_run h1 (Tree.Expr.lam_cost hb)).cast
    (by simp only [gac14XB,gpvMkF,gfbAbsCost,Tree.Expr.abs,Tree.Expr.overhead]; omega)

/-- Exact bootstrap cost; the controller's private A is literally final self. -/
theorem gac14Main_run {p : gac14Ctl 0} {Y r : Tree} {k N : Nat}
    (h : Tree.gcRunC (gac14Prog p)
      [gac14Compile p,gac14W (gac14Entry p),Y,.fork Y (gac14W (gac14Entry p))]
      (gac14CtlFO p) r k N) :
    ∃ k, Tree.gcRunC (gac14Prog p) [.fork Y (gac14W (gac14Entry p))]
      (gac14Main p) r k (N+659) := by
  obtain ⟨ks,hs⟩ := gac14SelfLiteral p Y
  exact garMk (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    (Tree.gcRunC.caseStem (.stem hs) h)) (by omega)

/-- Every source trace executes, including all wrapper and decoder overhead. -/
theorem gac14Forward {p : gac14Ctl 0} {Y r : Tree} {c : Nat}
    {os : List (Option (Tree × Nat))}
    (h : gac14Exec (gac14Compile p) Y p gac14Empty os r c) :
    ∃ n, Tree.EvalC (gac14Compile p) Y r n ∧ c+725 ≤ n ∧
      n ≤ gac14Upper p gac14Empty os + 725 := by
  obtain ⟨k,N,hc,hl,hu⟩ := gac14Ctl_run [gac14Main p] (gac14Compile p)
    (gac14W (gac14Entry p)) Y (.fork Y (gac14W (gac14Entry p))) h
  simp only [List.ofFn_zero,List.nil_append] at hc
  obtain ⟨km,hm⟩ := gac14Main_run hc
  have he : Tree.EvalC (gac14Entry p) (.fork Y (gac14W (gac14Entry p))) r ((N+659)+18) :=
    gcEntry_sim (f := 6) (body := gac14Main p) rfl hm
  have hh := gac14Engine_run he
  exact ⟨(N+659)+66,hh,by omega,by omega⟩

/-- Reverse adequacy follows from total source traces and deterministic exact costs. -/
theorem gac14Reverse {p : gac14Ctl 0} {Y r : Tree} {n : Nat}
    (h : Tree.EvalC (gac14Compile p) Y r n) :
    ∃ os c, gac14Exec (gac14Compile p) Y p gac14Empty os r c ∧ c+725 ≤ n ∧
      n ≤ gac14Upper p gac14Empty os + 725 := by
  obtain ⟨os,s,c,hs⟩ := gac14Exec_total (gac14Compile p) Y p gac14Empty
  obtain ⟨m,hm,hl,hu⟩ := gac14Forward hs
  obtain ⟨er,en⟩ := Tree.EvalC.det hm h
  subst s
  subst m
  exact ⟨os,c,hs,hl,hu⟩

/-- The actual compiler discharges both realization clauses. -/
theorem gac14Realizes (p : gac14Ctl 0) :
    gadRealizes (gac14Compile p) (gac14Policy p gac14Empty) := by
  constructor
  · intro Y r n h
    obtain ⟨os,c,hs,hl,hu⟩ := gac14Reverse h
    exact ⟨c,by omega,gac14Exec_policy hs⟩
  · intro Y r c h
    obtain ⟨os,hs⟩ := gac14Exec_of_policy p gac14Empty h
    obtain ⟨n,hn,hl,hu⟩ := gac14Forward hs
    exact hn.eval

theorem gac14Total (p : gac14Ctl 0) (Y : Tree) :
    ∃ r n, Tree.EvalC (gac14Compile p) Y r n := by
  obtain ⟨os,r,c,h⟩ := gac14Exec_total (gac14Compile p) Y p gac14Empty
  obtain ⟨n,hn,_,_⟩ := gac14Forward h
  exact ⟨r,n,hn⟩

theorem gac14NotBoth (p : gac14Ctl 0) :
    ¬ (Tree.Eval (gac14Compile p) (gac14Compile p) Tree.tt ∧
      ∀ Y, Tree.Eval (gac14Compile p) Y Tree.tt → Tree.Eval Y (gac14Compile p) Tree.tt) :=
  gad_not_both (gac14Realizes p)

theorem gac14Dilemma (p : gac14Ctl 0)
    (h : Tree.Eval (gac14Compile p) (gac14Compile p) Tree.tt) :
    Tree.Eval (gac14Compile p) garE Tree.tt ∧ Tree.Eval garE (gac14Compile p) Tree.ff :=
  gad_dilemma (gac14Realizes p) h

/-- Code-inspecting CliqueBot remains outside the compiled observation-only class. -/
theorem gac14NotClique (p : gac14Ctl 0) (tag : Tree) : gac14Compile p ≠ garCQ tag := by
  intro he
  have hr := gac14Realizes p
  rw [he] at hr
  exact gad_cq_not_realizable tag _ hr

end Gat
end TreeCalculus
