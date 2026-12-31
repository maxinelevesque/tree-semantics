/-
# Costing evaluator-based proof rules

The proof checker has a rule recording a bounded tree evaluation, and an
axiom-scheme rule that evaluates the scheme. These lemmas count the actual
first-order checker on those proof trees, using the previously established
bounds for evaluation and size computation. They apply whether the bounded
computation succeeds or fails.

* **`gsuChkRun_cost`**: a run-rule node costs at most the evaluator bound,
  the cost of computing its proof-tree size, and a fixed overhead.
* **`gsuChkAx_cost`**: the same bound for an axiom-scheme node.
* **`gsuChkK_cost`**, **`gsuChkS_cost`**, **`gsuChkHyp_cost`** cost three
  more nonrecursive rule forms.
* **`gsuChkNec_cost`**, **`gsuChkSeal_cost`** compose supplied subproof costs.
* **`gsuChkBc_cost`** bounds the two-evaluation box-congruence rule.
* **`gsuChkMP_cost`** composes the two subproof costs for modus ponens.

Not proved here. The unconditional recursive composition of these rule bounds
is deferred to `GatSearchUpperChk`; this module alone does not bound the full
checker or search.
-/
import TreeCalculus.GatSearchUpperArith

namespace TreeCalculus
namespace Gat

theorem gsuChkRun_cost (Ax ctx n f x : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPRun n f x))] gpwChkF
      (gpwChkT Ax ctx (gpwPRun n f x))
      (gsuApCost (gpwFuel n) + gsuSizeBCost (gpwPRun n f x) + 10000) := by
  have ia := gsuAp_cost n f x
  have isz := gsuSizeB_cost (gpwPRun n f x)
  cases e : Tree.ap (gpwFuel n) f x with
  | none =>
    rw [e] at ia
    simp only [gpwPRun, gpwChkT, gpwRunT, e] at *
    gc_run
  | some v =>
    rw [e] at ia
    simp only [gpwPRun, gpwChkT, gpwRunT, e] at *
    gc_run

theorem gsuChkAx_cost (Ax ctx n Y : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPAx n Y))] gpwChkF
      (gpwChkT Ax ctx (gpwPAx n Y))
      (gsuApCost (gpwFuel n) + gsuSizeBCost (gpwPAx n Y) + 10000) := by
  have ia := gsuAp_cost n Ax Y
  have isz := gsuSizeB_cost (gpwPAx n Y)
  cases e : Tree.ap (gpwFuel n) Ax Y with
  | none =>
    rw [e] at ia
    simp only [gpwPAx, gpwChkT, gpwAxT, e] at *
    gc_run
  | some v =>
    rw [e] at ia
    simp only [gpwPAx, gpwChkT, gpwAxT, e] at *
    gc_run

theorem gsuChkK_cost (Ax ctx φ ψ : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPK φ ψ))] gpwChkF
      (gpwChkT Ax ctx (gpwPK φ ψ)) (gsuSizeBCost (gpwPK φ ψ) + 10000) := by
  have isz := gsuSizeB_cost (gpwPK φ ψ)
  simp only [gpwPK, gpwChkT, gpwKT] at *
  gc_run

theorem gsuChkS_cost (Ax ctx φ ψ χ : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPS φ ψ χ))] gpwChkF
      (gpwChkT Ax ctx (gpwPS φ ψ χ)) (gsuSizeBCost (gpwPS φ ψ χ) + 10000) := by
  have isz := gsuSizeB_cost (gpwPS φ ψ χ)
  simp only [gpwPS, gpwChkT, gpwST] at *
  gc_run

theorem gsuChkHyp_cost (Ax ctx i : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPHyp i))] gpwChkF
      (gpwChkT Ax ctx (gpwPHyp i)) (1000 * (Tree.gcSz ctx + 1) + 10000) := by
  have inn := gsuNth_cost ctx i
  cases e : gpwNth ctx (gpwFuel i) with
  | none =>
    rw [e] at inn
    simp only [gpwPHyp, gpwChkT, gpwHypT, e] at *
    gc_run
  | some v =>
    rw [e] at inn
    simp only [gpwPHyp, gpwChkT, gpwHypT, e] at *
    cases v <;> gc_run

/-- Necessitation overhead, using the actual result of the recursive checker. -/
def gsuNecExtra (kN result : Tree) : Nat :=
  match result with
  | .stem (.fork _ c) => gsuLLCost c kN + gsuSizeBCost kN +
      gsuAddCost c (gpwSizeB kN) + gsuAddCost (gpwAdd c (gpwSizeB kN)) gpwSeven
  | _ => 0

theorem gsuChkNec_cost (Ax ctx kN p : Tree) (c : Nat)
    (ip : Tree.gcRunLe gpwProg [.fork Ax (.fork ctx p)] gpwChkF (gpwChkT Ax ctx p) c) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPNec kN p))] gpwChkF
      (gpwChkT Ax ctx (gpwPNec kN p))
      (c + gsuNecExtra kN (gpwChkT Ax ctx p) + 10000) := by
  rcases gpwChkT_shape Ax ctx p with hp | ⟨s, cT, hp⟩
  · rw [hp] at ip
    simp only [gpwPNec, gpwChkT, hp, gpwNecT, gsuNecExtra]
    gc_run
  · rw [hp] at ip
    have il := (gsuLL_cost cT kN).1
    have isz := gsuSizeB_cost kN
    have i1 := gsuAdd_cost cT (gpwSizeB kN)
    have i2 := gsuAdd_cost (gpwAdd cT (gpwSizeB kN)) gpwSeven
    cases hl : (gpwLL cT kN).1
    · rw [hl] at il
      simp only [gpwPNec, gpwChkT, hp, gpwNecT, hl, gsuNecExtra]
      gc_run
    · rw [hl] at il
      simp only [gpwPNec, gpwChkT, hp, gpwNecT, hl, gsuNecExtra]
      gc_run

/-- Seal overhead, using the recursive checker result and explicit list size. -/
def gsuSealExtra (hs kN T result : Tree) : Nat :=
  gsuSizeBCost (gpwPSeal hs kN T) + 1000 * (Tree.gcSz hs + 1) +
    match result with
    | .stem (.fork _ c) => gsuLLCost c kN
    | _ => 0

theorem gsuChkSeal_cost (Ax ctx hs kN T : Tree) (c : Nat)
    (ip : Tree.gcRunLe gpwProg [.fork Ax (.fork hs T)] gpwChkF (gpwChkT Ax hs T) c) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPSeal hs kN T))] gpwChkF
      (gpwChkT Ax ctx (gpwPSeal hs kN T))
      (c + gsuSealExtra hs kN T (gpwChkT Ax hs T) + 10000) := by
  have isz := gsuSizeB_cost (gpwPSeal hs kN T)
  rcases gpwChkT_shape Ax hs T with hp | ⟨s, cT, hp⟩
  · rw [hp] at ip
    simp only [gpwPSeal, gpwChkT, hp, gpwSealT, gsuSealExtra] at *
    gc_run
  · rw [hp] at ip
    have il := (gsuLL_cost cT kN).1
    have ich := gsuChain_cost hs (gpwQ kN s)
    cases hl : (gpwLL cT kN).1
    · rw [hl] at il
      simp only [gpwPSeal, gpwChkT, hp, gpwSealT, hl, gsuSealExtra] at *
      gc_run
    · rw [hl] at il
      simp only [gpwPSeal, gpwChkT, hp, gpwSealT, hl, gsuSealExtra] at *
      gc_run

def gsuBcExtra (n f x m g y : Tree) : Nat :=
  match Tree.ap (gpwFuel n) f x, Tree.ap (gpwFuel m) g y with
  | some _, some v => 40 * Tree.gcSz v
  | _, _ => 0

theorem gsuChkBc_cost (Ax ctx kN n f x m g y : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPBc kN n f x m g y))] gpwChkF
      (gpwChkT Ax ctx (gpwPBc kN n f x m g y))
      (gsuApCost (gpwFuel n) + gsuApCost (gpwFuel m) + gsuBcExtra n f x m g y +
        gsuSizeBCost (gpwPBc kN n f x m g y) + 10000) := by
  have ia := gsuAp_cost n f x
  have ib := gsuAp_cost m g y
  have isz := gsuSizeB_cost (gpwPBc kN n f x m g y)
  cases e1 : Tree.ap (gpwFuel n) f x with
  | none =>
    rw [e1] at ia
    simp only [gpwPBc, gpwChkT, gpwBcT, e1, gsuBcExtra] at *
    gc_run
  | some v =>
    rw [e1] at ia
    cases e2 : Tree.ap (gpwFuel m) g y with
    | none =>
      rw [e2] at ib
      simp only [gpwPBc, gpwChkT, gpwBcT, e1, e2, gsuBcExtra] at *
      exact Tree.gcRunLe.weaken (by
        repeat gsu_step
        apply Tree.gcRunLe.caseStem
        apply gcCall
        · exact rfl
        · exact ia
        repeat gsu_step
        apply Tree.gcRunLe.caseLeaf
        apply gcCall
        · exact rfl
        · exact ib
        repeat gsu_step) (by omega)
    | some w =>
      rw [e2] at ib
      have ie := gsuEq_cost v w
      by_cases hv : v = w
      · subst w
        rw [decide_eq_true (rfl : v = v)] at ie
        simp only [gpwPBc, gpwChkT, gpwBcT, e1, e2, gsuBcExtra] at *
        exact Tree.gcRunLe.weaken (by
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact ia
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact ib
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact ie
          repeat gsu_step) (by omega)
      · rw [decide_eq_false hv] at ie
        simp only [gpwPBc, gpwChkT, gpwBcT, e1, e2, gsuBcExtra, decide_eq_false hv] at *
        exact Tree.gcRunLe.weaken (by
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact ia
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact ib
          repeat gsu_step
          apply Tree.gcRunLe.caseLeaf
          apply gcCall
          · exact rfl
          · exact ie
          repeat gsu_step) (by omega)

def gsuMPExtra (r1 r2 : Tree) : Nat :=
  match r1, r2 with
  | .stem (.fork (.fork .leaf (.fork _ _)) c1), .stem (.fork A2 c2) =>
    40 * Tree.gcSz A2 + gsuAddCost c1 c2 + gsuAddCost (gpwAdd c1 c2) gpwFive
  | _, _ => 0

theorem gsuChkMP_cost (Ax ctx p q : Tree) (c d : Nat)
    (ip : Tree.gcRunLe gpwProg [.fork Ax (.fork ctx p)] gpwChkF (gpwChkT Ax ctx p) c)
    (iq : Tree.gcRunLe gpwProg [.fork Ax (.fork ctx q)] gpwChkF (gpwChkT Ax ctx q) d) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx (gpwPMP p q))] gpwChkF
      (gpwChkT Ax ctx (gpwPMP p q))
      (c + d + gsuMPExtra (gpwChkT Ax ctx p) (gpwChkT Ax ctx q) + 10000) := by
  rcases gpwChkT_shape Ax ctx p with hp | ⟨s1, c1, hp⟩
  · rw [hp] at ip
    simp only [gpwPMP, gpwChkT, hp, gpwMPT, gsuMPExtra]
    gc_run
  · rw [hp] at ip
    rcases s1 with _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨A, B⟩⟩
    all_goals first
      | (simp only [gpwPMP, gpwChkT, hp, gpwMPT, gsuMPExtra]
         gc_run)
      | (rcases gpwChkT_shape Ax ctx q with hq | ⟨A2, c2, hq⟩
         · rw [hq] at iq
           simp only [gpwPMP, gpwChkT, hp, hq, gpwMPT, gpwMPT2, gsuMPExtra]
           exact Tree.gcRunLe.weaken (by
             repeat gsu_step
             apply Tree.gcRunLe.caseStem
             apply gcCall
             · exact rfl
             · exact ip
             repeat gsu_step
             apply Tree.gcRunLe.caseLeaf
             apply gcCall
             · exact rfl
             · exact iq
             repeat gsu_step) (by omega)
         · rw [hq] at iq
           have ie := gsuEq_cost A A2
           have i1 := gsuAdd_cost c1 c2
           have i2 := gsuAdd_cost (gpwAdd c1 c2) gpwFive
           by_cases hA : A = A2
           · subst hA
             rw [decide_eq_true (rfl : A = A)] at ie
             simp only [gpwPMP, gpwChkT, hp, hq, gpwMPT, gpwMPT2, gsuMPExtra]
             exact Tree.gcRunLe.weaken (by
               repeat gsu_step
               apply Tree.gcRunLe.caseStem
               apply gcCall
               · exact rfl
               · exact ip
               repeat gsu_step
               apply Tree.gcRunLe.caseStem
               apply gcCall
               · exact rfl
               · exact iq
               repeat gsu_step
               apply Tree.gcRunLe.caseStem
               apply gcCall
               · exact rfl
               · exact ie
               repeat gsu_step) (by omega)
           · rw [decide_eq_false hA] at ie
             simp only [gpwPMP, gpwChkT, hp, hq, gpwMPT, gpwMPT2, gsuMPExtra, decide_eq_false hA]
             exact Tree.gcRunLe.weaken (by
               repeat gsu_step
               apply Tree.gcRunLe.caseStem
               apply gcCall
               · exact rfl
               · exact ip
               repeat gsu_step
               apply Tree.gcRunLe.caseStem
               apply gcCall
               · exact rfl
               · exact iq
               repeat gsu_step
               apply Tree.gcRunLe.caseLeaf
               apply gcCall
               · exact rfl
               · exact ie
               repeat gsu_step) (by omega))

end Gat
end TreeCalculus
