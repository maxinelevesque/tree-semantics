/-
# A recursive cost for the proof checker

This cost follows the proof tree and the actual intermediate checker results.
Every branch is a total Lean function. The result bounds first-order nodes of
the existing `gpwChkF` on every tree, including malformed candidates.

* **`gsuChk_cost`**: the checker runs within `gsuChkCost Ax ctx t` nodes.

Not proved here. This is not a bound in input sizes alone, and the acceptance
and search-loop bounds are composed with it in `GatSearchUpperBound`.
-/
import TreeCalculus.GatSearchUpperRules

namespace TreeCalculus
namespace Gat

def gsuChkCost (Ax : Tree) : Tree → Tree → Nat
  | _, .fork .leaf (.fork φ ψ) => gsuSizeBCost (gpwPK φ ψ) + 10000
  | _, .fork (.stem .leaf) (.fork φ (.fork ψ χ)) => gsuSizeBCost (gpwPS φ ψ χ) + 10000
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) =>
      gsuChkCost Ax ctx p + gsuChkCost Ax ctx q +
        gsuMPExtra (gpwChkT Ax ctx p) (gpwChkT Ax ctx q) + 10000
  | _, .fork (.stem (.stem (.stem .leaf))) (.fork n (.fork f x)) =>
      gsuApCost (gpwFuel n) + gsuSizeBCost (gpwPRun n f x) + 10000
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) =>
      gsuChkCost Ax ctx p + gsuNecExtra kN (gpwChkT Ax ctx p) + 10000
  | _, .fork (.stem (.stem (.stem (.stem (.stem .leaf)))))
      (.fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y)))) =>
      gsuApCost (gpwFuel n) + gsuApCost (gpwFuel m) + gsuBcExtra n f x m g y +
        gsuSizeBCost (gpwPBc kN n f x m g y) + 10000
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) =>
      gsuChkCost Ax hs T + gsuSealExtra hs kN T (gpwChkT Ax hs T) + 10000
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) _i =>
      1000 * (Tree.gcSz ctx + 1) + 10000
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.fork n Y) =>
      gsuApCost (gpwFuel n) + gsuSizeBCost (gpwPAx n Y) + 10000
  | _, _ => 10000

theorem gsuChk_cost (Ax : Tree) : ∀ (ctx t : Tree),
    Tree.gcRunLe gpwProg [.fork Ax (.fork ctx t)] gpwChkF (gpwChkT Ax ctx t) (gsuChkCost Ax ctx t)
  | _, .leaf => by simp only [gsuChkCost]; gc_run
  | _, .stem _ => by simp only [gsuChkCost]; gc_run
  | ctx, .fork .leaf pl => by
    rcases pl with _ | _ | ⟨φ, ψ⟩
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · exact gsuChkK_cost Ax ctx φ ψ
  | ctx, .fork (.stem .leaf) pl => by
    rcases pl with _ | _ | ⟨φ, _ | _ | ⟨ψ, χ⟩⟩
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · exact gsuChkS_cost Ax ctx φ ψ χ
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) =>
    gsuChkMP_cost Ax ctx p q _ _ (gsuChk_cost Ax ctx p) (gsuChk_cost Ax ctx q)
  | _, .fork (.stem (.stem .leaf)) .leaf => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem .leaf)) (.stem _) => by simp only [gsuChkCost]; gc_run
  | ctx, .fork (.stem (.stem (.stem .leaf))) pl => by
    rcases pl with _ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · exact gsuChkRun_cost Ax ctx n f x
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) =>
    gsuChkNec_cost Ax ctx kN p _ (gsuChk_cost Ax ctx p)
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _) => by simp only [gsuChkCost]; gc_run
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl => by
    rcases pl with _ | _ | ⟨kN, _ | _ | ⟨_ | _ | ⟨n, _ | _ | ⟨f, x⟩⟩, _ | _ | ⟨m, _ | _ | ⟨g, y⟩⟩⟩⟩
    all_goals first
      | (simp only [gsuChkCost]; gc_run)
      | exact gsuChkBc_cost Ax ctx kN n f x m g y
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) =>
    gsuChkSeal_cost Ax ctx hs kN T _ (gsuChk_cost Ax hs T)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _) => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf) => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)) => by simp only [gsuChkCost]; gc_run
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i => gsuChkHyp_cost Ax ctx i
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl => by
    rcases pl with _ | _ | ⟨n, Y⟩
    · simp only [gsuChkCost]; gc_run
    · simp only [gsuChkCost]; gc_run
    · exact gsuChkAx_cost Ax ctx n Y
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.fork _ _) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.fork _ _)) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.fork _ _))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _ => by simp only [gsuChkCost]; gc_run
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _ => by simp only [gsuChkCost]; gc_run

end Gat
end TreeCalculus
