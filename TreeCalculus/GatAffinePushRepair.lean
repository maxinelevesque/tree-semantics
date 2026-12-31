/-
# Paid toggling of generated test code, then actual re-execution

Update grammar. The only permitted update is `toggle e`: replace edge `e`'s
generated test program `r15NetTest (b e)` by `r15NetTest (!b e)`, i.e. change
that edge's offset. Each toggle is priced at `r15APTogglePrice` and debited
from the SAME allowance numeral that later funds test execution.

Protected observations. The graph (vertex set, edge list, endpoints, order),
the per-edge test interface and certificate format, and every untoggled
edge's offset/test are unchanged (`r15APToggles_other`).

Semantics. A repair produces a NEW system: the original equations remain
inconsistent (`r15APRepair_original`). Vertex gauges never repair
(accepted `r15AffineOdd_gauge_no_repair`). If the allowance cannot pay for
the toggles, nothing changes and every original table stays refused.

Benchmark on the accepted actual network: the inconsistent closing test is
`r15AffineNetworkOffset true`; one paid toggle of edge 2 yields exactly
`r15AffineNetworkOffset false`, whose generated tests are then executed by
the realization tree with the remaining allowance, succeeding exactly for the
extracted profiles. No success field is assumed: success is the realization
theorem applied to the changed instance.
-/
import TreeCalculus.GatAffinePushRealizeExamples

namespace TreeCalculus
namespace Gat

def r15APTogglePrice : Nat := 1000

def r15APToggles {m : Nat} (b : r15AffineOffset m) : List (Fin m) → r15AffineOffset m
  | [] => b
  | e :: es => r15APToggles (r15AffineToggleEdge b e) es

/-- A permitted repair: pay for the toggles from the allowance, or refuse. -/
def r15APRepair {m : Nat} (b : r15AffineOffset m) (es : List (Fin m)) (F : Nat) :
    Option (r15AffineOffset m × Nat) :=
  if es.length * r15APTogglePrice ≤ F then
    some (r15APToggles b es, F - es.length * r15APTogglePrice)
  else none

theorem r15APToggles_other {m : Nat} (es : List (Fin m)) :
    ∀ (b : r15AffineOffset m) (f : Fin m), f ∉ es → r15APToggles b es f = b f := by
  induction es with
  | nil => intro b f _; rfl
  | cons e es ih =>
    intro b f hf
    have hfe : f ≠ e := fun h => hf (h ▸ List.mem_cons_self)
    have hfes : f ∉ es := fun h => hf (List.mem_cons_of_mem _ h)
    rw [r15APToggles, ih _ f hfes, r15AffineToggleEdge_other b e f hfe]

theorem r15APRepair_unaffordable {m : Nat} (b : r15AffineOffset m) (es : List (Fin m)) (F : Nat)
    (hF : F < es.length * r15APTogglePrice) : r15APRepair b es F = none := by
  simp [r15APRepair, Nat.not_le.2 hF]

/-! ## Benchmark: the accepted network's inconsistent closing test -/

theorem r15APRepair_network_offset :
    r15APToggles (r15AffineNetworkOffset true) [2] = r15AffineNetworkOffset false := by
  funext i
  rcases r15AffineFin3Cases i with rfl | rfl | rfl <;> rfl

/-- The original equations stay inconsistent; no gauge and no table changes that. -/
theorem r15APRepair_original (F : Nat) (x : r15AffineAssignment 3) :
    (¬ ∃ y, r15AffineCompatible r15AffineTriangle (r15AffineNetworkOffset true) y) ∧
      (∀ a : r15AffineAssignment 3, ¬ ∃ y, r15AffineCompatible r15AffineTriangle
        (r15AffineGauge r15AffineTriangle a (r15AffineNetworkOffset true)) y) ∧
      ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance r15AffineTriangle (r15AffineNetworkOffset true))
          (r15APTableCode (Array.ofFn x)))) .leaf (N + 18) := by
  have hno : ¬ ∃ y, r15AffineCompatible r15AffineTriangle (r15AffineNetworkOffset true) y :=
    fun ⟨y, hy⟩ => r15NetNegative ⟨_, (r15AffineNetworkExtract_iff true
      (r15AffineNetworkProfile y)).2 (by rw [r15AffineNetworkAssignment_profile]; exact hy)⟩
  refine ⟨hno, fun a => r15AffineOdd_gauge_no_repair a, ?_⟩
  exact r15APRealize_incompatible _ _ x (fun hx => hno ⟨x, hx⟩) F

/-- An unaffordable repair changes nothing. -/
theorem r15APRepair_network_unaffordable (F : Nat) (hF : F < r15APTogglePrice) :
    r15APRepair (r15AffineNetworkOffset true) [2] F = none :=
  r15APRepair_unaffordable _ _ F (by simpa using hF)

/-- A funded repair installs the equality closing test; the changed generated
tests are executed with the remaining allowance and succeed exactly on the
actually extracted profiles. -/
theorem r15APRepair_network (F : Nat) (p : r15NetProfile)
    (hF : r15APTogglePrice + r15APTotalCost r15AffineTriangle (r15AffineNetworkOffset false)
      (r15AffineNetworkAssignment p) ≤ F) :
    r15APRepair (r15AffineNetworkOffset true) [2] F =
        some (r15AffineNetworkOffset false, F - r15APTogglePrice) ∧
      ((∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num (F - r15APTogglePrice))
          (.fork (r15APInstance r15AffineTriangle (r15AffineNetworkOffset false))
            (r15APTableCode (Array.ofFn (r15AffineNetworkAssignment p)))))
        (.stem (Tree.num (F - r15APTogglePrice - r15APTotalCost r15AffineTriangle
          (r15AffineNetworkOffset false) (r15AffineNetworkAssignment p)))) (N + 18)) ↔
        r15NetExtract false p) := by
  constructor
  · have hle : r15APTogglePrice ≤ F := by omega
    simp [r15APRepair, r15APRepair_network_offset, hle]
  · exact r15APRealize_network false p (F - r15APTogglePrice) (by omega)

/-- Both extracted profiles of the repaired network (they are constant; this
benchmark is not a nonconstant one) are realized after paying for the repair. -/
theorem r15APRepair_network_realized (F : Nat) (seed : Bool)
    (hF : r15APTogglePrice + r15APTotalCost r15AffineTriangle (r15AffineNetworkOffset false)
      (r15AffineNetworkAssignment (seed, seed, seed)) ≤ F) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num (F - r15APTogglePrice))
        (.fork (r15APInstance r15AffineTriangle (r15AffineNetworkOffset false))
          (r15APTableCode (Array.ofFn (r15AffineNetworkAssignment (seed, seed, seed))))))
      (.stem (Tree.num (F - r15APTogglePrice - r15APTotalCost r15AffineTriangle
        (r15AffineNetworkOffset false) (r15AffineNetworkAssignment (seed, seed, seed))))) (N + 18) :=
  ((r15APRepair_network F (seed, seed, seed) hF).2).2 (r15AffineNetwork_positive seed).1

end Gat
end TreeCalculus
