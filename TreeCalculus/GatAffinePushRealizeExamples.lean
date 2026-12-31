/-
# Realization controls on the same data

* Nonconstant positive benchmark: the mixed graph's computed table is the same
  byte payload as the solver's serialized answer, and one funded compiled run
  executes all five actual edge tests, returning the exact remaining allowance.
* Changed code: changing only the loop offset changes the generated loop test
  to the inequality program; the same table is refused at every allowance.
* Disconnected negative fixture: for that changed instance no table at all is
  accepted, while the solver's odd walk passes the compiled verifier.
* Underfunded: with allowance 0 the compatible table is refused.
* Malformed result: a two-entry table returns the refusal value.
* Actual network: on the accepted triangle the generated tests are exactly
  the extraction's three programs, inputs and certificates, now executed in
  order in one EvalC run against one allowance.
-/
import TreeCalculus.GatAffinePushRealize
import TreeCalculus.GatAffinePushForestExamples
import TreeCalculus.GatAffine15Network

namespace TreeCalculus
namespace Gat

/-- The table computed for the mixed even instance (true exactly at 1 and 5). -/
def r15APMixedTable : r15AffineAssignment 7 := fun v => decide (v.val = 1 ∨ v.val = 5)

theorem r15APMixedTable_bytes :
    Array.ofFn r15APMixedTable = #[false, true, false, false, false, true, false] := by
  decide +kernel

/-- The realized payload is the solver's own serialized answer payload. -/
theorem r15APMixedTable_solver :
    r15APRawCode (r15AffinePushSolveRaw r15AffinePushMixed r15AffinePushMixedEven) =
      .fork .leaf (r15APTableCode (Array.ofFn r15APMixedTable)) := by
  simp only [r15AffinePushMixed_even, r15APMixedTable_bytes, r15APRawCode]

theorem r15APMixedTable_compatible :
    r15AffineCompatible r15AffinePushMixed r15AffinePushMixedEven r15APMixedTable := by
  decide +kernel

theorem r15APMixedTable_changed :
    ¬ r15AffineCompatible r15AffinePushMixed r15AffinePushMixedOdd r15APMixedTable := by
  decide +kernel

theorem r15APMixedTable_nonconstant : r15APMixedTable 0 ≠ r15APMixedTable 1 := by
  decide +kernel

/-- Funded positive benchmark: one run, exact debit. -/
theorem r15APMixed_realized (F : Nat)
    (hF : r15APTotalCost r15AffinePushMixed r15AffinePushMixedEven r15APMixedTable ≤ F) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedEven)
        (r15APTableCode (Array.ofFn r15APMixedTable))))
      (.stem (Tree.num
        (F - r15APTotalCost r15AffinePushMixed r15AffinePushMixedEven r15APMixedTable))) (N + 18) := by
  obtain ⟨N, h, _⟩ := r15APRealize_success _ _ _ r15APMixedTable_compatible F hF
  exact ⟨N, h⟩

/-- The extraction's canonical allowance per edge funds the benchmark. -/
theorem r15APMixed_funded :
    r15APTotalCost r15AffinePushMixed r15AffinePushMixedEven r15APMixedTable ≤ 5 * r15NetTestBudget :=
  r15APTotalCost_le _ _ _

/-- Changed loop code: the same table is refused at every allowance. -/
theorem r15APMixed_changed_code (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedOdd)
        (r15APTableCode (Array.ofFn r15APMixedTable)))) .leaf (N + 18) :=
  r15APRealize_incompatible _ _ _ r15APMixedTable_changed F

/-- Disconnected negative fixture: no table whatsoever is realized. -/
theorem r15APMixed_negative (x : r15AffineAssignment 7) (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedOdd)
        (r15APTableCode (Array.ofFn x)))) .leaf (N + 18) := by
  apply r15APRealize_incompatible
  intro hx
  exact r15AffinePushMixed_classes.2 ((r15AffineClass_zero_iff _ _).2 ⟨x, hx⟩)

/-- Its actual solver answer, an odd walk, is accepted by the compiled verifier. -/
theorem r15APMixed_negative_verified :
    ∃ N, Tree.EvalC r15APVerifier
      (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedOdd)
        (r15APRawCode (r15AffinePushSolveRaw r15AffinePushMixed r15AffinePushMixedOdd)))
      Tree.tt (N + 18) := by
  obtain ⟨N, h, _⟩ := r15APVerifier_solver r15AffinePushMixed r15AffinePushMixedOdd
  exact ⟨N, h⟩

/-- Underfunded: allowance zero refuses the compatible table. -/
theorem r15APMixed_underfunded :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num 0) (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedEven)
        (r15APTableCode (Array.ofFn r15APMixedTable)))) .leaf (N + 18) := by
  apply r15APRealize_underfunded
  have h := r15APTotalCost_ge r15AffinePushMixed r15AffinePushMixedEven r15APMixedTable
  omega

/-- The wrong-length table returns the refusal value. -/
theorem r15APMixed_malformed (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffinePushMixed r15AffinePushMixedEven)
        (r15APTableCode #[false, true]))) .leaf (N + 18) := by
  obtain ⟨N, h, _⟩ := r15APRealize_malformed r15AffinePushMixed r15AffinePushMixedEven
    (r15APTableCode #[false, true]) F (by decide +kernel)
  exact ⟨N, h⟩

/-! ## The accepted three-agent network as one ordered funded run -/

/-- On the triangle with the network's offset, the generated tests and their
canonical certificates are the extraction's; one compiled run succeeds with
exact debit exactly for the actually extracted profiles. -/
theorem r15APRealize_network (lastFlip : Bool) (p : r15NetProfile) (F : Nat)
    (hF : r15APTotalCost r15AffineTriangle (r15AffineNetworkOffset lastFlip)
      (r15AffineNetworkAssignment p) ≤ F) :
    (∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffineTriangle (r15AffineNetworkOffset lastFlip))
        (r15APTableCode (Array.ofFn (r15AffineNetworkAssignment p)))))
      (.stem (Tree.num (F - r15APTotalCost r15AffineTriangle (r15AffineNetworkOffset lastFlip)
        (r15AffineNetworkAssignment p)))) (N + 18)) ↔
      r15NetExtract lastFlip p := by
  constructor
  · rintro ⟨N, h⟩
    obtain ⟨N', h', _⟩ := r15APRealize_run r15AffineTriangle (r15AffineNetworkOffset lastFlip)
      (r15AffineNetworkAssignment p) F
    have he := (Tree.EvalC.det h h').1
    cases hd : r15APDebit ((List.ofFn (r15APTriple r15AffineTriangle
        (r15AffineNetworkOffset lastFlip))).map
        (r15APTripleOutcome (r15AffineNetworkAssignment p))) F with
    | none =>
      rw [hd] at he
      cases he
    | some F' =>
      exact (r15AffineNetworkExtract_iff lastFlip p).2
        ((r15APOutcomes_ok_iff _ _ _).1 (r15APDebit_ok _ F F' hd))
  · intro hx
    obtain ⟨N, h, _⟩ := r15APRealize_success _ _ _
      ((r15AffineNetworkExtract_iff lastFlip p).1 hx) F hF
    exact ⟨N, h⟩

/-- The changed closing test refuses every profile at every allowance. -/
theorem r15APRealize_network_changed (p : r15NetProfile) (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffineTriangle (r15AffineNetworkOffset true))
        (r15APTableCode (Array.ofFn (r15AffineNetworkAssignment p))))) .leaf (N + 18) := by
  apply r15APRealize_incompatible
  intro hx
  exact r15NetNegative ⟨p, (r15AffineNetworkExtract_iff true p).2 hx⟩

end Gat
end TreeCalculus
