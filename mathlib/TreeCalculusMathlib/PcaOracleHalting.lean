/-
# A concrete nonrecursive oracle PCA, separated from ordinary K1

**`pco14HaltingOracle_not_computable`** reduces computability of the raw
halting characteristic function to Mathlib's fixed-input halting theorem,
using the actual Code encode/ofNat inverse. **`pco14Halting_not_equiv`**
instantiates the constructed oracle PCA separation. **`pco14Counterexample`**
retains decidable equality and internal enumeration in this same PCA.

Prior work. This is the nonrecursive-oracle separation direction of
Longley's thesis Proposition 3.1.6, as identified in the retained round-12
literature survey section P. The proof uses that survey's attribution and
the repository's canonical initiality results; no full Turing-degree
classification or new literature reading is claimed.

Not proved here. There is no classification of all oracle PCAs or all
applicative morphisms by Turing degree, and no complexity bound for the
guarded universal evaluator.
-/
import TreeCalculusMathlib.PcaOracleExtract
import TreeCalculusMathlib.PcaOracleEquality
import Mathlib.Computability.Halting

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

noncomputable def pco14HaltingOracle (n : Nat) : Bool := by
  classical
  exact decide ((Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode n) 0).Dom)

theorem pco14HaltingOracle_not_computable : ¬ Computable pco14HaltingOracle := by
  classical
  intro h
  have hc : Computable (fun c : Nat.Partrec.Code =>
      decide ((Nat.Partrec.Code.eval c 0).Dom)) := by
    apply (h.comp Primrec.encode.to_comp).of_eq
    intro c
    simp [pco14HaltingOracle, ← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hc.computablePred

theorem pco14Halting_not_equiv : ¬ Pk1Equiv (pco14Pca pco14HaltingOracle) pk1K1 :=
  pco14Oracle_not_equiv pco14HaltingOracle pco14HaltingOracle_not_computable

/-- The same concrete PCA has equality and enumeration, yet is not K1. -/
theorem pco14Counterexample :
    ∃ P : Pk1Pca, (∃ a b : P.A, a ≠ b) ∧ Pk1Decidable P ∧
      (∃ E : P.A, ∀ a : P.A, ∃ n, P.app E (pcn14Num P n) a) ∧
      ¬ Pk1Equiv P pk1K1 :=
  ⟨pco14Pca pco14HaltingOracle, pco14Pca_nontrivial _, pco14Pca_decidable _,
    pco14Pca_enumerates _, pco14Halting_not_equiv⟩

theorem pco14Halting_query_zero :
    pco14Eval pco14HaltingOracle pco14Oracle 0 = Part.some 1 := by
  simp [pco14HaltingOracle, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval]
  change True
  trivial

theorem pco14Empty_query_zero :
    pco14Eval (fun _ => false) pco14Oracle 0 = Part.some 0 := by simp

end Bridge
end TreeCalculus
