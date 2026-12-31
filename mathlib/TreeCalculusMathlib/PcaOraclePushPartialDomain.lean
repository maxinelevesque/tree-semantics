/-
# A blocking halting oracle is not its total domain characteristic

The partial function waits for the n-th ordinary program on input zero and
then returns zero. It is ordinarily partial recursive, so every program in
the new blocking-query language has an actual ordinary compiler. Its TOTAL
domain characteristic is exactly the accepted noncomputable halting oracle.
There is no ordinary program implementing that total characteristic.

This is the standard distinction between a semidecision procedure and a
total decision procedure, specialized to the SAME accepted Code numbering.
It rules out treating absence as a returned Boolean, even for an ordinarily
implemented partial oracle. No new classification or novelty claim is made.

Not proved here. No partial-oracle PCA is constructed, and no domain query
is added as an executable operation. popPartialDomain is explicitly a
noncomputable mathematical function. Actual tree costs remain unbounded by
the abstract ledger here.
-/
import TreeCalculusMathlib.PcaOraclePushPartialSupport
import TreeCalculusMathlib.PcaOracleHalting

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

noncomputable def popPartialHalting (n : Nat) : Part Nat :=
  ((Nat.Partrec.Code.ofNatCode n).eval 0).map (fun _ => 0)

noncomputable def popPartialDomain (O : Nat →. Nat) (n : Nat) : Bool := by
  classical
  exact decide ((O n).Dom)

theorem popPartialHalting_partrec : Nat.Partrec popPartialHalting := by
  have hc : Computable (fun n => Nat.Partrec.Code.ofNatCode n) := by
    simpa only [← Nat.Partrec.Code.ofNatCode_eq] using (Computable.ofNat Nat.Partrec.Code)
  apply Partrec.nat_iff.mp
  exact (Nat.Partrec.Code.eval_part.comp hc (Computable.const 0)).map
    (Computable.const (0 : Nat)).to₂

/-- The map to zero changes the returned value, not the domain. -/
theorem popPartialHalting_domain :
    popPartialDomain popPartialHalting = pco14HaltingOracle := by
  funext n
  rfl

theorem popPartialHalting_domain_not_computable :
    ¬ Computable (popPartialDomain popPartialHalting) := by
  rw [popPartialHalting_domain]
  exact pco14HaltingOracle_not_computable

theorem popPartialHalting_no_domain_program :
    ¬ ∃ d : Nat.Partrec.Code, ∀ n,
      d.eval n = pco14OracleFn (popPartialDomain popPartialHalting) n := by
  rintro ⟨d, hd⟩
  have hred : pco15Reducible pco14HaltingOracle (fun _ => false) := by
    rw [← popPartialHalting_domain]
    apply (pco15Reducible_iff_index _ _).mpr
    refine ⟨pco14Embed d, fun n => ?_⟩
    rw [pco14Embed_eval, hd]
  exact pco15Halting_not_reducible _ (Computable.const false) hred

/-- A concrete obstruction to replacing a blocking partial oracle by its
total domain bit: the first language compiles to ordinary code, the bit does not. -/
theorem popPartialHalting_signature_separation :
    (∃ C : Nat → Nat.Partrec.Code, Primrec C ∧
      ∀ e n, (C e).eval n = popPartialRawEval popPartialHalting e n) ∧
    ¬ ∃ d : Nat.Partrec.Code, ∀ n,
      d.eval n = pco14OracleFn (popPartialDomain popPartialHalting) n :=
  ⟨popPartialOrdinary_compile popPartialHalting popPartialHalting_partrec,
    popPartialHalting_no_domain_program⟩

theorem popPartialDomain_no_general_computability :
    ¬ (∀ O : Nat →. Nat, Nat.Partrec O → Computable (popPartialDomain O)) := by
  intro h
  exact popPartialHalting_domain_not_computable (h _ popPartialHalting_partrec)

end TreeCalculus.Bridge
