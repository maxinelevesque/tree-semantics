/-
# Both sides of every full-ground source equation are typed

**`irs14FullEq_typed`** checks every declared equation independently of
semantic soundness, including source beta/fix RHSs, Nat ground reductions
and closed-source AST comparisons.

Not proved here. Equation typing alone is not equation soundness.
-/
import TreeCalculus.IntRecSourceFullContext

namespace TreeCalculus

/-- Every source equation relates two terms of its declared source type. -/
theorem irs14FullEq_typed {Δ Γ : List irs14Ty} {M N : irs14Tm} {A : irs14Ty}
    (h : irs14FullEq Δ Γ M N A) : irs14Has Δ Γ M A ∧ irs14Has Δ Γ N A := by
  induction h with
  | refl ht => exact ⟨ht, ht⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩
  | congr K _ ih => exact ⟨irs14FullPlug_typed K ih.1, irs14FullPlug_typed K ih.2⟩
  | beta hM hN => exact ⟨.app (.lam hM) hN, irs14FullBetaLam_typed hM hN⟩
  | betaBox hM hN => exact ⟨.letbox (.box hM) hN, irs14FullBetaBox_typed hM hN⟩
  | fix hM => exact ⟨.fix hM, irs14FullFixUnfold_typed hM⟩
  | fst hM hN => exact ⟨.fst (.pair hM hN), hM⟩
  | snd hM hN => exact ⟨.snd (.pair hM hN), hN⟩
  | iteTrue hM hN => exact ⟨.ite .tru hM hN, hM⟩
  | iteFalse hM hN => exact ⟨.ite .fls hM hN, hN⟩

  | natSucc q => exact ⟨.app .succ (.numeral q), .numeral (q + 1)⟩
  | natPred q => exact ⟨.app .pred (.numeral q), .numeral (q - 1)⟩
  | natZeroTrue => exact ⟨.app .iszero (.numeral 0), .tru⟩
  | natZeroFalse q => exact ⟨.app .iszero (.numeral (q + 1)), .fls⟩
  | eqCode hM hN hm hn =>
    refine ⟨.app (.app .eqc (.box hM)) (.box hN), ?_⟩
    split <;> first | exact .tru | exact .fls

end TreeCalculus
