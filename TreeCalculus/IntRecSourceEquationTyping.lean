/-
# Both sides of every declared CBN source equation are typed

**`irs14CbnEq_typed`** proves typing of both sides of every derivation of
`irs14CbnEq`, including unrestricted ordinary beta, modal beta, the actual
source fix unfolding, both lazy product projections and all permitted
context congruences. No semantic equation is assumed by the typing proof.

Not proved here. This is equation typing, not the remaining CBN operational
or observational equation-soundness theorem.
-/
import TreeCalculus.IntRecSourceContext

namespace TreeCalculus

/-- Every source equation relates two terms of its declared source type. -/
theorem irs14CbnEq_typed {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (h : irs14CbnEq Δ Γ M N A) : IrcHas Δ Γ M A ∧ IrcHas Δ Γ N A := by
  induction h with
  | refl ht => exact ⟨ht, ht⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩
  | congr K _ ih => exact ⟨irs14Plug_typed K ih.1, irs14Plug_typed K ih.2⟩
  | beta hM hN => exact ⟨.app (.lam hM) hN, irbBetaLam_typed hM hN⟩
  | betaBox hM hN => exact ⟨.letbox (.box hM) hN, irbBetaBox_typed hM hN⟩
  | fix hM => exact ⟨.fix hM, irbFixUnfold_typed hM⟩
  | fst hM hN => exact ⟨.fst (.pair hM hN), hM⟩
  | snd hM hN => exact ⟨.snd (.pair hM hN), hN⟩
  | iteTrue hM hN => exact ⟨.ite .tru hM hN, hM⟩
  | iteFalse hM hN => exact ⟨.ite .fls hM hN, hN⟩

end TreeCalculus
