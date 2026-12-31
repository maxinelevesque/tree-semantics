/-
# Existing extensional witnesses remain intensionally distinguishable

**`irs14FullExistingFunctions_related`** relates the full-source embeddings
of the existing identity and Boolean case-analysis functions.
**`irs14FullExistingQuotes_false`** actually compares their source quotations
and obtains false. **`irs14FullIgnored_and_cbv`** retains the same ignored
divergent-argument contrast with the original compiler.

Not proved here. Function relatedness does not authorize box congruence,
which is excluded from the equation theory and its closing-context grammar.
-/
import TreeCalculus.IntRecSourceFullExamples

namespace TreeCalculus

open Tree

/-- The original pair of extensionally related functions in the full binary model. -/
theorem irs14FullExistingFunctions_related :
    irs14FullSem [] [] (irs14Embed ircM1) (irs14Embed ircM2) (.arr .bool .bool) := by
  apply irs14FullSem_lam
  intro n δ γ γ' hδ hγ r m hev hm
  obtain ⟨s, hs, hrs⟩ := irs14FullSem_v (Γ := [.bool]) (by rfl) n δ γ γ' hδ hγ r m hev hm
  rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨tt, Eval.s (Eval.s (Eval.k _ _) hs (Eval.tstem (Eval.k _ _)))
      (idT_eval γ') (irs14Full_tru δ γ'), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨ff, Eval.s (Eval.s (Eval.k _ _) hs (Eval.tleaf _ _ _))
      (idT_eval γ') (irs14Full_fls δ γ'), .inr ⟨rfl, rfl⟩⟩

/-- The declared intensional primitive distinguishes those same existing functions. -/
theorem irs14FullExistingQuotes_false (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (.app (.app (.eqc (.arr .bool .bool))
      (.box (irs14Embed ircM1))) (.box (irs14Embed ircM2)))) γ ff := by
  have hm : irs14FullMBound 0 (irs14Embed ircM1) := by trivial
  have hn : irs14FullMBound 0 (irs14Embed ircM2) := by trivial
  apply (irs14FullEqCode_exact δ (.arr .bool .bool) _ _ γ ff hm hn).mpr
  have he : irs14Embed ircM1 ≠ irs14Embed ircM2 := by decide
  simpa only [ite_eq_right he] using irs14Full_fls δ γ

/-- The exact original ignored divergent argument is now lazy and remains CBV-divergent. -/
theorem irs14FullIgnored_and_cbv (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (irs14Embed irbCBVRedex)) γ tt ∧
      ∀ r, ¬ Eval (ircC δ irbCBVRedex) γ r :=
  ⟨irs14FullIgnored δ γ, irbCBVRedex_diverges δ γ⟩

end TreeCalculus
