/-
# Typed closed source behind each paired quotation

**`irs14FullCodeSource_typed`** proves that a well-typed finite captured
code closure represents a closed source term of the same full source type.
**`irs14FullCodeTree_typedClosed`** combines this source typing with the
literal AST/executable same-source theorem. Thus quotation is an injective
representation of actual closed typed source, including quoted closures
and captured modal fixed points.

Not proved here. No categorical exposure/naturality law is inferred from
these operational representation and typing invariants.
-/
import TreeCalculus.IntRecSourceFullClosing
import TreeCalculus.IntRecSourceFullMachineTyping

namespace TreeCalculus

open Tree

mutual
/-- Closing captured modal code preserves its source type and ordinary closedness. -/
theorem irs14FullCodeSource_typed : ∀ {c : irs14FullCode} {A : irs14Ty},
    irs14FullCodeHas c A → irs14Has [] [] (irs14FullCodeSource c) A
  | .mk M δ, A, .mk ht hδ => by
    change irs14Has [] [] (irs14CloseAt 0 (irs14FullModalSource δ) M) A
    rw [irs14FullCloseAt_msubst M 0 _ (irs14FullModalSource_bound δ)]
    exact irs14FullMsubst ht _ (irs14FullModalSource_typed hδ)
/-- Valid modal indices select closed typed represented source. -/
theorem irs14FullModalSource_typed : ∀ {δ : irs14FullModEnv} {Δ : List irs14Ty},
    irs14FullModalHas δ Δ → ∀ i A, Δ[i]? = some A →
      irs14Has [] [] (irs14FullModalSource δ i) A
  | .nil, [], .nil, _, _, hi => by simp at hi
  | .cons c δ, B :: Δ, .cons hc hδ, 0, A, hi => by
    simp at hi
    subst hi
    exact irs14FullCodeSource_typed hc
  | .cons c δ, B :: Δ, .cons hc hδ, i + 1, A, hi =>
    irs14FullModalSource_typed hδ i A (by simpa using hi)
end

/-- **Every typed quote pair represents the AST and compiler of one closed typed term.** -/
theorem irs14FullCodeTree_typedClosed {c : irs14FullCode} {A : irs14Ty}
    (h : irs14FullCodeHas c A) :
    ∃ M, irs14Has [] [] M A ∧ irs14FullCodeTree c =
      .fork (irs14TmCode M) (irs14FullC (irs14FullModalTree .nil) M) := by
  refine ⟨irs14FullCodeSource c, irs14FullCodeSource_typed h, ?_⟩
  simp only [irs14FullCodeTree, irs14FullCodeAst, irs14FullCodeExec_closed]

end TreeCalculus
