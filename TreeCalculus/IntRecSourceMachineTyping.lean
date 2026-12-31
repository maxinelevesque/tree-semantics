/-
# Typing source thunks, modal code closures and lazy evaluation results

**`irs14CbnSource_preserves`** proves preservation for every rule of the
independent source closure evaluator. Modal variables run ordinary-closed
code on the current environment; recursive bodies receive a typed delayed
quotation of their own source closure. Function, code and product values are
distinguished by their source types rather than by an injectivity assumption
about executable compilation.

Not proved here. This typing theorem does not supply reverse compiler
adequacy or the remaining source-equation soundness theorem.
-/
import TreeCalculus.IntRecSourceMachine

namespace TreeCalculus

mutual
inductive irs14CbnCodeHas : irs14CbnCode → IrcTy → Prop where
  | mk {M δ Δ A} : IrcHas Δ [] M A → irs14CbnModalHas δ Δ →
      irs14CbnCodeHas (.mk M δ) A
inductive irs14CbnModalHas : irs14CbnModEnv → List IrcTy → Prop where
  | nil : irs14CbnModalHas .nil []
  | cons {c δ A Δ} : irs14CbnCodeHas c A → irs14CbnModalHas δ Δ →
      irs14CbnModalHas (.cons c δ) (A :: Δ)
end

mutual
inductive irs14CbnClosHas : irs14CbnClos → IrcTy → Prop where
  | mk {M δ γ Δ Γ A} : IrcHas Δ Γ M A → irs14CbnModalHas δ Δ → irs14CbnOrdHas γ Γ →
      irs14CbnClosHas (.mk M δ γ) A
inductive irs14CbnOrdHas : irs14CbnOrdEnv → List IrcTy → Prop where
  | nil : irs14CbnOrdHas .nil []
  | cons {a γ A Γ} : irs14CbnClosHas a A → irs14CbnOrdHas γ Γ →
      irs14CbnOrdHas (.cons a γ) (A :: Γ)
end

/-- Source result typing, independent of its possibly noninjective tree code. -/
inductive irs14CbnValHas : irs14CbnVal → IrcTy → Prop where
  | tru : irs14CbnValHas .tru .bool
  | fls : irs14CbnValHas .fls .bool
  | fn {A B M δ γ Δ Γ} : IrcHas Δ (A :: Γ) M B →
      irs14CbnModalHas δ Δ → irs14CbnOrdHas γ Γ →
      irs14CbnValHas (.fn A M δ γ) (.arr A B)
  | pair {a b A B} : irs14CbnClosHas a A → irs14CbnClosHas b B →
      irs14CbnValHas (.pair a b) (.prod A B)
  | code {c A} : irs14CbnCodeHas c A → irs14CbnValHas (.code c) (.box A)
  | eq0 (A : IrcTy) : irs14CbnValHas (.eq0 A) (.arr (.box A) (.arr (.box A) .bool))
  | eq1 {A a} : irs14CbnClosHas a (.box A) →
      irs14CbnValHas (.eq1 A a) (.arr (.box A) .bool)

theorem irs14CbnModal_lookup {δ : irs14CbnModEnv} {Δ : List IrcTy}
    (h : irs14CbnModalHas δ Δ) : ∀ {i A}, Δ[i]? = some A →
      ∃ c, irs14CbnCodeAt δ i = some c ∧ irs14CbnCodeHas c A := by
  intro i A hi
  induction i generalizing δ Δ with
  | zero =>
    cases h with
    | nil => simp at hi
    | cons hc hδ => simp at hi; subst hi; exact ⟨_, rfl, hc⟩
  | succ i ih =>
    cases h with
    | nil => simp at hi
    | cons hc hδ => exact ih hδ (by simpa using hi)

theorem irs14CbnOrd_lookup {γ : irs14CbnOrdEnv} {Γ : List IrcTy}
    (h : irs14CbnOrdHas γ Γ) : ∀ {i A}, Γ[i]? = some A →
      ∃ a, irs14CbnClosAt γ i = some a ∧ irs14CbnClosHas a A := by
  intro i A hi
  induction i generalizing γ Γ with
  | zero =>
    cases h with
    | nil => simp at hi
    | cons ha hγ => simp at hi; subst hi; exact ⟨_, rfl, ha⟩
  | succ i ih =>
    cases h with
    | nil => simp at hi
    | cons ha hγ => exact ih hγ (by simpa using hi)

/-- Ordinary-closed code can run in the ambient ordinary environment. -/
theorem irs14CbnCode_ambient {M : IrcTm} {δ : irs14CbnModEnv} {A : IrcTy}
    (h : irs14CbnCodeHas (.mk M δ) A) {γ : irs14CbnOrdEnv} {Γ : List IrcTy}
    (hγ : irs14CbnOrdHas γ Γ) : irs14CbnClosHas (.mk M δ γ) A := by
  cases h with
  | mk ht hδ => exact .mk (irbClosed_weaken ht _) hδ hγ

/-- **Source closure evaluation preserves every existing source type.** -/
theorem irs14CbnSource_preserves {a : irs14CbnClos} {v : irs14CbnVal}
    (h : irs14CbnSourceEval a v) : ∀ {A}, irs14CbnClosHas a A → irs14CbnValHas v A := by
  induction h with
  | mv hi he ih =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | mv hv =>
        obtain ⟨c, hc, hcT⟩ := irs14CbnModal_lookup hδ hv
        cases hi.symm.trans hc
        exact ih (irs14CbnCode_ambient hcT hγ)
  | var hi he ih =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | v hv =>
        obtain ⟨a, ha, haT⟩ := irs14CbnOrd_lookup hγ hv
        cases hi.symm.trans ha
        exact ih haT
  | lam =>
    intro A hs
    cases hs with
    | mk ht hδ hγ => cases ht with | lam hb => exact .fn hb hδ hγ
  | appFn hf hb ihf ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv with
        | fn htB hδ' hγ' => exact ihb (.mk htB hδ' (.cons (.mk htN hδ hγ) hγ'))
  | pair =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | pair htM htN => exact .pair (.mk htM hδ hγ) (.mk htN hδ hγ)
  | fst hp ha ihp iha =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | fst htP =>
        have hv := ihp (.mk htP hδ hγ)
        cases hv with | pair ha hb => exact iha ha
  | snd hp hb ihp ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | snd htP =>
        have hv := ihp (.mk htP hδ hγ)
        cases hv with | pair ha hb => exact ihb hb
  | tru => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .tru
  | fls => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .fls
  | iteTrue hc hb ihc ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ => cases ht with | ite htC htT htF => exact ihb (.mk htT hδ hγ)
  | iteFalse hc hb ihc ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ => cases ht with | ite htC htT htF => exact ihb (.mk htF hδ hγ)
  | box =>
    intro A hs
    cases hs with
    | mk ht hδ hγ => cases ht with | box hb => exact .code (.mk hb hδ)
  | letbox hc hb ihc ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | letbox htC htB =>
        have hv := ihc (.mk htC hδ hγ)
        cases hv with | code hcT => exact ihb (.mk htB (.cons hcT hδ) hγ)
  | fix hb ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | fix htB => exact ihb (.mk htB hδ (.cons (.mk (.box (.fix htB)) hδ .nil) .nil))
  | eqc =>
    intro A hs
    cases hs with
    | mk ht hδ hγ => cases ht; exact .eq0 _
  | eqFirst hf ihf =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .eq1 (.mk htN hδ hγ)
  | eqTrue hf ha hb he ihf iha ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .tru
  | eqFalse hf ha hb he ihf iha ihb =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .fls

end TreeCalculus
