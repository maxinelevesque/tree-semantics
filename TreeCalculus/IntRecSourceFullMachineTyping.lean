/-
# Typing every full-ground source closure computation

**`irs14FullSource_preserves`** proves source preservation for the entire
Bool/Nat/product/arrow/box closure evaluator, including both applications
of the AST primitive, every Nat primitive, let-box and unrestricted fix.
Modal and ordinary environments are independently typed finite closures.

Not proved here. Literal closing of those source closures and reverse
compiler adequacy are separate obligations; preservation alone supplies
neither equation soundness nor a categorical model.
-/
import TreeCalculus.IntRecSourceFullMachine

namespace TreeCalculus

mutual
inductive irs14FullCodeHas : irs14FullCode → irs14Ty → Prop where
  | mk {M δ Δ A} : irs14Has Δ [] M A → irs14FullModalHas δ Δ →
      irs14FullCodeHas (.mk M δ) A
inductive irs14FullModalHas : irs14FullModEnv → List irs14Ty → Prop where
  | nil : irs14FullModalHas .nil []
  | cons {c δ A Δ} : irs14FullCodeHas c A → irs14FullModalHas δ Δ →
      irs14FullModalHas (.cons c δ) (A :: Δ)
end

mutual
inductive irs14FullClosHas : irs14FullClos → irs14Ty → Prop where
  | mk {M δ γ Δ Γ A} : irs14Has Δ Γ M A → irs14FullModalHas δ Δ → irs14FullOrdHas γ Γ →
      irs14FullClosHas (.mk M δ γ) A
inductive irs14FullOrdHas : irs14FullOrdEnv → List irs14Ty → Prop where
  | nil : irs14FullOrdHas .nil []
  | cons {a γ A Γ} : irs14FullClosHas a A → irs14FullOrdHas γ Γ →
      irs14FullOrdHas (.cons a γ) (A :: Γ)
end

/-- Source result typing, independent of its possibly noninjective tree code. -/
inductive irs14FullValHas : irs14FullVal → irs14Ty → Prop where
  | tru : irs14FullValHas .tru .bool
  | fls : irs14FullValHas .fls .bool
  | nat (n : Nat) : irs14FullValHas (.nat n) .nat
  | succ : irs14FullValHas .succ (.arr .nat .nat)
  | pred : irs14FullValHas .pred (.arr .nat .nat)
  | iszero : irs14FullValHas .iszero (.arr .nat .bool)
  | fn {A B M δ γ Δ Γ} : irs14Has Δ (A :: Γ) M B →
      irs14FullModalHas δ Δ → irs14FullOrdHas γ Γ →
      irs14FullValHas (.fn A M δ γ) (.arr A B)
  | pair {a b A B} : irs14FullClosHas a A → irs14FullClosHas b B →
      irs14FullValHas (.pair a b) (.prod A B)
  | code {c A} : irs14FullCodeHas c A → irs14FullValHas (.code c) (.box A)
  | eq0 (A : irs14Ty) : irs14FullValHas (.eq0 A) (.arr (.box A) (.arr (.box A) .bool))
  | eq1 {A a} : irs14FullClosHas a (.box A) →
      irs14FullValHas (.eq1 A a) (.arr (.box A) .bool)

theorem irs14FullModal_lookup {δ : irs14FullModEnv} {Δ : List irs14Ty}
    (h : irs14FullModalHas δ Δ) : ∀ {i A}, Δ[i]? = some A →
      ∃ c, irs14FullCodeAt δ i = some c ∧ irs14FullCodeHas c A := by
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

theorem irs14FullOrd_lookup {γ : irs14FullOrdEnv} {Γ : List irs14Ty}
    (h : irs14FullOrdHas γ Γ) : ∀ {i A}, Γ[i]? = some A →
      ∃ a, irs14FullClosAt γ i = some a ∧ irs14FullClosHas a A := by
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
theorem irs14FullCode_ambient {M : irs14Tm} {δ : irs14FullModEnv} {A : irs14Ty}
    (h : irs14FullCodeHas (.mk M δ) A) {γ : irs14FullOrdEnv} {Γ : List irs14Ty}
    (hγ : irs14FullOrdHas γ Γ) : irs14FullClosHas (.mk M δ γ) A := by
  cases h with
  | mk ht hδ => exact .mk (irs14FullClosed_weaken ht _) hδ hγ

/-- **Source closure evaluation preserves every existing source type.** -/
theorem irs14FullSource_preserves {a : irs14FullClos} {v : irs14FullVal}
    (h : irs14FullSourceEval a v) : ∀ {A}, irs14FullClosHas a A → irs14FullValHas v A := by
  induction h with
  | mv hi he ih =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | mv hv =>
        obtain ⟨c, hc, hcT⟩ := irs14FullModal_lookup hδ hv
        cases hi.symm.trans hc
        exact ih (irs14FullCode_ambient hcT hγ)
  | var hi he ih =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | v hv =>
        obtain ⟨a, ha, haT⟩ := irs14FullOrd_lookup hγ hv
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

  | numeral n => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .nat n
  | succ => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .succ
  | pred => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .pred
  | iszero => intro A hs; cases hs with | mk ht _ _ => cases ht; exact .iszero
  | appSucc hf hn ihf ihn =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .nat _
  | appPred hf hn ihf ihn =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .nat _
  | appZeroTrue hf hn ihf ihn =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .tru
  | appZeroFalse hf hn ihf ihn =>
    intro A hs
    cases hs with
    | mk ht hδ hγ =>
      cases ht with
      | app htF htN =>
        have hv := ihf (.mk htF hδ hγ)
        cases hv
        exact .fls

end TreeCalculus
