/-
# Substitution preserves the full intensional typing judgement

This is metatheory of `IntRecSyntax`, including recursion at arbitrary types,
free modal variables in recursive bodies, and closures under `box`.
**`irbMsubst`** substitutes terms closed in the ordinary context for modal
variables. **`irbOsubst`** substitutes ordinary terms, shifting them under
both kinds of binder. **`irbFixUnfold_typed`** types the actual syntactic
unfolding `M[box (fix z in M)/z]`. The renaming lemmas use preservation of
successful lookups, so they support weakening an empty context as well.

Not proved here. These are typing theorems, not semantic equations or a
call-by-name operational correspondence. In particular the syntactic fix
unfolding is not identified with its compilation by this module.
-/
import TreeCalculus.IntRecSyntax

namespace TreeCalculus

/-- Renaming needs to preserve only variables that occur in the context. -/
theorem irbMren {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : ∀ {Δ' : List IrcTy} (ξ : Nat → Nat),
    (∀ i B, Δ[i]? = some B → Δ'[ξ i]? = some B) → IrcHas Δ' Γ (M.mren ξ) A := by
  induction h with
  | mv hi => intro Δ' ξ hξ; exact .mv (hξ _ _ hi)
  | v hk => intro Δ' ξ hξ; exact .v hk
  | lam _ ih => intro Δ' ξ hξ; exact .lam (ih ξ hξ)
  | app _ _ ih1 ih2 => intro Δ' ξ hξ; exact .app (ih1 ξ hξ) (ih2 ξ hξ)
  | pair _ _ ih1 ih2 => intro Δ' ξ hξ; exact .pair (ih1 ξ hξ) (ih2 ξ hξ)
  | fst _ ih => intro Δ' ξ hξ; exact .fst (ih ξ hξ)
  | snd _ ih => intro Δ' ξ hξ; exact .snd (ih ξ hξ)
  | tru => intro Δ' ξ hξ; exact .tru
  | fls => intro Δ' ξ hξ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Δ' ξ hξ; exact .ite (ih1 ξ hξ) (ih2 ξ hξ) (ih3 ξ hξ)
  | box _ ih => intro Δ' ξ hξ; exact .box (ih ξ hξ)
  | letbox _ _ ih1 ih2 =>
    intro Δ' ξ hξ
    refine .letbox (ih1 ξ hξ) (ih2 (ircLift ξ) ?_)
    intro i B hi
    cases i with
    | zero => simpa [ircLift] using hi
    | succ j => simpa [ircLift] using hξ j B (by simpa using hi)
  | fix _ ih => intro Δ' ξ hξ; exact .fix (ih ξ hξ)
  | eqc => intro Δ' ξ hξ; exact .eqc

/-- The analogous renaming theorem for the ordinary context. -/
theorem irbOren {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : ∀ {Γ' : List IrcTy} (ξ : Nat → Nat),
    (∀ k B, Γ[k]? = some B → Γ'[ξ k]? = some B) → IrcHas Δ Γ' (M.oren ξ) A := by
  induction h with
  | mv hi => intro Γ' ξ hξ; exact .mv hi
  | v hk => intro Γ' ξ hξ; exact .v (hξ _ _ hk)
  | lam _ ih =>
    intro Γ' ξ hξ
    refine .lam (ih (ircLift ξ) ?_)
    intro k B hk
    cases k with
    | zero => simpa [ircLift] using hk
    | succ j => simpa [ircLift] using hξ j B (by simpa using hk)
  | app _ _ ih1 ih2 => intro Γ' ξ hξ; exact .app (ih1 ξ hξ) (ih2 ξ hξ)
  | pair _ _ ih1 ih2 => intro Γ' ξ hξ; exact .pair (ih1 ξ hξ) (ih2 ξ hξ)
  | fst _ ih => intro Γ' ξ hξ; exact .fst (ih ξ hξ)
  | snd _ ih => intro Γ' ξ hξ; exact .snd (ih ξ hξ)
  | tru => intro Γ' ξ hξ; exact .tru
  | fls => intro Γ' ξ hξ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Γ' ξ hξ; exact .ite (ih1 ξ hξ) (ih2 ξ hξ) (ih3 ξ hξ)
  | box hM _ => intro Γ' ξ hξ; exact .box hM
  | letbox _ _ ih1 ih2 => intro Γ' ξ hξ; exact .letbox (ih1 ξ hξ) (ih2 ξ hξ)
  | fix hM _ => intro Γ' ξ hξ; exact .fix hM
  | eqc => intro Γ' ξ hξ; exact .eqc

/-- An ordinary-closed term is unaffected by ordinary renaming. -/
theorem irbOren_closed {Δ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ [] M A) : ∀ ξ, M.oren ξ = M := by
  have key : ∀ {Δ Γ M A}, IrcHas Δ Γ M A →
      ∀ ξ, (∀ k B, Γ[k]? = some B → ξ k = k) → M.oren ξ = M := by
    intro Δ Γ M A ht
    induction ht with
    | mv _ => intro ξ hξ; rfl
    | v hk => intro ξ hξ; simp [IrcTm.oren, hξ _ _ hk]
    | lam _ ih =>
      intro ξ hξ
      simp only [IrcTm.oren]
      rw [ih (ircLift ξ) (by
        intro k B hk
        cases k with
        | zero => rfl
        | succ j => simp [ircLift, hξ j B (by simpa using hk)])]
    | app _ _ ih1 ih2 => intro ξ hξ; simp [IrcTm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | pair _ _ ih1 ih2 => intro ξ hξ; simp [IrcTm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | fst _ ih => intro ξ hξ; simp [IrcTm.oren, ih ξ hξ]
    | snd _ ih => intro ξ hξ; simp [IrcTm.oren, ih ξ hξ]
    | tru => intro ξ hξ; rfl
    | fls => intro ξ hξ; rfl
    | ite _ _ _ ih1 ih2 ih3 => intro ξ hξ; simp [IrcTm.oren, ih1 ξ hξ, ih2 ξ hξ, ih3 ξ hξ]
    | box _ _ => intro ξ hξ; rfl
    | letbox _ _ ih1 ih2 => intro ξ hξ; simp [IrcTm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | fix _ _ => intro ξ hξ; rfl
    | eqc => intro ξ hξ; rfl
  exact fun ξ => key h ξ (by intro k B hk; simp at hk)

/-- Weakening an empty ordinary context, without changing syntax. -/
theorem irbClosed_weaken {Δ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ [] M A) (Γ : List IrcTy) : IrcHas Δ Γ M A := by
  have ht := irbOren h (Γ' := Γ) id (by intro k B hk; simp at hk)
  rwa [irbOren_closed h] at ht

/-- **Modal substitution preserves typing**, with no restriction on recursion. -/
theorem irbMsubst {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : ∀ {Δ' : List IrcTy} (τ : Nat → IrcTm),
    (∀ i B, Δ[i]? = some B → IrcHas Δ' [] (τ i) B) →
      IrcHas Δ' Γ (M.msubst τ) A := by
  induction h with
  | mv hi => intro Δ' τ hτ; exact irbClosed_weaken (hτ _ _ hi) _
  | v hk => intro Δ' τ hτ; exact .v hk
  | lam _ ih => intro Δ' τ hτ; exact .lam (ih τ hτ)
  | app _ _ ih1 ih2 => intro Δ' τ hτ; exact .app (ih1 τ hτ) (ih2 τ hτ)
  | pair _ _ ih1 ih2 => intro Δ' τ hτ; exact .pair (ih1 τ hτ) (ih2 τ hτ)
  | fst _ ih => intro Δ' τ hτ; exact .fst (ih τ hτ)
  | snd _ ih => intro Δ' τ hτ; exact .snd (ih τ hτ)
  | tru => intro Δ' τ hτ; exact .tru
  | fls => intro Δ' τ hτ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Δ' τ hτ; exact .ite (ih1 τ hτ) (ih2 τ hτ) (ih3 τ hτ)
  | box _ ih => intro Δ' τ hτ; exact .box (ih τ hτ)
  | letbox _ _ ih1 ih2 =>
    intro Δ' τ hτ
    refine .letbox (ih1 τ hτ) (ih2 (ircMUp τ) ?_)
    intro i B hi
    cases i with
    | zero => exact .mv (by simpa using hi)
    | succ j =>
      exact irbMren (hτ j B (by simpa using hi)) Nat.succ (by intro i C hc; simpa using hc)
  | fix _ ih => intro Δ' τ hτ; exact .fix (ih τ hτ)
  | eqc => intro Δ' τ hτ; exact .eqc

/-- **Ordinary substitution preserves typing**, including both binder kinds. -/
theorem irbOsubst {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : ∀ {Γ' : List IrcTy} (σ : Nat → IrcTm),
    (∀ k B, Γ[k]? = some B → IrcHas Δ Γ' (σ k) B) →
      IrcHas Δ Γ' (M.osubst σ) A := by
  induction h with
  | mv hi => intro Γ' σ hσ; exact .mv hi
  | v hk => intro Γ' σ hσ; exact hσ _ _ hk
  | lam _ ih =>
    intro Γ' σ hσ
    refine .lam (ih (ircOUp σ) ?_)
    intro k B hk
    cases k with
    | zero => exact .v (by simpa using hk)
    | succ j =>
      exact irbOren (hσ j B (by simpa using hk)) Nat.succ (by intro k C hc; simpa using hc)
  | app _ _ ih1 ih2 => intro Γ' σ hσ; exact .app (ih1 σ hσ) (ih2 σ hσ)
  | pair _ _ ih1 ih2 => intro Γ' σ hσ; exact .pair (ih1 σ hσ) (ih2 σ hσ)
  | fst _ ih => intro Γ' σ hσ; exact .fst (ih σ hσ)
  | snd _ ih => intro Γ' σ hσ; exact .snd (ih σ hσ)
  | tru => intro Γ' σ hσ; exact .tru
  | fls => intro Γ' σ hσ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Γ' σ hσ; exact .ite (ih1 σ hσ) (ih2 σ hσ) (ih3 σ hσ)
  | box hM _ => intro Γ' σ hσ; exact .box hM
  | letbox _ _ ih1 ih2 =>
    intro Γ' σ hσ
    refine .letbox (ih1 σ hσ) (ih2 (fun k => (σ k).mren Nat.succ) ?_)
    intro k B hk
    exact irbMren (hσ k B hk) Nat.succ (by intro i C hc; simpa using hc)
  | fix hM _ => intro Γ' σ hσ; exact .fix hM
  | eqc => intro Γ' σ hσ; exact .eqc

/-- Typing the ordinary single-variable substitution. -/
theorem irbBetaLam_typed {Δ Γ : List IrcTy} {M N : IrcTm} {A B : IrcTy}
    (hM : IrcHas Δ (A :: Γ) M B) (hN : IrcHas Δ Γ N A) :
    IrcHas Δ Γ (M.osubst (ircOInst N)) B := by
  apply irbOsubst hM
  intro k C hk
  cases k with
  | zero =>
    simp at hk
    subst hk
    exact hN
  | succ j => exact .v (by simpa using hk)

/-- Typing the modal single-variable substitution. -/
theorem irbBetaBox_typed {Δ Γ : List IrcTy} {M N : IrcTm} {A B : IrcTy}
    (hM : IrcHas Δ [] M A) (hN : IrcHas (A :: Δ) Γ N B) :
    IrcHas Δ Γ (N.msubst (ircMInst M)) B := by
  apply irbMsubst hN
  intro i C hi
  cases i with
  | zero =>
    simp at hi
    subst hi
    exact hM
  | succ j => exact .mv (by simpa using hi)

/-- **The syntactic fix unfolding is well typed** at every result type. -/
theorem irbFixUnfold_typed {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ [.box A] M A) :
    IrcHas Δ Γ (M.osubst (ircOInst (.box (.fix A M)))) A := by
  apply irbOsubst hM
  intro k B hk
  cases k with
  | zero =>
    have e : .box A = B := by simpa using hk
    subst e
    exact .box (.fix hM)
  | succ j => simp at hk

end TreeCalculus
