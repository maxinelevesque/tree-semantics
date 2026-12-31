/-
# Full-ground source renaming and substitution

**`irs14FullMsubst`** and **`irs14FullOsubst`** preserve the full
Bool/Nat/product/arrow/box source judgement, including unrestricted fix and
both binder kinds. **`irs14FullFixUnfold_typed`** types the actual source
fix RHS. These are syntax metatheorems for the paired-code compiler's source,
not assumptions of its semantic coherence.

Not proved here. Literal paired-code compiler coherence, full-ground
operational adequacy and equation soundness remain separate obligations.
-/
import TreeCalculus.IntRecSourceSyntax

namespace TreeCalculus

namespace irs14Tm

def mren (ξ : Nat → Nat) : irs14Tm → irs14Tm
  | .mv i => .mv (ξ i)
  | .v i => .v i
  | .lam A M => .lam A (M.mren ξ)
  | .app M N => .app (M.mren ξ) (N.mren ξ)
  | .pair M N => .pair (M.mren ξ) (N.mren ξ)
  | .fst M => .fst (M.mren ξ)
  | .snd M => .snd (M.mren ξ)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (M.mren ξ) (N.mren ξ) (P.mren ξ)
  | .box M => .box (M.mren ξ)
  | .letbox M N => .letbox (M.mren ξ) (N.mren (ircLift ξ))
  | .fix A M => .fix A (M.mren ξ)
  | .eqc A => .eqc A
  | .numeral n => .numeral n
  | .succ => .succ
  | .pred => .pred
  | .iszero => .iszero

end irs14Tm

def irs14FullMUp (τ : Nat → irs14Tm) : Nat → irs14Tm
  | 0 => .mv 0
  | i + 1 => (τ i).mren Nat.succ

namespace irs14Tm

def msubst (τ : Nat → irs14Tm) : irs14Tm → irs14Tm
  | .mv i => τ i
  | .v i => .v i
  | .lam A M => .lam A (M.msubst τ)
  | .app M N => .app (M.msubst τ) (N.msubst τ)
  | .pair M N => .pair (M.msubst τ) (N.msubst τ)
  | .fst M => .fst (M.msubst τ)
  | .snd M => .snd (M.msubst τ)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (M.msubst τ) (N.msubst τ) (P.msubst τ)
  | .box M => .box (M.msubst τ)
  | .letbox M N => .letbox (M.msubst τ) (N.msubst (irs14FullMUp τ))
  | .fix A M => .fix A (M.msubst τ)
  | .eqc A => .eqc A
  | .numeral n => .numeral n
  | .succ => .succ
  | .pred => .pred
  | .iszero => .iszero

def oren (ξ : Nat → Nat) : irs14Tm → irs14Tm
  | .mv i => .mv i
  | .v i => .v (ξ i)
  | .lam A M => .lam A (M.oren (ircLift ξ))
  | .app M N => .app (M.oren ξ) (N.oren ξ)
  | .pair M N => .pair (M.oren ξ) (N.oren ξ)
  | .fst M => .fst (M.oren ξ)
  | .snd M => .snd (M.oren ξ)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (M.oren ξ) (N.oren ξ) (P.oren ξ)
  | .box M => .box M
  | .letbox M N => .letbox (M.oren ξ) (N.oren ξ)
  | .fix A M => .fix A M
  | .eqc A => .eqc A
  | .numeral n => .numeral n
  | .succ => .succ
  | .pred => .pred
  | .iszero => .iszero

end irs14Tm

def irs14FullOUp (σ : Nat → irs14Tm) : Nat → irs14Tm
  | 0 => .v 0
  | i + 1 => (σ i).oren Nat.succ

namespace irs14Tm

def osubst (σ : Nat → irs14Tm) : irs14Tm → irs14Tm
  | .mv i => .mv i
  | .v i => σ i
  | .lam A M => .lam A (M.osubst (irs14FullOUp σ))
  | .app M N => .app (M.osubst σ) (N.osubst σ)
  | .pair M N => .pair (M.osubst σ) (N.osubst σ)
  | .fst M => .fst (M.osubst σ)
  | .snd M => .snd (M.osubst σ)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (M.osubst σ) (N.osubst σ) (P.osubst σ)
  | .box M => .box M
  | .letbox M N => .letbox (M.osubst σ) (N.osubst (fun i => (σ i).mren Nat.succ))
  | .fix A M => .fix A M
  | .eqc A => .eqc A
  | .numeral n => .numeral n
  | .succ => .succ
  | .pred => .pred
  | .iszero => .iszero

end irs14Tm

def irs14FullOInst (N : irs14Tm) : Nat → irs14Tm
  | 0 => N
  | i + 1 => .v i

def irs14FullMInst (N : irs14Tm) : Nat → irs14Tm
  | 0 => N
  | i + 1 => .mv i

theorem irs14FullMren {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ Γ M A) : ∀ {Δ' : List irs14Ty} (ξ : Nat → Nat),
    (∀ i B, Δ[i]? = some B → Δ'[ξ i]? = some B) → irs14Has Δ' Γ (M.mren ξ) A := by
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
  | numeral n => intro Δ' ξ hξ; exact .numeral n
  | succ => intro Δ' ξ hξ; exact .succ
  | pred => intro Δ' ξ hξ; exact .pred
  | iszero => intro Δ' ξ hξ; exact .iszero

/-- The analogous renaming theorem for the ordinary context. -/
theorem irs14FullOren {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ Γ M A) : ∀ {Γ' : List irs14Ty} (ξ : Nat → Nat),
    (∀ k B, Γ[k]? = some B → Γ'[ξ k]? = some B) → irs14Has Δ Γ' (M.oren ξ) A := by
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
  | numeral n => intro Γ' ξ hξ; exact .numeral n
  | succ => intro Γ' ξ hξ; exact .succ
  | pred => intro Γ' ξ hξ; exact .pred
  | iszero => intro Γ' ξ hξ; exact .iszero

/-- An ordinary-closed term is unaffected by ordinary renaming. -/
theorem irs14FullOren_closed {Δ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ [] M A) : ∀ ξ, M.oren ξ = M := by
  have key : ∀ {Δ Γ M A}, irs14Has Δ Γ M A →
      ∀ ξ, (∀ k B, Γ[k]? = some B → ξ k = k) → M.oren ξ = M := by
    intro Δ Γ M A ht
    induction ht with
    | mv _ => intro ξ hξ; rfl
    | v hk => intro ξ hξ; simp [irs14Tm.oren, hξ _ _ hk]
    | lam _ ih =>
      intro ξ hξ
      simp only [irs14Tm.oren]
      rw [ih (ircLift ξ) (by
        intro k B hk
        cases k with
        | zero => rfl
        | succ j => simp [ircLift, hξ j B (by simpa using hk)])]
    | app _ _ ih1 ih2 => intro ξ hξ; simp [irs14Tm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | pair _ _ ih1 ih2 => intro ξ hξ; simp [irs14Tm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | fst _ ih => intro ξ hξ; simp [irs14Tm.oren, ih ξ hξ]
    | snd _ ih => intro ξ hξ; simp [irs14Tm.oren, ih ξ hξ]
    | tru => intro ξ hξ; rfl
    | fls => intro ξ hξ; rfl
    | ite _ _ _ ih1 ih2 ih3 => intro ξ hξ; simp [irs14Tm.oren, ih1 ξ hξ, ih2 ξ hξ, ih3 ξ hξ]
    | box _ _ => intro ξ hξ; rfl
    | letbox _ _ ih1 ih2 => intro ξ hξ; simp [irs14Tm.oren, ih1 ξ hξ, ih2 ξ hξ]
    | fix _ _ => intro ξ hξ; rfl
    | eqc => intro ξ hξ; rfl
    | numeral n => intro ξ hξ; rfl
    | succ => intro ξ hξ; rfl
    | pred => intro ξ hξ; rfl
    | iszero => intro ξ hξ; rfl
  exact fun ξ => key h ξ (by intro k B hk; simp at hk)

/-- Weakening an empty ordinary context, without changing syntax. -/
theorem irs14FullClosed_weaken {Δ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ [] M A) (Γ : List irs14Ty) : irs14Has Δ Γ M A := by
  have ht := irs14FullOren h (Γ' := Γ) id (by intro k B hk; simp at hk)
  rwa [irs14FullOren_closed h] at ht

/-- **Modal substitution preserves typing**, with no restriction on recursion. -/
theorem irs14FullMsubst {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ Γ M A) : ∀ {Δ' : List irs14Ty} (τ : Nat → irs14Tm),
    (∀ i B, Δ[i]? = some B → irs14Has Δ' [] (τ i) B) →
      irs14Has Δ' Γ (M.msubst τ) A := by
  induction h with
  | mv hi => intro Δ' τ hτ; exact irs14FullClosed_weaken (hτ _ _ hi) _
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
    refine .letbox (ih1 τ hτ) (ih2 (irs14FullMUp τ) ?_)
    intro i B hi
    cases i with
    | zero => exact .mv (by simpa using hi)
    | succ j =>
      exact irs14FullMren (hτ j B (by simpa using hi)) Nat.succ (by intro i C hc; simpa using hc)
  | fix _ ih => intro Δ' τ hτ; exact .fix (ih τ hτ)
  | eqc => intro Δ' τ hτ; exact .eqc
  | numeral n => intro Δ' τ hτ; exact .numeral n
  | succ => intro Δ' τ hτ; exact .succ
  | pred => intro Δ' τ hτ; exact .pred
  | iszero => intro Δ' τ hτ; exact .iszero

/-- **Ordinary substitution preserves typing**, including both binder kinds. -/
theorem irs14FullOsubst {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ Γ M A) : ∀ {Γ' : List irs14Ty} (σ : Nat → irs14Tm),
    (∀ k B, Γ[k]? = some B → irs14Has Δ Γ' (σ k) B) →
      irs14Has Δ Γ' (M.osubst σ) A := by
  induction h with
  | mv hi => intro Γ' σ hσ; exact .mv hi
  | v hk => intro Γ' σ hσ; exact hσ _ _ hk
  | lam _ ih =>
    intro Γ' σ hσ
    refine .lam (ih (irs14FullOUp σ) ?_)
    intro k B hk
    cases k with
    | zero => exact .v (by simpa using hk)
    | succ j =>
      exact irs14FullOren (hσ j B (by simpa using hk)) Nat.succ (by intro k C hc; simpa using hc)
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
    exact irs14FullMren (hσ k B hk) Nat.succ (by intro i C hc; simpa using hc)
  | fix hM _ => intro Γ' σ hσ; exact .fix hM
  | eqc => intro Γ' σ hσ; exact .eqc
  | numeral n => intro Γ' σ hσ; exact .numeral n
  | succ => intro Γ' σ hσ; exact .succ
  | pred => intro Γ' σ hσ; exact .pred
  | iszero => intro Γ' σ hσ; exact .iszero

/-- Typing the ordinary single-variable substitution. -/
theorem irs14FullBetaLam_typed {Δ Γ : List irs14Ty} {M N : irs14Tm} {A B : irs14Ty}
    (hM : irs14Has Δ (A :: Γ) M B) (hN : irs14Has Δ Γ N A) :
    irs14Has Δ Γ (M.osubst (irs14FullOInst N)) B := by
  apply irs14FullOsubst hM
  intro k C hk
  cases k with
  | zero =>
    simp at hk
    subst hk
    exact hN
  | succ j => exact .v (by simpa using hk)

/-- Typing the modal single-variable substitution. -/
theorem irs14FullBetaBox_typed {Δ Γ : List irs14Ty} {M N : irs14Tm} {A B : irs14Ty}
    (hM : irs14Has Δ [] M A) (hN : irs14Has (A :: Δ) Γ N B) :
    irs14Has Δ Γ (N.msubst (irs14FullMInst M)) B := by
  apply irs14FullMsubst hN
  intro i C hi
  cases i with
  | zero =>
    simp at hi
    subst hi
    exact hM
  | succ j => exact .mv (by simpa using hi)

/-- **The syntactic fix unfolding is well typed** at every result type. -/
theorem irs14FullFixUnfold_typed {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (hM : irs14Has Δ [.box A] M A) :
    irs14Has Δ Γ (M.osubst (irs14FullOInst (.box (.fix A M)))) A := by
  apply irs14FullOsubst hM
  intro k B hk
  cases k with
  | zero =>
    have e : .box A = B := by simpa using hk
    subst e
    exact .box (.fix hM)
  | succ j => simp at hk


end TreeCalculus
