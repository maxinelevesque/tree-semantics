/-
# Literal modal substitution for the direct CBN compiler

**`irs14CbnTmpl_msubst`** proves literal template substitution coherence,
including recursive bodies with free modal variables. **`irs14CbnBetaBox`**
proves the actual syntactically substituted box-beta equation with exactly
matching tree results. The direct compiler's declared code representation
is preserved on the nose; no extensional quotient is used.

Not proved here. This concerns the direct CBN compiled-code representation,
not injective source reification or preservation of the previous compiler's
code-equality operation. Ordinary beta, two-way source adequacy and full
equational soundness remain obligations.
-/
import TreeCalculus.IntRecSourceCbn

namespace TreeCalculus

open Tree

/-- The fixed-point wrapper commutes with literal modal substitution. -/
theorem irs14CbnFix_subst (σ : Nat → IrcT) (t : IrcT) :
    (irs14CbnFixT t).subst σ = irs14CbnFixT (t.subst σ) := by
  simp [irs14CbnFixT, ircSubst_fixT, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]

theorem irs14CbnTmpl_mren : ∀ (M : IrcTm) (ξ : Nat → Nat),
    irs14CbnTmpl (M.mren ξ) = (irs14CbnTmpl M).subst (fun i => .hole (ξ i))
  | .mv i, ξ => rfl
  | .v k, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .lam A M, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircSubst_lamT, irs14CbnTmpl_mren M ξ]
  | .app M N, ξ => by
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_mren M ξ, irs14CbnTmpl_mren N ξ]
  | .pair M N, ξ => by
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_mren M ξ, irs14CbnTmpl_mren N ξ]
  | .fst M, ξ => by
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_mren M ξ]
  | .snd M, ξ => by
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_mren M ξ]
  | .tru, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, ξ => by
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree,
      irs14CbnTmpl_mren M ξ, irs14CbnTmpl_mren N ξ, irs14CbnTmpl_mren P ξ]
  | .box M, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircK, IrcT.subst, irs14CbnTmpl_mren M ξ]
  | .letbox M N, ξ => by
    have hN := irs14CbnTmpl_mren N (ircLift ξ)
    rw [← ircTUp_hole] at hN
    simp [IrcTm.mren, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree,
      irs14CbnTmpl_mren M ξ, hN, ircBuild_subst]
  | .fix A M, ξ => by simp [IrcTm.mren, irs14CbnTmpl, irs14CbnFix_subst, irs14CbnTmpl_mren M ξ]
  | .eqc A, ξ => by simp [IrcTm.mren, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]

theorem irs14CbnUp_tmpl (τ : Nat → IrcTm) :
    ircTUp (fun i => irs14CbnTmpl (τ i)) = fun i => irs14CbnTmpl (ircMUp τ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => simp [ircTUp, ircMUp, IrcT.shift, irs14CbnTmpl_mren]

/-- **Compilation commutes with modal substitution**, exactly: substituting
a term for a modal variable pastes its program into the hole. -/
theorem irs14CbnTmpl_msubst : ∀ (M : IrcTm) (τ : Nat → IrcTm),
    irs14CbnTmpl (M.msubst τ) = (irs14CbnTmpl M).subst (fun i => irs14CbnTmpl (τ i))
  | .mv i, τ => rfl
  | .v k, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .lam A M, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircSubst_lamT, irs14CbnTmpl_msubst M τ]
  | .app M N, τ => by
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_msubst M τ, irs14CbnTmpl_msubst N τ]
  | .pair M N, τ => by
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_msubst M τ, irs14CbnTmpl_msubst N τ]
  | .fst M, τ => by
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_msubst M τ]
  | .snd M, τ => by
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14CbnTmpl_msubst M τ]
  | .tru, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, τ => by
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree,
      irs14CbnTmpl_msubst M τ, irs14CbnTmpl_msubst N τ, irs14CbnTmpl_msubst P τ]
  | .box M, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircK, IrcT.subst, irs14CbnTmpl_msubst M τ]
  | .letbox M N, τ => by
    have hN := irs14CbnTmpl_msubst N (ircMUp τ)
    rw [← irs14CbnUp_tmpl] at hN
    simp [IrcTm.msubst, irs14CbnTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree,
      irs14CbnTmpl_msubst M τ, hN, ircBuild_subst]
  | .fix A M, τ => by simp [IrcTm.msubst, irs14CbnTmpl, irs14CbnFix_subst, irs14CbnTmpl_msubst M τ]
  | .eqc A, τ => by simp [IrcTm.msubst, irs14CbnTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]


/-- Actual CBN code after a modal source substitution. -/
theorem irs14CbnC_minst (δ : Nat → Tree) (M N : IrcTm) :
    irs14CbnC δ (N.msubst (ircMInst M)) =
      irs14CbnC (ircCons (irs14CbnC δ M) δ) N := by
  simp only [irs14CbnC, irs14CbnTmpl_msubst, IrcT.plug_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Let-box pastes precisely the returned literal CBN code. -/
theorem irs14CbnLetbox {δ : Nat → Tree} {M N : IrcTm} {γ r : Tree} :
    Eval (irs14CbnC δ (.letbox M N)) γ r ↔
      ∃ c, Eval (irs14CbnC δ M) γ c ∧
        Eval (irs14CbnC (ircCons c δ) N) γ r := by
  constructor
  · intro h
    change Eval (.fork (.stem (.fork (.stem (.fork .leaf
      ((ircBuild (irs14CbnTmpl N)).plug δ))) (irs14CbnC δ M))) idT) γ r at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s k1 k2 k3 =>
        cases k1
        cases k3.det (ircBuild_eval δ _ _)
        cases h2.det (idT_eval γ)
        exact ⟨_, k2, h3⟩
  · rintro ⟨c, hm, hn⟩
    exact Eval.s (Eval.s (Eval.k _ _) hm (ircBuild_eval δ c _)) (idT_eval γ) hn

/-- **Syntactic box beta**, exactly, for the direct CBN compiler. -/
theorem irs14CbnBetaBox (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (irs14CbnC δ (.letbox (.box M) N)) γ r ↔
      Eval (irs14CbnC δ (N.msubst (ircMInst M))) γ r := by
  rw [irs14CbnC_minst, irs14CbnLetbox]
  constructor
  · rintro ⟨c, hc, h⟩
    cases (irs14Cbn_box δ M γ).det hc
    exact h
  · intro h
    exact ⟨_, irs14Cbn_box δ M γ, h⟩

/-- Modal substitution specifically passes through an intensional fixed point. -/
theorem irs14CbnModalFix (δ : Nat → Tree) (A : IrcTy) (M N : IrcTm) :
    irs14CbnC δ (.fix A (M.msubst (ircMInst N))) =
      irs14CbnC (ircCons (irs14CbnC δ N) δ) (.fix A M) :=
  irs14CbnC_minst δ N (.fix A M)

end TreeCalculus
