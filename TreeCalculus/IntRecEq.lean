/-
# The equational theory of Kavvos's calculus, sound in the tree model

`IntRecPer` reads the calculus without `fix` in PERs on trees. This module
proves that its typed equational theory is sound there, with both β laws
stated with syntactic substitution.

**`→`-β.** `(λx. M) N = M[N/x]` (`ircBetaLam_sound`). Unlike `□`-β, this is
not an identity of programs: a closure captures its whole environment, so
`M[N/x]` and `M` run on the environment extended by the value of `N` may
return different trees; they return related ones. The proof is the usual
pair of logical-relation lemmas: renaming (`ircRen_sem`) and substitution
(`ircSub_sem`), each by induction on the typing derivation, relating the
program of `M` on one environment to the program of the renamed or
substituted term on another. `box` and `fix` bodies are closed in the
ordinary context and untouched by both; under `let box` the substituted
terms are shifted past the new modal variable, which does not change their
programs (`ircC_mren_succ`).

**`□`-β.** `let box u ⇐ box M in N = N[M/u]`, from the exact law
`ircBetaBox_exact` and the fundamental lemma.

`IrcEq` is the typed equational theory: reflexivity on typed terms without
`fix` (the conditional rules `iteTru`/`iteFls` ask only the selected branch to be
fix-free, so a `fix` may sit in a dead branch, which is sound because the
conditional is lazy), symmetry, transitivity, the congruences of Kavvos's reduction
relation (`λ`, application, `let box` in both positions), those of products
and the conditional, and the laws `→`-β, `□`-β, product β and the
conditional on `true`/`false`. There is no congruence for `box`: it would be
unsound (`IntRecIntens.ircBoxCong_fails`). **It is sound** (`IrcEq.sound`).

* `ircC_mren_succ`                    shifting modal variables past a new one does not change
                                      a program
* **`ircRen_sem`**, **`ircSub_sem`**  renaming and substitution lemmas
* **`ircBetaLam_sound`**              `→`-β
* `IrcEq`, **`IrcEq.sound`**          the equational theory, sound

Not proved here. Nothing about `fix`: its unfolding has no sound reading in
this (total) model (`IntRecPer.ircTotal_fix_unsound`); its exact form is
`IntRecCode.ircFix_unfold`. No `η` laws, no completeness of `IrcEq` for the
model. Full ordinary and modal typing substitution is now proved in
`IntRecBinSubst`; it is not needed by the laws in this module.
-/
import TreeCalculus.IntRecPer

namespace TreeCalculus

open Tree

/-- Shifting the modal variables of `M` past a new one, filled by `c`, does
not change its program. -/
theorem ircC_mren_succ (δ : Nat → Tree) (c : Tree) (M : IrcTm) :
    ircC (ircCons c δ) (M.mren Nat.succ) = ircC δ M := by
  simp only [ircC, ircTmpl_mren, IrcT.plug_subst]
  rfl

/-- **The renaming lemma.** -/
theorem ircRen_sem {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A)
    (hf : M.fixFree = true) :
    ∀ (ξ : Nat → Nat) (δ : Nat → Tree), ircModOk Δ δ → ∀ γ γ' : Tree,
      (∀ k B, Γ[k]? = some B →
        ∃ a a', Eval (ircProj k) γ a ∧ Eval (ircProj (ξ k)) γ' a' ∧ B.per.rel a a') →
      ∃ r r', Eval (ircC δ M) γ r ∧ Eval (ircC δ (M.oren ξ)) γ' r' ∧ A.per.rel r r' := by
  induction h with
  | mv hi => intro ξ δ hδ γ γ' _; exact (hδ _ _ hi).2 γ γ'
  | v hk =>
    intro ξ δ _ γ γ' hρ
    simp only [IrcTm.oren]
    rw [ircC_v, ircC_v]
    exact hρ _ _ hk
  | lam _ ih =>
    intro ξ δ hδ γ γ' hρ
    simp only [IrcTm.fixFree] at hf
    simp only [IrcTm.oren]
    refine ⟨_, _, ircLam_eval δ _ _ γ, ircLam_eval δ _ _ γ', ?_⟩
    intro a a' ha
    obtain ⟨r, r', h1, h2, h3⟩ := ih hf (ircLift ξ) δ hδ (.fork γ a) (.fork γ' a') (by
      intro k B hk
      cases k with
      | zero =>
        simp at hk
        subst hk
        exact ⟨a, a', ircProj_eval_zero _ _, ircProj_eval_zero _ _, ha⟩
      | succ k =>
        simp at hk
        obtain ⟨b, b', e1, e2, e3⟩ := hρ k B hk
        exact ⟨b, b', ircProj_eval_succ e1, ircProj_eval_succ e2, e3⟩)
    exact ⟨r, r', ircClo_apply h1, ircClo_apply h2, h3⟩
  | app _ _ ih1 ih2 =>
    intro ξ δ hδ γ γ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨f, f', hf1, hf2, hff⟩ := ih1 hf.1 ξ δ hδ γ γ' hρ
    obtain ⟨a, a', ha1, ha2, haa⟩ := ih2 hf.2 ξ δ hδ γ γ' hρ
    obtain ⟨r, r', e1, e2, e3⟩ := hff a a' haa
    exact ⟨r, r', ircApp_eval hf1 ha1 e1, ircApp_eval hf2 ha2 e2, e3⟩
  | pair _ _ ih1 ih2 =>
    intro ξ δ hδ γ γ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨a, a', ha1, ha2, haa⟩ := ih1 hf.1 ξ δ hδ γ γ' hρ
    obtain ⟨b, b', hb1, hb2, hbb⟩ := ih2 hf.2 ξ δ hδ γ γ' hρ
    exact ⟨_, _, ircPair_eval ha1 hb1, ircPair_eval ha2 hb2, a, b, a', b', rfl, rfl, haa, hbb⟩
  | fst _ ih =>
    intro ξ δ hδ γ γ' hρ
    obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, ha, _⟩ := ih hf ξ δ hδ γ γ' hρ
    exact ⟨a, a', ircFst_eval hp, ircFst_eval hp', ha⟩
  | snd _ ih =>
    intro ξ δ hδ γ γ' hρ
    obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, _, hb⟩ := ih hf ξ δ hδ γ γ' hρ
    exact ⟨b, b', ircSnd_eval hp, ircSnd_eval hp', hb⟩
  | tru => intro ξ δ _ γ γ' _; exact ⟨tt, tt, ircTru_eval δ γ, ircTru_eval δ γ', .inl ⟨rfl, rfl⟩⟩
  | fls => intro ξ δ _ γ γ' _; exact ⟨ff, ff, ircFls_eval δ γ, ircFls_eval δ γ', .inr ⟨rfl, rfl⟩⟩
  | ite _ _ _ ih1 ih2 ih3 =>
    intro ξ δ hδ γ γ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨b, b', hb, hb', hbb⟩ := ih1 hf.1.1 ξ δ hδ γ γ' hρ
    rcases hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨r, r', e1, e2, e3⟩ := ih2 hf.1.2 ξ δ hδ γ γ' hρ
      exact ⟨r, r', ircIteT_eval hb e1, ircIteT_eval hb' e2, e3⟩
    · obtain ⟨r, r', e1, e2, e3⟩ := ih3 hf.2 ξ δ hδ γ γ' hρ
      exact ⟨r, r', ircIteF_eval hb e1, ircIteF_eval hb' e2, e3⟩
  | box hM _ =>
    intro ξ δ hδ γ γ' _
    simp only [IrcTm.oren]
    exact ⟨_, _, ircBox_eval δ _ γ, ircBox_eval δ _ γ', rfl,
      fun γ1 γ2 => hM.sem hf δ hδ γ1 γ2 trivial⟩
  | letbox _ _ ih1 ih2 =>
    intro ξ δ hδ γ γ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨c, c', hc, hc', e, hrun⟩ := ih1 hf.1 ξ δ hδ γ γ' hρ
    subst e
    obtain ⟨r, r', e1, e2, e3⟩ := ih2 hf.2 ξ (ircCons c δ) (ircModOk_cons hδ ⟨rfl, hrun⟩) γ γ' hρ
    exact ⟨r, r', ircLetbox_eval hc e1, ircLetbox_eval hc' e2, e3⟩
  | fix _ _ => simp [IrcTm.fixFree] at hf
  | eqc =>
    intro ξ δ _ γ γ' _
    exact ⟨eqT, eqT, ircEqc_eval δ _ γ, ircEqc_eval δ _ γ', ircEqT_rel _⟩

/-- **The substitution lemma.** The program of `M` on `γ` and the program of
`M[σ]` on `γ'` return related values, when each variable's value in `γ` is
related to the value of its substitute on `γ'`. -/
theorem ircSub_sem {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A)
    (hf : M.fixFree = true) :
    ∀ (Γ' : List IrcTy) (σ : Nat → IrcTm),
      (∀ k B, Γ[k]? = some B → IrcHas Δ Γ' (σ k) B ∧ (σ k).fixFree = true) →
      ∀ (δ : Nat → Tree), ircModOk Δ δ → ∀ γ γ' : Tree, ircEnvRel Γ' γ' γ' →
      (∀ k B, Γ[k]? = some B →
        ∃ a a', Eval (ircProj k) γ a ∧ Eval (ircC δ (σ k)) γ' a' ∧ B.per.rel a a') →
      ∃ r r', Eval (ircC δ M) γ r ∧ Eval (ircC δ (M.osubst σ)) γ' r' ∧ A.per.rel r r' := by
  induction h with
  | mv hi => intro Γ' σ _ δ hδ γ γ' _ _; exact (hδ _ _ hi).2 γ γ'
  | v hk =>
    intro Γ' σ _ δ _ γ γ' _ hρ
    rw [ircC_v]
    exact hρ _ _ hk
  | @lam Δ Γ A B M _ ih =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    simp only [IrcTm.fixFree] at hf
    simp only [IrcTm.osubst]
    refine ⟨_, _, ircLam_eval δ _ _ γ, ircLam_eval δ _ _ γ', ?_⟩
    intro a a' ha
    have ha' : A.per.rel a' a' := A.per.trans (A.per.symm ha) ha
    obtain ⟨r, r', h1, h2, h3⟩ := ih hf (A :: Γ') (ircOUp σ) (by
      intro k C hk
      cases k with
      | zero =>
        simp at hk
        subst hk
        exact ⟨.v rfl, rfl⟩
      | succ k =>
        simp at hk
        obtain ⟨hty, hff⟩ := hσ k C hk
        refine ⟨hty.oren Nat.succ (fun j => by simp), ?_⟩
        simp only [ircOUp, IrcTm.fixFree_oren, hff])
      δ hδ (.fork γ a) (.fork γ' a') ⟨γ', a', γ', a', rfl, rfl, hγ', ha'⟩ (by
      intro k C hk
      cases k with
      | zero =>
        simp at hk
        subst hk
        refine ⟨a, a', ircProj_eval_zero _ _, ?_, ha⟩
        show Eval (ircC δ (.v 0)) _ _
        rw [ircC_v]
        exact ircProj_eval_zero _ _
      | succ k =>
        simp at hk
        obtain ⟨x, y, hx, hy, hxy⟩ := hρ k C hk
        obtain ⟨hty, hff⟩ := hσ k C hk
        obtain ⟨y1, y2, hy1, hy2, hy12⟩ := ircRen_sem hty hff Nat.succ δ hδ γ' (.fork γ' a') (by
          intro j D hj
          obtain ⟨b, b', e1, e2, e3⟩ := ircEnvRel_proj hj hγ'
          exact ⟨b, b', e1, ircProj_eval_succ e2, e3⟩)
        cases hy.det hy1
        exact ⟨x, y2, ircProj_eval_succ hx, hy2, C.per.trans hxy hy12⟩)
    exact ⟨r, r', ircClo_apply h1, ircClo_apply h2, h3⟩
  | app _ _ ih1 ih2 =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨f, f', hf1, hf2, hff⟩ := ih1 hf.1 Γ' σ hσ δ hδ γ γ' hγ' hρ
    obtain ⟨a, a', ha1, ha2, haa⟩ := ih2 hf.2 Γ' σ hσ δ hδ γ γ' hγ' hρ
    obtain ⟨r, r', e1, e2, e3⟩ := hff a a' haa
    exact ⟨r, r', ircApp_eval hf1 ha1 e1, ircApp_eval hf2 ha2 e2, e3⟩
  | pair _ _ ih1 ih2 =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨a, a', ha1, ha2, haa⟩ := ih1 hf.1 Γ' σ hσ δ hδ γ γ' hγ' hρ
    obtain ⟨b, b', hb1, hb2, hbb⟩ := ih2 hf.2 Γ' σ hσ δ hδ γ γ' hγ' hρ
    exact ⟨_, _, ircPair_eval ha1 hb1, ircPair_eval ha2 hb2, a, b, a', b', rfl, rfl, haa, hbb⟩
  | fst _ ih =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, ha, _⟩ := ih hf Γ' σ hσ δ hδ γ γ' hγ' hρ
    exact ⟨a, a', ircFst_eval hp, ircFst_eval hp', ha⟩
  | snd _ ih =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, _, hb⟩ := ih hf Γ' σ hσ δ hδ γ γ' hγ' hρ
    exact ⟨b, b', ircSnd_eval hp, ircSnd_eval hp', hb⟩
  | tru =>
    intro Γ' σ _ δ _ γ γ' _ _
    exact ⟨tt, tt, ircTru_eval δ γ, ircTru_eval δ γ', .inl ⟨rfl, rfl⟩⟩
  | fls =>
    intro Γ' σ _ δ _ γ γ' _ _
    exact ⟨ff, ff, ircFls_eval δ γ, ircFls_eval δ γ', .inr ⟨rfl, rfl⟩⟩
  | ite _ _ _ ih1 ih2 ih3 =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨b, b', hb, hb', hbb⟩ := ih1 hf.1.1 Γ' σ hσ δ hδ γ γ' hγ' hρ
    rcases hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨r, r', e1, e2, e3⟩ := ih2 hf.1.2 Γ' σ hσ δ hδ γ γ' hγ' hρ
      exact ⟨r, r', ircIteT_eval hb e1, ircIteT_eval hb' e2, e3⟩
    · obtain ⟨r, r', e1, e2, e3⟩ := ih3 hf.2 Γ' σ hσ δ hδ γ γ' hγ' hρ
      exact ⟨r, r', ircIteF_eval hb e1, ircIteF_eval hb' e2, e3⟩
  | box hM _ =>
    intro Γ' σ _ δ hδ γ γ' _ _
    simp only [IrcTm.osubst]
    exact ⟨_, _, ircBox_eval δ _ γ, ircBox_eval δ _ γ', rfl,
      fun γ1 γ2 => hM.sem hf δ hδ γ1 γ2 trivial⟩
  | @letbox Δ Γ A C M N _ _ ih1 ih2 =>
    intro Γ' σ hσ δ hδ γ γ' hγ' hρ
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    obtain ⟨c, c', hc, hc', e, hrun⟩ := ih1 hf.1 Γ' σ hσ δ hδ γ γ' hγ' hρ
    subst e
    obtain ⟨r, r', e1, e2, e3⟩ := ih2 hf.2 Γ' (fun k => (σ k).mren Nat.succ) (by
        intro k B hk
        obtain ⟨hty, hff⟩ := hσ k B hk
        exact ⟨hty.mren Nat.succ (fun i => by simp), by rw [IrcTm.fixFree_mren]; exact hff⟩)
      (ircCons c δ) (ircModOk_cons hδ ⟨rfl, hrun⟩) γ γ' hγ' (by
        intro k B hk
        rw [ircC_mren_succ]
        exact hρ k B hk)
    exact ⟨r, r', ircLetbox_eval hc e1, ircLetbox_eval hc' e2, e3⟩
  | fix _ _ => simp [IrcTm.fixFree] at hf
  | eqc =>
    intro Γ' σ _ δ _ γ γ' _ _
    exact ⟨eqT, eqT, ircEqc_eval δ _ γ, ircEqc_eval δ _ γ', ircEqT_rel _⟩

/-- **`→`-β is sound**: `(λx. M) N` and `M[N/x]` are semantically equal. -/
theorem ircBetaLam_sound {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm}
    (hM : IrcHas Δ (A :: Γ) M B) (hMf : M.fixFree = true) (hN : IrcHas Δ Γ N A)
    (hNf : N.fixFree = true) :
    ircSemEq Δ Γ (.app (.lam A M) N) (M.osubst (ircOInst N)) B := by
  intro δ hδ γ γ' hγ
  obtain ⟨a, a', ha, ha', haa⟩ := hN.sem hNf δ hδ γ γ' hγ
  obtain ⟨r, r', h1, h2, h3⟩ := ircSub_sem hM hMf Γ (ircOInst N) (by
      intro k C hk
      cases k with
      | zero =>
        simp at hk
        subst hk
        exact ⟨hN, hNf⟩
      | succ k =>
        simp at hk
        exact ⟨.v hk, rfl⟩)
    δ hδ (.fork γ a) γ' (ircEnvRel_trans (ircEnvRel_symm hγ) hγ) (by
      intro k C hk
      cases k with
      | zero =>
        simp at hk
        subst hk
        exact ⟨a, a', ircProj_eval_zero _ _, ha', haa⟩
      | succ k =>
        simp at hk
        obtain ⟨b, b', e1, e2, e3⟩ := ircEnvRel_proj hk hγ
        refine ⟨b, b', ircProj_eval_succ e1, ?_, e3⟩
        show Eval (ircC δ (.v k)) _ _
        rw [ircC_v]
        exact e2)
  exact ⟨r, r', ircBetaLam_sem.mpr ⟨a, ha, h1⟩, h2, h3⟩

/-! ## The equational theory -/

/-- **The equational theory** of the calculus without `fix` (except in the dead
branch of a conditional, see the module doc). -/
inductive IrcEq : List IrcTy → List IrcTy → IrcTm → IrcTm → IrcTy → Prop where
  | refl {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} :
      IrcHas Δ Γ M A → M.fixFree = true → IrcEq Δ Γ M M A
  | symm {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy} : IrcEq Δ Γ M N A → IrcEq Δ Γ N M A
  | trans {Δ Γ : List IrcTy} {M N P : IrcTm} {A : IrcTy} :
      IrcEq Δ Γ M N A → IrcEq Δ Γ N P A → IrcEq Δ Γ M P A
  | lam {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcEq Δ (A :: Γ) M N B → IrcEq Δ Γ (.lam A M) (.lam A N) (.arr A B)
  | app {Δ Γ : List IrcTy} {A B : IrcTy} {M M' N N' : IrcTm} :
      IrcEq Δ Γ M M' (.arr A B) → IrcEq Δ Γ N N' A → IrcEq Δ Γ (.app M N) (.app M' N') B
  | pair {Δ Γ : List IrcTy} {A B : IrcTy} {M M' N N' : IrcTm} :
      IrcEq Δ Γ M M' A → IrcEq Δ Γ N N' B → IrcEq Δ Γ (.pair M N) (.pair M' N') (.prod A B)
  | fst {Δ Γ : List IrcTy} {A B : IrcTy} {M M' : IrcTm} :
      IrcEq Δ Γ M M' (.prod A B) → IrcEq Δ Γ (.fst M) (.fst M') A
  | snd {Δ Γ : List IrcTy} {A B : IrcTy} {M M' : IrcTm} :
      IrcEq Δ Γ M M' (.prod A B) → IrcEq Δ Γ (.snd M) (.snd M') B
  | ite {Δ Γ : List IrcTy} {C : IrcTy} {M M' N N' P P' : IrcTm} :
      IrcEq Δ Γ M M' .bool → IrcEq Δ Γ N N' C → IrcEq Δ Γ P P' C →
      IrcEq Δ Γ (.ite M N P) (.ite M' N' P') C
  | letbox {Δ Γ : List IrcTy} {A C : IrcTy} {M M' N N' : IrcTm} :
      IrcEq Δ Γ M M' (.box A) → IrcEq (A :: Δ) Γ N N' C →
      IrcEq Δ Γ (.letbox M N) (.letbox M' N') C
  | betaLam {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcHas Δ (A :: Γ) M B → M.fixFree = true → IrcHas Δ Γ N A → N.fixFree = true →
      IrcEq Δ Γ (.app (.lam A M) N) (M.osubst (ircOInst N)) B
  | betaBox {Δ Γ : List IrcTy} {A C : IrcTy} {M N : IrcTm} :
      IrcHas Δ [] M A → M.fixFree = true → IrcHas (A :: Δ) Γ N C → N.fixFree = true →
      IrcEq Δ Γ (.letbox (.box M) N) (N.msubst (ircMInst M)) C
  | betaFst {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcHas Δ Γ M A → M.fixFree = true → IrcHas Δ Γ N B → N.fixFree = true →
      IrcEq Δ Γ (.fst (.pair M N)) M A
  | betaSnd {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcHas Δ Γ M A → M.fixFree = true → IrcHas Δ Γ N B → N.fixFree = true →
      IrcEq Δ Γ (.snd (.pair M N)) N B
  | iteTru {Δ Γ : List IrcTy} {C : IrcTy} {N P : IrcTm} :
      IrcHas Δ Γ N C → N.fixFree = true → IrcHas Δ Γ P C → IrcEq Δ Γ (.ite .tru N P) N C
  | iteFls {Δ Γ : List IrcTy} {C : IrcTy} {N P : IrcTm} :
      IrcHas Δ Γ N C → IrcHas Δ Γ P C → P.fixFree = true → IrcEq Δ Γ (.ite .fls N P) P C

/-- **Soundness of the equational theory.** -/
theorem IrcEq.sound {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy} (h : IrcEq Δ Γ M N A) :
    ircSemEq Δ Γ M N A := by
  induction h with
  | refl h hf => exact h.sem hf
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ ih => exact ircSem_lam ih
  | app _ _ ih1 ih2 => exact ircSem_app ih1 ih2
  | pair _ _ ih1 ih2 => exact ircSem_pair ih1 ih2
  | fst _ ih => exact ircSem_fst ih
  | snd _ ih => exact ircSem_snd ih
  | ite _ _ _ ih1 ih2 ih3 => exact ircSem_ite ih1 ih2 ih3
  | letbox _ _ ih1 ih2 => exact ircSem_letbox ih1 ih2
  | betaLam hM hMf hN hNf => exact ircBetaLam_sound hM hMf hN hNf
  | @betaBox Δ Γ A C M N hM hMf hN hNf =>
    have hL := (IrcHas.letbox (IrcHas.box (Γ := Γ) hM) hN).sem
      (by simp [IrcTm.fixFree, hMf, hNf])
    intro δ hδ γ γ' hγ
    obtain ⟨r, r', e1, e2, e3⟩ := hL δ hδ γ γ' hγ
    exact ⟨r, r', e1, (ircBetaBox_exact δ M N γ' r').mp e2, e3⟩
  | betaFst hM hMf hN hNf =>
    intro δ hδ γ γ' hγ
    obtain ⟨a, a', ha, ha', haa⟩ := hM.sem hMf δ hδ γ γ' hγ
    obtain ⟨b, _, hb, _, _⟩ := hN.sem hNf δ hδ γ γ (ircEnvRel_left hγ)
    exact ⟨a, a', ircFst_eval (ircPair_eval ha hb), ha', haa⟩
  | betaSnd hM hMf hN hNf =>
    intro δ hδ γ γ' hγ
    obtain ⟨b, b', hb, hb', hbb⟩ := hN.sem hNf δ hδ γ γ' hγ
    obtain ⟨a, _, ha, _, _⟩ := hM.sem hMf δ hδ γ γ (ircEnvRel_left hγ)
    exact ⟨b, b', ircSnd_eval (ircPair_eval ha hb), hb', hbb⟩
  | iteTru hN hNf _ =>
    intro δ hδ γ γ' hγ
    obtain ⟨r, r', e1, e2, e3⟩ := hN.sem hNf δ hδ γ γ' hγ
    exact ⟨r, r', ircIteT_eval (ircTru_eval δ γ) e1, e2, e3⟩
  | iteFls _ hP hPf =>
    intro δ hδ γ γ' hγ
    obtain ⟨r, r', e1, e2, e3⟩ := hP.sem hPf δ hδ γ γ' hγ
    exact ⟨r, r', ircIteF_eval (ircFls_eval δ γ) e1, e2, e3⟩

end TreeCalculus
