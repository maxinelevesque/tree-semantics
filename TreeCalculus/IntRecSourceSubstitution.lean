/-
# Ordinary source substitution under explicit Kripke thunk views

**`irs14CbnSubst`** relates both syntactically substituted source terms
under an explicitly prefix-stable substitution interpretation. Its proof
covers every typing constructor, including mixed binders and unrestricted
intensional fix. Literal modal coherence handles let-box; relation
transitivity is not used.

Not proved here. The beta substitution views still need to be constructed
from the typed argument before unrestricted beta or equation soundness can
be claimed. The hypothesis is stated explicitly rather than hidden in a
semantic abbreviation for those target equations.
-/
import TreeCalculus.IntRecSourceSubstitutionContext

namespace TreeCalculus

open Tree

theorem irs14CbnSubst {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (ht : IrcHas Δ Γ M A) :
    ∀ σ τ n δ γ γ', irs14CbnMod Δ n δ → irs14CbnSubView Γ σ τ n δ γ γ' →
      irbRun (irs14CbnRel A) n (irs14CbnC δ (M.osubst σ)) γ (irs14CbnC δ (M.osubst τ)) γ' := by
  induction ht with
  | mv hi =>
    intro σ τ n δ γ γ' hδ hγ
    exact (hδ _ _ hi).2 n (Nat.le_refl n) γ γ'
  | @v Δ Γ k A hi =>
    intro σ τ n δ γ γ' hδ hγ
    have hv := hγ n (Nat.le_refl n) [] γ γ' .nil k A hi
    change irbRun (irs14CbnRel A) n (irs14CbnC δ ((σ k).oren id)) γ
      (irs14CbnC δ ((τ k).oren id)) γ' at hv
    simpa only [IrcTm.osubst, irs14Oren_id] using hv
  | lam hb ih =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    cases hev.eval.det (irs14Cbn_lam _ _ _ γ)
    refine ⟨_, irs14Cbn_lam _ _ _ γ', ?_⟩
    intro j hj a a' haa s k hk hkj
    obtain ⟨k', hk', he⟩ := ircClo_apply_inv hk
    obtain ⟨t, ht, hst⟩ := ih (ircOUp σ) (ircOUp τ) j δ (.fork γ a) (.fork γ' a')
      (irs14CbnMod_mono (by omega) hδ) (irs14CbnSubView_up (by omega) hγ haa)
      s k' hk' (by omega)
    exact ⟨t, ircClo_apply ht, irs14CbnRel_mono _ (by omega) hst⟩
  | @app Δ Γ A B M N hM hN ihM ihN =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    change EvalC (.fork (.stem (irs14CbnC δ _)) ((irs14ThunkT (irs14CbnTmpl _)).plug δ)) γ r m at hev
    cases hev with
    | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
      cases e2.eval.det (irs14Thunk_eval δ _ γ)
      obtain ⟨f', hf', hff⟩ := ihM σ τ n δ γ γ' hδ hγ _ _ e1 (by omega)
      have ht : irs14Lazy (irs14CbnRel A) (n - n1) (.fork (irs14CbnC δ (N.osubst σ)) γ)
          (.fork (irs14CbnC δ (N.osubst τ)) γ') := by
        apply irs14CbnThunk_build
        intro j hj
        exact ihN σ τ j δ γ γ' (irs14CbnMod_mono (by omega) hδ)
          (irs14CbnSubView_mono (by omega) hγ)
      obtain ⟨s, hs, hrs⟩ := hff (n - n1) (Nat.le_refl _) _ _ ht r n3 e3 (by omega)
      exact ⟨s, irs14Cbn_app hf' hs, irs14CbnRel_mono _ (by omega) hrs⟩
  | pair hM hN ihM ihN =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    cases hev.eval.det (irs14Cbn_pair δ _ _ γ)
    refine ⟨_, irs14Cbn_pair δ _ _ γ', _, _, _, _, rfl, rfl, ?_, ?_⟩
    · apply irs14CbnThunk_build
      intro j hj
      exact ihM σ τ j δ γ γ' (irs14CbnMod_mono (by omega) hδ)
        (irs14CbnSubView_mono (by omega) hγ)
    · apply irs14CbnThunk_build
      intro j hj
      exact ihN σ τ j δ γ γ' (irs14CbnMod_mono (by omega) hδ)
        (irs14CbnSubView_mono (by omega) hγ)
  | fst hP ih =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst, irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      cases e2 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := ih σ τ n δ γ γ' hδ hγ _ _ g2 (by omega)
        cases g3.eval.det (fstT_eval a b)
        obtain ⟨s, hs, hrs⟩ := ha (n - k2) (Nat.le_refl _) r _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (fstT_eval _ _)) hs,
          irs14CbnRel_mono _ (by omega) hrs⟩
  | snd hP ih =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst, irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      cases e2 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := ih σ τ n δ γ γ' hδ hγ _ _ g2 (by omega)
        cases g3.eval.det (sndT_eval a b)
        obtain ⟨s, hs, hrs⟩ := hb (n - k2) (Nat.le_refl _) r _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (sndT_eval _ _)) hs,
          irs14CbnRel_mono _ (by omega) hrs⟩
  | tru =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    cases hev.eval.det (irs14Cbn_tru δ γ)
    exact ⟨tt, irs14Cbn_tru δ γ', .inl ⟨rfl, rfl⟩⟩
  | fls =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    cases hev.eval.det (irs14Cbn_fls δ γ)
    exact ⟨ff, irs14Cbn_fls δ γ', .inr ⟨rfl, rfl⟩⟩
  | ite hC hT hF ihC ihT ihF =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst, irs14CbnC, irs14CbnTmpl, ircS, ircK, ircTriT,
      IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨b', hb', hbb⟩ := ihC σ τ n δ γ γ' hδ hγ _ _ g2 (by omega)
        rcases hbb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · subst hb
          cases g3 with
          | tstem g4 =>
            cases g4
            obtain ⟨s, hs, hrs⟩ := ihT σ τ n δ γ γ' hδ hγ _ _ e3 (by omega)
            exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tstem (Eval.k _ _))) (idT_eval γ') hs,
              irs14CbnRel_mono _ (by omega) hrs⟩
        · subst hb
          cases g3
          obtain ⟨s, hs, hrs⟩ := ihF σ τ n δ γ γ' hδ hγ _ _ e3 (by omega)
          exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tleaf _ _ _)) (idT_eval γ') hs,
            irs14CbnRel_mono _ (by omega) hrs⟩
  | box hM ih =>
    intro σ τ n δ γ γ' hδ hγ
    exact irs14CbnSem_box (Γ := []) (irs14CbnFundamental hM) n δ γ γ' hδ trivial
  | letbox hM hN ihM ihN =>
    intro σ τ n δ γ γ' hδ hγ r m hev hm
    simp only [IrcTm.osubst, irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨c', hc', heq, hcode⟩ := ihM σ τ n δ γ γ' hδ hγ _ _ g2 (by omega)
        subst heq
        cases g3.eval.det (ircBuild_eval δ _ _)
        obtain ⟨s, hs, hrs⟩ := ihN (fun i => (σ i).mren Nat.succ) (fun i => (τ i).mren Nat.succ) (n - k2) (ircCons _ δ) γ γ'
          (irs14CbnMod_cons (irs14CbnMod_mono (Nat.sub_le _ _) hδ) ⟨rfl, hcode⟩)
          (irs14CbnSubView_modal (irs14CbnSubView_mono (Nat.sub_le _ _) hγ)) r _ e3 (by omega)
        exact ⟨s, irs14CbnLetbox.mpr ⟨_, hc', hs⟩, irs14CbnRel_mono _ (by omega) hrs⟩
  | fix hM ih =>
    intro σ τ n δ γ γ' hδ hγ
    exact irs14CbnSem_fix (Γ := []) (irs14CbnFundamental hM) n δ γ γ' hδ trivial
  | eqc =>
    intro σ τ n δ γ γ' hδ hγ
    exact irs14CbnSem_eqc (Γ := []) n δ γ γ' hδ trivial


end TreeCalculus
