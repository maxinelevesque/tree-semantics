/-
# Generalized ordinary renaming under full paired code

**`irs14FullOrdRen`** extends the direct binary ordinary-substitution argument
to the full Bool/Nat/product/arrow/box source, retaining paired literal code
and unrestricted recursion. Ordinary arguments remain delayed, including
ones that diverge. Mixed binders use literal paired modal coherence.

Not proved here. No finite-index transitivity is assumed. Full permitted-context
equation soundness and categorical naturality remain separate obligations.
-/
import TreeCalculus.IntRecSourceFullCompatibility

namespace TreeCalculus

open Tree

/-- Directly related views of the source ordinary variables. -/
def irs14FullView (Γ : List irs14Ty) (ξ ξ' : Nat → Nat) (n : Nat) (γ γ' : Tree) : Prop :=
  ∀ i A, Γ[i]? = some A → ∃ a a', Eval (ircProj (ξ i)) γ a ∧
    Eval (ircProj (ξ' i)) γ' a' ∧ irs14Lazy (irs14FullRel A) n a a'

theorem irs14FullView_mono {Γ : List irs14Ty} {ξ ξ' : Nat → Nat} {m n : Nat} {γ γ' : Tree}
    (hmn : m ≤ n) (h : irs14FullView Γ ξ ξ' n γ γ') : irs14FullView Γ ξ ξ' m γ γ' := by
  intro i A hi
  obtain ⟨a, a', ha, ha', haa⟩ := h i A hi
  exact ⟨a, a', ha, ha', irs14Lazy_mono hmn haa⟩

/-- **Binary renaming for arbitrary typed source terms**, with literal code
preserved in box/fix bodies and both contexts tracked through let-box. -/
theorem irs14FullOrdRen {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty} (ht : irs14Has Δ Γ M A) :
    ∀ ξ ξ' n δ γ γ', irs14FullMod Δ n δ → irs14FullView Γ ξ ξ' n γ γ' →
      irbRun (irs14FullRel A) n (irs14FullC δ (M.oren ξ)) γ (irs14FullC δ (M.oren ξ')) γ' := by
  induction ht with
  | mv hi =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact hδ _ _ hi n (Nat.le_refl n) γ γ'
  | v hi =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren, irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev ⊢
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      obtain ⟨a, a', ha, ha', haa⟩ := hγ _ _ hi
      cases e2.eval.det ha
      obtain ⟨s, hs, hrs⟩ := haa n (Nat.le_refl n) r _ e3 (by omega)
      exact ⟨s, Eval.s (Eval.k _ _) ha' hs, irs14FullRel_mono _ (by omega) hrs⟩
  | lam hb ih =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren] at hev ⊢
    cases hev.eval.det (irs14Full_lam _ _ _ γ)
    refine ⟨_, irs14Full_lam _ _ _ γ', ?_⟩
    intro j hj a a' haa s k hk hkj
    obtain ⟨k', hk', he⟩ := ircClo_apply_inv hk
    obtain ⟨t, ht, hst⟩ := ih (ircLift ξ) (ircLift ξ') j δ (.fork γ a) (.fork γ' a')
      (irs14FullMod_mono (by omega) hδ) (by
        intro i B hi
        cases i with
        | zero =>
          simp at hi; subst hi
          exact ⟨a, a', ircProj_eval_zero _ _, ircProj_eval_zero _ _, haa⟩
        | succ i =>
          obtain ⟨b, b', hb, hb', hbb⟩ := hγ i B (by simpa using hi)
          exact ⟨b, b', ircProj_eval_succ hb, ircProj_eval_succ hb', irs14Lazy_mono (by omega) hbb⟩)
      s k' hk' (by omega)
    exact ⟨t, ircClo_apply ht, irs14FullRel_mono _ (by omega) hst⟩
  | @app Δ Γ A B M N hM hN ihM ihN =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren] at hev ⊢
    change EvalC (.fork (.stem (irs14FullC δ _)) ((irs14ThunkT (irs14FullTmpl _)).plug δ)) γ r m at hev
    cases hev with
    | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
      cases e2.eval.det (irs14Thunk_eval δ _ γ)
      obtain ⟨f', hf', hff⟩ := ihM ξ ξ' n δ γ γ' hδ hγ _ _ e1 (by omega)
      have ht : irs14Lazy (irs14FullRel A) (n - n1) (.fork (irs14FullC δ (N.oren ξ)) γ)
          (.fork (irs14FullC δ (N.oren ξ')) γ') := by
        apply irs14FullThunk_build
        intro j hj
        exact ihN ξ ξ' j δ γ γ' (irs14FullMod_mono (by omega) hδ)
          (irs14FullView_mono (by omega) hγ)
      obtain ⟨s, hs, hrs⟩ := hff (n - n1) (Nat.le_refl _) _ _ ht r n3 e3 (by omega)
      exact ⟨s, irs14Full_app hf' hs, irs14FullRel_mono _ (by omega) hrs⟩
  | pair hM hN ihM ihN =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren] at hev ⊢
    cases hev.eval.det (irs14Full_pair δ _ _ γ)
    refine ⟨_, irs14Full_pair δ _ _ γ', _, _, _, _, rfl, rfl, ?_, ?_⟩
    · apply irs14FullThunk_build
      intro j hj
      exact ihM ξ ξ' j δ γ γ' (irs14FullMod_mono (by omega) hδ)
        (irs14FullView_mono (by omega) hγ)
    · apply irs14FullThunk_build
      intro j hj
      exact ihN ξ ξ' j δ γ γ' (irs14FullMod_mono (by omega) hδ)
        (irs14FullView_mono (by omega) hγ)
  | fst hP ih =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren, irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      cases e2 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := ih ξ ξ' n δ γ γ' hδ hγ _ _ g2 (by omega)
        cases g3.eval.det (fstT_eval a b)
        obtain ⟨s, hs, hrs⟩ := ha (n - k2) (Nat.le_refl _) r _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (fstT_eval _ _)) hs,
          irs14FullRel_mono _ (by omega) hrs⟩
  | snd hP ih =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren, irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      cases e2 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := ih ξ ξ' n δ γ γ' hδ hγ _ _ g2 (by omega)
        cases g3.eval.det (sndT_eval a b)
        obtain ⟨s, hs, hrs⟩ := hb (n - k2) (Nat.le_refl _) r _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (sndT_eval _ _)) hs,
          irs14FullRel_mono _ (by omega) hrs⟩
  | tru =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    cases hev.eval.det (irs14Full_tru δ γ)
    exact ⟨tt, irs14Full_tru δ γ', .inl ⟨rfl, rfl⟩⟩
  | fls =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    cases hev.eval.det (irs14Full_fls δ γ)
    exact ⟨ff, irs14Full_fls δ γ', .inr ⟨rfl, rfl⟩⟩
  | ite hC hT hF ihC ihT ihF =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren, irs14FullC, irs14FullTmpl, ircS, ircK, ircTriT,
      IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨b', hb', hbb⟩ := ihC ξ ξ' n δ γ γ' hδ hγ _ _ g2 (by omega)
        rcases hbb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · subst hb
          cases g3 with
          | tstem g4 =>
            cases g4
            obtain ⟨s, hs, hrs⟩ := ihT ξ ξ' n δ γ γ' hδ hγ _ _ e3 (by omega)
            exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tstem (Eval.k _ _))) (idT_eval γ') hs,
              irs14FullRel_mono _ (by omega) hrs⟩
        · subst hb
          cases g3
          obtain ⟨s, hs, hrs⟩ := ihF ξ ξ' n δ γ γ' hδ hγ _ _ e3 (by omega)
          exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tleaf _ _ _)) (idT_eval γ') hs,
            irs14FullRel_mono _ (by omega) hrs⟩
  | box hM ih =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_box (Γ := []) (irs14FullFundamental hM) n δ γ γ' hδ trivial
  | letbox hM hN ihM ihN =>
    intro ξ ξ' n δ γ γ' hδ hγ r m hev hm
    simp only [irs14Tm.oren, irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨c', hc', heq, ast, exe, hshape, hcode⟩ := ihM ξ ξ' n δ γ γ' hδ hγ _ _ g2 (by omega)
        subst heq
        cases hshape
        cases g3.eval.det (irs14Build2_eval δ ast exe _)
        obtain ⟨s, hs, hrs⟩ := ihN ξ ξ' (n - k2) (ircCons ast (ircCons exe δ)) γ γ'
          (irs14FullMod_cons (irs14FullMod_mono (Nat.sub_le _ _) hδ) ⟨rfl, ast, exe, rfl, hcode⟩)
          (irs14FullView_mono (Nat.sub_le _ _) hγ) r _ e3 (by omega)
        exact ⟨s, irs14FullLetbox hc' hs, irs14FullRel_mono _ (by omega) hrs⟩
  | fix hM ih =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_fix (Γ := []) (irs14FullFundamental hM) n δ γ γ' hδ trivial
  | eqc =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_eqc (Γ := []) n δ γ γ' hδ trivial
  | numeral q =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_numeral q (Γ := []) n δ γ γ' hδ trivial
  | succ  =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_succ (Γ := []) n δ γ γ' hδ trivial
  | pred  =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_pred (Γ := []) n δ γ γ' hδ trivial
  | iszero  =>
    intro ξ ξ' n δ γ γ' hδ hγ
    exact irs14FullSem_iszero (Γ := []) n δ γ γ' hδ trivial

end TreeCalculus
