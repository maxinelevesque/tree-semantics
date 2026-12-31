/-
# Binary value substitution with recursive source terms

**`irs14ValueSubst`** relates the compiled terms `M[σ]` and `M[τ]`
whenever `M` is typed, each substitution consists of variables or boxed
terms, and the substituted values are directly related. The theorem allows
recursion at every type, arbitrary modal parameters and closures in boxes.
It does not compose the nontransitive finite-index value relation.

Not proved here. Substitution of arbitrary computations, unrestricted
call-by-name beta, and a categorical model of full iPCF are not established.
-/
import TreeCalculus.IntRecBinEq

namespace TreeCalculus

open Tree

/-- Values needed for environment insertion: variables and delayed code. -/
inductive irs14Value : IrcTm → Prop where
  | var (k : Nat) : irs14Value (.v k)
  | box (M : IrcTm) : irs14Value (.box M)

/-- Ordinary weakening of these values preserves their evaluated result. -/
theorem irs14Value_shift {V : IrcTm} (hV : irs14Value V)
    {δ : Nat → Tree} {γ a r : Tree} (h : Eval (ircC δ V) γ r) :
    Eval (ircC δ (V.oren Nat.succ)) (.fork γ a) r := by
  cases hV with
  | var k =>
    simp only [IrcTm.oren, ircC_v] at h ⊢
    exact ircProj_eval_succ h
  | box M =>
    cases h.det (ircBox_eval δ M γ)
    exact ircBox_eval δ M (.fork γ a)

/-- Ordinary renaming preserves the value grammar. -/
theorem irs14Value_rename {V : IrcTm} (hV : irs14Value V) (ξ : Nat → Nat) :
    irs14Value (V.oren ξ) := by
  cases hV with
  | var k => exact .var (ξ k)
  | box M => exact .box M

/-- Modal renaming preserves the value grammar. -/
theorem irs14Value_mren {V : IrcTm} (hV : irs14Value V) (ξ : Nat → Nat) :
    irs14Value (V.mren ξ) := by
  cases hV with
  | var k => exact .var k
  | box M => exact .box (M.mren ξ)

/-- Lifting a value substitution under an ordinary binder. -/
theorem irs14Value_up {σ : Nat → IrcTm} (hσ : ∀ k, irs14Value (σ k)) :
    ∀ k, irs14Value (ircOUp σ k) := by
  intro k
  cases k with
  | zero => exact .var 0
  | succ k => exact irs14Value_rename (hσ k) Nat.succ

/-- Modal weakening preserves the same class of values. -/
theorem irs14Value_modal {σ : Nat → IrcTm} (hσ : ∀ k, irs14Value (σ k)) :
    ∀ k, irs14Value ((σ k).mren Nat.succ) :=
  fun k => irs14Value_mren (hσ k) Nat.succ

/-- Modal weakening followed by filling the new hole preserves a program. -/
theorem irs14C_modal (δ : Nat → Tree) (c : Tree) (M : IrcTm) :
    ircC (ircCons c δ) (M.mren Nat.succ) = ircC δ M := by
  simp only [ircC, ircTmpl_mren, IrcT.plug_subst]
  rfl

/-- Ordinary identity substitution is literally the identity. -/
theorem irs14Osubst_id (M : IrcTm) : M.osubst IrcTm.v = M := by
  induction M with
  | mv i => rfl
  | v k => rfl
  | lam A M ih =>
    have he : ircOUp IrcTm.v = IrcTm.v := by
      funext k
      cases k <;> rfl
    simpa only [IrcTm.osubst, he] using congrArg (IrcTm.lam A) ih
  | app M N ih1 ih2 => simp only [IrcTm.osubst, ih1, ih2]
  | pair M N ih1 ih2 => simp only [IrcTm.osubst, ih1, ih2]
  | fst M ih => simp only [IrcTm.osubst, ih]
  | snd M ih => simp only [IrcTm.osubst, ih]
  | tru => rfl
  | fls => rfl
  | ite M N P ih1 ih2 ih3 => simp only [IrcTm.osubst, ih1, ih2, ih3]
  | box M ih => rfl
  | letbox M N ih1 ih2 => simpa only [IrcTm.osubst, IrcTm.mren, ih1, ih2]
  | fix A M ih => rfl
  | eqc A => rfl

/-- **Binary ordinary value substitution**, including mixed binders and fix.
The hypothesis relates substituted values directly at the current index;
there is no use of finite-index transitivity. -/
theorem irs14ValueSubst {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (ht : IrcHas Δ Γ M A) :
    ∀ (σ τ : Nat → IrcTm), (∀ k, irs14Value (σ k)) → (∀ k, irs14Value (τ k)) →
    ∀ n δ γ γ', irbMod Δ n δ →
      (∀ k B, Γ[k]? = some B → ∃ a a',
        Eval (ircC δ (σ k)) γ a ∧ Eval (ircC δ (τ k)) γ' a' ∧ irbRel B n a a') →
      irbRun (irbRel A) n (ircC δ (M.osubst σ)) γ (ircC δ (M.osubst τ)) γ' := by
  induction ht with
  | mv hi =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ
    exact (hδ _ _ hi).2 n (Nat.le_refl n) γ γ'
  | v hk =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    obtain ⟨a, a', ha, ha', haa⟩ := hρ _ _ hk
    cases hev.eval.det ha
    exact ⟨a', ha', irbRel_mono _ (Nat.sub_le n m) haa⟩
  | lam _ ih =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    cases hev.eval.det (ircLam_eval δ _ _ γ)
    refine ⟨_, ircLam_eval δ _ _ γ', ?_⟩
    intro j hj a a' haa s k hk hkj
    obtain ⟨k', hk', he⟩ := ircClo_apply_inv hk
    obtain ⟨t, ht, hst⟩ := ih (ircOUp σ) (ircOUp τ)
      (irs14Value_up hσ) (irs14Value_up hτ) j δ (.fork γ a) (.fork γ' a')
      (irbMod_mono (by omega) hδ) (by
        intro i B hi
        cases i with
        | zero =>
          simp at hi
          subst hi
          exact ⟨a, a', by rw [ircOUp, ircC_v]; exact ircProj_eval_zero _ _,
            by rw [ircOUp, ircC_v]; exact ircProj_eval_zero _ _, haa⟩
        | succ i =>
          obtain ⟨b, b', hb, hb', hbb⟩ := hρ i B (by simpa using hi)
          exact ⟨b, b', irs14Value_shift (hσ i) hb, irs14Value_shift (hτ i) hb',
            irbRel_mono B (by omega) hbb⟩) s k' hk' (by omega)
    exact ⟨t, ircClo_apply ht, irbRel_mono _ (by omega) hst⟩
  | app _ _ ih1 ih2 =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_app] at hev
    cases hev with
    | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
      obtain ⟨f', hf', hff⟩ := ih1 σ τ hσ hτ n δ γ γ' hδ hρ _ _ e1 (by omega)
      obtain ⟨a', ha', haa⟩ := ih2 σ τ hσ hτ n δ γ γ' hδ hρ _ _ e2 (by omega)
      obtain ⟨s, hs, hrs⟩ := hff (n - n1 - n2) (by omega) _ a'
        (irbRel_mono _ (by omega) haa) r n3 e3 (by omega)
      exact ⟨s, ircApp_eval hf' ha' hs, irbRel_mono _ (by omega) hrs⟩
  | pair _ _ ih1 ih2 =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_pair] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1; cases g3; cases e3
        obtain ⟨a', ha', haa⟩ := ih1 σ τ hσ hτ n δ γ γ' hδ hρ _ _ g2 (by omega)
        obtain ⟨b', hb', hbb⟩ := ih2 σ τ hσ hτ n δ γ γ' hδ hρ _ _ e2 (by omega)
        exact ⟨_, ircPair_eval ha' hb', _, _, a', b', rfl, rfl,
          irbRel_mono _ (by omega) haa, irbRel_mono _ (by omega) hbb⟩
  | fst _ ih =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_fst] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, _⟩ :=
        ih σ τ hσ hτ n δ γ γ' hδ hρ _ _ e2 (by omega)
      cases e3.eval.det (fstT_eval a b)
      exact ⟨a', ircFst_eval hp', irbRel_mono _ (by omega) ha⟩
  | snd _ ih =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_snd] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1
      obtain ⟨_, hp', a, b, a', b', rfl, rfl, _, hb⟩ :=
        ih σ τ hσ hτ n δ γ γ' hδ hρ _ _ e2 (by omega)
      cases e3.eval.det (sndT_eval a b)
      exact ⟨b', ircSnd_eval hp', irbRel_mono _ (by omega) hb⟩
  | tru =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    cases hev.eval.det (ircTru_eval δ γ)
    exact ⟨tt, ircTru_eval δ γ', .inl ⟨rfl, rfl⟩⟩
  | fls =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    cases hev.eval.det (ircFls_eval δ γ)
    exact ⟨ff, ircFls_eval δ γ', .inr ⟨rfl, rfl⟩⟩
  | ite _ _ _ ih1 ih2 ih3 =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_ite] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨b', hb', hbb⟩ := ih1 σ τ hσ hτ n δ γ γ' hδ hρ _ _ g2 (by omega)
        rcases hbb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · subst hb
          cases g3 with
          | tstem g4 =>
            cases g4
            obtain ⟨s, hs, hrs⟩ := ih2 σ τ hσ hτ n δ γ γ' hδ hρ _ _ e3 (by omega)
            exact ⟨s, ircIteT_eval hb' hs, irbRel_mono _ (by omega) hrs⟩
        · subst hb
          cases g3
          obtain ⟨s, hs, hrs⟩ := ih3 σ τ hσ hτ n δ γ γ' hδ hρ _ _ e3 (by omega)
          exact ⟨s, ircIteF_eval hb' hs, irbRel_mono _ (by omega) hrs⟩
  | box hM _ =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ
    exact irbSem_box (Γ := []) (irbFundamental hM) n δ γ γ' hδ trivial
  | letbox _ _ ih1 ih2 =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ r m hev hm
    simp only [IrcTm.osubst] at hev ⊢
    rw [ircC_letbox] at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1 with
      | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
        cases g1
        cases e2.eval.det (idT_eval γ)
        obtain ⟨c', hc', heq, hcode⟩ := ih1 σ τ hσ hτ n δ γ γ' hδ hρ _ _ g2 (by omega)
        subst heq
        cases g3.eval.det (ircBuild_eval δ _ _)
        obtain ⟨s, hs, hrs⟩ := ih2 (fun k => (σ k).mren Nat.succ)
          (fun k => (τ k).mren Nat.succ) (irs14Value_modal hσ) (irs14Value_modal hτ)
          (n - k2) (ircCons _ δ) γ γ'
          (irbMod_cons (irbMod_mono (Nat.sub_le _ _) hδ) ⟨rfl, hcode⟩) (by
            intro i B hi
            obtain ⟨a, a', ha, ha', haa⟩ := hρ i B hi
            exact ⟨a, a', by rw [irs14C_modal]; exact ha,
              by rw [irs14C_modal]; exact ha', irbRel_mono B (Nat.sub_le _ _) haa⟩)
          r _ e3 (by omega)
        exact ⟨s, ircLetbox_eval hc' hs, irbRel_mono _ (by omega) hrs⟩
  | fix hM _ =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ
    exact irbSem_fix (Γ := []) (irbFundamental hM) n δ γ γ' hδ trivial
  | eqc =>
    intro σ τ hσ hτ n δ γ γ' hδ hρ
    exact irbSem_eqc (Γ := []) n δ γ γ' hδ trivial

end TreeCalculus
