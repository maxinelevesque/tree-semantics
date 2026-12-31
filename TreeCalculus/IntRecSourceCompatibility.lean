/-
# Constructor compatibility for the direct lazy binary interpretation

**`irs14CbnFundamental`** validates every typing constructor of the existing
Boolean/product fragment for the direct CBN compiler. Function arguments
and product components are delayed; intensional fix is allowed at every
result type, with arbitrary modal parameters. Code equality forces its
arguments and uses literal executable-code identity.

Not proved here. No transitivity of the finite-index relation, ordinary
syntactic beta substitution or full CBN source-equation soundness is inferred.
The direct-code signature remains separate from injective AST quotation.
-/
import TreeCalculus.IntRecSourceBinary

namespace TreeCalculus

open Tree

section
variable {Δ Γ : List IrcTy}

theorem irs14CbnSem_v {i : Nat} {A : IrcTy} (hi : Γ[i]? = some A) :
    irs14CbnSem Δ Γ (.v i) (.v i) A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev ⊢
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨a, a', ha, ha', haa⟩ := irs14CbnEnv_proj hi hγ
    cases e2.eval.det ha
    obtain ⟨s, hs, hrs⟩ := haa n (Nat.le_refl n) r _ e3 (by omega)
    exact ⟨s, Eval.s (Eval.k _ _) ha' hs, irs14CbnRel_mono A (by omega) hrs⟩

theorem irs14CbnSem_lam {A B : IrcTy} {M N : IrcTm}
    (h : irs14CbnSem Δ (A :: Γ) M N B) :
    irs14CbnSem Δ Γ (.lam A M) (.lam A N) (.arr A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_lam δ A M γ)
  refine ⟨_, irs14Cbn_lam δ A N γ', ?_⟩
  intro j hj a a' haa s k hk hkj
  obtain ⟨k', hk', he⟩ := ircClo_apply_inv hk
  obtain ⟨t, ht, hst⟩ := h j δ (.fork γ a) (.fork γ' a')
    (irs14CbnMod_mono (by omega) hδ)
    ⟨γ, a, γ', a', rfl, rfl, irs14CbnEnv_mono (by omega) hγ, haa⟩ s k' hk' (by omega)
  exact ⟨t, ircClo_apply ht, irs14CbnRel_mono B (by omega) hst⟩

theorem irs14CbnSem_app {A B : IrcTy} {M M' N N' : IrcTm}
    (hf : irs14CbnSem Δ Γ M M' (.arr A B)) (ha : irs14CbnSem Δ Γ N N' A) :
    irs14CbnSem Δ Γ (.app M N) (.app M' N') B := by
  intro n δ γ γ' hδ hγ r m hev hm
  change EvalC (.fork (.stem (irs14CbnC δ M)) ((irs14ThunkT (irs14CbnTmpl N)).plug δ)) γ r m at hev
  cases hev with
  | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
    cases e2.eval.det (irs14Thunk_eval δ _ γ)
    obtain ⟨f', hf', hff⟩ := hf n δ γ γ' hδ hγ _ _ e1 (by omega)
    have ht : irs14Lazy (irs14CbnRel A) (n - n1)
        (.fork (irs14CbnC δ N) γ) (.fork (irs14CbnC δ N') γ') := by
      apply irs14CbnThunk_build A
      intro j hj
      exact ha j δ γ γ' (irs14CbnMod_mono (by omega) hδ) (irs14CbnEnv_mono (by omega) hγ)
    obtain ⟨s, hs, hrs⟩ := hff (n - n1) (Nat.le_refl _) _ _ ht r n3 e3 (by omega)
    exact ⟨s, irs14Cbn_app hf' hs, irs14CbnRel_mono B (by omega) hrs⟩

theorem irs14CbnSem_pair {A B : IrcTy} {M M' N N' : IrcTm}
    (ha : irs14CbnSem Δ Γ M M' A) (hb : irs14CbnSem Δ Γ N N' B) :
    irs14CbnSem Δ Γ (.pair M N) (.pair M' N') (.prod A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_pair δ M N γ)
  refine ⟨_, irs14Cbn_pair δ M' N' γ', _, _, _, _, rfl, rfl, ?_, ?_⟩
  · apply irs14CbnThunk_build A
    intro j hj
    exact ha j δ γ γ' (irs14CbnMod_mono (by omega) hδ) (irs14CbnEnv_mono (by omega) hγ)
  · apply irs14CbnThunk_build B
    intro j hj
    exact hb j δ γ γ' (irs14CbnMod_mono (by omega) hδ) (irs14CbnEnv_mono (by omega) hγ)

theorem irs14CbnSem_fst {A B : IrcTy} {M N : IrcTm}
    (h : irs14CbnSem Δ Γ M N (.prod A B)) : irs14CbnSem Δ Γ (.fst M) (.fst N) A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2 with
    | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
      cases g1
      obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := h n δ γ γ' hδ hγ _ _ g2 (by omega)
      cases g3.eval.det (fstT_eval a b)
      obtain ⟨s, hs, hrs⟩ := ha (n - k2) (Nat.le_refl _) r _ e3 (by omega)
      exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (fstT_eval _ _)) hs,
        irs14CbnRel_mono A (by omega) hrs⟩

theorem irs14CbnSem_snd {A B : IrcTy} {M N : IrcTm}
    (h : irs14CbnSem Δ Γ M N (.prod A B)) : irs14CbnSem Δ Γ (.snd M) (.snd N) B := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2 with
    | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
      cases g1
      obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, hb⟩ := h n δ γ γ' hδ hγ _ _ g2 (by omega)
      cases g3.eval.det (sndT_eval a b)
      obtain ⟨s, hs, hrs⟩ := hb (n - k2) (Nat.le_refl _) r _ e3 (by omega)
      exact ⟨s, Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp' (sndT_eval _ _)) hs,
        irs14CbnRel_mono B (by omega) hrs⟩

theorem irs14CbnSem_tru : irs14CbnSem Δ Γ .tru .tru .bool := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_tru δ γ)
  exact ⟨tt, irs14Cbn_tru δ γ', .inl ⟨rfl, rfl⟩⟩

theorem irs14CbnSem_fls : irs14CbnSem Δ Γ .fls .fls .bool := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_fls δ γ)
  exact ⟨ff, irs14Cbn_fls δ γ', .inr ⟨rfl, rfl⟩⟩

theorem irs14CbnSem_ite {A : IrcTy} {M M' N N' P P' : IrcTm}
    (hc : irs14CbnSem Δ Γ M M' .bool) (ht : irs14CbnSem Δ Γ N N' A)
    (hf : irs14CbnSem Δ Γ P P' A) : irs14CbnSem Δ Γ (.ite M N P) (.ite M' N' P') A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      obtain ⟨b', hb', hbb⟩ := hc n δ γ γ' hδ hγ _ _ g2 (by omega)
      rcases hbb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
      · subst hb
        cases g3 with
        | tstem g4 =>
          cases g4
          obtain ⟨s, hs, hrs⟩ := ht n δ γ γ' hδ hγ _ _ e3 (by omega)
          exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tstem (Eval.k _ _))) (idT_eval γ') hs,
            irs14CbnRel_mono A (by omega) hrs⟩
      · subst hb
        cases g3
        obtain ⟨s, hs, hrs⟩ := hf n δ γ γ' hδ hγ _ _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tleaf _ _ _)) (idT_eval γ') hs,
          irs14CbnRel_mono A (by omega) hrs⟩

theorem irs14CbnSem_box {A : IrcTy} {M : IrcTm} (h : irs14CbnSem Δ [] M M A) :
    irs14CbnSem Δ Γ (.box M) (.box M) (.box A) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_box δ M γ)
  refine ⟨_, irs14Cbn_box δ M γ', rfl, ?_⟩
  intro j hj g g'
  exact h j δ g g' (irs14CbnMod_mono (by omega) hδ) trivial

theorem irs14CbnSem_letbox {A B : IrcTy} {M M' N N' : IrcTm}
    (hc : irs14CbnSem Δ Γ M M' (.box A)) (hb : irs14CbnSem (A :: Δ) Γ N N' B) :
    irs14CbnSem Δ Γ (.letbox M N) (.letbox M' N') B := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      obtain ⟨c', hc', heq, hcode⟩ := hc n δ γ γ' hδ hγ _ _ g2 (by omega)
      subst heq
      cases g3.eval.det (ircBuild_eval δ _ _)
      obtain ⟨s, hs, hrs⟩ := hb (n - k2) (ircCons _ δ) γ γ'
        (irs14CbnMod_cons (irs14CbnMod_mono (Nat.sub_le _ _) hδ) ⟨rfl, hcode⟩)
        (irs14CbnEnv_mono (Nat.sub_le _ _) hγ) r _ e3 (by omega)
      exact ⟨s, irs14CbnLetbox.mpr ⟨_, hc', hs⟩, irs14CbnRel_mono B (by omega) hrs⟩

/-- Self code is related by induction on actual recursive execution cost. -/
theorem irs14CbnFix_code {A : IrcTy} {M : IrcTm} (h : irs14CbnSem Δ [.box A] M M A)
    (n : Nat) (δ : Nat → Tree) (hδ : irs14CbnMod Δ n δ) :
    irs14CbnRel (.box A) n (irs14CbnC δ (.fix A M)) (irs14CbnC δ (.fix A M)) := by
  have key : ∀ k, k ≤ n → irs14CbnRel (.box A) k
      (irs14CbnC δ (.fix A M)) (irs14CbnC δ (.fix A M)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      have := hev.pos
      omega
    | succ k ih =>
      intro hk
      refine ⟨rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      obtain ⟨m', hm', hlt⟩ := irs14CbnFix_unfoldC hev
      have hc := irs14CbnRel_mono (.box A) (show j - 1 ≤ k by omega) (ih (by omega))
      obtain ⟨s, hs, hrs⟩ := h (j - 1) δ _ _ (irs14CbnMod_mono (by omega) hδ)
        ⟨.leaf, _, .leaf, _, rfl, rfl, trivial, irs14CbnThunk_constant (.box A) hc⟩
        r m' hm' (by omega)
      exact ⟨s, irs14CbnFix_unfold.mpr hs, irs14CbnRel_mono A (by omega) hrs⟩
  exact key n (Nat.le_refl n)

theorem irs14CbnSem_fix {A : IrcTy} {M : IrcTm} (h : irs14CbnSem Δ [.box A] M M A) :
    irs14CbnSem Δ Γ (.fix A M) (.fix A M) A := by
  intro n δ γ γ' hδ hγ
  exact (irs14CbnFix_code h n δ hδ).2 n (Nat.le_refl n) γ γ'

theorem irs14CbnSem_eqc {A : IrcTy} :
    irs14CbnSem Δ Γ (.eqc A) (.eqc A) (.arr (.box A) (.arr (.box A) .bool)) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Cbn_eqc δ A γ)
  refine ⟨_, irs14Cbn_eqc δ A γ', ?_⟩
  intro j hj a a' haa p k hk hkj
  cases hk.eval.det (irs14EqThunk_first a)
  refine ⟨_, irs14EqThunk_first a', ?_⟩
  intro l hl b b' hbb q t ht htl
  obtain ⟨c, d, u, v, hA, hB, hut, hvt, hq⟩ := irs14EqThunk_invC ht
  obtain ⟨c', hc', hcc⟩ := haa l (by omega) c u hA (by omega)
  obtain ⟨d', hd', hdd⟩ := hbb l (Nat.le_refl l) d v hB (by omega)
  obtain rfl := hcc.1
  obtain rfl := hdd.1
  have hright := irs14EqThunk_second hc' hd'
  subst hq
  by_cases he : c = d
  · refine ⟨tt, ?_, .inl ⟨by simp only [ite_eq_left he], rfl⟩⟩
    simpa only [ite_eq_left he] using hright
  · refine ⟨ff, ?_, .inr ⟨by simp only [ite_eq_right he], rfl⟩⟩
    simpa only [ite_eq_right he] using hright

end

/-- **Every typing derivation is validated by the lazy binary interpretation.** -/
theorem irs14CbnFundamental {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : irs14CbnSem Δ Γ M M A := by
  induction h with
  | mv hi => exact irs14CbnSem_mv hi
  | v hi => exact irs14CbnSem_v hi
  | lam _ ih => exact irs14CbnSem_lam ih
  | app _ _ ih ih' => exact irs14CbnSem_app ih ih'
  | pair _ _ ih ih' => exact irs14CbnSem_pair ih ih'
  | fst _ ih => exact irs14CbnSem_fst ih
  | snd _ ih => exact irs14CbnSem_snd ih
  | tru => exact irs14CbnSem_tru
  | fls => exact irs14CbnSem_fls
  | ite _ _ _ ih ih' ih'' => exact irs14CbnSem_ite ih ih' ih''
  | box _ ih => exact irs14CbnSem_box ih
  | letbox _ _ ih ih' => exact irs14CbnSem_letbox ih ih'
  | fix _ ih => exact irs14CbnSem_fix ih
  | eqc => exact irs14CbnSem_eqc

end TreeCalculus
