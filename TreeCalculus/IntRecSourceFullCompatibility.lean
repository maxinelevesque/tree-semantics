/-
# All-constructor compatibility for full-ground paired quotation

**`irs14FullFundamental`** validates every full typing constructor, including
Nat primitives, AST equality and unrestricted fix with free modal parameters.
Function arguments and product fields are delayed; box values retain both
literal code components. No finite-index transitivity is assumed.

Not proved here. This fundamental lemma is infrastructure for actual source
beta and the permitted-context equation theorem, which remain separate.
-/
import TreeCalculus.IntRecSourceFullBinary

namespace TreeCalculus

open Tree

section
variable {Δ Γ : List irs14Ty}

theorem irs14FullSem_v {i : Nat} {A : irs14Ty} (hi : Γ[i]? = some A) :
    irs14FullSem Δ Γ (.v i) (.v i) A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev ⊢
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨a, a', ha, ha', haa⟩ := irs14FullEnv_proj hi hγ
    cases e2.eval.det ha
    obtain ⟨s, hs, hrs⟩ := haa n (Nat.le_refl n) r _ e3 (by omega)
    exact ⟨s, Eval.s (Eval.k _ _) ha' hs, irs14FullRel_mono A (by omega) hrs⟩

theorem irs14FullSem_lam {A B : irs14Ty} {M N : irs14Tm}
    (h : irs14FullSem Δ (A :: Γ) M N B) :
    irs14FullSem Δ Γ (.lam A M) (.lam A N) (.arr A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_lam δ A M γ)
  refine ⟨_, irs14Full_lam δ A N γ', ?_⟩
  intro j hj a a' haa s k hk hkj
  obtain ⟨k', hk', he⟩ := ircClo_apply_inv hk
  obtain ⟨t, ht, hst⟩ := h j δ (.fork γ a) (.fork γ' a')
    (irs14FullMod_mono (by omega) hδ)
    ⟨γ, a, γ', a', rfl, rfl, irs14FullEnv_mono (by omega) hγ, haa⟩ s k' hk' (by omega)
  exact ⟨t, ircClo_apply ht, irs14FullRel_mono B (by omega) hst⟩

theorem irs14FullSem_app {A B : irs14Ty} {M M' N N' : irs14Tm}
    (hf : irs14FullSem Δ Γ M M' (.arr A B)) (ha : irs14FullSem Δ Γ N N' A) :
    irs14FullSem Δ Γ (.app M N) (.app M' N') B := by
  intro n δ γ γ' hδ hγ r m hev hm
  change EvalC (.fork (.stem (irs14FullC δ M)) ((irs14ThunkT (irs14FullTmpl N)).plug δ)) γ r m at hev
  cases hev with
  | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
    cases e2.eval.det (irs14Thunk_eval δ _ γ)
    obtain ⟨f', hf', hff⟩ := hf n δ γ γ' hδ hγ _ _ e1 (by omega)
    have ht : irs14Lazy (irs14FullRel A) (n - n1)
        (.fork (irs14FullC δ N) γ) (.fork (irs14FullC δ N') γ') := by
      apply irs14FullThunk_build A
      intro j hj
      exact ha j δ γ γ' (irs14FullMod_mono (by omega) hδ) (irs14FullEnv_mono (by omega) hγ)
    obtain ⟨s, hs, hrs⟩ := hff (n - n1) (Nat.le_refl _) _ _ ht r n3 e3 (by omega)
    exact ⟨s, irs14Full_app hf' hs, irs14FullRel_mono B (by omega) hrs⟩

theorem irs14FullSem_pair {A B : irs14Ty} {M M' N N' : irs14Tm}
    (ha : irs14FullSem Δ Γ M M' A) (hb : irs14FullSem Δ Γ N N' B) :
    irs14FullSem Δ Γ (.pair M N) (.pair M' N') (.prod A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_pair δ M N γ)
  refine ⟨_, irs14Full_pair δ M' N' γ', _, _, _, _, rfl, rfl, ?_, ?_⟩
  · apply irs14FullThunk_build A
    intro j hj
    exact ha j δ γ γ' (irs14FullMod_mono (by omega) hδ) (irs14FullEnv_mono (by omega) hγ)
  · apply irs14FullThunk_build B
    intro j hj
    exact hb j δ γ γ' (irs14FullMod_mono (by omega) hδ) (irs14FullEnv_mono (by omega) hγ)

theorem irs14FullSem_fst {A B : irs14Ty} {M N : irs14Tm}
    (h : irs14FullSem Δ Γ M N (.prod A B)) : irs14FullSem Δ Γ (.fst M) (.fst N) A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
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
        irs14FullRel_mono A (by omega) hrs⟩

theorem irs14FullSem_snd {A B : irs14Ty} {M N : irs14Tm}
    (h : irs14FullSem Δ Γ M N (.prod A B)) : irs14FullSem Δ Γ (.snd M) (.snd N) B := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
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
        irs14FullRel_mono B (by omega) hrs⟩

theorem irs14FullSem_tru : irs14FullSem Δ Γ .tru .tru .bool := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_tru δ γ)
  exact ⟨tt, irs14Full_tru δ γ', .inl ⟨rfl, rfl⟩⟩

theorem irs14FullSem_fls : irs14FullSem Δ Γ .fls .fls .bool := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_fls δ γ)
  exact ⟨ff, irs14Full_fls δ γ', .inr ⟨rfl, rfl⟩⟩

theorem irs14FullSem_ite {A : irs14Ty} {M M' N N' P P' : irs14Tm}
    (hc : irs14FullSem Δ Γ M M' .bool) (ht : irs14FullSem Δ Γ N N' A)
    (hf : irs14FullSem Δ Γ P P' A) : irs14FullSem Δ Γ (.ite M N P) (.ite M' N' P') A := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at hev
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
            irs14FullRel_mono A (by omega) hrs⟩
      · subst hb
        cases g3
        obtain ⟨s, hs, hrs⟩ := hf n δ γ γ' hδ hγ _ _ e3 (by omega)
        exact ⟨s, Eval.s (Eval.s (Eval.k _ _) hb' (Eval.tleaf _ _ _)) (idT_eval γ') hs,
          irs14FullRel_mono A (by omega) hrs⟩

theorem irs14FullSem_box {A : irs14Ty} {M : irs14Tm} (h : irs14FullSem Δ [] M M A) :
    irs14FullSem Δ Γ (.box M) (.box M) (.box A) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_box δ M γ)
  refine ⟨_, irs14Full_box δ M γ', rfl, _, _, rfl, ?_⟩
  intro j hj g g'
  exact h j δ g g' (irs14FullMod_mono (by omega) hδ) trivial

theorem irs14FullSem_letbox {A B : irs14Ty} {M M' N N' : irs14Tm}
    (hc : irs14FullSem Δ Γ M M' (.box A)) (hb : irs14FullSem (A :: Δ) Γ N N' B) :
    irs14FullSem Δ Γ (.letbox M N) (.letbox M' N') B := by
  intro n δ γ γ' hδ hγ r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      obtain ⟨c', hc', heq, ast, exe, hshape, hcode⟩ := hc n δ γ γ' hδ hγ _ _ g2 (by omega)
      subst heq
      cases hshape
      cases g3.eval.det (irs14Build2_eval δ ast exe _)
      obtain ⟨s, hs, hrs⟩ := hb (n - k2) (ircCons ast (ircCons exe δ)) γ γ'
        (irs14FullMod_cons (irs14FullMod_mono (Nat.sub_le _ _) hδ)
          ⟨rfl, ast, exe, rfl, hcode⟩)
        (irs14FullEnv_mono (Nat.sub_le _ _) hγ) r _ e3 (by omega)
      exact ⟨s, irs14FullLetbox hc' hs, irs14FullRel_mono B (by omega) hrs⟩

/-- Full recursive code retains finite source AST metadata in its code pair. -/
noncomputable def irs14FullSelf (δ : Nat → Tree) (A : irs14Ty) (M : irs14Tm) : Tree :=
  .fork ((irs14FullAstT 0 (.fix A M)).plug δ) (irs14FullC δ (.fix A M))

/-- Both recursive slots are related by induction on actual execution cost. -/
theorem irs14FullFix_code {A : irs14Ty} {M : irs14Tm} (h : irs14FullSem Δ [.box A] M M A)
    (n : Nat) (δ : Nat → Tree) (hδ : irs14FullMod Δ n δ) :
    irs14FullRel (.box A) n (irs14FullSelf δ A M) (irs14FullSelf δ A M) := by
  have key : ∀ k, k ≤ n → irs14FullRel (.box A) k
      (irs14FullSelf δ A M) (irs14FullSelf δ A M) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨rfl, _, _, rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      have := hev.pos
      omega
    | succ k ih =>
      intro hk
      refine ⟨rfl, _, _, rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      obtain ⟨m', hm', hlt⟩ := irs14FullFix_unfoldC hev
      have hc := irs14FullRel_mono (.box A) (show j - 1 ≤ k by omega) (ih (by omega))
      obtain ⟨s, hs, hrs⟩ := h (j - 1) δ _ _ (irs14FullMod_mono (by omega) hδ)
        ⟨.leaf, _, .leaf, _, rfl, rfl, trivial, irs14FullThunk_constant (.box A) hc⟩
        r m' hm' (by omega)
      exact ⟨s, irs14FullFix_unfold.mpr hs, irs14FullRel_mono A (by omega) hrs⟩
  exact key n (Nat.le_refl n)

theorem irs14FullSem_fix {A : irs14Ty} {M : irs14Tm} (h : irs14FullSem Δ [.box A] M M A) :
    irs14FullSem Δ Γ (.fix A M) (.fix A M) A := by
  intro n δ γ γ' hδ hγ
  exact irs14FullBox_run (irs14FullFix_code h n δ hδ) n (Nat.le_refl n) γ γ'

theorem irs14Full_eqc (δ : Nat → Tree) (A : irs14Ty) (γ : Tree) :
    Eval (irs14FullC δ (.eqc A)) γ irs14AstEqThunk := by
  simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14FullSem_eqc {A : irs14Ty} :
    irs14FullSem Δ Γ (.eqc A) (.eqc A) (.arr (.box A) (.arr (.box A) .bool)) := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_eqc δ A γ)
  refine ⟨_, irs14Full_eqc δ A γ', ?_⟩
  intro j hj a a' haa p k hk hkj
  cases hk.eval.det (irs14AstEq_first a)
  refine ⟨_, irs14AstEq_first a', ?_⟩
  intro l hl b b' hbb q t ht htl
  obtain ⟨c, d, ast, ast', u, v, hA, hB, hp, hp', hut, hvt, hq⟩ := irs14AstEq_invC ht
  obtain ⟨c', hc', hcc⟩ := haa l (by omega) c u hA (by omega)
  obtain ⟨d', hd', hdd⟩ := hbb l (Nat.le_refl l) d v hB (by omega)
  obtain ⟨rfl, ca, ce, rfl, hcRun⟩ := hcc
  obtain ⟨rfl, da, de, rfl, hdRun⟩ := hdd
  cases hp.det (fstT_eval ca ce)
  cases hp'.det (fstT_eval da de)
  have hright := irs14AstEq_second hc' hd'
  subst hq
  by_cases he : ast = ast'
  · refine ⟨tt, ?_, .inl ⟨by simp only [ite_eq_left he], rfl⟩⟩
    simpa only [ite_eq_left he] using hright
  · refine ⟨ff, ?_, .inr ⟨by simp only [ite_eq_right he], rfl⟩⟩
    simpa only [ite_eq_right he] using hright

/-- A computable unary ground operation preserves the delayed Nat relation. -/
theorem irs14FullNatThunk_rel (B : irs14Ty) (op : Tree)
    (hground : ∀ q n, ∃ v, Eval op (num q) v ∧ irs14FullRel B n v v) (n : Nat) :
    irs14FullRel (.arr .nat B) n (irs14NatThunk op) (irs14NatThunk op) := by
  intro j hj a a' haa r m hev hm
  obtain ⟨v, k, hk, hkm, ho⟩ := irs14NatThunk_invC hev
  obtain ⟨v', hv', q, hv, hvq⟩ := haa j (Nat.le_refl j) v k hk (by omega)
  subst hv; subst hvq
  obtain ⟨s, hs, hss⟩ := hground q (j - m)
  rw [ho.det hs]
  exact ⟨s, irs14NatThunk_eval hv' hs, hss⟩

theorem irs14FullSem_numeral (q : Nat) : irs14FullSem Δ Γ (.numeral q) (.numeral q) .nat := by
  intro n δ γ γ' hδ hγ r m hev hm
  cases hev.eval.det (irs14Full_numeral δ γ q)
  exact ⟨_, irs14Full_numeral δ γ' q, q, rfl, rfl⟩

theorem irs14FullSem_succ : irs14FullSem Δ Γ .succ .succ (.arr .nat .nat) := by
  intro n δ γ γ' hδ hγ r m hev hm
  have hc : ∀ g, Eval (irs14FullC δ .succ) g (irs14NatThunk .leaf) := by
    intro g; simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  cases hev.eval.det (hc γ)
  exact ⟨_, hc γ', irs14FullNatThunk_rel .nat .leaf
    (fun q n => ⟨_, Eval.leaf _, q + 1, rfl, rfl⟩) _⟩

theorem irs14FullSem_pred : irs14FullSem Δ Γ .pred .pred (.arr .nat .nat) := by
  intro n δ γ γ' hδ hγ r m hev hm
  have hc : ∀ g, Eval (irs14FullC δ .pred) g (irs14NatThunk irs14NatPred) := by
    intro g; simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  cases hev.eval.det (hc γ)
  refine ⟨_, hc γ', irs14FullNatThunk_rel .nat irs14NatPred ?_ _⟩
  intro q n
  cases q with
  | zero => exact ⟨_, Eval.tleaf _ _ _, 0, rfl, rfl⟩
  | succ q => exact ⟨_, Eval.tstem (idT_eval _), q, rfl, rfl⟩

theorem irs14FullSem_iszero : irs14FullSem Δ Γ .iszero .iszero (.arr .nat .bool) := by
  intro n δ γ γ' hδ hγ r m hev hm
  have hc : ∀ g, Eval (irs14FullC δ .iszero) g (irs14NatThunk irs14NatZero) := by
    intro g; simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  cases hev.eval.det (hc γ)
  refine ⟨_, hc γ', irs14FullNatThunk_rel .bool irs14NatZero ?_ _⟩
  intro q n
  cases q with
  | zero => exact ⟨_, Eval.tleaf _ _ _, .inl ⟨rfl, rfl⟩⟩
  | succ q => exact ⟨_, Eval.tstem (Eval.k _ _), .inr ⟨rfl, rfl⟩⟩

end

/-- **All full-source typing constructors satisfy the lazy binary interpretation.** -/
theorem irs14FullFundamental {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (h : irs14Has Δ Γ M A) : irs14FullSem Δ Γ M M A := by
  induction h with
  | mv hi => exact irs14FullSem_mv hi
  | v hi => exact irs14FullSem_v hi
  | lam _ ih => exact irs14FullSem_lam ih
  | app _ _ ih ih' => exact irs14FullSem_app ih ih'
  | pair _ _ ih ih' => exact irs14FullSem_pair ih ih'
  | fst _ ih => exact irs14FullSem_fst ih
  | snd _ ih => exact irs14FullSem_snd ih
  | tru => exact irs14FullSem_tru
  | fls => exact irs14FullSem_fls
  | ite _ _ _ ih ih' ih'' => exact irs14FullSem_ite ih ih' ih''
  | box _ ih => exact irs14FullSem_box ih
  | letbox _ _ ih ih' => exact irs14FullSem_letbox ih ih'
  | fix _ ih => exact irs14FullSem_fix ih
  | eqc => exact irs14FullSem_eqc
  | numeral q => exact irs14FullSem_numeral q
  | succ => exact irs14FullSem_succ
  | pred => exact irs14FullSem_pred
  | iszero => exact irs14FullSem_iszero

end TreeCalculus
