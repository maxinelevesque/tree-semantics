/-
# A binary indexed simulation for the call-by-value intensional fragment

Values are related by **`irbRel`**: Boolean agreement, componentwise
products, related calls at function types, and literal code equality plus
related runs on arbitrary environments at code types. **`irbRun`** observes
every left-hand terminating computation within its index and requires an
actual right-hand termination, with related results at the remaining index.
Divergence therefore cannot simulate a terminating Boolean in this direction.
**`irbFundamental`** validates every typing rule of `IntRecSyntax`, including
`fix` at every type, closures under `box`, and free modal variables in fix
bodies. This is a directed logical relation, not an assertion that each
finite-index relation is a PER.

The source is the Boolean/product fragment with code equality described in
`IntRecSyntax`, inspired by Kavvos, arXiv:1703.01288, and thesis
arXiv:1712.09302, Chapters 8 and 9.2.3. Its compiler evaluates arguments by
value. The relation provides a basis for equations of that compiler; it does
not change the compiler to Kavvos's call-by-name evaluation.

Not proved here. No unrestricted source beta law, syntactic fix-unfolding
equation, naturality/exposure model, completeness, or model of full iPCF is
claimed. In particular matching termination may have a different cost:
only the left-hand cost is charged against each simulation index.
-/
import TreeCalculus.IntRecCode
import TreeCalculus.IntRecBinSubst

namespace TreeCalculus

open Tree

/-- Directed, termination-sensitive lifting of a family of value relations. -/
def irbRun (R : Nat → Tree → Tree → Prop) (n : Nat) (c γ d γ' : Tree) : Prop :=
  ∀ r m, EvalC c γ r m → m ≤ n → ∃ r', Eval d γ' r' ∧ R (n - m) r r'

/-- **Binary step-indexed values**. Codes retain their syntax. -/
def irbRel : IrcTy → Nat → Tree → Tree → Prop
  | .bool, _, b, b' => (b = tt ∧ b' = tt) ∨ (b = ff ∧ b' = ff)
  | .prod A B, n, p, p' =>
      ∃ a b a' b', p = .fork a b ∧ p' = .fork a' b' ∧ irbRel A n a a' ∧ irbRel B n b b'
  | .arr A B, n, f, f' => ∀ j, j ≤ n → ∀ a a', irbRel A j a a' →
      irbRun (irbRel B) j f a f' a'
  | .box A, n, c, c' => c = c' ∧ ∀ j, j ≤ n → ∀ γ γ', irbRun (irbRel A) j c γ c' γ'

/-- Values remain related at smaller observation indices. -/
theorem irbRel_mono (A : IrcTy) {m n : Nat} {v v' : Tree} (hmn : m ≤ n)
    (h : irbRel A n v v') : irbRel A m v v' := by
  induction A generalizing m n v v' with
  | bool => exact h
  | prod A B ihA ihB =>
    obtain ⟨a, b, a', b', rfl, rfl, ha, hb⟩ := h
    exact ⟨a, b, a', b', rfl, rfl, ihA hmn ha, ihB hmn hb⟩
  | arr A B ihA ihB => exact fun j hj a a' ha => h j (Nat.le_trans hj hmn) a a' ha
  | box A ih => exact ⟨h.1, fun j hj γ γ' => h.2 j (Nat.le_trans hj hmn) γ γ'⟩

/-- Binary ordinary environments. -/
def irbEnv : List IrcTy → Nat → Tree → Tree → Prop
  | [], _, _, _ => True
  | A :: Γ, n, γ, γ' => ∃ g a g' a', γ = .fork g a ∧ γ' = .fork g' a' ∧
      irbEnv Γ n g g' ∧ irbRel A n a a'

/-- Lowering an environment's observation index. -/
theorem irbEnv_mono : ∀ {Γ : List IrcTy} {m n : Nat} {γ γ' : Tree}, m ≤ n →
    irbEnv Γ n γ γ' → irbEnv Γ m γ γ'
  | [], _, _, _, _, _, _ => trivial
  | A :: _, _, _, _, _, hmn, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ =>
      ⟨g, a, g', a', rfl, rfl, irbEnv_mono hmn hg, irbRel_mono A hmn ha⟩

/-- Looking up related ordinary values. -/
theorem irbEnv_proj : ∀ {Γ : List IrcTy} {k : Nat} {A : IrcTy} {n : Nat} {γ γ' : Tree},
    Γ[k]? = some A → irbEnv Γ n γ γ' →
      ∃ a a', Eval (ircProj k) γ a ∧ Eval (ircProj k) γ' a' ∧ irbRel A n a a'
  | [], _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, _, ha⟩ => by
    simp at hk
    subst hk
    exact ⟨a, a', ircProj_eval_zero g a, ircProj_eval_zero g' a', ha⟩
  | _ :: _, k + 1, _, _, _, _, hk, ⟨_, _, _, _, rfl, rfl, hg, _⟩ => by
    simp at hk
    obtain ⟨a, a', ha, ha', haa⟩ := irbEnv_proj hk hg
    exact ⟨a, a', ircProj_eval_succ ha, ircProj_eval_succ ha', haa⟩

/-- Modal assignments are identical codes which respect the binary relation. -/
def irbMod (Δ : List IrcTy) (n : Nat) (δ : Nat → Tree) : Prop :=
  ∀ i A, Δ[i]? = some A → irbRel (.box A) n (δ i) (δ i)

theorem irbMod_mono {Δ : List IrcTy} {m n : Nat} {δ : Nat → Tree} (hmn : m ≤ n)
    (h : irbMod Δ n δ) : irbMod Δ m δ :=
  fun i A hi => irbRel_mono (.box A) hmn (h i A hi)

theorem irbMod_cons {Δ : List IrcTy} {n : Nat} {δ : Nat → Tree} {A : IrcTy} {c : Tree}
    (h : irbMod Δ n δ) (hc : irbRel (.box A) n c c) : irbMod (A :: Δ) n (ircCons c δ) := by
  intro i B hi
  cases i with
  | zero => simp at hi; subst hi; exact hc
  | succ j => exact h j B (by simpa using hi)

/-- Binary semantic approximation of open terms, on related environments. -/
def irbSem (Δ Γ : List IrcTy) (M N : IrcTm) (A : IrcTy) : Prop :=
  ∀ n δ γ γ', irbMod Δ n δ → irbEnv Γ n γ γ' →
    irbRun (irbRel A) n (ircC δ M) γ (ircC δ N) γ'

section
variable {Δ Γ : List IrcTy}

theorem irbSem_mv {i : Nat} {A : IrcTy} (hi : Δ[i]? = some A) : irbSem Δ Γ (.mv i) (.mv i) A :=
  fun n _ γ γ' hδ _ => (hδ i A hi).2 n (Nat.le_refl n) γ γ'

theorem irbSem_v {k : Nat} {A : IrcTy} (hk : Γ[k]? = some A) : irbSem Δ Γ (.v k) (.v k) A := by
  intro n δ γ γ' _ hγ r m hev _
  rw [ircC_v] at hev ⊢
  obtain ⟨a, a', ha, ha', haa⟩ := irbEnv_proj hk hγ
  cases hev.eval.det ha
  exact ⟨a', ha', irbRel_mono A (Nat.sub_le n m) haa⟩

theorem irbSem_lam {A B : IrcTy} {M N : IrcTm} (h : irbSem Δ (A :: Γ) M N B) :
    irbSem Δ Γ (.lam A M) (.lam A N) (.arr A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  obtain rfl := hev.eval.det (ircLam_eval δ A M γ)
  refine ⟨_, ircLam_eval δ A N γ', ?_⟩
  intro j hj a a' ha r' k hk hkj
  obtain ⟨k', hk', rfl⟩ := ircClo_apply_inv hk
  obtain ⟨s, hs, hrs⟩ := h j δ (.fork γ a) (.fork γ' a')
    (irbMod_mono (by omega) hδ)
    ⟨γ, a, γ', a', rfl, rfl, irbEnv_mono (by omega) hγ, ha⟩ r' k' hk' (by omega)
  exact ⟨s, ircClo_apply hs, irbRel_mono B (by omega) hrs⟩

theorem irbSem_app {A B : IrcTy} {M M' N N' : IrcTm}
    (h1 : irbSem Δ Γ M M' (.arr A B)) (h2 : irbSem Δ Γ N N' A) :
    irbSem Δ Γ (.app M N) (.app M' N') B := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_app] at hev
  cases hev with
  | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
    obtain ⟨f', hf', hff⟩ := h1 n δ γ γ' hδ hγ _ _ e1 (by omega)
    obtain ⟨a', ha', haa⟩ := h2 n δ γ γ' hδ hγ _ _ e2 (by omega)
    obtain ⟨s, hs, hrs⟩ := hff (n - n1 - n2) (by omega) _ a'
      (irbRel_mono A (by omega) haa) r n3 e3 (by omega)
    exact ⟨s, ircApp_eval hf' ha' hs, irbRel_mono B (by omega) hrs⟩

theorem irbSem_pair {A B : IrcTy} {M M' N N' : IrcTm}
    (h1 : irbSem Δ Γ M M' A) (h2 : irbSem Δ Γ N N' B) :
    irbSem Δ Γ (.pair M N) (.pair M' N') (.prod A B) := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_pair] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1; cases g3; cases e3
      obtain ⟨a', ha', haa⟩ := h1 n δ γ γ' hδ hγ _ _ g2 (by omega)
      obtain ⟨b', hb', hbb⟩ := h2 n δ γ γ' hδ hγ _ _ e2 (by omega)
      exact ⟨_, ircPair_eval ha' hb', _, _, a', b', rfl, rfl,
        irbRel_mono A (by omega) haa, irbRel_mono B (by omega) hbb⟩

theorem irbSem_fst {A B : IrcTy} {M N : IrcTm} (h : irbSem Δ Γ M N (.prod A B)) :
    irbSem Δ Γ (.fst M) (.fst N) A := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_fst] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨_, hp', a, b, a', b', rfl, rfl, ha, _⟩ := h n δ γ γ' hδ hγ _ _ e2 (by omega)
    cases e3.eval.det (fstT_eval a b)
    exact ⟨a', ircFst_eval hp', irbRel_mono A (by omega) ha⟩

theorem irbSem_snd {A B : IrcTy} {M N : IrcTm} (h : irbSem Δ Γ M N (.prod A B)) :
    irbSem Δ Γ (.snd M) (.snd N) B := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_snd] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨_, hp', a, b, a', b', rfl, rfl, _, hb⟩ := h n δ γ γ' hδ hγ _ _ e2 (by omega)
    cases e3.eval.det (sndT_eval a b)
    exact ⟨b', ircSnd_eval hp', irbRel_mono B (by omega) hb⟩

theorem irbSem_tru : irbSem Δ Γ .tru .tru .bool := by
  intro n δ γ γ' _ _ r m hev _
  rw [ircC_tru] at hev
  cases hev
  exact ⟨tt, (by rw [ircC_tru]; exact Eval.k _ _), .inl ⟨rfl, rfl⟩⟩

theorem irbSem_fls : irbSem Δ Γ .fls .fls .bool := by
  intro n δ γ γ' _ _ r m hev _
  rw [ircC_fls] at hev
  cases hev
  exact ⟨ff, (by rw [ircC_fls]; exact Eval.k _ _), .inr ⟨rfl, rfl⟩⟩

theorem irbSem_ite {C : IrcTy} {M M' N N' P P' : IrcTm}
    (hM : irbSem Δ Γ M M' .bool) (hN : irbSem Δ Γ N N' C) (hP : irbSem Δ Γ P P' C) :
    irbSem Δ Γ (.ite M N P) (.ite M' N' P') C := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_ite] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      obtain ⟨b', hb', hbb⟩ := hM n δ γ γ' hδ hγ _ _ g2 (by omega)
      rcases hbb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
      · subst hb
        have g3' : EvalC (.fork (.fork (ircC δ P) (.fork .leaf (ircC δ N))) .leaf)
            (.stem .leaf) _ _ := g3
        cases g3' with
        | tstem g4 =>
          cases g4
          obtain ⟨s, hs, hrs⟩ := hN n δ γ γ' hδ hγ _ _ e3 (by omega)
          exact ⟨s, ircIteT_eval hb' hs, irbRel_mono C (by omega) hrs⟩
      · subst hb
        have g3' : EvalC (.fork (.fork (ircC δ P) (.fork .leaf (ircC δ N))) .leaf)
            .leaf _ _ := g3
        cases g3'
        obtain ⟨s, hs, hrs⟩ := hP n δ γ γ' hδ hγ _ _ e3 (by omega)
        exact ⟨s, ircIteF_eval hb' hs, irbRel_mono C (by omega) hrs⟩

theorem irbSem_box {A : IrcTy} {M : IrcTm} (h : irbSem Δ [] M M A) :
    irbSem Δ Γ (.box M) (.box M) (.box A) := by
  intro n δ γ γ' hδ _ r m hev hm
  rw [ircC_box] at hev
  cases hev
  refine ⟨_, ircBox_eval δ M γ', rfl, ?_⟩
  intro j hj g g'
  exact h j δ g g' (irbMod_mono (by omega) hδ) trivial

theorem irbSem_letbox {A C : IrcTy} {M M' N N' : IrcTm}
    (h1 : irbSem Δ Γ M M' (.box A)) (h2 : irbSem (A :: Δ) Γ N N' C) :
    irbSem Δ Γ (.letbox M N) (.letbox M' N') C := by
  intro n δ γ γ' hδ hγ r m hev hm
  rw [ircC_letbox] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | @s _ _ _ _ _ _ k1 k2 k3 g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      obtain ⟨c', hc', heq, hcode⟩ := h1 n δ γ γ' hδ hγ _ _ g2 (by omega)
      subst heq
      cases g3.eval.det (ircBuild_eval δ _ (ircTmpl N))
      obtain ⟨s, hs, hrs⟩ := h2 (n - k2) (ircCons _ δ) γ γ'
        (irbMod_cons (irbMod_mono (Nat.sub_le _ _) hδ) ⟨rfl, hcode⟩)
        (irbEnv_mono (Nat.sub_le _ _) hγ) r _ e3 (by omega)
      exact ⟨s, ircLetbox_eval hc' hs, irbRel_mono C (by omega) hrs⟩

theorem irbSem_eqc {A : IrcTy} : irbSem Δ Γ (.eqc A) (.eqc A) (.arr (.box A) (.arr (.box A) .bool)) := by
  intro n δ γ γ' _ _ r m hev _
  rw [ircC_eqc] at hev
  cases hev
  refine ⟨eqT, ircEqc_eval δ A γ', ?_⟩
  intro j hj c c' hc p k hk hkj
  obtain rfl := hc.1
  obtain ⟨p0, hp0, hs⟩ := eqT_spec c
  cases hk.eval.det hp0
  refine ⟨_, hp0, ?_⟩
  intro l hl d d' hd b t ht htl
  obtain rfl := hd.1
  cases Classical.em (c = d) with
  | inl e =>
    cases ht.eval.det ((hs d).1 e)
    exact ⟨tt, (hs d).1 e, .inl ⟨rfl, rfl⟩⟩
  | inr e =>
    cases ht.eval.det ((hs d).2 e)
    exact ⟨ff, (hs d).2 e, .inr ⟨rfl, rfl⟩⟩

/-- The code of a recursive term is related uniformly on all environments. -/
theorem irbFix_code {A : IrcTy} {M : IrcTm} (h : irbSem Δ [.box A] M M A)
    (n : Nat) (δ : Nat → Tree) (hδ : irbMod Δ n δ) :
    irbRel (.box A) n (ircC δ (.fix A M)) (ircC δ (.fix A M)) := by
  have key : ∀ k, k ≤ n → irbRel (.box A) k (ircC δ (.fix A M)) (ircC δ (.fix A M)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      have := hev.pos
      omega
    | succ k ih =>
      intro hk
      refine ⟨rfl, ?_⟩
      intro j hj γ γ' r m hev hm
      obtain ⟨m', hm', hlt⟩ := ircFix_unfoldC hev
      obtain ⟨s, hs, hrs⟩ := h (j - 1) δ (.fork .leaf (ircC δ (.fix A M)))
        (.fork .leaf (ircC δ (.fix A M))) (irbMod_mono (by omega) hδ)
        ⟨.leaf, _, .leaf, _, rfl, rfl, trivial, irbRel_mono (.box A) (by omega) (ih (by omega))⟩
        r m' hm' (by omega)
      exact ⟨s, ircFix_unfold.mpr hs, irbRel_mono A (by omega) hrs⟩
  exact key n (Nat.le_refl n)

/-- Recursive compatibility uses a strictly smaller left-hand evaluation cost. -/
theorem irbSem_fix {A : IrcTy} {M : IrcTm} (h : irbSem Δ [.box A] M M A) :
    irbSem Δ Γ (.fix A M) (.fix A M) A := by
  intro n δ γ γ' hδ _
  exact (irbFix_code h n δ hδ).2 n (Nat.le_refl n) γ γ'

end

/-- **Binary fundamental lemma for every typing rule of this CBV fragment.** -/
theorem irbFundamental {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : irbSem Δ Γ M M A := by
  induction h with
  | mv hi => exact irbSem_mv hi
  | v hk => exact irbSem_v hk
  | lam _ ih => exact irbSem_lam ih
  | app _ _ ih1 ih2 => exact irbSem_app ih1 ih2
  | pair _ _ ih1 ih2 => exact irbSem_pair ih1 ih2
  | fst _ ih => exact irbSem_fst ih
  | snd _ ih => exact irbSem_snd ih
  | tru => exact irbSem_tru
  | fls => exact irbSem_fls
  | ite _ _ _ ih1 ih2 ih3 => exact irbSem_ite ih1 ih2 ih3
  | box _ ih => exact irbSem_box ih
  | letbox _ _ ih1 ih2 => exact irbSem_letbox ih1 ih2
  | fix _ ih => exact irbSem_fix ih
  | eqc => exact irbSem_eqc

end TreeCalculus
