/-
# The step-indexed model: intensional recursion is sound, by Löb induction

`IntRecPer` shows that no total model of PERs validates `fix`. This module
gives the reading in which every typed term of `IntRecSyntax`'s calculus,
`fix` included, is sound: types are step-indexed predicates on trees
(`Tree.SType` of `Tree.Guarded`), read as partial correctness, with the index
counting `EvalC` steps.

* `Bool`: `tt` or `ff`; `A → B`: `SType.arr` (a run of the call within the
  index returns an inhabitant of `B` at the index left over); `A × B`: forks
  of inhabitants; `□A` (`ircBoxS`): a **code**, a tree whose every run on any
  environment within the index returns an inhabitant of `A`. A code may never
  return: codes are thunks, so the code of a diverging term exists.
* `ircSemS Δ Γ M A`: at every index `n`, with modal variables filled by
  codes at `n` and ordinary ones by inhabitants at `n`, every run of `ircC δ
  M` of cost `m ≤ n` returns an inhabitant of `A` at `n - m`.

**Fundamental lemma** (`IrcHas.semS`): every typed term satisfies
`ircSemS`, with `fix` at every type, with free modal variables in the body of
a `fix`, and with closures under `box`. The `fix` case is Löb induction on the
index: the program `T` of `fix z in M` runs `M` with `z := T` at a strictly
smaller cost (`ircFix_unfoldC`), so if `T` is a code of `A` at index `k` then
it is one at `k + 1`. The code-level map `z ↦ M` may inspect `z` (for example
compare it with another code by `eqc`); the index alone makes the induction
go through.

Consequences: a closed term of type `Bool` returns `tt` or `ff` if it returns
at all (`ircStep_bool`); every closed typed term that returns has a value
inhabiting its type at every index (`ircStep_value`); the Gödel–Löb term
`λf. let box g ⇐ f in box (fix z in g z)` is realized
(`ircGL_semS`, `ircGL_value`), as are T, K and 4.

* `ircBoxS`, `ircProdS`, `IrcTy.st`, `ircEnvOk`, `ircModOkS`, **`ircSemS`**
* `ircSemS_*`                         one lemma per construct; **`ircSemS_fix`** by Löb induction
* **`IrcHas.semS`**                   soundness of the whole calculus
* `ircStep_value`, `ircStep_bool`     what a closed derivation guarantees
* **`ircGL_semS`**, `ircGL_value`, `ircT_semS`, `ircK_semS`, `ircFour_semS`   the axioms
                                      GL, T, K, 4 realized

Compared with Kavvos's own model (thesis, Ch. 8: assemblies over Kleene's
first algebra, for the restricted "iPCF v2.0"), this reading lifts all three
restrictions he lists (§9.2.3): closures under `box`, free modal variables in
the body of `fix`, and `fix` at every type. It pays for that by being unary
and of partial correctness, as below.

Not proved here. The model is unary: it says which trees inhabit a type, not
when two are equal, so it validates no equation; the equational laws of
`fix` are the exact facts of `IntRecCode` (`ircFix_unfold`), and the
equational theory is modelled only without `fix` (`IntRecEq`). Partial
correctness gives no termination: `fix z in eval z` inhabits every type by
never returning. Round 13 `IntRecBin` gives a binary directed indexed
simulation and a fundamental theorem for every typing rule; `IntRecBinEq`
validates recursive box-beta and conditional equations and compiled fix
unfolding. It is not a PER, and semantic syntactic fix unfolding and a model
of full iPCF with its equations remain open.
-/
import TreeCalculus.IntRecCode

namespace TreeCalculus

open Tree

/-- Every tree, at every index. -/
def ircTopS : SType := SType.ofPred fun _ => True

/-- **Codes, step-indexed**: a tree whose every run within the index, on any
environment, returns an inhabitant of `A` at the index left over. -/
def ircBoxS (A : SType) : SType := SType.pi ircTopS fun _ => A

/-- Products: forks of inhabitants. -/
def ircProdS (A B : SType) : SType where
  P := fun n p => ∃ a b, p = .fork a b ∧ A.P n a ∧ B.P n b
  mono := fun ⟨a, b, h, ha, hb⟩ => ⟨a, b, h, A.mono ha, B.mono hb⟩

/-- Booleans. -/
def ircBoolS : SType := SType.ofPred fun b => b = tt ∨ b = ff

/-- The step-indexed meaning of a type. -/
def IrcTy.st : IrcTy → SType
  | .bool => ircBoolS
  | .arr A B => SType.arr A.st B.st
  | .prod A B => ircProdS A.st B.st
  | .box A => ircBoxS A.st

/-- An environment inhabits an ordinary context at an index. -/
def ircEnvOk : List IrcTy → Nat → Tree → Prop
  | [], _, _ => True
  | A :: Γ, n, γ => ∃ g a, γ = .fork g a ∧ ircEnvOk Γ n g ∧ A.st.P n a

theorem ircEnvOk_mono : ∀ {Γ : List IrcTy} {m n : Nat} {γ : Tree}, m ≤ n →
    ircEnvOk Γ n γ → ircEnvOk Γ m γ
  | [], _, _, _, _, _ => trivial
  | A :: _, _, _, _, hmn, ⟨g, a, rfl, h, ha⟩ =>
    ⟨g, a, rfl, ircEnvOk_mono hmn h, A.st.mono_le hmn ha⟩

theorem ircEnvOk_proj : ∀ {Γ : List IrcTy} {k : Nat} {A : IrcTy} {n : Nat} {γ : Tree},
    Γ[k]? = some A → ircEnvOk Γ n γ → ∃ a, Eval (ircProj k) γ a ∧ A.st.P n a
  | [], _, _, _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, _, _, hk, ⟨g, a, rfl, _, ha⟩ => by
    simp at hk
    subst hk
    exact ⟨a, ircProj_eval_zero g a, ha⟩
  | _ :: _, _ + 1, _, _, _, hk, ⟨_, _, rfl, h, _⟩ => by
    simp at hk
    obtain ⟨b, h1, hb⟩ := ircEnvOk_proj hk h
    exact ⟨b, ircProj_eval_succ h1, hb⟩

/-- Modal variables are filled with codes at the index. -/
def ircModOkS (Δ : List IrcTy) (n : Nat) (δ : Nat → Tree) : Prop :=
  ∀ i A, Δ[i]? = some A → (ircBoxS A.st).P n (δ i)

theorem ircModOkS_mono {Δ : List IrcTy} {m n : Nat} {δ : Nat → Tree} (hmn : m ≤ n)
    (h : ircModOkS Δ n δ) : ircModOkS Δ m δ :=
  fun i A hi => (ircBoxS A.st).mono_le hmn (h i A hi)

theorem ircModOkS_cons {Δ : List IrcTy} {n : Nat} {δ : Nat → Tree} {A : IrcTy} {c : Tree}
    (h : ircModOkS Δ n δ) (hc : (ircBoxS A.st).P n c) : ircModOkS (A :: Δ) n (ircCons c δ) := by
  intro i B hi
  cases i with
  | zero =>
    simp at hi
    subst hi
    exact hc
  | succ j =>
    simp at hi
    exact h j B hi

/-- **Semantic typing, step-indexed.** -/
def ircSemS (Δ Γ : List IrcTy) (M : IrcTm) (A : IrcTy) : Prop :=
  ∀ n δ γ, ircModOkS Δ n δ → ircEnvOk Γ n γ →
    ∀ r m, EvalC (ircC δ M) γ r m → m ≤ n → A.st.P (n - m) r

section
variable {Δ Γ : List IrcTy}

theorem ircSemS_mv {i : Nat} {A : IrcTy} (hi : Δ[i]? = some A) : ircSemS Δ Γ (.mv i) A :=
  fun n _ γ hδ _ r m hev hm => hδ i A hi n (Nat.le_refl n) γ trivial r m hev hm

theorem ircSemS_v {k : Nat} {A : IrcTy} (hk : Γ[k]? = some A) : ircSemS Δ Γ (.v k) A := by
  intro n δ γ _ hγ r m hev _
  rw [ircC_v] at hev
  obtain ⟨a, ha, hP⟩ := ircEnvOk_proj hk hγ
  cases hev.eval.det ha
  exact A.st.mono_le (Nat.sub_le n m) hP

theorem ircSemS_lam {A B : IrcTy} {M : IrcTm} (h : ircSemS Δ (A :: Γ) M B) :
    ircSemS Δ Γ (.lam A M) (.arr A B) := by
  intro n δ γ hδ hγ r m hev hm
  obtain rfl := hev.eval.det (ircLam_eval δ A M γ)
  intro j hj a ha r' k hk hkj
  obtain ⟨k', hk', rfl⟩ := ircClo_apply_inv hk
  have := h j δ (.fork γ a) (ircModOkS_mono (by omega) hδ)
    ⟨γ, a, rfl, ircEnvOk_mono (by omega) hγ, ha⟩ r' k' hk' (by omega)
  exact B.st.mono_le (by omega) this

theorem ircSemS_app {A B : IrcTy} {M N : IrcTm} (h1 : ircSemS Δ Γ M (.arr A B))
    (h2 : ircSemS Δ Γ N A) : ircSemS Δ Γ (.app M N) B := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_app] at hev
  cases hev with
  | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
    have hf := h1 n δ γ hδ hγ _ _ e1 (by omega)
    have ha := h2 n δ γ hδ hγ _ _ e2 (by omega)
    have := hf (n - n1 - n2) (by omega) _ (A.st.mono_le (by omega) ha) r _ e3 (by omega)
    exact B.st.mono_le (by omega) this

theorem ircSemS_pair {A B : IrcTy} {M N : IrcTm} (h1 : ircSemS Δ Γ M A)
    (h2 : ircSemS Δ Γ N B) : ircSemS Δ Γ (.pair M N) (.prod A B) := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_pair] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1
      cases g3
      cases e3
      have ha := h1 n δ γ hδ hγ _ _ g2 (by omega)
      have hb := h2 n δ γ hδ hγ _ _ e2 (by omega)
      exact ⟨_, _, rfl, A.st.mono_le (by omega) ha, B.st.mono_le (by omega) hb⟩

theorem ircSemS_fst {A B : IrcTy} {M : IrcTm} (h : ircSemS Δ Γ M (.prod A B)) :
    ircSemS Δ Γ (.fst M) A := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_fst] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨a, b, rfl, ha, _⟩ := h n δ γ hδ hγ _ _ e2 (by omega)
    cases e3.eval.det (fstT_eval a b)
    exact A.st.mono_le (by omega) ha

theorem ircSemS_snd {A B : IrcTy} {M : IrcTm} (h : ircSemS Δ Γ M (.prod A B)) :
    ircSemS Δ Γ (.snd M) B := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_snd] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    obtain ⟨a, b, rfl, _, hb⟩ := h n δ γ hδ hγ _ _ e2 (by omega)
    cases e3.eval.det (sndT_eval a b)
    exact B.st.mono_le (by omega) hb

theorem ircSemS_tru : ircSemS Δ Γ .tru .bool := by
  intro n δ γ _ _ r m hev _
  rw [ircC_tru] at hev
  cases hev
  exact .inl rfl

theorem ircSemS_fls : ircSemS Δ Γ .fls .bool := by
  intro n δ γ _ _ r m hev _
  rw [ircC_fls] at hev
  cases hev
  exact .inr rfl

theorem ircSemS_ite {C : IrcTy} {M N P : IrcTm} (hM : ircSemS Δ Γ M .bool)
    (hN : ircSemS Δ Γ N C) (hP : ircSemS Δ Γ P C) : ircSemS Δ Γ (.ite M N P) C := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_ite] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      have hb := hM n δ γ hδ hγ _ _ g2 (by omega)
      rcases hb with hb | hb
      · subst hb
        have g3' : EvalC (.fork (.fork (ircC δ P) (.fork .leaf (ircC δ N))) .leaf)
            (.stem .leaf) _ _ := g3
        cases g3' with
        | tstem g4 =>
          cases g4
          have := hN n δ γ hδ hγ _ _ e3 (by omega)
          exact C.st.mono_le (by omega) this
      · subst hb
        have g3' : EvalC (.fork (.fork (ircC δ P) (.fork .leaf (ircC δ N))) .leaf)
            .leaf _ _ := g3
        cases g3'
        have := hP n δ γ hδ hγ _ _ e3 (by omega)
        exact C.st.mono_le (by omega) this

theorem ircSemS_box {A : IrcTy} {M : IrcTm} (h : ircSemS Δ [] M A) :
    ircSemS Δ Γ (.box M) (.box A) := by
  intro n δ γ hδ _ r m hev hm
  rw [ircC_box] at hev
  cases hev
  intro j hj γ' _ r' k hk hkj
  exact h j δ γ' (ircModOkS_mono (by omega) hδ) trivial r' k hk hkj

theorem ircSemS_letbox {A C : IrcTy} {M N : IrcTm} (h1 : ircSemS Δ Γ M (.box A))
    (h2 : ircSemS (A :: Δ) Γ N C) : ircSemS Δ Γ (.letbox M N) C := by
  intro n δ γ hδ hγ r m hev hm
  rw [ircC_letbox] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1 with
    | s g1 g2 g3 =>
      cases g1
      cases e2.eval.det (idT_eval γ)
      have hc := h1 n δ γ hδ hγ _ _ g2 (by omega)
      cases g3.eval.det (ircBuild_eval δ _ (ircTmpl N))
      have := h2 _ (ircCons _ δ) γ (ircModOkS_cons (ircModOkS_mono (Nat.sub_le _ _) hδ) hc)
        (ircEnvOk_mono (Nat.sub_le _ _) hγ) r _ e3 (by omega)
      exact C.st.mono_le (by omega) this

theorem ircSemS_eqc {A : IrcTy} : ircSemS Δ Γ (.eqc A) (.arr (.box A) (.arr (.box A) .bool)) := by
  intro n δ γ _ _ r m hev _
  rw [ircC_eqc] at hev
  cases hev
  intro j _ c _ p k hk _
  intro j' _ d _ r' k' hk' _
  obtain ⟨p0, hp0, hs⟩ := eqT_spec c
  cases hk.eval.det hp0
  cases Classical.em (c = d) with
  | inl e => exact .inl (hk'.eval.det ((hs d).1 e))
  | inr e => exact .inr (hk'.eval.det ((hs d).2 e))

/-- **Intensional recursion is sound, by Löb induction on the index.** -/
theorem ircSemS_fix {A : IrcTy} {M : IrcTm} (h : ircSemS Δ [.box A] M A) :
    ircSemS Δ Γ (.fix A M) A := by
  intro n δ γ hδ _ r m hev hm
  have key : ∀ k, k ≤ n → (ircBoxS A.st).P k (ircC δ (.fix A M)) := by
    intro k
    induction k with
    | zero =>
      intro _ j hj γ' _ r' m' hev' hm'
      have := hev'.pos
      omega
    | succ k ih =>
      intro hk j hj γ' _ r' m' hev' hm'
      obtain ⟨m'', hm'', hlt⟩ := ircFix_unfoldC hev'
      have hT := ih (by omega)
      have := h (j - 1) δ (.fork .leaf (ircC δ (.fix A M))) (ircModOkS_mono (by omega) hδ)
        ⟨.leaf, _, rfl, trivial, (ircBoxS A.st).mono_le (by omega) hT⟩ r' m'' hm'' (by omega)
      exact A.st.mono_le (by omega) this
  exact key n (Nat.le_refl n) n (Nat.le_refl n) γ trivial r m hev hm

end

/-- **Soundness of the whole calculus**, `fix` included. -/
theorem IrcHas.semS {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A) :
    ircSemS Δ Γ M A := by
  induction h with
  | mv hi => exact ircSemS_mv hi
  | v hk => exact ircSemS_v hk
  | lam _ ih => exact ircSemS_lam ih
  | app _ _ ih1 ih2 => exact ircSemS_app ih1 ih2
  | pair _ _ ih1 ih2 => exact ircSemS_pair ih1 ih2
  | fst _ ih => exact ircSemS_fst ih
  | snd _ ih => exact ircSemS_snd ih
  | tru => exact ircSemS_tru
  | fls => exact ircSemS_fls
  | ite _ _ _ ih1 ih2 ih3 => exact ircSemS_ite ih1 ih2 ih3
  | box _ ih => exact ircSemS_box ih
  | letbox _ _ ih1 ih2 => exact ircSemS_letbox ih1 ih2
  | fix _ ih => exact ircSemS_fix ih
  | eqc => exact ircSemS_eqc

/-- **Adequacy.** A closed typed term that returns has a value inhabiting
its type at every index. -/
theorem ircStep_value {M : IrcTm} {A : IrcTy} (h : IrcHas [] [] M A) (δ : Nat → Tree)
    {γ r : Tree} (hev : Eval (ircC δ M) γ r) : ∀ n, A.st.P n r := by
  intro n
  obtain ⟨m, hm⟩ := hev.cost
  have := h.semS (n + m) δ γ (fun i B hi => by simp at hi) trivial r m hm (by omega)
  rwa [show n + m - m = n by omega] at this

/-- **Partial correctness at `Bool`.** -/
theorem ircStep_bool {M : IrcTm} (h : IrcHas [] [] M .bool) (δ : Nat → Tree) {γ r : Tree}
    (hev : Eval (ircC δ M) γ r) : r = tt ∨ r = ff :=
  ircStep_value h δ hev 0

/-! ## The modal axioms are realized -/

theorem ircGL_semS (A : IrcTy) :
    ircSemS [] [] (ircGLTm A) (.arr (.box (.arr (.box A) A)) (.box A)) :=
  (ircGL_typed A).semS

/-- **The Gödel–Löb axiom is realized**: the value of the GL term inhabits
`□(□A → A) → □A` at every index. -/
theorem ircGL_value (A : IrcTy) (δ : Nat → Tree) (γ : Tree) :
    ∃ g, Eval (ircC δ (ircGLTm A)) γ g ∧
      ∀ n, (IrcTy.arr (.box (.arr (.box A) A)) (.box A)).st.P n g :=
  ⟨_, ircLam_eval δ _ _ γ, ircStep_value (ircGL_typed A) δ (ircLam_eval δ _ _ γ)⟩

theorem ircT_semS (A : IrcTy) : ircSemS [] [] (ircTTm A) (.arr (.box A) A) :=
  (ircT_typed A).semS

theorem ircK_semS (A B : IrcTy) :
    ircSemS [] [] (ircKTm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) :=
  (ircK_typed A B).semS

theorem ircFour_semS (A : IrcTy) :
    ircSemS [] [] (ircFourTm A) (.arr (.box A) (.box (.box A))) :=
  (ircFour_typed A).semS

end TreeCalculus
