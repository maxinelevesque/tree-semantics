/-
# The total PER model of Kavvos's calculus without `fix`

Types of `IntRecSyntax` are read as partial equivalence relations on trees:
`Bool`, `→` and `×` as in `Tree.Programs`, and `□A` as the PER of codes,
`ircBoxPER`: a code is a tree that, run on any environment, returns an
inhabitant of `A`, and two codes are equal only when they are the same
tree. Modal variables range over codes, ordinary variables over values, and
a term means its compiled program `ircC δ M` (`IntRecCode`). Two terms are
semantically equal, `ircSemEq Δ Γ M N A`, when on related environments their
programs return related values.

**Fundamental lemma.** Every typed term without `fix` is semantically equal
to itself (`IrcHas.sem`): it terminates on every environment of its context
and respects the equality of every type. The proof goes through one
compatibility lemma per construct; `box` is compatible only with itself:
`box M` and `box N` are equal only when `M` and `N` compile to the same
program, and `IntRecIntens` shows that this congruence genuinely fails.

The equational theory, with the laws `□`-β and `→`-β, is in `IntRecEq`.

**Intensional recursion has no total model.** The `fix` rule is not sound
here, and cannot be for any choice of program: no code `x` of `□Bool` (in
this model) satisfies the unfolding of `fix z in Mneg` with `z := x`, where
`Mneg` is code-level negation (`ircTotal_no_fixpoint`); and the typed term
`fix z in Mneg : Bool` is not semantically equal to itself
(`ircTotal_fix_unsound`), since its program never returns
(`ircFixNeg_diverges`). `IntRecStep` gives the model in which `fix` is
sound.

* `ircBoxPER`, `IrcTy.per`, `ircEnvRel`, `ircModOk`, **`ircSemEq`**   the model
* `ircSemEq.symm`, `ircSemEq.trans`, compatibility lemmas `ircSem_*`
* **`IrcHas.sem`**                    the fundamental lemma, for terms without `fix`
* `ircT_sem`, `ircK_sem`, `ircFour_sem`   T, K and 4 are realized
* **`ircTotal_no_fixpoint`**, **`ircTotal_fix_unsound`**   no total reading of `fix`

Not proved here. Evaluation is call by value (arguments are run before the
call), while Kavvos's calculus is call by name; in this total model the two
agree on the laws proved, but nothing here is about divergent arguments.
-/
import TreeCalculus.IntRecCode

namespace TreeCalculus

open Tree

/-- **Codes**: the same tree on both sides, which returns related values on
every pair of environments. -/
def ircBoxPER (A : PER) : PER where
  rel := fun c c' => c = c' ∧ ∀ γ γ', ∃ r r', Eval c γ r ∧ Eval c γ' r' ∧ A.rel r r'
  symm := by
    rintro a b ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  trans := by
    rintro a b c ⟨rfl, h⟩ ⟨rfl, _⟩
    exact ⟨rfl, h⟩

/-- The meaning of a type. -/
def IrcTy.per : IrcTy → PER
  | .bool => boolPER
  | .arr A B => A.per.arrow B.per
  | .prod A B => A.per.prod B.per
  | .box A => ircBoxPER A.per

/-- Related environments for an ordinary context (newest variable on the
right of a fork). -/
def ircEnvRel : List IrcTy → Tree → Tree → Prop
  | [], _, _ => True
  | A :: Γ, γ, γ' => ∃ g a g' a', γ = .fork g a ∧ γ' = .fork g' a' ∧ ircEnvRel Γ g g' ∧ A.per.rel a a'

theorem ircEnvRel_symm : ∀ {Γ : List IrcTy} {γ γ' : Tree}, ircEnvRel Γ γ γ' → ircEnvRel Γ γ' γ
  | [], _, _, _ => trivial
  | A :: _, _, _, ⟨g, a, g', a', rfl, rfl, h, ha⟩ =>
    ⟨g', a', g, a, rfl, rfl, ircEnvRel_symm h, A.per.symm ha⟩

theorem ircEnvRel_trans : ∀ {Γ : List IrcTy} {γ γ' γ'' : Tree},
    ircEnvRel Γ γ γ' → ircEnvRel Γ γ' γ'' → ircEnvRel Γ γ γ''
  | [], _, _, _, _, _ => trivial
  | A :: _, _, _, _, ⟨g, a, g', a', rfl, rfl, h, ha⟩, ⟨g2, a2, g3, a3, e, rfl, h2, ha2⟩ => by
    cases e
    exact ⟨g, a, g3, a3, rfl, rfl, ircEnvRel_trans h h2, A.per.trans ha ha2⟩

theorem ircEnvRel_left {Γ : List IrcTy} {γ γ' : Tree} (h : ircEnvRel Γ γ γ') : ircEnvRel Γ γ γ :=
  ircEnvRel_trans h (ircEnvRel_symm h)

theorem ircEnvRel_proj : ∀ {Γ : List IrcTy} {k : Nat} {A : IrcTy} {γ γ' : Tree},
    Γ[k]? = some A → ircEnvRel Γ γ γ' →
    ∃ a a', Eval (ircProj k) γ a ∧ Eval (ircProj k) γ' a' ∧ A.per.rel a a'
  | [], _, _, _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, _, ha⟩ => by
    simp at hk
    subst hk
    exact ⟨a, a', ircProj_eval_zero g a, ircProj_eval_zero g' a', ha⟩
  | _ :: _, _ + 1, _, _, _, hk, ⟨_, _, _, _, rfl, rfl, h, _⟩ => by
    simp at hk
    obtain ⟨b, b', h1, h2, hb⟩ := ircEnvRel_proj hk h
    exact ⟨b, b', ircProj_eval_succ h1, ircProj_eval_succ h2, hb⟩

/-- Modal variables are filled with codes. -/
def ircModOk (Δ : List IrcTy) (δ : Nat → Tree) : Prop :=
  ∀ i A, Δ[i]? = some A → (ircBoxPER A.per).rel (δ i) (δ i)

theorem ircModOk_cons {Δ : List IrcTy} {δ : Nat → Tree} {A : IrcTy} {c : Tree}
    (h : ircModOk Δ δ) (hc : (ircBoxPER A.per).rel c c) : ircModOk (A :: Δ) (ircCons c δ) := by
  intro i B hi
  cases i with
  | zero =>
    simp at hi
    subst hi
    exact hc
  | succ j =>
    simp at hi
    exact h j B hi

/-- **Semantic equality** of two terms at a type. -/
def ircSemEq (Δ Γ : List IrcTy) (M N : IrcTm) (A : IrcTy) : Prop :=
  ∀ δ, ircModOk Δ δ → ∀ γ γ', ircEnvRel Γ γ γ' →
    ∃ r r', Eval (ircC δ M) γ r ∧ Eval (ircC δ N) γ' r' ∧ A.per.rel r r'

section
variable {Δ Γ : List IrcTy}

theorem ircSemEq.symm {M N : IrcTm} {A : IrcTy} (h : ircSemEq Δ Γ M N A) :
    ircSemEq Δ Γ N M A := by
  intro δ hδ γ γ' hγ
  obtain ⟨r, r', h1, h2, h3⟩ := h δ hδ γ' γ (ircEnvRel_symm hγ)
  exact ⟨r', r, h2, h1, A.per.symm h3⟩

theorem ircSemEq.trans {M N P : IrcTm} {A : IrcTy} (h1 : ircSemEq Δ Γ M N A)
    (h2 : ircSemEq Δ Γ N P A) : ircSemEq Δ Γ M P A := by
  intro δ hδ γ γ' hγ
  obtain ⟨r, s, e1, e2, e3⟩ := h1 δ hδ γ γ' hγ
  obtain ⟨s', t, f1, f2, f3⟩ := h2 δ hδ γ' γ' (ircEnvRel_trans (ircEnvRel_symm hγ) hγ)
  cases e2.det f1
  exact ⟨r, t, e1, f2, A.per.trans e3 f3⟩

/-! ## Compatibility lemmas -/

theorem ircSem_mv {i : Nat} {A : IrcTy} (hi : Δ[i]? = some A) :
    ircSemEq Δ Γ (.mv i) (.mv i) A := fun _ hδ γ γ' _ => (hδ i A hi).2 γ γ'

theorem ircSem_v {k : Nat} {A : IrcTy} (hk : Γ[k]? = some A) : ircSemEq Δ Γ (.v k) (.v k) A := by
  intro δ _ γ γ' hγ
  rw [ircC_v]
  exact ircEnvRel_proj hk hγ

theorem ircSem_lam {A B : IrcTy} {M N : IrcTm} (h : ircSemEq Δ (A :: Γ) M N B) :
    ircSemEq Δ Γ (.lam A M) (.lam A N) (.arr A B) := by
  intro δ hδ γ γ' hγ
  refine ⟨_, _, ircLam_eval δ A M γ, ircLam_eval δ A N γ', ?_⟩
  intro a a' ha
  obtain ⟨r, r', h1, h2, h3⟩ := h δ hδ (.fork γ a) (.fork γ' a') ⟨γ, a, γ', a', rfl, rfl, hγ, ha⟩
  exact ⟨r, r', ircClo_apply h1, ircClo_apply h2, h3⟩

theorem ircSem_app {A B : IrcTy} {M M' N N' : IrcTm} (h1 : ircSemEq Δ Γ M M' (.arr A B))
    (h2 : ircSemEq Δ Γ N N' A) : ircSemEq Δ Γ (.app M N) (.app M' N') B := by
  intro δ hδ γ γ' hγ
  obtain ⟨f, f', hf, hf', hff⟩ := h1 δ hδ γ γ' hγ
  obtain ⟨a, a', ha, ha', haa⟩ := h2 δ hδ γ γ' hγ
  obtain ⟨r, r', e1, e2, e3⟩ := hff a a' haa
  exact ⟨r, r', ircApp_eval hf ha e1, ircApp_eval hf' ha' e2, e3⟩

theorem ircSem_pair {A B : IrcTy} {M M' N N' : IrcTm} (h1 : ircSemEq Δ Γ M M' A)
    (h2 : ircSemEq Δ Γ N N' B) : ircSemEq Δ Γ (.pair M N) (.pair M' N') (.prod A B) := by
  intro δ hδ γ γ' hγ
  obtain ⟨a, a', ha, ha', haa⟩ := h1 δ hδ γ γ' hγ
  obtain ⟨b, b', hb, hb', hbb⟩ := h2 δ hδ γ γ' hγ
  exact ⟨_, _, ircPair_eval ha hb, ircPair_eval ha' hb', a, b, a', b', rfl, rfl, haa, hbb⟩

theorem ircSem_fst {A B : IrcTy} {M M' : IrcTm} (h : ircSemEq Δ Γ M M' (.prod A B)) :
    ircSemEq Δ Γ (.fst M) (.fst M') A := by
  intro δ hδ γ γ' hγ
  obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, ha, _⟩ := h δ hδ γ γ' hγ
  exact ⟨a, a', ircFst_eval hp, ircFst_eval hp', ha⟩

theorem ircSem_snd {A B : IrcTy} {M M' : IrcTm} (h : ircSemEq Δ Γ M M' (.prod A B)) :
    ircSemEq Δ Γ (.snd M) (.snd M') B := by
  intro δ hδ γ γ' hγ
  obtain ⟨p, p', hp, hp', a, b, a', b', rfl, rfl, _, hb⟩ := h δ hδ γ γ' hγ
  exact ⟨b, b', ircSnd_eval hp, ircSnd_eval hp', hb⟩

theorem ircTru_eval (δ : Nat → Tree) (γ : Tree) : Eval (ircC δ .tru) γ tt := by
  rw [ircC_tru]; exact Eval.k _ _

theorem ircFls_eval (δ : Nat → Tree) (γ : Tree) : Eval (ircC δ .fls) γ ff := by
  rw [ircC_fls]; exact Eval.k _ _

theorem ircSem_tru : ircSemEq Δ Γ .tru .tru .bool := fun δ _ γ γ' _ =>
  ⟨tt, tt, ircTru_eval δ γ, ircTru_eval δ γ', .inl ⟨rfl, rfl⟩⟩

theorem ircSem_fls : ircSemEq Δ Γ .fls .fls .bool := fun δ _ γ γ' _ =>
  ⟨ff, ff, ircFls_eval δ γ, ircFls_eval δ γ', .inr ⟨rfl, rfl⟩⟩

theorem ircSem_ite {C : IrcTy} {M M' N N' P P' : IrcTm} (hm : ircSemEq Δ Γ M M' .bool)
    (hn : ircSemEq Δ Γ N N' C) (hp : ircSemEq Δ Γ P P' C) :
    ircSemEq Δ Γ (.ite M N P) (.ite M' N' P') C := by
  intro δ hδ γ γ' hγ
  obtain ⟨b, b', hb, hb', hbb⟩ := hm δ hδ γ γ' hγ
  rcases hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨r, r', e1, e2, e3⟩ := hn δ hδ γ γ' hγ
    exact ⟨r, r', ircIteT_eval hb e1, ircIteT_eval hb' e2, e3⟩
  · obtain ⟨r, r', e1, e2, e3⟩ := hp δ hδ γ γ' hγ
    exact ⟨r, r', ircIteF_eval hb e1, ircIteF_eval hb' e2, e3⟩

/-- `box` is compatible with itself only: its value is the program. -/
theorem ircSem_box {A : IrcTy} {M : IrcTm} (h : ircSemEq Δ [] M M A) :
    ircSemEq Δ Γ (.box M) (.box M) (.box A) := by
  intro δ hδ γ γ' _
  exact ⟨ircC δ M, ircC δ M, ircBox_eval δ M γ, ircBox_eval δ M γ', rfl,
    fun γ1 γ2 => h δ hδ γ1 γ2 trivial⟩

theorem ircSem_letbox {A C : IrcTy} {M M' N N' : IrcTm} (h1 : ircSemEq Δ Γ M M' (.box A))
    (h2 : ircSemEq (A :: Δ) Γ N N' C) : ircSemEq Δ Γ (.letbox M N) (.letbox M' N') C := by
  intro δ hδ γ γ' hγ
  obtain ⟨c, c', hc, hc', e, hrun⟩ := h1 δ hδ γ γ' hγ
  subst e
  obtain ⟨r, r', e1, e2, e3⟩ := h2 (ircCons c δ) (ircModOk_cons hδ ⟨rfl, hrun⟩) γ γ' hγ
  exact ⟨r, r', ircLetbox_eval hc e1, ircLetbox_eval hc' e2, e3⟩

/-- Equality of code is a map `□A → □A → Bool`. -/
theorem ircEqT_rel (A : PER) :
    ((ircBoxPER A).arrow ((ircBoxPER A).arrow boolPER)).rel eqT eqT := by
  rintro a a' ⟨h, _⟩
  subst h
  obtain ⟨p, hp, hs⟩ := eqT_spec a
  refine ⟨p, p, hp, hp, ?_⟩
  rintro b b' ⟨h, _⟩
  subst h
  cases Classical.em (a = b) with
  | inl e => exact ⟨tt, tt, (hs b).1 e, (hs b).1 e, .inl ⟨rfl, rfl⟩⟩
  | inr e => exact ⟨ff, ff, (hs b).2 e, (hs b).2 e, .inr ⟨rfl, rfl⟩⟩

theorem ircSem_eqc {A : IrcTy} :
    ircSemEq Δ Γ (.eqc A) (.eqc A) (.arr (.box A) (.arr (.box A) .bool)) := fun δ _ γ γ' _ =>
  ⟨eqT, eqT, ircEqc_eval δ A γ, ircEqc_eval δ A γ', ircEqT_rel A.per⟩

end

/-- **The fundamental lemma.** A typed term without `fix` is semantically
equal to itself. -/
theorem IrcHas.sem {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A)
    (hf : M.fixFree = true) : ircSemEq Δ Γ M M A := by
  induction h with
  | mv hi => exact ircSem_mv hi
  | v hk => exact ircSem_v hk
  | lam _ ih => exact ircSem_lam (ih hf)
  | app _ _ ih1 ih2 =>
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    exact ircSem_app (ih1 hf.1) (ih2 hf.2)
  | pair _ _ ih1 ih2 =>
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    exact ircSem_pair (ih1 hf.1) (ih2 hf.2)
  | fst _ ih => exact ircSem_fst (ih hf)
  | snd _ ih => exact ircSem_snd (ih hf)
  | tru => exact ircSem_tru
  | fls => exact ircSem_fls
  | ite _ _ _ ih1 ih2 ih3 =>
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    exact ircSem_ite (ih1 hf.1.1) (ih2 hf.1.2) (ih3 hf.2)
  | box _ ih => exact ircSem_box (ih hf)
  | letbox _ _ ih1 ih2 =>
    simp only [IrcTm.fixFree, Bool.and_eq_true] at hf
    exact ircSem_letbox (ih1 hf.1) (ih2 hf.2)
  | fix _ _ => simp [IrcTm.fixFree] at hf
  | eqc => exact ircSem_eqc

/-- **Termination.** A closed typed term without `fix` has a value of its
type. -/
theorem IrcHas.terminates {M : IrcTm} {A : IrcTy} (h : IrcHas [] [] M A) (hf : M.fixFree = true)
    (δ : Nat → Tree) (γ : Tree) : ∃ r, Eval (ircC δ M) γ r ∧ A.per.rel r r := by
  obtain ⟨r, r', h1, h2, h3⟩ := h.sem hf δ (fun i A hi => by simp at hi) γ γ trivial
  cases h1.det h2
  exact ⟨r, h1, h3⟩

/-! ## T, K and 4 are realized -/

theorem ircT_sem (A : IrcTy) : ircSemEq [] [] (ircTTm A) (ircTTm A) (.arr (.box A) A) :=
  (ircT_typed A).sem rfl

theorem ircK_sem (A B : IrcTy) : ircSemEq [] [] (ircKTm A B) (ircKTm A B)
    (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) :=
  (ircK_typed A B).sem rfl

theorem ircFour_sem (A : IrcTy) :
    ircSemEq [] [] (ircFourTm A) (ircFourTm A) (.arr (.box A) (.box (.box A))) :=
  (ircFour_typed A).sem rfl

/-! ## No total reading of intensional recursion -/

/-- **No code of `□Bool` is a fixed point of code-level negation.** For every
code `x` of the total model, the unfolding `fix z in Mneg = Mneg[x/z]` fails
on the environment `[z := x]`: whatever tree interprets `fix z in Mneg`,
the total model cannot validate its unfolding. -/
theorem ircTotal_no_fixpoint (δ : Nat → Tree) (x : Tree) (hx : (ircBoxPER boolPER).rel x x) :
    ¬ (∀ γ r, Eval x γ r ↔ Eval (ircC δ ircNegTm) (.fork .leaf x) r) := by
  intro hfix
  obtain ⟨_, hrun⟩ := hx
  obtain ⟨b, _, hb, _, hbool⟩ := hrun (.fork .leaf x) (.fork .leaf x)
  have hs : Eval (ircC δ (.letbox (.v 0) (.mv 0))) (.fork .leaf x) b :=
    ircLetbox_eval (by rw [ircC_v]; exact ircProj_eval_zero .leaf x) hb
  rcases hbool with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have h := (hfix (.fork .leaf x) _).mpr (ircIteT_eval (P := .tru) hs (ircFls_eval δ _))
    cases hb.det h
  · have h := (hfix (.fork .leaf x) _).mpr (ircIteF_eval (N := .fls) hs (ircTru_eval δ _))
    cases hb.det h

/-- **The `fix` rule is unsound in the total model**: `fix z in Mneg : Bool`
is typed, and not semantically equal to itself. -/
theorem ircTotal_fix_unsound :
    IrcHas [] [] (.fix .bool ircNegTm) .bool
      ∧ ¬ ircSemEq [] [] (.fix .bool ircNegTm) (.fix .bool ircNegTm) .bool := by
  refine ⟨.fix ircNeg_typed, fun h => ?_⟩
  obtain ⟨r, _, hr, _, _⟩ := h (fun _ => .leaf) (fun i A hi => by simp at hi) .leaf .leaf trivial
  exact ircFixNeg_diverges _ _ _ hr

end TreeCalculus
