/-
# Recursive beta-box equations, Boolean observations, and the CBV boundary

**`irbBetaBox`** validates the syntactic beta-box equation in both directed
logical relations, with no fix-free hypothesis. **`irbIteTru`** and
**`irbIteFls`** likewise permit recursion in either branch. `irbBoth` records
the two simulations; the compatibility lemmas cover lambda, application,
products, conditionals and let-box. **`irbFix_unfold_binary`** relates the
compiled recursive program to its body on the environment containing its
own code, in both directions. Its right-hand side is a tree computation,
not the syntactically substituted source term.

**`irbClosed_results`** gives termination and related results at every index
for a closed binary approximation. At Boolean type **`irbClosed_bool`**
gives exactly the same Boolean result. **`irbUnrestrictedBeta_fails`** is a
closed, typed counterexample: `(lambda b. true) (fix z in Mneg)` diverges,
while its syntactic beta contractum is `true`. This formalizes the boundary
between this compiler and Kavvos's call-by-name beta rule (arXiv:1703.01288,
Figure 2). **`irbBoxCong_fails`** preserves the distinction between related
functions and literally equal codes. **`irbRel_not_transitive`** exhibits
three functions showing why the finite-index directed relation is not a PER.

Not proved here. No transitivity theorem for the induced term relation,
unrestricted ordinary beta, general syntactic fix-unfolding
semantic equation, compiler for call by name, or FairBot term is claimed.
These results are a binary model of typing and specified recursive CBV
laws, not a model of full iPCF's equational theory.
-/
import TreeCalculus.IntRecBin
import TreeCalculus.IntRecIntens

namespace TreeCalculus

open Tree

/-- Two directed logical simulations. No finite-index PER claim is implicit. -/
def irbBoth (Δ Γ : List IrcTy) (M N : IrcTm) (A : IrcTy) : Prop :=
  irbSem Δ Γ M N A ∧ irbSem Δ Γ N M A

theorem irbBoth_refl {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) : irbBoth Δ Γ M M A :=
  ⟨irbFundamental h, irbFundamental h⟩

theorem irbBoth_symm {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (h : irbBoth Δ Γ M N A) : irbBoth Δ Γ N M A := ⟨h.2, h.1⟩

theorem irbBoth_lam {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm}
    (h : irbBoth Δ (A :: Γ) M N B) : irbBoth Δ Γ (.lam A M) (.lam A N) (.arr A B) :=
  ⟨irbSem_lam h.1, irbSem_lam h.2⟩

theorem irbBoth_app {Δ Γ : List IrcTy} {A B : IrcTy} {M M' N N' : IrcTm}
    (h : irbBoth Δ Γ M M' (.arr A B)) (h' : irbBoth Δ Γ N N' A) :
    irbBoth Δ Γ (.app M N) (.app M' N') B :=
  ⟨irbSem_app h.1 h'.1, irbSem_app h.2 h'.2⟩

theorem irbBoth_pair {Δ Γ : List IrcTy} {A B : IrcTy} {M M' N N' : IrcTm}
    (h : irbBoth Δ Γ M M' A) (h' : irbBoth Δ Γ N N' B) :
    irbBoth Δ Γ (.pair M N) (.pair M' N') (.prod A B) :=
  ⟨irbSem_pair h.1 h'.1, irbSem_pair h.2 h'.2⟩

theorem irbBoth_fst {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm}
    (h : irbBoth Δ Γ M N (.prod A B)) : irbBoth Δ Γ (.fst M) (.fst N) A :=
  ⟨irbSem_fst h.1, irbSem_fst h.2⟩

theorem irbBoth_snd {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm}
    (h : irbBoth Δ Γ M N (.prod A B)) : irbBoth Δ Γ (.snd M) (.snd N) B :=
  ⟨irbSem_snd h.1, irbSem_snd h.2⟩

theorem irbBoth_ite {Δ Γ : List IrcTy} {C : IrcTy} {M M' N N' P P' : IrcTm}
    (h : irbBoth Δ Γ M M' .bool) (h' : irbBoth Δ Γ N N' C) (h'' : irbBoth Δ Γ P P' C) :
    irbBoth Δ Γ (.ite M N P) (.ite M' N' P') C :=
  ⟨irbSem_ite h.1 h'.1 h''.1, irbSem_ite h.2 h'.2 h''.2⟩

theorem irbBoth_letbox {Δ Γ : List IrcTy} {A C : IrcTy} {M M' N N' : IrcTm}
    (h : irbBoth Δ Γ M M' (.box A)) (h' : irbBoth (A :: Δ) Γ N N' C) :
    irbBoth Δ Γ (.letbox M N) (.letbox M' N') C :=
  ⟨irbSem_letbox h.1 h'.1, irbSem_letbox h.2 h'.2⟩

/-- Replacing the right-hand program by one with exactly the same evaluations. -/
theorem irbSem_exact_right {Δ Γ : List IrcTy} {M N P : IrcTm} {A : IrcTy}
    (h : irbSem Δ Γ M N A)
    (he : ∀ δ γ r, Eval (ircC δ N) γ r ↔ Eval (ircC δ P) γ r) :
    irbSem Δ Γ M P A := by
  intro n δ γ γ' hδ hγ r m hev hm
  obtain ⟨s, hs, hrs⟩ := h n δ γ γ' hδ hγ r m hev hm
  exact ⟨s, (he δ γ' s).mp hs, hrs⟩

/-- Exact evaluation equations lift to both simulations when both sides type. -/
theorem irbExact_equation {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ Γ M A) (hN : IrcHas Δ Γ N A)
    (he : ∀ δ γ r, Eval (ircC δ M) γ r ↔ Eval (ircC δ N) γ r) :
    irbBoth Δ Γ M N A :=
  ⟨irbSem_exact_right (irbFundamental hM) he,
    irbSem_exact_right (irbFundamental hN) (fun δ γ r => (he δ γ r).symm)⟩

/-- **Syntactic beta-box**, including recursion in both parts. -/
theorem irbBetaBox {Δ Γ : List IrcTy} {M N : IrcTm} {A B : IrcTy}
    (hM : IrcHas Δ [] M A) (hN : IrcHas (A :: Δ) Γ N B) :
    irbBoth Δ Γ (.letbox (.box M) N) (N.msubst (ircMInst M)) B :=
  irbExact_equation (.letbox (.box hM) hN) (irbBetaBox_typed hM hN)
    (fun δ γ r => ircBetaBox_exact δ M N γ r)

/-- Exact selection of the true branch, regardless of either branch's recursion. -/
theorem irbIteTru_exact (δ : Nat → Tree) (N P : IrcTm) (γ r : Tree) :
    Eval (ircC δ (.ite .tru N P)) γ r ↔ Eval (ircC δ N) γ r := by
  constructor
  · intro h
    rw [ircC_ite] at h
    cases h with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (ircTru_eval δ γ)
        cases e2.det (idT_eval γ)
        cases g3 with
        | tstem g4 => cases g4; exact e3
  · exact ircIteT_eval (ircTru_eval δ γ)

/-- Exact selection of the false branch. -/
theorem irbIteFls_exact (δ : Nat → Tree) (N P : IrcTm) (γ r : Tree) :
    Eval (ircC δ (.ite .fls N P)) γ r ↔ Eval (ircC δ P) γ r := by
  constructor
  · intro h
    rw [ircC_ite] at h
    cases h with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (ircFls_eval δ γ)
        cases e2.det (idT_eval γ)
        cases g3
        exact e3
  · exact ircIteF_eval (ircFls_eval δ γ)

/-- **The true-conditional equation**, with arbitrary recursive branches. -/
theorem irbIteTru {Δ Γ : List IrcTy} {N P : IrcTm} {A : IrcTy}
    (hN : IrcHas Δ Γ N A) (hP : IrcHas Δ Γ P A) :
    irbBoth Δ Γ (.ite .tru N P) N A :=
  irbExact_equation (.ite .tru hN hP) hN (fun δ γ r => irbIteTru_exact δ N P γ r)

/-- **The false-conditional equation**, with arbitrary recursive branches. -/
theorem irbIteFls {Δ Γ : List IrcTy} {N P : IrcTm} {A : IrcTy}
    (hN : IrcHas Δ Γ N A) (hP : IrcHas Δ Γ P A) :
    irbBoth Δ Γ (.ite .fls N P) P A :=
  irbExact_equation (.ite .fls hN hP) hP (fun δ γ r => irbIteFls_exact δ N P γ r)

/-- **Binary compiled unfolding**, not an equation of syntactically substituted terms. -/
theorem irbFix_unfold_binary {Δ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ [.box A] M A) (n : Nat) (δ : Nat → Tree) (hδ : irbMod Δ n δ)
    (γ : Tree) :
    irbRun (irbRel A) n (ircC δ (.fix A M)) γ
      (ircC δ M) (.fork .leaf (ircC δ (.fix A M))) ∧
    irbRun (irbRel A) n (ircC δ M) (.fork .leaf (ircC δ (.fix A M)))
      (ircC δ (.fix A M)) γ := by
  have hc := irbFix_code (irbFundamental hM) n δ hδ
  constructor
  · intro r m hev hm
    obtain ⟨s, hs, hrs⟩ := hc.2 n (Nat.le_refl n) γ γ r m hev hm
    exact ⟨s, ircFix_unfold.mp hs, hrs⟩
  · intro r m hev hm
    obtain ⟨s, hs, hrs⟩ := irbFundamental hM n δ
      (.fork .leaf (ircC δ (.fix A M))) (.fork .leaf (ircC δ (.fix A M))) hδ
      ⟨.leaf, _, .leaf, _, rfl, rfl, trivial, hc⟩ r m hev hm
    exact ⟨s, ircFix_unfold.mpr hs, hrs⟩

/-- **Closed simulation preserves termination and gives related values at all indices.** -/
theorem irbClosed_results {M N : IrcTm} {A : IrcTy} (h : irbSem [] [] M N A)
    (δ : Nat → Tree) {γ r : Tree} (hev : Eval (ircC δ M) γ r) (γ' : Tree) :
    ∃ s, Eval (ircC δ N) γ' s ∧ ∀ n, irbRel A n r s := by
  obtain ⟨m, hm⟩ := hev.cost
  obtain ⟨s, hs, _⟩ := h m δ γ γ' (by intro i B hi; simp at hi) trivial r m hm (Nat.le_refl m)
  refine ⟨s, hs, ?_⟩
  intro n
  obtain ⟨t, ht, hrt⟩ := h (n + m) δ γ γ' (by intro i B hi; simp at hi) trivial r m hm (by omega)
  cases ht.det hs
  simpa using hrt

/-- **At closed Boolean terms, simulation preserves the exact result.** -/
theorem irbClosed_bool {M N : IrcTm} (h : irbSem [] [] M N .bool)
    (δ : Nat → Tree) {γ r : Tree} (hev : Eval (ircC δ M) γ r) (γ' : Tree) :
    Eval (ircC δ N) γ' r := by
  obtain ⟨s, hs, hrs⟩ := irbClosed_results h δ hev γ'
  rcases hrs 0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · exact hs

/-- The binary interpretation separates the two Boolean constants. -/
theorem irbBooleans_distinct : ¬ irbSem [] [] .tru .fls .bool := by
  intro h
  have he := irbClosed_bool h (fun _ => .leaf) (ircTru_eval _ .leaf) .leaf
  have e := he.det (ircFls_eval _ .leaf)
  exact (by decide : tt ≠ ff) e

/-- The closed call-by-value beta redex with a divergent argument. -/
def irbCBVRedex : IrcTm := .app (.lam .bool .tru) (.fix .bool ircNegTm)

theorem irbCBVRedex_typed : IrcHas [] [] irbCBVRedex .bool :=
  .app (.lam .tru) (.fix ircNeg_typed)

theorem irbCBVRedex_diverges (δ : Nat → Tree) (γ r : Tree) :
    ¬ Eval (ircC δ irbCBVRedex) γ r := by
  intro h
  obtain ⟨a, ha, _⟩ := ircBetaLam_sem.mp h
  exact ircFixNeg_diverges δ γ a ha

/-- **Unrestricted syntactic beta fails** for this compiler and binary relation. -/
theorem irbUnrestrictedBeta_fails :
    IrcHas [] [] irbCBVRedex .bool ∧ IrcHas [] [] .tru .bool ∧
      ¬ irbBoth [] [] irbCBVRedex .tru .bool := by
  refine ⟨irbCBVRedex_typed, .tru, ?_⟩
  intro h
  exact irbCBVRedex_diverges (fun _ => .leaf) .leaf tt
    (irbClosed_bool h.2 (fun _ => .leaf) (ircTru_eval _ .leaf) .leaf)

/-- Related functions need not have identical code. -/
theorem irbFunctions_related : irbSem [] [] ircM1 ircM2 (.arr .bool .bool) := by
  apply irbSem_lam
  intro n δ γ γ' _ hγ r m hev hm
  obtain ⟨g, a, g', a', rfl, rfl, _, ha⟩ := hγ
  rw [ircC_v] at hev
  cases hev.eval.det (ircProj_eval_zero g a)
  have h0 : Eval (ircC δ (.v 0)) (.fork g' a') a' := by
    rw [ircC_v]; exact ircProj_eval_zero g' a'
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨tt, ircIteT_eval h0 (ircTru_eval δ _), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨ff, ircIteF_eval h0 (ircFls_eval δ _), .inr ⟨rfl, rfl⟩⟩

/-- **Box congruence fails** even for related closed, typed functions. -/
theorem irbBoxCong_fails :
    ¬ irbSem [] [] (.box ircM1) (.box ircM2) (.box (.arr .bool .bool)) := by
  intro h
  obtain ⟨s, hs, hrs⟩ := irbClosed_results h (fun _ => .leaf) (ircBox_eval _ ircM1 .leaf) .leaf
  have he := hs.det (ircBox_eval _ ircM2 .leaf)
  subst he
  exact ircCode12_ne _ (hrs 0).1

/-- A total constant-true function with more than one evaluation step. -/
def irbSlowTrue : Tree := .fork (.stem (.fork .leaf idT)) (.fork .leaf tt)

theorem irbSlowTrue_eval (a : Tree) : Eval irbSlowTrue a tt :=
  Eval.s (Eval.k _ _) (Eval.k _ _) (idT_eval tt)

/-- Every run of the delayed constant uses at least four steps. -/
theorem irbSlowTrue_cost {a r : Tree} {m : Nat} (h : EvalC irbSlowTrue a r m) : 4 ≤ m := by
  cases h with
  | s h1 h2 h3 =>
    have := h1.pos
    have := h2.pos
    have := h3.pos
    omega

/-- **Finite-index directed simulation is not transitive**: the middle
constant-true function is too slow to be observed at index one. -/
theorem irbRel_not_transitive :
    ∃ f g h : Tree,
      irbRel (.arr .bool .bool) 1 f g ∧ irbRel (.arr .bool .bool) 1 g h ∧
        ¬ irbRel (.arr .bool .bool) 1 f h := by
  refine ⟨.fork .leaf tt, irbSlowTrue, .fork .leaf ff, ?_, ?_, ?_⟩
  · intro j hj a a' _ r m hev hm
    cases hev
    exact ⟨tt, irbSlowTrue_eval a', .inl ⟨rfl, rfl⟩⟩
  · intro j hj a a' _ r m hev hm
    have := irbSlowTrue_cost hev
    omega
  · intro h
    obtain ⟨s, hs, hrs⟩ := h 1 (Nat.le_refl 1) tt tt (.inl ⟨rfl, rfl⟩)
      tt 1 (EvalC.k tt tt) (Nat.le_refl 1)
    cases hs.det (Eval.k ff tt)
    rcases hrs with ⟨_, hbad⟩ | ⟨hbad, _⟩
    · exact (by decide : ff ≠ tt) hbad
    · exact (by decide : tt ≠ ff) hbad

end TreeCalculus
