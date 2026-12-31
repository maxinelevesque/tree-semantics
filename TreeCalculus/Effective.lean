import TreeCalculus.Machine

namespace TreeCalculus

universe u v

/-! ## Every number is the code of a tree; coding and decoding are programs -/

theorem exists_pr : ∀ p, 0 < p → ∃ a b, pr a b = p ∧ a < p ∧ b < p
  | p, hp => by
    cases Nat.mod_two_eq_zero_or_one p with
    | inr hodd =>
      exact ⟨0, p / 2, by show 2 * (p / 2) + 1 = p; omega, hp, by omega⟩
    | inl heven =>
      have hpos : 0 < p / 2 := by omega
      obtain ⟨a, b, h, ha, hb⟩ := exists_pr (p / 2) hpos
      exact ⟨a + 1, b, by show 2 * pr a b = p; rw [h]; omega, by omega, by omega⟩
termination_by p => p
decreasing_by omega

namespace Tree
open Expr

/-- **Every number is the code of a tree.** With injectivity, coding is a
bijection between trees and numbers. -/
theorem code_surjective : ∀ n, ∃ T : Tree, code T = n
  | n => by
    cases Nat.eq_zero_or_pos n with
    | inl h0 => exact ⟨leaf, h0.symm⟩
    | inr hpos =>
      cases Nat.mod_two_eq_zero_or_one n with
      | inr hodd =>
        obtain ⟨T, hT⟩ := code_surjective (n / 2)
        exact ⟨stem T, by show 2 * code T + 1 = n; rw [hT]; omega⟩
      | inl heven =>
        have hp : 0 < n / 2 := by omega
        obtain ⟨a, b, hab, ha, hb⟩ := exists_pr (n / 2) hp
        obtain ⟨Ta, hTa⟩ := code_surjective a
        obtain ⟨Tb, hTb⟩ := code_surjective b
        exact ⟨fork Ta Tb, by show 2 * pr (code Ta) (code Tb) = n; rw [hTa, hTb, hab]; omega⟩
termination_by n => n
decreasing_by all_goals omega

/-- A binary partial recursive function as a curried tree on numerals. -/
theorem binary_tree (c : PRec) : ∃ t : Tree, ∀ a, ∃ ta, Eval t (num a) ta
    ∧ ∀ b r, c.Ev [a, b] r → Eval ta (num b) (num r) := by
  obtain ⟨t0, ht0⟩ := prec_representable c
  let body : Expr (Option (Option Empty)) :=
    .app (.const t0) (consE (.var (some none)) (consE (.var none) (.const leaf)))
  refine ⟨lam ρ0 (abs body), fun a => ⟨lam (ext ρ0 (num a)) body, lam_spec (lam_ev _ _), ?_⟩⟩
  intro b r h
  exact lam_spec (Ev.app (.const _)
    (consE_ev (Ev.var (some none)) (consE_ev (Ev.var none) (.const leaf))) (ht0 [a, b] r h))

/-- **Quote.** A tree that maps every tree to the numeral of its code. -/
theorem exists_quote : ∃ q : Tree, ∀ T, Eval q T (num (code T)) := by
  obtain ⟨bT, hbT, -⟩ := partrec_tree_fn PRec.stemP
  obtain ⟨cT, hcT⟩ := binary_tree PRec.forkP
  obtain ⟨q, h0, h1, h2⟩ := cata leaf bT cT
  refine ⟨q, fun T => ?_⟩
  induction T with
  | leaf => exact h0
  | stem t ih => exact h1 t _ _ ih ((hbT _ _).mp (PRec.stemP_ev _))
  | fork t u iht ihu =>
    obtain ⟨ta, hta, hta'⟩ := hcT (code t)
    exact h2 t u _ _ ta _ iht ihu hta (hta' _ _ (PRec.forkP_ev _ _))

theorem num_pos {N : Nat} (h : 0 < N) : num N = stem (num (N - 1)) := by
  cases N with
  | zero => omega
  | succ n => rfl

/-- **Unquote.** A tree that maps the numeral of a code back to the tree. -/
theorem exists_unquote : ∃ unq : Tree, ∀ T, Eval unq (num (code T)) T := by
  obtain ⟨aPar, haPar, -⟩ := partrec_tree_fn PRec.parP
  obtain ⟨aHalf, haHalf, -⟩ := partrec_tree_fn PRec.halfP
  obtain ⟨aL, haL, -⟩ := partrec_tree_fn (PRec.c1 PRec.unLP PRec.halfP)
  obtain ⟨aR, haR, -⟩ := partrec_tree_fn (PRec.c1 PRec.unRP PRec.halfP)
  have hPar : ∀ n, Eval aPar (num n) (num (n % 2)) := fun n => (haPar _ _).mp (PRec.parP_ev n)
  have hHalf : ∀ n, Eval aHalf (num n) (num (n / 2)) := fun n => (haHalf _ _).mp (PRec.halfP_ev n)
  have hL : ∀ n, Eval aL (num n) (num (dL n)) := fun n =>
    (haL _ _).mp (PRec.c1_ev (PRec.halfP_ev n) (PRec.unLP_ev _))
  have hR : ∀ n, Eval aR (num n) (num (dR n)) := fun n =>
    (haR _ _).mp (PRec.c1_ev (PRec.halfP_ev n) (PRec.unRP_ev _))
  -- contexts: C4, D4 : [n'', n', n, self];  B3 : [n', n, self];  body : [n, self]
  let C4 : Expr (Option (Option (Option (Option Empty)))) :=
    consE (.app (.var (some (some (some none)))) (.app (.const aL) (.var none)))
      (.app (.var (some (some (some none)))) (.app (.const aR) (.var none)))
  let D4 : Expr (Option (Option (Option (Option Empty)))) :=
    .app (.const leaf) (.app (.var (some (some (some none)))) (.app (.const aHalf) (.var none)))
  let B3 : Expr (Option (Option (Option Empty))) :=
    .app (.app (tri (abs C4) (.app (.const (stem leaf)) (abs D4)) (.const leaf))
      (.app (.const aPar) (.var none))) (.var none)
  let body : Expr (Option (Option Empty)) :=
    .app (.app (tri (.const (fork leaf leaf)) (.app (.const (stem leaf)) (abs B3)) (.const leaf))
      (.var none)) (.var none)
  obtain ⟨unq, hunq⟩ := second_recursion (lam ρ0 (abs body))
  have hFx : Eval (lam ρ0 (abs body)) unq (lam (ext ρ0 unq) body) := lam_spec (lam_ev _ _)
  have unfold : ∀ n r, Ev (ext (ext ρ0 unq) n) body r → Eval unq n r :=
    fun n r h => (hunq _ hFx n r).mpr (lam_spec h)
  -- the common prefix for a nonzero numeral: reach the closure of `B3` and run it
  have pos : ∀ N r, 0 < N → Ev (ext (ext (ext ρ0 unq) (num N)) (num N)) B3 r →
      Eval unq (num N) r := by
    intro N r hN hB
    apply unfold
    refine Ev.app (Ev.app (tri_ev (.const _) (Ev.app (.const _) (lam_ev _ B3) (Eval.stem _ _))
      (.const _)) (Ev.var none) ?_) (Ev.var none) (lam_spec hB)
    show Eval _ (num N) _
    rw [num_pos hN]
    exact Eval.tstem (Eval.k _ _)
  refine ⟨unq, fun T => ?_⟩
  induction T with
  | leaf =>
    exact unfold _ _ (Ev.app (Ev.app (tri_ev (.const _)
      (Ev.app (.const _) (lam_ev _ B3) (Eval.stem _ _)) (.const _)) (Ev.var none)
      (Eval.tleaf _ _ _)) (Ev.var none) (Eval.k _ _))
  | stem t ih =>
    have hN : 0 < code (stem t) := Nat.pos_of_ne_zero (code_stem_ne t)
    apply pos _ _ hN
    have hp : Eval aPar (num (code (stem t))) (stem leaf) := by
      have := hPar (code (stem t))
      rwa [par_stem] at this
    have hh : Eval aHalf (num (code (stem t))) (num (code t)) := by
      have := hHalf (code (stem t))
      rwa [half_stem] at this
    exact Ev.app (Ev.app (tri_ev (lam_ev _ C4) (Ev.app (.const _) (lam_ev _ D4) (Eval.stem _ _))
        (.const _)) (Ev.app (.const _) (Ev.var none) hp) (Eval.tstem (Eval.k _ _)))
      (Ev.var none)
      (lam_spec (Ev.app (.const _)
        (Ev.app (Ev.var (some (some (some none)))) (Ev.app (.const _) (Ev.var none) hh) ih)
        (Eval.leaf _)))
  | fork t u iht ihu =>
    have hN : 0 < code (fork t u) := Nat.pos_of_ne_zero (code_fork_ne t u)
    apply pos _ _ hN
    have hp : Eval aPar (num (code (fork t u))) leaf := by
      have := hPar (code (fork t u))
      rwa [par_fork] at this
    have hl : Eval aL (num (code (fork t u))) (num (code t)) := by
      have := hL (code (fork t u))
      rwa [dL_fork] at this
    have hr : Eval aR (num (code (fork t u))) (num (code u)) := by
      have := hR (code (fork t u))
      rwa [dR_fork] at this
    exact Ev.app (Ev.app (tri_ev (lam_ev _ C4) (Ev.app (.const _) (lam_ev _ D4) (Eval.stem _ _))
        (.const _)) (Ev.app (.const _) (Ev.var none) hp) (Eval.tleaf _ _ _))
      (Ev.var none)
      (lam_spec (consE_ev
        (Ev.app (Ev.var (some (some (some none)))) (Ev.app (.const _) (Ev.var none) hl) iht)
        (Ev.app (Ev.var (some (some (some none)))) (Ev.app (.const _) (Ev.var none) hr) ihu)))

end Tree


/-! ## Kleene's first algebra on the numbers

Application on numbers is the partial recursive function `evalP`. It is a
universal function for the partial recursive functions, it has the
parametrization property, and it is the tree calculus transported along the
coding. Its realizability tripos is the tripos of the tree calculus. -/

namespace Tree
open Expr

/-- Application on the numbers: a fixed partial recursive function of the
index and the argument. -/
def KNat (n m r : Nat) : Prop := evalP.Ev [n, m] r

/-- The algebra on numbers is the tree calculus, transported along coding. -/
theorem knat_code (a b : Tree) (n : Nat) :
    KNat (code a) (code b) n ↔ ∃ r, n = code r ∧ Eval a b r := app_partrec_iff a b n

/-- Application on numbers is a partial function. -/
theorem KNat.det {n m r r' : Nat} (h : KNat n m r) (h' : KNat n m r') : r = r' :=
  PRec.Ev.det h h'

/-- Unquoting is exact: on the numeral of `n` it returns the tree coded by
`n` and nothing else. -/
theorem unquote_exact {unq : Tree} (hunq : ∀ T, Eval unq (num (code T)) T) (n : Nat) (R : Tree) :
    Eval unq (num n) R ↔ code R = n := by
  constructor
  · intro h
    obtain ⟨T, rfl⟩ := code_surjective n
    rw [h.det (hunq T)]
  · rintro rfl
    exact hunq R

/-- On codes, application on numbers is tree application, with the value
given as a code. -/
theorem knat_code_eval (a b r : Tree) : KNat (code a) (code b) (code r) ↔ Eval a b r := by
  rw [knat_code]
  exact ⟨fun ⟨r', e, h⟩ => code_injective _ _ e ▸ h, fun h => ⟨r, rfl, h⟩⟩

/-- **Enumeration, exactly.** Every partial recursive function of one
argument has an index whose graph is exactly the graph of the function: it is
defined where the function is, with the same value, and nowhere else. -/
theorem knat_universal_exact (c : PRec) : ∃ n, ∀ m r, c.Ev [m] r ↔ KNat n m r := by
  obtain ⟨s, hs, hsnum⟩ := partrec_tree_fn c
  obtain ⟨q, hq⟩ := exists_quote
  obtain ⟨unq, hunq⟩ := exists_unquote
  refine ⟨code (lam ρ0 (.app (.const unq) (.app (.const s) (.app (.const q) (.var none))))),
    fun m r => ?_⟩
  obtain ⟨M, rfl⟩ := code_surjective m
  obtain ⟨R, rfl⟩ := code_surjective r
  rw [knat_code_eval]
  constructor
  · intro h
    exact lam_spec (Ev.app (.const _)
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (hq M)) ((hs _ _).mp h)) (hunq R))
  · intro h
    cases lam_spec_conv h with
    | app h1 h2 h3 =>
      cases h1
      cases h2 with
      | app h4 h5 h6 =>
        cases h4
        cases h5 with
        | app h7 h8 h9 =>
          cases h7
          cases h8
          have e := h9.det (hq M)
          subst e
          obtain ⟨r', rfl⟩ := hsnum _ _ h6
          rw [(unquote_exact hunq r' R).mp h3]
          exact (hs _ _).mpr h6

/-- **Parametrization, exactly.** For every partial recursive function `c`
of two arguments there is an index `n` that, applied to any `i`, yields an
index `k` whose graph is exactly the graph of `m ↦ c [i, m]`. -/
theorem knat_smn_exact (c : PRec) :
    ∃ n, ∀ i, ∃ k, KNat n i k ∧ ∀ m r, c.Ev [i, m] r ↔ KNat k m r := by
  obtain ⟨s2, hs2⟩ := prec_exact c
  obtain ⟨q, hq⟩ := exists_quote
  obtain ⟨unq, hunq⟩ := exists_unquote
  let arg : Expr (Option (Option Empty)) :=
    consE (.app (.const q) (.var (some none))) (consE (.app (.const q) (.var none)) (.const leaf))
  let body : Expr (Option (Option Empty)) := .app (.const unq) (.app (.const s2) arg)
  refine ⟨code (lam ρ0 (abs body)), fun i => ?_⟩
  obtain ⟨I, rfl⟩ := code_surjective i
  refine ⟨code (lam (ext ρ0 I) body), app_partrec (lam_spec (lam_ev _ _)), fun m r => ?_⟩
  obtain ⟨M, rfl⟩ := code_surjective m
  obtain ⟨R, rfl⟩ := code_surjective r
  have harg : Ev (ext (ext ρ0 I) M) arg (encNats [code I, code M]) :=
    consE_ev (Ev.app (.const _) (Ev.var (some none)) (hq I))
      (consE_ev (Ev.app (.const _) (Ev.var none) (hq M)) (.const leaf))
  rw [knat_code_eval]
  constructor
  · intro h
    exact lam_spec (Ev.app (.const _) (Ev.app (.const _) harg ((hs2 _ _).mpr ⟨_, rfl, h⟩))
      (hunq R))
  · intro h
    have hb : Ev (ext (ext ρ0 I) M) (.app (.const unq) (.app (.const s2) arg)) R :=
      lam_spec_conv h
    cases hb with
    | app h1 h2 h3 =>
      cases h1
      cases h2 with
      | app h4 h5 h6 =>
        cases h4
        have e := h5.det harg
        subst e
        obtain ⟨r', rfl, hr'⟩ := (hs2 _ _).mp h6
        rw [(unquote_exact hunq r' R).mp h3]
        exact hr'

/-- **Enumeration.** Every partial recursive function has an index computing
an extension of it: defined wherever the function is, with the same value.
This inclusion is the form the entailment results use; the exact form, with
no further values, is `knat_universal_exact`. -/
theorem knat_universal (c : PRec) : ∃ n, ∀ m r, c.Ev [m] r → KNat n m r :=
  (knat_universal_exact c).imp fun _ h m r => (h m r).mp

/-- **Parametrization.** For every partial recursive function of two
arguments there is an index that, applied to the first argument, always
yields an index computing an extension of the function of the second. This
inclusion is all the comparison of triposes needs; the exact form is
`knat_smn_exact`. -/
theorem knat_smn (c : PRec) : ∃ n, ∀ i, ∃ k, KNat n i k ∧ ∀ m r, c.Ev [i, m] r → KNat k m r :=
  (knat_smn_exact c).imp fun _ h i =>
    (h i).imp fun _ hk => ⟨hk.1, fun m r => (hk.2 m r).mp⟩

/-- **The algebra on numbers is a partial combinatory algebra.** -/
theorem knat_pca :
    (∃ k, ∀ a b, ∃ ka, KNat k a ka ∧ KNat ka b a)
    ∧ (∃ s, ∀ a b, ∃ sa sab, KNat s a sa ∧ KNat sa b sab
        ∧ ∀ c ac bc r, KNat a c ac → KNat b c bc → KNat ac bc r → KNat sab c r) := by
  obtain ⟨hk, hs⟩ := pca
  constructor
  · refine ⟨code kT, fun a b => ?_⟩
    obtain ⟨A, rfl⟩ := code_surjective a
    obtain ⟨B, rfl⟩ := code_surjective b
    obtain ⟨ka, h1, h2⟩ := hk A B
    exact ⟨code ka, app_partrec h1, app_partrec h2⟩
  · refine ⟨code sT, fun a b => ?_⟩
    obtain ⟨A, rfl⟩ := code_surjective a
    obtain ⟨B, rfl⟩ := code_surjective b
    obtain ⟨sa, sab, h1, h2, h3⟩ := hs A B
    refine ⟨code sa, code sab, app_partrec h1, app_partrec h2, fun c ac bc r hac hbc hr => ?_⟩
    obtain ⟨C, rfl⟩ := code_surjective c
    obtain ⟨AC, rfl, hAC⟩ := (knat_code A C ac).mp hac
    obtain ⟨BC, rfl, hBC⟩ := (knat_code B C bc).mp hbc
    obtain ⟨R, rfl, hR⟩ := (knat_code AC BC r).mp hr
    exact app_partrec (h3 C AC BC R hAC hBC hR)

/-- Realizable entailment over the numbers. -/
def EntN {X : Type} (φ ψ : X → Nat → Prop) : Prop :=
  ∃ e : Nat, ∀ x a, φ x a → ∃ b, KNat e a b ∧ ψ x b

/-- **The tripos over the numbers is the tripos over trees.** A predicate
valued in sets of numbers entails another exactly when the corresponding
predicates valued in sets of trees do. -/
theorem entN_iff {X : Type} (φ ψ : X → Nat → Prop) :
    EntN φ ψ ↔ Ent (fun x t => φ x (code t)) (fun x t => ψ x (code t)) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨Te, rfl⟩ := code_surjective e
    refine ⟨Te, fun x t ht => ?_⟩
    obtain ⟨b, hb, hψ⟩ := he x (code t) ht
    obtain ⟨r, rfl, hr⟩ := (knat_code Te t b).mp hb
    exact ⟨r, hr, hψ⟩
  · rintro ⟨t, ht⟩
    refine ⟨code t, fun x a ha => ?_⟩
    obtain ⟨T, rfl⟩ := code_surjective a
    obtain ⟨r, hr, hψ⟩ := ht x T ha
    exact ⟨code r, app_partrec hr, hψ⟩

end Tree


/-! ## The choice of enumeration does not matter

A Kleene algebra on the numbers is an application given by one partial
recursive function of index and argument, with the parametrization property.
Any two of them compute each other's application uniformly, so they have the
same realizability tripos, and that tripos is the one over trees.

`KleeneAlg` asks for parametrization only up to inclusion of graphs, which is
all the comparison of triposes needs. `KleeneAlgExact` asks for the exact
form. Between exact algebras the translation is exact: one index turns every
index of the first into an index of the second with the same graph
(`kleene_translate_exact`). Hence the identity on numbers is an exact
applicative morphism in both directions between any two exact algebras
(`kleene_iso`), and coding and decoding of trees are mutually inverse exact
applicative morphisms between the tree calculus and any exact algebra
(`trees_iso_kleene`), in the sense of `ExactMor` below.

Not proved here: whether every `KleeneAlg` (inclusion-only parametrization)
also has exact parametrization (it does: `Bridge.pk1_smn_exact` in the Mathlib
bridge `PcaK1Exact`, by the recursion theorem and a race); the category of partial combinatory algebras
and applicative morphisms itself (with its preorder on morphisms) is not
formalized, only the single-valued, exact morphisms of `ExactMor`. -/

namespace Tree

/-- A Kleene algebra on the numbers: application is the graph of one partial
recursive function of index and argument, and parametrization holds up to
inclusion (the translated index may have further values). -/
structure KleeneAlg where
  app : Nat → Nat → Nat → Prop
  univ : PRec
  univ_spec : ∀ n m r, app n m r ↔ univ.Ev [n, m] r
  smn : ∀ c : PRec, ∃ n, ∀ i, ∃ k, app n i k ∧ ∀ m r, c.Ev [i, m] r → app k m r

/-- The algebra built in this file from the coding of trees. -/
def knatAlg : KleeneAlg := ⟨KNat, evalP, fun _ _ _ => Iff.rfl, knat_smn⟩

/-- **Any Kleene algebra translates into any other.** One index of the second
turns every index of the first into an index of the second that is defined
wherever the first is, with the same value. Only this inclusion of graphs is
stated, and it is all the entailment results below need; for exact algebras
`kleene_translate_exact` gives the same partial function. -/
theorem kleene_translate (K K' : KleeneAlg) :
    ∃ t, ∀ a, ∃ m, K'.app t a m ∧ ∀ b c, K.app a b c → K'.app m b c := by
  obtain ⟨n, hn⟩ := K'.smn K.univ
  refine ⟨n, fun a => ?_⟩
  obtain ⟨k, hk, hk'⟩ := hn a
  exact ⟨k, hk, fun b c h => hk' b c ((K.univ_spec a b c).mp h)⟩

/-- Realizable entailment over a Kleene algebra. -/
def EntK (K : KleeneAlg) {X : Type} (φ ψ : X → Nat → Prop) : Prop :=
  ∃ e : Nat, ∀ x a, φ x a → ∃ b, K.app e a b ∧ ψ x b

theorem entK_mono (K K' : KleeneAlg) {X : Type} (φ ψ : X → Nat → Prop) (h : EntK K φ ψ) :
    EntK K' φ ψ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨t, ht⟩ := kleene_translate K K'
  obtain ⟨m, _, hm⟩ := ht e
  refine ⟨m, fun x a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := he x a ha
  exact ⟨b, hm a b hb, hψ⟩

/-- **The tripos does not depend on the enumeration.** -/
theorem entK_indep (K K' : KleeneAlg) {X : Type} (φ ψ : X → Nat → Prop) :
    EntK K φ ψ ↔ EntK K' φ ψ :=
  ⟨entK_mono K K' φ ψ, entK_mono K' K φ ψ⟩

/-- **Every Kleene algebra has the tripos of the tree calculus.** -/
theorem entK_iff_trees (K : KleeneAlg) {X : Type} (φ ψ : X → Nat → Prop) :
    EntK K φ ψ ↔ Ent (fun x t => φ x (code t)) (fun x t => ψ x (code t)) :=
  (entK_indep K knatAlg φ ψ).trans (entN_iff φ ψ)

/-! ### Exact Kleene algebras and exact translations -/

/-- A Kleene algebra with exact parametrization: for every partial recursive
`c` of two arguments, an index `n` that maps every `i` to an index whose graph
is exactly the graph of `m ↦ c [i, m]`. -/
structure KleeneAlgExact where
  app : Nat → Nat → Nat → Prop
  univ : PRec
  univ_spec : ∀ n m r, app n m r ↔ univ.Ev [n, m] r
  smn : ∀ c : PRec, ∃ n, ∀ i, ∃ k, app n i k ∧ ∀ m r, c.Ev [i, m] r ↔ app k m r

/-- An exact Kleene algebra is a Kleene algebra (forget exactness). -/
def KleeneAlgExact.toKleeneAlg (K : KleeneAlgExact) : KleeneAlg :=
  ⟨K.app, K.univ, K.univ_spec, fun c => (K.smn c).imp fun _ h i =>
    (h i).imp fun _ hk => ⟨hk.1, fun m r => (hk.2 m r).mp⟩⟩

/-- Application in an exact Kleene algebra is a partial function. -/
theorem KleeneAlgExact.det (K : KleeneAlgExact) {n m r r' : Nat} (h : K.app n m r)
    (h' : K.app n m r') : r = r' :=
  PRec.Ev.det ((K.univ_spec n m r).mp h) ((K.univ_spec n m r').mp h')

/-- **The algebra on numbers from the coding of trees is exact.** -/
def knatAlgExact : KleeneAlgExact := ⟨KNat, evalP, fun _ _ _ => Iff.rfl, knat_smn_exact⟩

/-- Forgetting exactness of `knatAlgExact` gives an algebra with the same
application and universal code as `knatAlg`. -/
theorem knatAlgExact_toKleeneAlg :
    knatAlgExact.toKleeneAlg.app = knatAlg.app ∧ knatAlgExact.toKleeneAlg.univ = knatAlg.univ :=
  ⟨rfl, rfl⟩

/-- **Exact translation.** For any two exact Kleene algebras, one index `t`
of the second turns every index `a` of the first into an index `m` of the
second computing the same partial function: `K.app a b c ↔ K'.app m b c` for
all `b, c`. The index `m` is unique (`KleeneAlgExact.det`). -/
theorem kleene_translate_exact (K K' : KleeneAlgExact) :
    ∃ t, ∀ a, ∃ m, K'.app t a m ∧ ∀ b c, K.app a b c ↔ K'.app m b c := by
  obtain ⟨n, hn⟩ := K'.smn K.univ
  refine ⟨n, fun a => ?_⟩
  obtain ⟨k, hk, hk'⟩ := hn a
  exact ⟨k, hk, fun b c => (K.univ_spec a b c).trans (hk' b c)⟩

/-- **Translating there and back is the identity up to extensional
equality.** For exact `K` and `K'` there are translation indices `t` (from
`K` to `K'`) and `t'` (back) such that for every index `a` of `K`, its
translation `m` and the translation `a'` of `m` back exist, and `a'` computes
in `K` the same partial function as `a`. -/
theorem kleene_roundtrip (K K' : KleeneAlgExact) :
    ∃ t t', ∀ a, ∃ m a', K'.app t a m ∧ K.app t' m a' ∧ ∀ b c, K.app a b c ↔ K.app a' b c := by
  obtain ⟨t, ht⟩ := kleene_translate_exact K K'
  obtain ⟨t', ht'⟩ := kleene_translate_exact K' K
  refine ⟨t, t', fun a => ?_⟩
  obtain ⟨m, hm, hm'⟩ := ht a
  obtain ⟨a', ha', ha''⟩ := ht' m
  exact ⟨m, a', hm, ha', fun b c => (hm' b c).trans (ha'' b c)⟩

/-- **Exact applicative morphisms.** A map `f` from one applicative structure
to another is an exact applicative morphism when one element `r` of the
target realizes application: for every `a`, `r · f a` is defined, with a
value `x`, and for every `a'` the values of `x · f a'` are exactly the images
`f c` of the values `c` of `a · a'`. This is a single-valued and exact
strengthening of Longley's applicative morphisms (which only ask that
`r · f a · f a'` be defined and in the image when `a · a'` is defined). The
second argument ranges over images `f a'` only; for the bijections used below
that is every element. -/
def ExactMor {A B : Type} (appA : A → A → A → Prop) (appB : B → B → B → Prop) (f : A → B) :
    Prop :=
  ∃ r : B, ∀ a, ∃ x, appB r (f a) x ∧ ∀ a' y, appB x (f a') y ↔ ∃ c, appA a a' c ∧ y = f c

/-- **Between exact Kleene algebras the identity is an exact applicative
morphism, in both directions.** -/
theorem kleene_iso (K K' : KleeneAlgExact) :
    ExactMor K.app K'.app id ∧ ExactMor K'.app K.app id := by
  have h : ∀ K K' : KleeneAlgExact, ExactMor K.app K'.app id := by
    intro K K'
    obtain ⟨t, ht⟩ := kleene_translate_exact K K'
    refine ⟨t, fun a => ?_⟩
    obtain ⟨m, hm, hm'⟩ := ht a
    exact ⟨m, hm, fun a' y => ⟨fun h => ⟨y, (hm' a' y).mpr h, rfl⟩,
      fun ⟨c, hc, e⟩ => e ▸ (hm' a' c).mp hc⟩⟩
  exact ⟨h K K', h K' K⟩

/-- The tree with a given code. -/
noncomputable def uncode (n : Nat) : Tree := Classical.choose (code_surjective n)

theorem code_uncode (n : Nat) : code (uncode n) = n := Classical.choose_spec (code_surjective n)

theorem uncode_code (T : Tree) : uncode (code T) = T := code_injective _ _ (code_uncode _)

/-- **The tree calculus and any exact Kleene algebra are isomorphic by exact
applicative morphisms.** Coding `Tree → Nat` is an exact applicative morphism
from tree application `Eval` to `K.app`; decoding `Nat → Tree` is an exact
applicative morphism back; and the two maps are mutually inverse bijections. -/
theorem trees_iso_kleene (K : KleeneAlgExact) :
    ExactMor Eval K.app code ∧ ExactMor K.app Eval uncode
    ∧ (∀ T, uncode (code T) = T) ∧ (∀ n, code (uncode n) = n) := by
  refine ⟨?_, ?_, uncode_code, code_uncode⟩
  · obtain ⟨t, ht⟩ := kleene_translate_exact knatAlgExact K
    refine ⟨t, fun A => ?_⟩
    obtain ⟨m, hm, hm'⟩ := ht (code A)
    refine ⟨m, hm, fun A' y => ?_⟩
    obtain ⟨Y, rfl⟩ := code_surjective y
    refine (hm' (code A') (code Y)).symm.trans ?_
    show KNat (code A) (code A') (code Y) ↔ _
    rw [knat_code_eval]
    exact ⟨fun h => ⟨Y, h, rfl⟩, fun ⟨C, hC, e⟩ => code_injective _ _ e ▸ hC⟩
  · obtain ⟨t', ht'⟩ := kleene_translate_exact K knatAlgExact
    refine ⟨uncode t', fun a => ?_⟩
    obtain ⟨m, hm, hm'⟩ := ht' a
    have hm2 : KNat (code (uncode t')) (code (uncode a)) m := by
      rw [code_uncode, code_uncode]; exact hm
    obtain ⟨X, rfl, hX⟩ := (knat_code _ _ m).mp hm2
    refine ⟨X, hX, fun a' y => ?_⟩
    rw [← knat_code_eval, code_uncode]
    refine (hm' a' (code y)).symm.trans ?_
    exact ⟨fun h => ⟨code y, h, (uncode_code y).symm⟩,
      fun ⟨c, hc, e⟩ => by rw [e, code_uncode]; exact hc⟩

/-- Exact entailment results restated: an exact Kleene algebra has the
tripos of the tree calculus. -/
theorem entK_iff_trees_exact (K : KleeneAlgExact) {X : Type} (φ ψ : X → Nat → Prop) :
    EntK K.toKleeneAlg φ ψ ↔ Ent (fun x t => φ x (code t)) (fun x t => ψ x (code t)) :=
  entK_iff_trees K.toKleeneAlg φ ψ

/-! ### The inclusion forms say less

For the nowhere-defined function `μ succ`, an index of a total tree satisfies
the inclusion of `knat_universal` but not the exact form; the exact form
yields an index with empty graph. -/

/-- `μ succ` is defined nowhere. -/
theorem mu_succ_nowhere (xs : List Nat) (r : Nat) : ¬ (PRec.mu .succ).Ev xs r := by
  intro h
  cases h with
  | mu _ h0 _ => cases h0

/-- **The inclusion does not determine the function.** There are a code `c`
and an index `n` such that `n` satisfies the inclusion of `knat_universal`
for `c` but not the exact form of `knat_universal_exact`. -/
theorem knat_universal_inclusion_loose :
    ∃ (c : PRec) (n : Nat), (∀ m r, c.Ev [m] r → KNat n m r)
      ∧ ¬ ∀ m r, c.Ev [m] r ↔ KNat n m r := by
  refine ⟨.mu .succ, code kT, fun m r h => absurd h (mu_succ_nowhere _ _), fun h => ?_⟩
  have hk : KNat (code kT) (code leaf) (code (fork leaf leaf)) := app_partrec (Eval.stem _ _)
  exact mu_succ_nowhere _ _ ((h _ _).mpr hk)

/-- **An index with empty graph**, from the exact form. -/
theorem knat_empty_index : ∃ n, ∀ m r, ¬ KNat n m r := by
  obtain ⟨n, hn⟩ := knat_universal_exact (.mu .succ)
  exact ⟨n, fun m r h => mu_succ_nowhere _ _ ((hn m r).mpr h)⟩

namespace RObj
open Expr

/-! ## The topos is presented by partitioned assemblies -/

/-- **Every morphism is induced by a tracked function between covers.** -/
theorem mor_lift {X Y : RObj} (F : FRel X Y) :
    ∃ f : Asm.Hom (covAsm X) (covAsm Y),
      (comp (covRel Y) (graph f)).Equiv (comp F (covRel X)) := by
  obtain ⟨H, hH⟩ := partitioned_projective (covAsm_partitioned X) (covRel Y) (covRel_cover Y)
    (comp F (covRel X))
  obtain ⟨f, hf⟩ := graph_full H
  exact ⟨f, (comp_congr hf (FRel.Equiv.refl _)).trans hH⟩

/-- **Two such functions inducing the same morphism agree up to the equality
of the codomain**, by a realizer. -/
theorem mor_lift_unique {X Y : RObj} (F : FRel X Y) (f g : Asm.Hom (covAsm X) (covAsm Y))
    (hf : (comp (covRel Y) (graph f)).Equiv (comp F (covRel X)))
    (hg : (comp (covRel Y) (graph g)).Equiv (comp F (covRel X))) :
    ∃ e, ∀ p : (covAsm X).carrier, ∃ b, Eval e p.1.2 b ∧ Y.E (f.fn p).1.1 (g.fn p).1.1 b := by
  obtain ⟨⟨e1, he1⟩, _⟩ := hf.trans hg.symm
  obtain ⟨ef, hef⟩ := f.tracked
  obtain ⟨sY, hsY⟩ := Y.sym
  refine ⟨compT sY (compT sndT (compT sndT (compT e1 (pairT idT (pairT ef ef))))), fun p => ?_⟩
  obtain ⟨w, hw, hwreal⟩ := hef p p.1.2 rfl
  have hw' : w = (f.fn p).1.2 := hwreal
  subst hw'
  obtain ⟨d, hd, q', i', c'', rfl, ⟨rfl, _⟩, ⟨k', rfl, hk'⟩⟩ :=
    he1 p (f.fn p).1.1 (fork p.1.2 (fork (f.fn p).1.2 (f.fn p).1.2))
      ⟨f.fn p, p.1.2, _, rfl, ⟨rfl, rfl⟩, ⟨(f.fn p).1.2, rfl, (f.fn p).2⟩⟩
  obtain ⟨b, hb, hfg⟩ := hsY _ _ k' hk'
  exact ⟨b, by ev', hfg⟩

/-- **Every tracked function that respects equality induces a morphism.** -/
theorem mor_of_tracked {X Y : RObj} (f : Asm.Hom (covAsm X) (covAsm Y))
    (hresp : ∃ e, ∀ (p p' : (covAsm X).carrier) c, X.E p.1.1 p'.1.1 c →
      ∃ d, Eval e (fork p.1.2 (fork p'.1.2 c)) d ∧ Y.E (f.fn p).1.1 (f.fn p').1.1 d) :
    ∃ F : FRel X Y, (comp (covRel Y) (graph f)).Equiv (comp F (covRel X)) := by
  obtain ⟨e, he⟩ := hresp
  obtain ⟨ef, hef⟩ := f.tracked
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨tX, htX⟩ := X.trans
  obtain ⟨sY, hsY⟩ := Y.sym
  obtain ⟨tY, htY⟩ := Y.trans
  have hreal : ∀ p : (covAsm X).carrier, Eval ef p.1.2 (f.fn p).1.2 := by
    intro p
    obtain ⟨w, hw, hwreal⟩ := hef p p.1.2 rfl
    have hw' : w = (f.fn p).1.2 := hwreal
    subst hw'
    exact hw
  let F : FRel X Y :=
    { F := fun x y c => ∃ (p : (covAsm X).carrier) (k1 k2 : Tree),
        c = fork p.1.2 (fork k1 k2) ∧ X.E p.1.1 x k1 ∧ Y.E (f.fn p).1.1 y k2
      strict := by
        refine ⟨pairT (compT tX (pairT (compT sX (compT fstT sndT)) (compT fstT sndT)))
          (compT tY (pairT (compT sY (compT sndT sndT)) (compT sndT sndT))), ?_⟩
        rintro x y c ⟨p, k1, k2, rfl, h1, h2⟩
        obtain ⟨s1, hs1, hxp⟩ := hsX _ _ k1 h1
        obtain ⟨u, hu, hxx⟩ := htX _ _ _ s1 k1 hxp h1
        obtain ⟨s2, hs2, hyq⟩ := hsY _ _ k2 h2
        obtain ⟨v, hv, hyy⟩ := htY _ _ _ s2 k2 hyq h2
        exact ⟨u, v, by ev', hxx, hyy⟩
      rel := by
        refine ⟨pairT (compT fstT (compT sndT sndT)) (pairT
          (compT tX (pairT (compT fstT (compT sndT (compT sndT sndT))) fstT))
          (compT tY (pairT (compT sndT (compT sndT (compT sndT sndT))) (compT fstT sndT)))), ?_⟩
        rintro x x' y y' a b c ha hb ⟨p, k1, k2, rfl, h1, h2⟩
        obtain ⟨k1', hk1', hpx'⟩ := htX _ _ _ k1 a h1 ha
        obtain ⟨k2', hk2', hqy'⟩ := htY _ _ _ k2 b h2 hb
        exact ⟨_, by ev', p, k1', k2', rfl, hpx', hqy'⟩
      sv := by
        refine ⟨compT tY (pairT (compT sY (compT sndT (compT sndT fstT)))
          (compT tY (pairT
            (compT e (pairT (compT fstT fstT) (pairT (compT fstT sndT)
              (compT tX (pairT (compT fstT (compT sndT fstT))
                (compT sX (compT fstT (compT sndT sndT))))))))
            (compT sndT (compT sndT sndT))))), ?_⟩
        rintro x y y' c c' ⟨p, k1, k2, rfl, h1, h2⟩ ⟨p', k1', k2', rfl, h1', h2'⟩
        obtain ⟨s1', hs1', hxp'⟩ := hsX _ _ k1' h1'
        obtain ⟨cc, hcc, hpp'⟩ := htX _ _ _ k1 s1' h1 hxp'
        obtain ⟨d, hd, hff'⟩ := he p p' cc hpp'
        obtain ⟨s2, hs2, hyq⟩ := hsY _ _ k2 h2
        obtain ⟨m, hm, hqy'⟩ := htY _ _ _ d k2' hff' h2'
        obtain ⟨out, hout, hyy'⟩ := htY _ _ _ s2 m hyq hqy'
        exact ⟨out, by ev', hyy'⟩
      tot := by
        refine ⟨pairT idT (pairT idT ef), fun x a ha => ?_⟩
        have hr := hreal ⟨(x, a), ha⟩
        exact ⟨_, (f.fn ⟨(x, a), ha⟩).1.1, by ev', ⟨(x, a), ha⟩, a, _, rfl, ha,
          (f.fn ⟨(x, a), ha⟩).2⟩ }
  refine ⟨F, ⟨?_, ?_⟩⟩
  · refine ⟨pairT (pairT fstT fstT) (pairT fstT (pairT fstT (compT sndT sndT))), ?_⟩
    rintro p y c ⟨q, i, c', rfl, ⟨rfl, rfl⟩, ⟨k, rfl, hk⟩⟩
    exact ⟨_, by ev', p.1.1, fork p.1.2 p.1.2, _, rfl, ⟨p.1.2, rfl, p.2⟩,
      ⟨p, p.1.2, k, rfl, p.2, hk⟩⟩
  · refine ⟨pairT (compT fstT fstT) (pairT (compT ef (compT fstT fstT))
      (compT tY (pairT
        (compT e (pairT (compT fstT fstT) (pairT (compT fstT sndT)
          (compT tX (pairT (compT sndT fstT) (compT sX (compT fstT (compT sndT sndT))))))))
        (compT sndT (compT sndT sndT))))), ?_⟩
    rintro p y c ⟨x, j, c'', rfl, ⟨k0, rfl, hk0⟩, ⟨p', k1, k2, rfl, h1, h2⟩⟩
    obtain ⟨s1, hs1, hxp'⟩ := hsX _ _ k1 h1
    obtain ⟨cc, hcc, hpp'⟩ := htX _ _ _ k0 s1 hk0 hxp'
    obtain ⟨d, hd, hff'⟩ := he p p' cc hpp'
    obtain ⟨m, hm, hfy⟩ := htY _ _ _ d k2 hff' h2
    have hr := hreal p
    exact ⟨_, by ev', f.fn p, p.1.2, _, rfl, ⟨rfl, rfl⟩, ⟨m, rfl, hfy⟩⟩

end RObj
end Tree


/-! ## Discrete objects

An object of the topos is discrete when a family of points indexed by the
codiscrete two-point object, with any parameters, is constant. The discrete
objects are exactly the quotients of predicates on trees: the objects covered
by an assembly that is both partitioned and modest. -/

namespace Tree
namespace RObj
open Expr

/-- The codiscrete two-point object. -/
def nabla2 : RObj := ofAsm (Asm.nabla Bool)

/-- **Discrete.** For every parameter object `K`, a morphism from
`∇2 × K` does not depend on the first component, by a realizer. -/
def Discrete (X : RObj) : Prop :=
  ∀ (K : RObj) (F : FRel (prod nabla2 K) X),
    ∃ e, ∀ k x x' a b, F.F (true, k) x a → F.F (false, k) x' b →
      ∃ c, Eval e (fork a b) c ∧ X.E x x' c

/-- **Quotients of tree predicates are discrete.** -/
theorem discrete_of_cover {X : RObj} (M : Asm) (hM : Asm.Modest M) (C : FRel (ofAsm M) X)
    (hC : IsCoverR C) : Discrete X := by
  intro K F
  obtain ⟨eC, hcov⟩ := hC
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨vF, hvF⟩ := F.sv
  obtain ⟨tF, htF⟩ := F.tot
  obtain ⟨eCs, hCs⟩ := C.strict
  obtain ⟨vC, hvC⟩ := C.sv
  obtain ⟨tX, htX⟩ := X.trans
  refine ⟨compT tX (pairT
    (compT vF (pairT fstT
      (compT tF (pairT (fork leaf leaf) (compT sndT (compT fstT (compT eF fstT)))))))
    (compT tX (pairT
      (compT vC (pairT
        (compT eC (compT sndT (compT eF
          (compT tF (pairT (fork leaf leaf) (compT sndT (compT fstT (compT eF fstT))))))))
        (compT eC (compT sndT (compT eF
          (compT tF (pairT (fork leaf leaf) (compT sndT (compT fstT (compT eF fstT))))))))))
      (compT vF (pairT
        (compT tF (pairT (fork leaf leaf) (compT sndT (compT fstT (compT eF fstT)))))
        sndT))))), ?_⟩
  intro k x x' a b ha hb
  obtain ⟨p, q, hpq, ⟨a1, κ, rfl, _, hκ⟩, _⟩ := hF _ _ a ha
  -- the same realizer of existence serves at `true` and at `false`
  obtain ⟨g, xt, hg, hFt⟩ := htF (true, k) (fork leaf κ) ⟨leaf, κ, rfl, ⟨rfl, trivial⟩, hκ⟩
  obtain ⟨g', xf, hg', hFf⟩ := htF (false, k) (fork leaf κ) ⟨leaf, κ, rfl, ⟨rfl, trivial⟩, hκ⟩
  cases hg.det hg'
  obtain ⟨p1, v, hpv, _, hxt⟩ := hF _ _ g hFt
  obtain ⟨p2, v', hpv', _, hxf⟩ := hF _ _ g hFf
  cases hpv.det hpv'
  obtain ⟨mt, w, hw, hCt⟩ := hcov xt v hxt
  obtain ⟨mf, w', hw', hCf⟩ := hcov xf v hxf
  cases hw.det hw'
  obtain ⟨u, z, huz, ⟨_, hu⟩, _⟩ := hCs _ _ w hCt
  obtain ⟨u', z', huz', ⟨_, hu'⟩, _⟩ := hCs _ _ w hCf
  cases huz.det huz'
  cases hM mt mf u hu hu'
  obtain ⟨e1, he1, hE1⟩ := hvC _ _ _ w w hCt hCf
  obtain ⟨e2, he2, hE2⟩ := hvF _ _ _ a g ha hFt
  obtain ⟨e3, he3, hE3⟩ := hvF _ _ _ g b hFf hb
  obtain ⟨m1, hm1, hM1⟩ := htX _ _ _ e1 e3 hE1 hE3
  obtain ⟨out, hout, hOut⟩ := htX _ _ _ e2 m1 hE2 hM1
  exact ⟨out, by ev', hOut⟩

/-- The predicate of trees that witness the existence of some point. -/
def witAsm (X : RObj) : Asm :=
  ⟨{a : Tree // ∃ x, X.E x x a}, fun m b => b = m.1, fun m => ⟨m.1, rfl⟩⟩

theorem witAsm_partitioned (X : RObj) : Asm.Partitioned (witAsm X) := by
  rintro m a b rfl rfl
  rfl

theorem witAsm_modest (X : RObj) : Asm.Modest (witAsm X) := by
  rintro m m' a rfl h
  exact Subtype.ext h

/-- Pairs of points with a common witness of existence. -/
def pairAsm (X : RObj) : Asm :=
  ⟨{t : X.carrier × X.carrier × Tree // X.E t.1 t.1 t.2.2 ∧ X.E t.2.1 t.2.1 t.2.2},
   fun t b => b = t.1.2.2, fun t => ⟨t.1.2.2, rfl⟩⟩

/-- The morphism from `∇2 × pairs` that picks the first or the second point. -/
def pickRel (X : RObj) : FRel (prod nabla2 (ofAsm (pairAsm X))) X where
  F := fun p y c => ∃ k, c = fork p.2.1.2.2 k ∧ X.E (cond p.1 p.2.1.1 p.2.1.2.1) y k
  strict := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (pairT (fork leaf leaf) fstT) (compT tX (pairT (compT sX sndT) sndT)), ?_⟩
    rintro ⟨b, t⟩ y c ⟨k, rfl, hk⟩
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨v, hv, hyy⟩ := htX _ _ _ sk k hyx hk
    exact ⟨fork leaf t.1.2.2, v, by ev', ⟨leaf, _, rfl, ⟨rfl, trivial⟩, rfl, rfl⟩, hyy⟩
  rel := by
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (compT fstT (compT sndT sndT))
      (compT tX (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))), ?_⟩
    rintro ⟨b, t⟩ ⟨b', t'⟩ y y' a bb c ⟨a1, a2, rfl, ⟨hb, _⟩, ⟨ht, _⟩⟩ hbb ⟨k, rfl, hk⟩
    cases hb
    cases ht
    obtain ⟨k', hk', hxy'⟩ := htX _ _ _ k bb hk hbb
    exact ⟨_, by ev', k', rfl, hxy'⟩
  sv := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨compT tX (pairT (compT sX (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro ⟨b, t⟩ y y' c c' ⟨k, rfl, hk⟩ ⟨k', rfl, hk'⟩
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨d, hd, hyy'⟩ := htX _ _ _ sk k' hyx hk'
    exact ⟨d, by ev', hyy'⟩
  tot := by
    refine ⟨pairT sndT sndT, ?_⟩
    rintro ⟨b, t⟩ c ⟨a1, a2, rfl, _, ⟨_, ha2⟩⟩
    have e : a2 = t.1.2.2 := ha2
    subst e
    refine ⟨_, cond b t.1.1 t.1.2.1, by ev', t.1.2.2, rfl, ?_⟩
    cases b
    · exact t.2.2
    · exact t.2.1

/-- In a discrete object, two points with a common witness of existence are
equal, by a realizer computed from the witness alone. -/
theorem discrete_uniform {X : RObj} (hX : Discrete X) :
    ∃ U, ∀ x x' n, X.E x x n → X.E x' x' n → ∃ c, Eval U n c ∧ X.E x x' c := by
  obtain ⟨e, he⟩ := hX (ofAsm (pairAsm X)) (pickRel X)
  refine ⟨compT e (pairT (pairT idT idT) (pairT idT idT)), fun x x' n hx hx' => ?_⟩
  obtain ⟨c, hc, hE⟩ := he ⟨(x, x', n), hx, hx'⟩ x x' (fork n n) (fork n n)
    ⟨n, rfl, hx⟩ ⟨n, rfl, hx'⟩
  exact ⟨c, by ev', hE⟩

/-- The canonical morphism from the predicate of witnesses, for a discrete
object. -/
def witRel {X : RObj} (hX : Discrete X) : FRel (ofAsm (witAsm X)) X where
  F := fun m y c => ∃ x k, c = fork m.1 k ∧ X.E x x m.1 ∧ X.E x y k
  strict := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT fstT (compT tX (pairT (compT sX sndT) sndT)), ?_⟩
    rintro m y c ⟨x, k, rfl, _, hk⟩
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨v, hv, hyy⟩ := htX _ _ _ sk k hyx hk
    exact ⟨m.1, v, by ev', ⟨rfl, rfl⟩, hyy⟩
  rel := by
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (compT fstT (compT sndT sndT))
      (compT tX (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))), ?_⟩
    rintro m m' y y' a b c ⟨rfl, _⟩ hb ⟨x, k, rfl, hx, hk⟩
    obtain ⟨k', hk', hxy'⟩ := htX _ _ _ k b hk hb
    exact ⟨_, by ev', x, k', rfl, hx, hxy'⟩
  sv := by
    obtain ⟨U, hU⟩ := discrete_uniform hX
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨compT tX (pairT (compT sX (compT sndT fstT))
      (compT tX (pairT (compT U (compT fstT fstT)) (compT sndT sndT)))), ?_⟩
    rintro m y y' c c' ⟨x, k, rfl, hx, hk⟩ ⟨x', k', rfl, hx', hk'⟩
    obtain ⟨u, hu, hxx'⟩ := hU x x' m.1 hx hx'
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨d, hd, hxy'⟩ := htX _ _ _ u k' hxx' hk'
    obtain ⟨out, hout, hyy'⟩ := htX _ _ _ sk d hyx hxy'
    exact ⟨out, by ev', hyy'⟩
  tot := by
    refine ⟨pairT idT idT, ?_⟩
    rintro m c ⟨_, hc⟩
    have e : c = m.1 := hc
    subst e
    obtain ⟨x, hx⟩ := m.2
    exact ⟨_, x, by ev', x, m.1, rfl, hx, hx⟩

/-- **Discrete objects are quotients of tree predicates.** An object is
discrete exactly when it is covered by an assembly that is partitioned and
modest, that is, by a predicate on trees. -/
theorem discrete_iff (X : RObj) :
    Discrete X ↔ ∃ (M : Asm) (C : FRel (ofAsm M) X),
      Asm.Partitioned M ∧ Asm.Modest M ∧ IsCoverR C := by
  constructor
  · intro hX
    refine ⟨witAsm X, witRel hX, witAsm_partitioned X, witAsm_modest X, pairT idT idT, ?_⟩
    intro x a ha
    exact ⟨⟨a, x, ha⟩, fork a a, by ev', x, a, rfl, ha, ha⟩
  · rintro ⟨M, C, _, hM, hC⟩
    exact discrete_of_cover M hM C hC

/-- **Behaviours are discrete.** Every modest assembly, and so every type
given by a partial equivalence relation, is a discrete object. -/
theorem modest_discrete {M : Asm} (hM : Asm.Modest M) : Discrete (ofAsm M) :=
  discrete_of_cover M hM (idRel _) ⟨idT, fun x a ha => ⟨x, a, idT_eval a, ha⟩⟩

theorem per_discrete (R : PER) : Discrete (ofAsm (Asm.ofPER R)) :=
  modest_discrete (Asm.ofPER_modest R)

/-- The codiscrete two-point object is not discrete. -/
theorem nabla2_not_discrete : ¬ Discrete nabla2 := by
  intro h
  obtain ⟨e, he⟩ := h one (fstR nabla2 one)
  obtain ⟨c, _, hc, _⟩ := he () true false (fork leaf leaf) (fork leaf leaf)
    ⟨leaf, leaf, rfl, ⟨rfl, trivial⟩, trivial⟩ ⟨leaf, leaf, rfl, ⟨rfl, trivial⟩, trivial⟩
  cases hc

end RObj
end Tree


end TreeCalculus
