/-
# Partial combinatory algebras, applicative morphisms, decidability

A light interface for partial combinatory algebras (PCAs) and Longley's
applicative morphisms, enough to ask which PCAs are applicatively equivalent
to Kleene's first algebra `K1` (`PcaK1Crit`).

**PCAs.** `Pk1Pca` is a partial applicative structure (a carrier with a
single-valued application relation) with elements `k` and `s` such that
`k a b = a`, `s a b` is defined, and `s a b c = a c (b c)` whenever the right
side is defined. This is the "weak" form of the `s` axiom (the left side may be
defined when the right side is not); the instances of the core library
(`Tree.pca`, `Tree.knat_pca`) are stated in this form, and every PCA with the
usual Kleene-equality axiom is one. Combinatory completeness holds in this
form: `pk1Lam` is bracket abstraction on terms with constants, and
`pk1Lam_spec` says the abstraction is defined and its application extends
evaluation of the body.

**Morphisms.** An applicative morphism `Pk1Mor P Q` (Longley) is a total
relation `γ` from `P` to `Q` with a realizer `r` in `Q`: whenever `a a' = c`
in `P`, `b ∈ γ a` and `b' ∈ γ a'`, then `r b b'` is defined and lies in
`γ c`. Relations into `Q` are preordered by `Pk1Le` (`γ ≤ δ` when one element
of `Q` maps every `γ`-image to a `δ`-image of the same point), and `Pk1Equiv P
Q` (applicative equivalence) asks for morphisms both ways whose two composites
are isomorphic to the identities in this preorder.

**Decidability.** `Pk1Decidable P`: one element `E` decides equality of all
elements, `E a a' = k` when `a = a'` and `= k i` otherwise (`k` and `k i` are
the standard booleans). **A total PCA with two distinct elements is never
decidable** (`pk1_total_not_decidable`): from `E` one builds by bracket
abstraction an element `g` with `g x = E (x x) k (k i) k`, and `a = g g`
would satisfy `a = k ↔ a ≠ k`. In a partial PCA the same `g g` simply has no
value. This is Longley's argument (thesis 1994, Cor 3.1.9).

Instances: `pk1K1` (Kleene's first algebra on numbers, `Tree.KNat`),
`pk1Tree` (tree application `Tree.Eval`), `pk1OfTreeAlgebra` (any tree
algebra, a total PCA), in particular `pk1Conv`, closed tree-calculus terms
modulo convertibility (`Tm.TermModel Empty`), the tree-calculus analogue of
λ-terms modulo β, and `pk1One`, the one-point PCA.

* `Pk1Pca`, `Pk1Pca.kv`, `Pk1Pca.iE`, `Pk1Pca.ffE`   PCAs; `k a`, `i`, the boolean `k i`
* `Pk1Tm`, `Pk1Ev`, `pk1Ext`, `pk1Lam`, **`pk1Lam_spec`**   terms and bracket abstraction
* `Pk1Mor`, `Pk1Le`, `pk1Comp`, **`Pk1Equiv`**, `pk1Equiv_refl`, `pk1Equiv_symm`
                                           morphisms, preorder, applicative equivalence
* `Pk1Decidable`, `Pk1Pca.trivial_of_k_eq_ff`
* **`pk1_total_not_decidable`**: `(∀ a b, ∃ r, P.app a b r) → (∃ a b : P.A, a ≠ b) → ¬ Pk1Decidable P`
* `pk1K1`, `pk1Tree`, `pk1OfTreeAlgebra`, `pk1Conv`, `pk1One`, `pk1Conv_nontrivial`
* **`pk1Conv_not_decidable`**: terms modulo convertibility do not decide their own equality

Not proved here. The interface uses the weak `s` axiom; the usual strong form
(Kleene equality) is not assumed, and the results here do not distinguish the
two. Composition and equivalence transitivity are supplied by `PcaK1More`;
`PcaCanonical*` subsequently formalizes Curry numerals, decidable applicative
morphisms and the initiality comparisons for `K1`. The remaining 2-category
structure and λ-terms modulo β themselves are not formalized: `pk1Conv`
plays the latter role, and the argument applies verbatim to any nontrivial
total combinatory algebra.
-/
import TreeCalculus.Effective
import TreeCalculus.Meaning

namespace TreeCalculus

/-! ## Partial combinatory algebras -/

/-- **A partial combinatory algebra**, with the weak `s` axiom: application is
a single-valued relation, `k a b = a`, `s a b` is defined, and `s a b c` has
the value of `a c (b c)` whenever that is defined. -/
structure Pk1Pca where
  A : Type
  app : A → A → A → Prop
  det : ∀ {a b r r' : A}, app a b r → app a b r' → r = r'
  k : A
  s : A
  k_ax : ∀ a b, ∃ ka, app k a ka ∧ app ka b a
  s_ax : ∀ a b, ∃ sa sab, app s a sa ∧ app sa b sab ∧
    ∀ c ac bc r, app a c ac → app b c bc → app ac bc r → app sab c r

namespace Pk1Pca

variable (P : Pk1Pca)

theorem exists_kv (a : P.A) : ∃ ka, P.app P.k a ka ∧ ∀ b, P.app ka b a := by
  obtain ⟨ka, h1, -⟩ := P.k_ax a a
  refine ⟨ka, h1, fun b => ?_⟩
  obtain ⟨ka', h1', h2'⟩ := P.k_ax a b
  rw [P.det h1 h1']
  exact h2'

/-- The value of `k a`. -/
noncomputable def kv (a : P.A) : P.A := Classical.choose (P.exists_kv a)

theorem kv_app (a : P.A) : P.app P.k a (P.kv a) := (Classical.choose_spec (P.exists_kv a)).1

theorem kv_app2 (a b : P.A) : P.app (P.kv a) b a := (Classical.choose_spec (P.exists_kv a)).2 b

theorem exists_i : ∃ i, ∀ v, P.app i v v := by
  obtain ⟨sk, skk, -, -, h3⟩ := P.s_ax P.k P.k
  exact ⟨skk, fun v => h3 v (P.kv v) (P.kv v) v (P.kv_app v) (P.kv_app v) (P.kv_app2 v _)⟩

/-- The identity `i = s k k`. -/
noncomputable def iE : P.A := Classical.choose P.exists_i

theorem iE_app (v : P.A) : P.app P.iE v v := Classical.choose_spec P.exists_i v

/-- The boolean "false", `k i`; "true" is `k`. -/
noncomputable def ffE : P.A := P.kv P.iE

theorem ffE_app2 (x y : P.A) : ∃ i, P.app P.ffE x i ∧ P.app i y y :=
  ⟨P.iE, P.kv_app2 _ _, P.iE_app y⟩

/-- If the two booleans coincide, the algebra has one element. -/
theorem trivial_of_k_eq_ff (h : P.k = P.ffE) (x y : P.A) : x = y := by
  have h1 : P.app P.ffE x (P.kv x) := h ▸ P.kv_app x
  have h2 : P.app P.ffE x P.iE := P.kv_app2 _ _
  have e := P.det h1 h2
  have h3 := P.kv_app2 x y
  rw [e] at h3
  exact P.det h3 (P.iE_app y)

end Pk1Pca

/-! ## Terms and bracket abstraction -/

/-- Terms with constants from `X` and variables from `V`. -/
inductive Pk1Tm (X : Type) (V : Type) : Type where
  | var : V → Pk1Tm X V
  | const : X → Pk1Tm X V
  | app : Pk1Tm X V → Pk1Tm X V → Pk1Tm X V

/-- Evaluation of a term in a PCA, under an assignment of the variables. -/
inductive Pk1Ev (P : Pk1Pca) {V : Type} (ρ : V → P.A) : Pk1Tm P.A V → P.A → Prop where
  | var (v : V) : Pk1Ev P ρ (.var v) (ρ v)
  | const (a : P.A) : Pk1Ev P ρ (.const a) a
  | app {t u : Pk1Tm P.A V} {a b r : P.A} :
      Pk1Ev P ρ t a → Pk1Ev P ρ u b → P.app a b r → Pk1Ev P ρ (.app t u) r

/-- Extend an assignment by a value for the new variable `none`. -/
def pk1Ext {X V : Type} (ρ : V → X) (a : X) : Option V → X
  | none => a
  | some v => ρ v

/-- Bracket abstraction of the variable `none`. -/
def pk1Lam {X V : Type} (k s : X) : Pk1Tm X (Option V) → Pk1Tm X V
  | .var none => .app (.app (.const s) (.const k)) (.const k)
  | .var (some v) => .app (.const k) (.var v)
  | .const a => .app (.const k) (.const a)
  | .app t u => .app (.app (.const s) (pk1Lam k s t)) (pk1Lam k s u)

/-- **Combinatory completeness.** The abstraction of a term is defined, and
applied to `v` it has every value the body has with `v` for the variable. -/
theorem pk1Lam_spec (P : Pk1Pca) {V : Type} (ρ : V → P.A) :
    ∀ t : Pk1Tm P.A (Option V), ∃ f, Pk1Ev P ρ (pk1Lam P.k P.s t) f ∧
      ∀ v r, Pk1Ev P (pk1Ext ρ v) t r → P.app f v r
  | .var none => by
    obtain ⟨sk, skk, h1, h2, h3⟩ := P.s_ax P.k P.k
    refine ⟨skk, .app (.app (.const _) (.const _) h1) (.const _) h2, fun v r h => ?_⟩
    cases h
    exact h3 v (P.kv v) (P.kv v) v (P.kv_app v) (P.kv_app v) (P.kv_app2 v _)
  | .var (some w) => by
    refine ⟨P.kv (ρ w), .app (.const _) (.var w) (P.kv_app _), fun v r h => ?_⟩
    cases h
    exact P.kv_app2 _ _
  | .const a => by
    refine ⟨P.kv a, .app (.const _) (.const a) (P.kv_app _), fun v r h => ?_⟩
    cases h
    exact P.kv_app2 _ _
  | .app t u => by
    obtain ⟨ft, hft, ht⟩ := pk1Lam_spec P ρ t
    obtain ⟨fu, hfu, hu⟩ := pk1Lam_spec P ρ u
    obtain ⟨sa, sab, h1, h2, h3⟩ := P.s_ax ft fu
    refine ⟨sab, .app (.app (.const _) hft h1) hfu h2, fun v r h => ?_⟩
    cases h with
    | app h4 h5 h6 => exact h3 v _ _ r (ht v _ h4) (hu v _ h5) h6

/-! ## Applicative morphisms and equivalence -/

/-- **An applicative morphism** (Longley): a total relation with a realizer of
application. -/
structure Pk1Mor (P Q : Pk1Pca) where
  rel : P.A → Q.A → Prop
  total : ∀ a, ∃ b, rel a b
  realized : ∃ r : Q.A, ∀ a a' c b b', P.app a a' c → rel a b → rel a' b' →
    ∃ rb rbb', Q.app r b rb ∧ Q.app rb b' rbb' ∧ rel c rbb'

/-- The preorder on relations into `Q`: `γ ≤ δ` when one element of `Q` takes
every `γ`-image of a point to a `δ`-image of the same point. -/
def Pk1Le (Q : Pk1Pca) {X : Type} (γ δ : X → Q.A → Prop) : Prop :=
  ∃ t : Q.A, ∀ x b, γ x b → ∃ b', Q.app t b b' ∧ δ x b'

/-- Composition of relations, first `γ` then `δ`. -/
def pk1Comp {X Y Z : Type} (γ : X → Y → Prop) (δ : Y → Z → Prop) : X → Z → Prop :=
  fun x z => ∃ y, γ x y ∧ δ y z

/-- **Applicative equivalence**: morphisms both ways whose composites are
isomorphic to the identities in the preorder `Pk1Le`. -/
def Pk1Equiv (P Q : Pk1Pca) : Prop :=
  ∃ (γ : Pk1Mor P Q) (δ : Pk1Mor Q P),
    Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel δ.rel)
    ∧ Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a')
    ∧ Pk1Le Q (fun b b' => b = b') (pk1Comp δ.rel γ.rel)
    ∧ Pk1Le Q (pk1Comp δ.rel γ.rel) (fun b b' => b = b')

/-- The identity morphism. -/
noncomputable def pk1MorId (P : Pk1Pca) : Pk1Mor P P where
  rel := fun a b => a = b
  total := fun a => ⟨a, rfl⟩
  realized := ⟨P.iE, by
    rintro a a' c b b' h rfl rfl
    exact ⟨a, c, P.iE_app a, h, rfl⟩⟩

theorem pk1Equiv_refl (P : Pk1Pca) : Pk1Equiv P P := by
  have h1 : Pk1Le P (fun a a' => a = a') (pk1Comp (pk1MorId P).rel (pk1MorId P).rel) :=
    ⟨P.iE, by rintro _ _ rfl; exact ⟨_, P.iE_app _, _, rfl, rfl⟩⟩
  have h2 : Pk1Le P (pk1Comp (pk1MorId P).rel (pk1MorId P).rel) (fun a a' => a = a') :=
    ⟨P.iE, by rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, P.iE_app _, rfl⟩⟩
  exact ⟨pk1MorId P, pk1MorId P, h1, h2, h1, h2⟩

theorem pk1Equiv_symm {P Q : Pk1Pca} (h : Pk1Equiv P Q) : Pk1Equiv Q P := by
  obtain ⟨γ, δ, h1, h2, h3, h4⟩ := h
  exact ⟨δ, γ, h3, h4, h1, h2⟩

/-! ## Decidability -/

/-- **A decidable PCA**: one element decides equality of all elements, with
values the booleans `k` and `k i`. -/
def Pk1Decidable (P : Pk1Pca) : Prop :=
  ∃ E : P.A, ∀ a a', ∃ Ea, P.app E a Ea ∧ (a = a' → P.app Ea a' P.k)
    ∧ (a ≠ a' → P.app Ea a' P.ffE)

/-- **No total PCA with two distinct elements is decidable.** -/
theorem pk1_total_not_decidable (P : Pk1Pca) (htot : ∀ a b : P.A, ∃ r, P.app a b r)
    (hnt : ∃ a b : P.A, a ≠ b) : ¬ Pk1Decidable P := by
  rintro ⟨E, hE⟩
  obtain ⟨a0, a1, hne⟩ := hnt
  let body : Pk1Tm P.A (Option Empty) :=
    .app (.app (.app (.app (.const E) (.app (.var none) (.var none))) (.const P.k))
      (.const P.ffE)) (.const P.k)
  obtain ⟨g, -, hg⟩ := pk1Lam_spec P (fun e : Empty => e.elim) body
  obtain ⟨gg, hgg⟩ := htot g g
  obtain ⟨Eg, hEg, hT, hF⟩ := hE gg P.k
  have hxx : Pk1Ev P (pk1Ext (fun e : Empty => e.elim) g) (.app (.var none) (.var none)) gg :=
    .app (.var none) (.var none) hgg
  by_cases h : gg = P.k
  · have hev : Pk1Ev P (pk1Ext (fun e : Empty => e.elim) g) body P.ffE :=
      .app (.app (.app (.app (.const E) hxx hEg) (.const _) (hT h)) (.const _)
        (P.kv_app _)) (.const _) (P.kv_app2 _ _)
    have e := P.det (hg _ _ hev) hgg
    exact hne (P.trivial_of_k_eq_ff (e.trans h).symm a0 a1)
  · obtain ⟨i, hi1, hi2⟩ := P.ffE_app2 P.ffE P.k
    have hev : Pk1Ev P (pk1Ext (fun e : Empty => e.elim) g) body P.k :=
      .app (.app (.app (.app (.const E) hxx hEg) (.const _) (hF h)) (.const _) hi1)
        (.const _) hi2
    exact h (P.det hgg (hg _ _ hev))

/-! ## Instances -/

/-- **Kleene's first algebra** on numbers: application is `Tree.KNat`, the
partial recursive universal function `evalP`. -/
noncomputable def pk1K1 : Pk1Pca where
  A := Nat
  app := Tree.KNat
  det := Tree.KNat.det
  k := Classical.choose Tree.knat_pca.1
  s := Classical.choose Tree.knat_pca.2
  k_ax := Classical.choose_spec Tree.knat_pca.1
  s_ax := Classical.choose_spec Tree.knat_pca.2

theorem pk1K1_app : pk1K1.app = Tree.KNat := rfl

/-- **Trees** with application `Tree.Eval`. -/
def pk1Tree : Pk1Pca where
  A := Tree
  app := Tree.Eval
  det := Tree.Eval.det
  k := Tree.kT
  s := Tree.sT
  k_ax := Tree.pca.1
  s_ax := Tree.pca.2

/-- `s` in a tree algebra: `s a = △ (△ a)`, so `s a b c = a c (b c)`. -/
def pk1TaS (A : Type) [TreeAlgebra A] : A :=
  TreeAlgebra.app (TreeAlgebra.app TreeAlgebra.node (TreeAlgebra.app TreeAlgebra.node
    (TreeAlgebra.app (TreeAlgebra.app TreeAlgebra.node TreeAlgebra.node) TreeAlgebra.node)))
    TreeAlgebra.node

theorem pk1TaS_app (A : Type) [TreeAlgebra A] (a : A) :
    TreeAlgebra.app (pk1TaS A) a
      = TreeAlgebra.app TreeAlgebra.node (TreeAlgebra.app TreeAlgebra.node a) := by
  unfold pk1TaS
  rw [TreeAlgebra.ruleS, TreeAlgebra.ruleK]

/-- **Every tree algebra is a total PCA**, with `k = △ △`. -/
def pk1OfTreeAlgebra (A : Type) [TreeAlgebra A] : Pk1Pca where
  A := A
  app := fun a b r => r = TreeAlgebra.app a b
  det := by
    intro a b r r' h h'
    rw [h, h']
  k := TreeAlgebra.app TreeAlgebra.node TreeAlgebra.node
  s := pk1TaS A
  k_ax := fun a b => ⟨_, rfl, (TreeAlgebra.ruleK a b).symm⟩
  s_ax := by
    intro a b
    refine ⟨_, _, rfl, rfl, ?_⟩
    rintro c ac bc r rfl rfl rfl
    rw [pk1TaS_app, TreeAlgebra.ruleS]

theorem pk1OfTreeAlgebra_total (A : Type) [TreeAlgebra A] (a b : A) :
    ∃ r, (pk1OfTreeAlgebra A).app a b r :=
  ⟨_, rfl⟩

/-- **Closed tree-calculus terms modulo convertibility**: a total PCA, the
analogue for tree calculus of λ-terms modulo β. -/
def pk1Conv : Pk1Pca := pk1OfTreeAlgebra (Tm.TermModel Empty)

theorem pk1Conv_nontrivial : ∃ a b : pk1Conv.A, a ≠ b := by
  have h : TreeAlgebra.IsNontrivial (Tm.TermModel Empty) := Tm.termModel_nontrivial
  exact h

/-- **Terms modulo convertibility do not decide their own equality.** -/
theorem pk1Conv_not_decidable : ¬ Pk1Decidable pk1Conv :=
  pk1_total_not_decidable pk1Conv (pk1OfTreeAlgebra_total (Tm.TermModel Empty)) pk1Conv_nontrivial

/-- The one-point PCA. -/
def pk1One : Pk1Pca where
  A := Unit
  app := fun _ _ _ => True
  det := fun _ _ => rfl
  k := ()
  s := ()
  k_ax := fun _ _ => ⟨(), trivial, trivial⟩
  s_ax := fun _ _ => ⟨(), (), trivial, trivial, fun _ _ _ _ _ _ _ => trivial⟩

end TreeCalculus
