import TreeCalculus.Meaning

namespace TreeCalculus

universe u v

/-! ## Programming with trees: abstraction, recursion, equality

Call-by-value combinatory completeness with parameters, Kleene's second
recursion theorem, structural recursion, and a program that decides equality
of trees. -/

namespace Tree

/-- Applicative expressions over trees, with variables in `V`. -/
inductive Expr (V : Type) where
  | var : V → Expr V
  | const : Tree → Expr V
  | app : Expr V → Expr V → Expr V

namespace Expr
variable {V : Type}

/-- Call-by-value evaluation of an expression in an environment. -/
inductive Ev (ρ : V → Tree) : Expr V → Tree → Prop where
  | var (x) : Ev ρ (var x) (ρ x)
  | const (t) : Ev ρ (const t) t
  | app {e1 e2 a b r} : Ev ρ e1 a → Ev ρ e2 b → Eval a b r → Ev ρ (app e1 e2) r

theorem Ev.det {ρ : V → Tree} {e : Expr V} {a b : Tree} (h : Ev ρ e a) (h' : Ev ρ e b) :
    a = b := by
  induction h generalizing b with
  | var x => cases h'; rfl
  | const t => cases h'; rfl
  | app _ _ h3 ih1 ih2 =>
    cases h' with
    | app h1' h2' h3' =>
      have e1 := ih1 h1'
      have e2 := ih2 h2'
      subst e1 e2
      exact h3.det h3'

/-- Extend an environment with a value for the newest variable. -/
def ext (ρ : V → Tree) (v : Tree) : Option V → Tree
  | none => v
  | some x => ρ x

/-- Bracket abstraction of the newest variable. -/
def abs : Expr (Option V) → Expr V
  | var none => const (fork (stem (stem leaf)) leaf)
  | var (some x) => app (const (stem leaf)) (var x)
  | const a => const (fork leaf a)
  | app p q => app (app (const leaf) (app (const leaf) (abs p))) (abs q)

/-- An abstraction always evaluates: it is a closure. -/
theorem abs_value (ρ : V → Tree) : ∀ e : Expr (Option V), ∃ f, Ev ρ (abs e) f
  | var none => ⟨_, .const _⟩
  | var (some x) => ⟨fork leaf (ρ x), .app (.const _) (.var x) (Eval.stem _ _)⟩
  | const a => ⟨_, .const _⟩
  | app p q => by
    obtain ⟨a, ha⟩ := abs_value ρ p
    obtain ⟨b, hb⟩ := abs_value ρ q
    exact ⟨fork (stem a) b,
      .app (.app (.const _) (.app (.const _) ha (Eval.leaf _)) (Eval.leaf _)) hb
        (Eval.stem _ _)⟩

/-- **Combinatory completeness, call by value, with parameters.** Applying the
closure of `e` to `v` computes whatever `e` computes with the variable bound
to `v`. -/
theorem abs_spec {ρ : V → Tree} : ∀ {e : Expr (Option V)} {f v r : Tree},
    Ev ρ (abs e) f → Ev (ext ρ v) e r → Eval f v r := by
  intro e
  induction e with
  | var x =>
    intro f v r hf hr
    cases x with
    | none => cases hf; cases hr; exact idT_eval v
    | some x =>
      cases hf with
      | app h1 h2 h3 =>
        cases h1; cases h2; cases h3; cases hr
        exact Eval.k _ _
  | const a => intro f v r hf hr; cases hf; cases hr; exact Eval.k _ _
  | app p q ihp ihq =>
    intro f v r hf hr
    cases hf with
    | app h1 hb h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4
        cases h5 with
        | app h7 ha h8 =>
          cases h7; cases h8; cases h6; cases h3
          cases hr with
          | app hp hq hpq => exact Eval.s (ihp ha hp) (ihq hb hq) hpq

/-- The converse: a closure does nothing but run its body. -/
theorem abs_spec_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {f v r : Tree},
    Ev ρ (abs e) f → Eval f v r → Ev (ext ρ v) e r := by
  intro e
  induction e with
  | var x =>
    intro f v r hf hr
    cases x with
    | none =>
      cases hf
      have e := hr.det (idT_eval v)
      subst e
      exact Ev.var none
    | some x =>
      cases hf with
      | app h1 h2 h3 =>
        cases h1; cases h2; cases h3; cases hr
        exact Ev.var (some x)
  | const a => intro f v r hf hr; cases hf; cases hr; exact Ev.const a
  | app p q ihp ihq =>
    intro f v r hf hr
    cases hf with
    | app h1 hb h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4
        cases h5 with
        | app h7 ha h8 =>
          cases h7; cases h8; cases h6; cases h3
          cases hr with
          | s h1' h2' h3' => exact Ev.app (ihp ha h1') (ihq hb h2') h3'

/-- A triage closure, as an expression. -/
def tri (w x y : Expr V) : Expr V :=
  app (app (const leaf) (app (app (const leaf) w) x)) y

theorem tri_ev {ρ : V → Tree} {w x y : Expr V} {w' x' y' : Tree}
    (hw : Ev ρ w w') (hx : Ev ρ x x') (hy : Ev ρ y y') :
    Ev ρ (tri w x y) (fork (fork w' x') y') :=
  .app (.app (.const _) (.app (.app (.const _) hw (Eval.leaf _)) hx (Eval.stem _ _))
    (Eval.leaf _)) hy (Eval.stem _ _)

end Expr

open Expr

/-- The empty environment. -/
def ρ0 : Empty → Tree := fun e => nomatch e

/-- **Kleene's second recursion theorem.** For every tree `f` there is a tree
`x` that behaves like `f` applied to `x` itself. Since a tree is its own
code, the first and second recursion theorems coincide here. -/
theorem second_recursion (f : Tree) :
    ∃ x : Tree, ∀ fx, Eval f x fx → ∀ v r, Eval x v r ↔ Eval fx v r := by
  let inner : Expr (Option (Option Empty)) :=
    .app (.app (.var (some none)) (.var (some none))) (.var none)
  obtain ⟨ω, hω⟩ := abs_value ρ0 (.app (.const f) (abs inner))
  obtain ⟨x, hx⟩ := abs_value (ext ρ0 ω) inner
  refine ⟨x, fun fx hfx v r => ?_⟩
  have hωω : Eval ω ω fx := abs_spec hω (Ev.app (.const f) hx hfx)
  constructor
  · intro h
    have h' : Ev (ext (ext ρ0 ω) v)
        (.app (.app (.var (some none)) (.var (some none))) (.var none)) r :=
      abs_spec_conv hx h
    cases h' with
    | app h1 h2 h3 =>
      cases h2
      cases h1 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        have e := h6.det hωω
        subst e
        exact h3
  · intro h
    exact abs_spec hx (Ev.app (Ev.app (Ev.var (some none)) (Ev.var (some none)) hωω)
      (Ev.var none) h)

/-- **Structural recursion.** Given a value for leaves and step functions for
stems and forks, there is a tree that folds them over its argument. -/
theorem cata (a b c : Tree) : ∃ rec : Tree,
    Eval rec leaf a
    ∧ (∀ u ru r, Eval rec u ru → Eval b ru r → Eval rec (stem u) r)
    ∧ (∀ u v ru rv cu r, Eval rec u ru → Eval rec v rv → Eval c ru cu → Eval cu rv r →
        Eval rec (fork u v) r) := by
  let bE : Expr (Option (Option (Option Empty))) :=
    .app (.const b) (.app (.var (some (some none))) (.var none))
  let cE : Expr (Option (Option (Option (Option Empty)))) :=
    .app (.app (.const c) (.app (.var (some (some (some none)))) (.var (some none))))
      (.app (.var (some (some (some none)))) (.var none))
  let body : Expr (Option (Option Empty)) :=
    .app (tri (.const a) (abs bE) (abs (abs cE))) (.var none)
  obtain ⟨F, hF⟩ := abs_value ρ0 (abs body)
  obtain ⟨x, hx⟩ := second_recursion F
  obtain ⟨fx, hfx⟩ := abs_value (ext ρ0 x) body
  have hFx : Eval F x fx := abs_spec hF hfx
  have unfold : ∀ t r, Ev (ext (ext ρ0 x) t) body r → Eval x t r :=
    fun t r h => (hx fx hFx t r).mpr (abs_spec hfx h)
  refine ⟨x, ?_, ?_, ?_⟩
  · obtain ⟨bcl, hb⟩ := abs_value (ext (ext ρ0 x) leaf) bE
    obtain ⟨ccl, hc⟩ := abs_value (ext (ext ρ0 x) leaf) (abs cE)
    exact unfold _ _ (Ev.app (tri_ev (.const a) hb hc) (Ev.var none) (Eval.tleaf _ _ _))
  · intro u ru r hru hbr
    obtain ⟨bcl, hb⟩ := abs_value (ext (ext ρ0 x) (stem u)) bE
    obtain ⟨ccl, hc⟩ := abs_value (ext (ext ρ0 x) (stem u)) (abs cE)
    refine unfold _ _ (Ev.app (tri_ev (.const a) hb hc) (Ev.var none) (Eval.tstem ?_))
    exact abs_spec hb (Ev.app (.const b) (Ev.app (Ev.var (some (some none))) (Ev.var none) hru) hbr)
  · intro u v ru rv cu r hru hrv hc1 hc2
    obtain ⟨bcl, hb⟩ := abs_value (ext (ext ρ0 x) (fork u v)) bE
    obtain ⟨ccl, hc⟩ := abs_value (ext (ext ρ0 x) (fork u v)) (abs cE)
    obtain ⟨cu', hcu'⟩ := abs_value (ext (ext (ext ρ0 x) (fork u v)) u) cE
    refine unfold _ _ (Ev.app (tri_ev (.const a) hb hc) (Ev.var none)
      (Eval.tfork (abs_spec hc hcu') ?_))
    exact abs_spec hcu' (Ev.app
      (Ev.app (.const c) (Ev.app (Ev.var (some (some (some none)))) (Ev.var (some none)) hru) hc1)
      (Ev.app (Ev.var (some (some (some none)))) (Ev.var none) hrv) hc2)

/-! ### Equality of trees is a program -/

/-- `K ff` and `K (K ff)`. -/
def kff : Tree := fork leaf ff
def kkff : Tree := fork leaf (fork leaf ff)
/-- Is the argument a leaf? -/
def isLeafT : Tree := fork (fork tt kff) kkff

theorem exists_stemCase :
    ∃ bT : Tree, ∀ p, Eval bT p (fork (fork ff p) kkff) := by
  obtain ⟨bT, hbT⟩ := abs_value ρ0 (tri (.const ff) (.var none) (.const kkff))
  exact ⟨bT, fun p => abs_spec hbT (tri_ev (.const ff) (Ev.var none) (.const kkff))⟩

theorem exists_forkCase :
    ∃ cT : Tree, ∀ p q, ∃ cp clo, Eval cT p cp ∧ Eval cp q (fork (fork ff kff) clo)
      ∧ ∀ u' v' x y res, Eval p u' x → Eval q v' y →
          Eval (fork (fork ff (fork leaf y)) leaf) x res →
          ∃ m, Eval clo u' m ∧ Eval m v' res := by
  let cinner : Expr (Option (Option (Option (Option Empty)))) :=
    .app (tri (.const ff)
        (.app (.const (stem leaf)) (.app (.var (some (some none))) (.var none)))
        (.const leaf))
      (.app (.var (some (some (some none)))) (.var (some none)))
  let body : Expr (Option (Option Empty)) :=
    tri (.const ff) (.const kff) (abs (abs cinner))
  obtain ⟨cT, hcT⟩ := abs_value ρ0 (abs body)
  refine ⟨cT, fun p q => ?_⟩
  obtain ⟨cp, hcp⟩ := abs_value (ext ρ0 p) body
  obtain ⟨clo, hclo⟩ := abs_value (ext (ext ρ0 p) q) (abs cinner)
  refine ⟨cp, clo, abs_spec hcT hcp,
    abs_spec hcp (tri_ev (.const ff) (.const kff) hclo), ?_⟩
  intro u' v' x y res hx hy hres
  obtain ⟨m, hm⟩ := abs_value (ext (ext (ext ρ0 p) q) u') cinner
  refine ⟨m, abs_spec hclo hm, abs_spec hm ?_⟩
  exact Ev.app
    (tri_ev (.const ff)
      (Ev.app (.const _) (Ev.app (Ev.var (some (some none))) (Ev.var none) hy) (Eval.stem _ _))
      (.const leaf))
    (Ev.app (Ev.var (some (some (some none)))) (Ev.var (some none)) hx) hres

/-- **Equality of trees is decided by a tree.** There is a program `eq` such
that `eq t s` evaluates to `tt` when `t = s` and to `ff` otherwise. -/
theorem exists_eq : ∃ eq : Tree, ∀ t : Tree, ∃ p, Eval eq t p
    ∧ ∀ s, (t = s → Eval p s tt) ∧ (t ≠ s → Eval p s ff) := by
  obtain ⟨bT, hbT⟩ := exists_stemCase
  obtain ⟨cT, hcT⟩ := exists_forkCase
  obtain ⟨eq, h0, h1, h2⟩ := cata isLeafT bT cT
  refine ⟨eq, fun t => ?_⟩
  induction t with
  | leaf =>
    refine ⟨isLeafT, h0, fun s => ?_⟩
    cases s with
    | leaf => exact ⟨fun _ => Eval.tleaf _ _ _, fun h => absurd rfl h⟩
    | stem u => exact ⟨(fun h => nomatch h), fun _ => Eval.tstem (Eval.k _ _)⟩
    | fork u v => exact ⟨(fun h => nomatch h), fun _ => Eval.tfork (Eval.k _ _) (Eval.k _ _)⟩
  | stem u ih =>
    obtain ⟨pu, hpu, hspec⟩ := ih
    refine ⟨fork (fork ff pu) kkff, h1 u pu _ hpu (hbT pu), fun s => ?_⟩
    cases s with
    | leaf => exact ⟨(fun h => nomatch h), fun _ => Eval.tleaf _ _ _⟩
    | stem u' =>
      exact ⟨fun h => Eval.tstem ((hspec u').1 (by injection h)),
             fun h => Eval.tstem ((hspec u').2 (fun e => h (by rw [e])))⟩
    | fork u' v' =>
      exact ⟨(fun h => nomatch h), fun _ => Eval.tfork (Eval.k _ _) (Eval.k _ _)⟩
  | fork u v ihu ihv =>
    obtain ⟨pu, hpu, hsu⟩ := ihu
    obtain ⟨pv, hpv, hsv⟩ := ihv
    obtain ⟨cp, clo, hc1, hc2, hclo⟩ := hcT pu pv
    refine ⟨fork (fork ff kff) clo, h2 u v pu pv cp _ hpu hpv hc1 hc2, fun s => ?_⟩
    cases s with
    | leaf => exact ⟨(fun h => nomatch h), fun _ => Eval.tleaf _ _ _⟩
    | stem u' => exact ⟨(fun h => nomatch h), fun _ => Eval.tstem (Eval.k _ _)⟩
    | fork u' v' =>
      cases Classical.em (u = u') with
      | inl hu =>
        cases Classical.em (v = v') with
        | inl hv =>
          obtain ⟨m, hm1, hm2⟩ := hclo u' v' tt tt tt ((hsu u').1 hu) ((hsv v').1 hv)
            (Eval.tstem (Eval.k _ _))
          exact ⟨fun _ => Eval.tfork hm1 hm2, fun h => absurd (by rw [hu, hv]) h⟩
        | inr hv =>
          obtain ⟨m, hm1, hm2⟩ := hclo u' v' tt ff ff ((hsu u').1 hu) ((hsv v').2 hv)
            (Eval.tstem (Eval.k _ _))
          exact ⟨fun h => absurd (by injection h) hv, fun _ => Eval.tfork hm1 hm2⟩
      | inr hu =>
        cases Classical.em (v = v') with
        | inl hv =>
          obtain ⟨m, hm1, hm2⟩ := hclo u' v' ff tt ff ((hsu u').2 hu) ((hsv v').1 hv)
            (Eval.tleaf _ _ _)
          exact ⟨fun h => absurd (by injection h) hu, fun _ => Eval.tfork hm1 hm2⟩
        | inr hv =>
          obtain ⟨m, hm1, hm2⟩ := hclo u' v' ff ff ff ((hsu u').2 hu) ((hsv v').2 hv)
            (Eval.tleaf _ _ _)
          exact ⟨fun h => absurd (by injection h) hu, fun _ => Eval.tfork hm1 hm2⟩

end Tree


/-! ## A modal type discipline for code and behaviour, and its abstraction theorem

Types are partial equivalence relations on trees. `box A` is `A` with equality
replaced by identity of trees: the type of code for `A`. Typing is semantic,
in the style of types-as-predicates: a judgement says that an expression
sends related environments to related results. The typing rules below are
proved sound, and their soundness is the abstraction theorem. -/

namespace Tree
open Expr

/-- The code modality: the same inhabitants, compared by identity. -/
def PER.box (R : PER) : PER where
  rel := fun a b => a = b ∧ R.rel a a
  symm := by rintro a b ⟨h, r⟩; subst h; exact ⟨rfl, r⟩
  trans := by rintro a b c ⟨h1, r⟩ ⟨h2, _⟩; exact ⟨h1.trans h2, r⟩

/-- `□A → A`: forget the implementation. -/
theorem box_T (R : PER) : (R.box.arrow R).rel idT idT := by
  rintro a b ⟨h, r⟩
  subst h
  exact ⟨a, a, idT_eval a, idT_eval a, r⟩

/-- `□A → □□A`: code of code is code. -/
theorem box_4 (R : PER) : (R.box.arrow R.box.box).rel idT idT := by
  rintro a b ⟨h, r⟩
  subst h
  exact ⟨a, a, idT_eval a, idT_eval a, rfl, rfl, r⟩

/-- `□(A → B) → □A → □B`: one implementation applied to one realizer. -/
theorem box_K (R S : PER) :
    ((R.arrow S).box.arrow (R.box.arrow S.box)).rel idT idT := by
  rintro f g ⟨h, hf⟩
  subst h
  refine ⟨f, f, idT_eval f, idT_eval f, ?_⟩
  rintro a b ⟨hab, ha⟩
  subst hab
  obtain ⟨c, d, h1, h2, h3⟩ := hf a a ha
  have e := h1.det h2
  subst e
  exact ⟨c, c, h1, h1, rfl, h3⟩

/-- **Maps out of `□A` are exactly the maps on code.** A tree is a map
`□A → B` precisely when it is total on the inhabitants of `A`, with no
requirement that it respect their equality. -/
theorem box_arrow_iff (R S : PER) (g : Tree) :
    (R.box.arrow S).rel g g ↔ ∀ a, R.rel a a → ∃ b, Eval g a b ∧ S.rel b b := by
  constructor
  · intro h a ha
    obtain ⟨c, d, h1, h2, h3⟩ := h a a ⟨rfl, ha⟩
    have e := h1.det h2
    subst e
    exact ⟨c, h1, h3⟩
  · rintro h a b ⟨hab, ha⟩
    subst hab
    obtain ⟨c, hc, hS⟩ := h a ha
    exact ⟨c, c, hc, hc, hS⟩

/-- The identity is not a map `A → □A`: behaviours cannot be read as code. -/
theorem id_not_quote (R : PER) :
    ¬ ((R.arrow R).arrow (R.arrow R).box).rel idT idT := by
  intro h
  obtain ⟨c, d, h1, h2, h3, _⟩ := h idT idT' (idT_rel_idT' R)
  have e1 := h1.det (idT_eval idT)
  have e2 := h2.det (idT_eval idT')
  subst e1 e2
  cases h3

/-- The reflective test is typable once its argument is boxed. -/
theorem probeTotal_boxed (R : PER) :
    ((R.arrow R).box.arrow boolPER).rel probeTotal probeTotal := by
  rw [box_arrow_iff]
  intro a _
  obtain ⟨b, hb, h⟩ := probeTotal_total a
  refine ⟨b, hb, ?_⟩
  rcases h with h | h
  · exact .inl ⟨h, h⟩
  · exact .inr ⟨h, h⟩

/-- Semantic typing: related environments give related results. -/
def Sem {V : Type} (Γ : V → PER) (e : Expr V) (A : PER) : Prop :=
  ∀ ρ ρ' : V → Tree, (∀ x, (Γ x).rel (ρ x) (ρ' x)) →
    ∃ r r', Ev ρ e r ∧ Ev ρ' e r' ∧ A.rel r r'

/-- Extend a context with a type for the newest variable. -/
def extΓ {V : Type} (Γ : V → PER) (A : PER) : Option V → PER
  | none => A
  | some x => Γ x

/-- Typing rules. A variable whose type is boxed is a code variable; any
other variable is a behaviour variable. -/
inductive Typed : {V : Type} → (V → PER) → Expr V → PER → Prop where
  | var {V : Type} (Γ : V → PER) (x : V) : Typed Γ (.var x) (Γ x)
  | const {V : Type} (Γ : V → PER) {t : Tree} {A : PER} :
      A.rel t t → Typed Γ (.const t) A
  | app {V : Type} {Γ : V → PER} {e1 e2 : Expr V} {A B : PER} :
      Typed Γ e1 (A.arrow B) → Typed Γ e2 A → Typed Γ (.app e1 e2) B
  | lam {V : Type} {Γ : V → PER} {e : Expr (Option V)} {A B : PER} :
      Typed (extΓ Γ A) e B → Typed Γ (Expr.abs e) (A.arrow B)
  | boxI {V : Type} {Γ : V → PER} {e : Expr V} {A : PER} :
      (∀ x a b, (Γ x).rel a b → a = b) → Typed Γ e A → Typed Γ e A.box
  | boxE {V : Type} {Γ : V → PER} {e : Expr V} {A : PER} :
      Typed Γ e A.box → Typed Γ e A
  | reflect {V : Type} {Γ : V → PER} {e : Expr V} {g : Tree} {A B : PER} :
      (∀ a, A.rel a a → ∃ b, Eval g a b ∧ B.rel b b) → Typed Γ e A.box →
      Typed Γ (.app (.const g) e) B

/-- **Abstraction theorem.** Every typed expression sends related
environments to related results. -/
theorem abstraction {V : Type} {Γ : V → PER} {e : Expr V} {A : PER}
    (h : Typed Γ e A) : Sem Γ e A := by
  induction h with
  | var Γ x => intro ρ ρ' hρ; exact ⟨ρ x, ρ' x, .var x, .var x, hρ x⟩
  | const Γ ht => intro ρ ρ' _; exact ⟨_, _, .const _, .const _, ht⟩
  | app _ _ ih1 ih2 =>
    intro ρ ρ' hρ
    obtain ⟨f, f', hf, hf', hff⟩ := ih1 ρ ρ' hρ
    obtain ⟨a, a', ha, ha', haa⟩ := ih2 ρ ρ' hρ
    obtain ⟨c, d, hc, hd, hcd⟩ := hff a a' haa
    exact ⟨c, d, .app hf ha hc, .app hf' ha' hd, hcd⟩
  | @lam V Γ e A B _ ih =>
    intro ρ ρ' hρ
    obtain ⟨f, hf⟩ := abs_value ρ e
    obtain ⟨f', hf'⟩ := abs_value ρ' e
    refine ⟨f, f', hf, hf', ?_⟩
    intro a b hab
    obtain ⟨r, r', hr, hr', hB⟩ := ih (ext ρ a) (ext ρ' b) (by
      intro x
      cases x with
      | none => exact hab
      | some x => exact hρ x)
    exact ⟨r, r', abs_spec hf hr, abs_spec hf' hr', hB⟩
  | boxI hdisc _ ih =>
    intro ρ ρ' hρ
    have e : ρ = ρ' := funext fun x => hdisc x _ _ (hρ x)
    subst e
    obtain ⟨r, r', hr, hr', hA⟩ := ih ρ ρ hρ
    have e := hr.det hr'
    subst e
    exact ⟨r, r, hr, hr, rfl, hA⟩
  | boxE _ ih =>
    intro ρ ρ' hρ
    obtain ⟨r, r', hr, hr', hbox⟩ := ih ρ ρ' hρ
    obtain ⟨e, hA⟩ := hbox
    subst e
    exact ⟨r, r, hr, hr', hA⟩
  | reflect hg _ ih =>
    intro ρ ρ' hρ
    obtain ⟨r, r', hr, hr', hbox⟩ := ih ρ ρ' hρ
    obtain ⟨e, hA⟩ := hbox
    subst e
    obtain ⟨b, hgb, hB⟩ := hg r hA
    exact ⟨b, b, .app (.const _) hr hgb, .app (.const _) hr' hgb, hB⟩

/-- **The optimizer's licence.** In a typed program, a behaviour variable may
be replaced by any related implementation without changing the result up to
the result type's equality. -/
theorem rewrite_sound {V : Type} {Γ : V → PER} {e : Expr (Option V)} {A B : PER}
    (h : Typed (extΓ Γ A) e B) {ρ : V → Tree} (hρ : ∀ x, (Γ x).rel (ρ x) (ρ x))
    {v v' : Tree} (hv : A.rel v v') :
    ∃ r r', Ev (ext ρ v) e r ∧ Ev (ext ρ v') e r' ∧ B.rel r r' := by
  apply abstraction h
  intro x
  cases x with
  | none => exact hv
  | some x => exact hρ x

/-- Without the box, the reflective test is not typable at any function type:
the two contexts cannot be merged. -/
theorem probe_not_sem (R : PER) :
    ¬ Sem (fun _ : Unit => R.arrow R) (.app (.const probeTotal) (.var ())) boolPER := by
  intro h
  obtain ⟨r, r', hr, hr', hrel⟩ := h (fun _ => idT) (fun _ => idT') (fun _ => idT_rel_idT' R)
  cases hr with
  | app h1 h2 h3 =>
    cases h1; cases h2
    cases hr' with
    | app h1' h2' h3' =>
      cases h1'; cases h2'
      have e1 := h3.det (Eval.tfork (Eval.k _ _) (Eval.tleaf _ _ _))
      have e2 := h3'.det (Eval.tfork (Eval.k _ _) (Eval.tstem (Eval.k _ _)))
      subst e1 e2
      rcases hrel with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

end Tree


/-! ## Rice's theorem: decidable properties of behaviour are trivial -/

namespace Tree
open Expr

/-- Two trees have the same behaviour when they agree on every argument. -/
def BehEq (t s : Tree) : Prop := ∀ v r, Eval t v r ↔ Eval s v r

/-- **Rice's theorem for tree calculus.** A total test that respects
behaviour gives the same answer on every tree. Tests on code, such as
`probeTotal`, are exactly the ones that escape this. -/
theorem rice (d : Tree) (htot : ∀ t, Eval d t tt ∨ Eval d t ff)
    (hext : ∀ t s, BehEq t s → (Eval d t tt ↔ Eval d s tt)) :
    (∀ t, Eval d t tt) ∨ (∀ t, Eval d t ff) := by
  have hne : ∀ t, Eval d t tt → Eval d t ff → False := by
    intro t h1 h2
    cases h1.det h2
  cases Classical.em (∃ a, Eval d a tt) with
  | inr hno =>
    right
    intro t
    cases htot t with
    | inl h => exact absurd ⟨t, h⟩ hno
    | inr h => exact h
  | inl ha =>
    cases Classical.em (∃ b, Eval d b ff) with
    | inr hno =>
      left
      intro t
      cases htot t with
      | inl h => exact h
      | inr h => exact absurd ⟨t, h⟩ hno
    | inl hb =>
      exfalso
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      -- `f x` is `b` when the test accepts `x`, and `a` when it rejects.
      obtain ⟨f, hf⟩ := abs_value ρ0
        (.app (.const (fork (fork a (fork leaf b)) leaf)) (.app (.const d) (.var none)))
      obtain ⟨x, hx⟩ := second_recursion f
      cases htot x with
      | inl hxt =>
        have hfx : Eval f x b :=
          abs_spec hf (Ev.app (.const _) (Ev.app (.const d) (Ev.var none) hxt)
            (Eval.tstem (Eval.k _ _)))
        exact hne b ((hext x b (hx b hfx)).mp hxt) hb
      | inr hxf =>
        have hfx : Eval f x a :=
          abs_spec hf (Ev.app (.const _) (Ev.app (.const d) (Ev.var none) hxf)
            (Eval.tleaf _ _ _))
        exact hne x ((hext x a (hx a hfx)).mpr ha) hxf

/-- Membership in a function type depends only on behaviour. -/
theorem arrow_rel_behEq (R S : PER) {t s : Tree} (h : BehEq t s) :
    (R.arrow S).rel t t ↔ (R.arrow S).rel s s := by
  constructor
  · intro ht a b hab
    obtain ⟨c, d, h1, h2, h3⟩ := ht a b hab
    exact ⟨c, d, (h a c).mp h1, (h b d).mp h2, h3⟩
  · intro hs a b hab
    obtain ⟨c, d, h1, h2, h3⟩ := hs a b hab
    exact ⟨c, d, (h a c).mpr h1, (h b d).mpr h2, h3⟩

/-- **Function types are not runnable predicates.** If a tree decides
membership in `R → S`, then that type contains every tree or none. -/
theorem arrow_not_decidable (R S : PER) (d : Tree)
    (hd : ∀ t, ((R.arrow S).rel t t → Eval d t tt) ∧ (¬ (R.arrow S).rel t t → Eval d t ff)) :
    (∀ t, (R.arrow S).rel t t) ∨ (∀ t, ¬ (R.arrow S).rel t t) := by
  have hne : ∀ t, Eval d t tt → Eval d t ff → False := by
    intro t h1 h2
    cases h1.det h2
  have htot : ∀ t, Eval d t tt ∨ Eval d t ff := fun t =>
    (Classical.em ((R.arrow S).rel t t)).elim (fun h => .inl ((hd t).1 h))
      (fun h => .inr ((hd t).2 h))
  have hin : ∀ t, Eval d t tt → (R.arrow S).rel t t := fun t h =>
    Classical.byContradiction fun hn => hne t h ((hd t).2 hn)
  have hext : ∀ t s, BehEq t s → (Eval d t tt ↔ Eval d s tt) := fun t s hb =>
    ⟨fun h => (hd s).1 ((arrow_rel_behEq R S hb).mp (hin t h)),
     fun h => (hd t).1 ((arrow_rel_behEq R S hb).mpr (hin s h))⟩
  cases rice d htot hext with
  | inl h => exact .inl fun t => hin t (h t)
  | inr h => exact .inr fun t ht => hne t ((hd t).1 ht) (h t)

/-! ### Products of partial equivalence relations -/

/-- Product type: forks whose children are related componentwise. -/
def PER.prod (R S : PER) : PER where
  rel := fun p q => ∃ a b a' b', p = fork a b ∧ q = fork a' b' ∧ R.rel a a' ∧ S.rel b b'
  symm := by
    rintro p q ⟨a, b, a', b', rfl, rfl, h1, h2⟩
    exact ⟨a', b', a, b, rfl, rfl, R.symm h1, S.symm h2⟩
  trans := by
    rintro p q r ⟨a, b, a', b', rfl, rfl, h1, h2⟩ ⟨a2, b2, a3, b3, e, rfl, h3, h4⟩
    injection e with e1 e2
    subst e1 e2
    exact ⟨a, b, a3, b3, rfl, rfl, R.trans h1 h3, S.trans h2 h4⟩

/-- First projection: `triage{△, △, K}`. -/
def fstT : Tree := fork (fork leaf leaf) (stem leaf)
/-- Second projection: `triage{△, △, K I}`. -/
def sndT : Tree := fork (fork leaf leaf) (fork leaf idT)

theorem fst_typed (R S : PER) : ((R.prod S).arrow R).rel fstT fstT := by
  rintro p q ⟨a, b, a', b', rfl, rfl, h1, _⟩
  exact ⟨a, a', Eval.tfork (Eval.stem _ _) (Eval.k _ _),
    Eval.tfork (Eval.stem _ _) (Eval.k _ _), h1⟩

theorem snd_typed (R S : PER) : ((R.prod S).arrow S).rel sndT sndT := by
  rintro p q ⟨a, b, a', b', rfl, rfl, _, h2⟩
  exact ⟨b, b', Eval.tfork (Eval.k _ _) (idT_eval _),
    Eval.tfork (Eval.k _ _) (idT_eval _), h2⟩

/-- Pairing is typed: the constructor `△` itself is the pairing map. -/
theorem pair_typed (R S : PER) : (R.arrow (S.arrow (R.prod S))).rel leaf leaf := by
  intro a a' ha
  refine ⟨stem a, stem a', Eval.leaf _, Eval.leaf _, ?_⟩
  intro b b' hb
  exact ⟨fork a b, fork a' b', Eval.stem _ _, Eval.stem _ _, a, b, a', b', rfl, rfl, ha, hb⟩

end Tree

/-! ## The lazy-tree model is a tree-reflexive object, with `c` a bijection -/

namespace Lazy
open PT

theorem app_bot (Z : Lazy) : app bot Z = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases a with
    | bot =>
      cases n with
      | zero => simp only [papp] at hle; cases hle; trivial
      | succ n => simp only [papp] at hle; cases hle; trivial
    | leaf => exact False.elim ha
    | stem _ => exact False.elim ha
    | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (app bot Z).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

theorem app_fork_bot (Y Z : Lazy) : app (fork bot Y) Z = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; trivial
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; trivial
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork _ _ => exact False.elim ha.1
  · intro h
    cases d with
    | bot => exact (app _ Z).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

theorem app_tri_bot (W X Y : Lazy) : app (fork (fork W X) Y) bot = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases b with
    | bot =>
      cases n with
      | zero => simp only [papp] at hle; cases hle; trivial
      | succ n =>
        cases a with
        | bot => simp only [papp] at hle; cases hle; trivial
        | leaf => exact False.elim ha
        | stem _ => exact False.elim ha
        | fork p y =>
          cases p with
          | bot => simp only [papp] at hle; cases hle; trivial
          | leaf => exact False.elim ha.1
          | stem _ => exact False.elim ha.1
          | fork _ _ => simp only [papp] at hle; cases hle; trivial
    | leaf => exact False.elim hb
    | stem _ => exact False.elim hb
    | fork _ _ => exact False.elim hb
  · intro h
    cases d with
    | bot => exact (app _ bot).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

/-- The structure map `(1 + D + D × D)⊥ → D`. -/
def c : Shape Lazy → Lazy
  | .bot => bot
  | .leaf => leaf
  | .stem u => stem u
  | .fork u v => fork u v

theorem stem_inj {I J : Lazy} (h : stem I = stem J) : I = J := by
  apply ext
  intro d
  have := congrArg (fun K => K.mem (.stem d)) h
  exact iff_of_eq this

theorem fork_inj {I J I' J' : Lazy} (h : fork I J = fork I' J') : I = I' ∧ J = J' := by
  constructor
  · apply ext
    intro d
    have e := congrArg (fun K => K.mem (.fork d .bot)) h
    have e' : (I.mem d ∧ J.mem .bot) ↔ (I'.mem d ∧ J'.mem .bot) := iff_of_eq e
    exact ⟨fun hd => (e'.mp ⟨hd, J.ideal.bot⟩).1, fun hd => (e'.mpr ⟨hd, J'.ideal.bot⟩).1⟩
  · apply ext
    intro d
    have e := congrArg (fun K => K.mem (.fork .bot d)) h
    have e' : (I.mem .bot ∧ J.mem d) ↔ (I'.mem .bot ∧ J'.mem d) := iff_of_eq e
    exact ⟨fun hd => (e'.mp ⟨I.ideal.bot, hd⟩).2, fun hd => (e'.mpr ⟨I'.ideal.bot, hd⟩).2⟩

/-- The structure map is injective. -/
theorem c_injective : ∀ s s' : Shape Lazy, c s = c s' → s = s' := by
  intro s s' h
  have at_ (p : PT) : (c s).mem p ↔ (c s').mem p := by rw [h]
  cases s with
  | bot =>
    cases s' with
    | bot => rfl
    | leaf => exact False.elim ((at_ .leaf).mpr trivial)
    | stem u => exact False.elim ((at_ (.stem .bot)).mpr u.ideal.bot)
    | fork u v => exact False.elim ((at_ (.fork .bot .bot)).mpr ⟨u.ideal.bot, v.ideal.bot⟩)
  | leaf =>
    cases s' with
    | bot => exact False.elim ((at_ .leaf).mp trivial)
    | leaf => rfl
    | stem u => exact False.elim ((at_ .leaf).mp trivial)
    | fork u v => exact False.elim ((at_ .leaf).mp trivial)
  | stem u =>
    cases s' with
    | bot => exact False.elim ((at_ (.stem .bot)).mp u.ideal.bot)
    | leaf => exact False.elim ((at_ .leaf).mpr trivial)
    | stem u' => rw [stem_inj h]
    | fork u' v' => exact False.elim ((at_ (.stem .bot)).mp u.ideal.bot)
  | fork u v =>
    cases s' with
    | bot => exact False.elim ((at_ (.fork .bot .bot)).mp ⟨u.ideal.bot, v.ideal.bot⟩)
    | leaf => exact False.elim ((at_ .leaf).mpr trivial)
    | stem u' => exact False.elim ((at_ (.stem .bot)).mpr u'.ideal.bot)
    | fork u' v' =>
      obtain ⟨h1, h2⟩ := fork_inj h
      rw [h1, h2]

/-- The structure map is surjective. -/
theorem c_surjective (I : Lazy) : ∃ s, c s = I := by
  rcases shape I with h | h | ⟨J, h⟩ | ⟨J, K, h⟩
  · exact ⟨.bot, h.symm⟩
  · exact ⟨.leaf, h.symm⟩
  · exact ⟨.stem J, h.symm⟩
  · exact ⟨.fork J K, h.symm⟩

/-- The inverse of the structure map. -/
noncomputable def d (I : Lazy) : Shape Lazy := Classical.choose (c_surjective I)

theorem c_d (I : Lazy) : c (d I) = I := Classical.choose_spec (c_surjective I)

theorem d_c (s : Shape Lazy) : d (c s) = s := c_injective _ _ (c_d (c s))

/-- **`D ≅ (1 + D + D × D)⊥`, and application is the evaluator.** The lazy
trees form a tree-reflexive object whose structure map is a bijection. -/
noncomputable def treeReflexive : TreeReflexive Lazy where
  c := c
  d := d
  dc := d_c
  app := app
  app_eq := by
    intro a z
    obtain ⟨s, rfl⟩ := c_surjective a
    rw [d_c]
    cases s with
    | bot => exact app_bot z
    | leaf => exact app_leaf z
    | stem u => exact app_stem u z
    | fork p y =>
      obtain ⟨sp, rfl⟩ := c_surjective p
      simp only [d_c]
      cases sp with
      | bot => exact app_fork_bot y z
      | leaf => exact app_K y z
      | stem x => exact app_S x y z
      | fork w x =>
        obtain ⟨sz, rfl⟩ := c_surjective z
        simp only [d_c]
        cases sz with
        | bot => exact app_tri_bot w x y
        | leaf => exact app_tl w x y
        | stem u => exact app_ts w x y u
        | fork u v => exact app_tf w x y u v

end Lazy


/-! ## Natural numbers: `△ⁿ△`, successor and iteration -/

namespace Tree

/-- The numeral `n`, as `△ⁿ△`. -/
def num : Nat → Tree
  | 0 => leaf
  | n + 1 => stem (num n)

/-- The type of natural numbers. -/
def natPER : PER where
  rel := fun a b => ∃ n, a = num n ∧ b = num n
  symm := by rintro a b ⟨n, h1, h2⟩; exact ⟨n, h2, h1⟩
  trans := by
    rintro a b c ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
    exact ⟨m, h1.trans (h2.symm.trans h3), h4⟩

/-- Successor is the operator `△` itself. -/
theorem succ_typed : (natPER.arrow natPER).rel leaf leaf := by
  rintro a b ⟨n, rfl, rfl⟩
  exact ⟨num (n + 1), num (n + 1), Eval.leaf _, Eval.leaf _, n + 1, rfl, rfl⟩

/-- **Iteration.** For any type `A`, a start value and a step function give a
map out of the natural numbers that satisfies the two recursion equations. -/
theorem nat_iter (A : PER) {a b : Tree} (ha : A.rel a a) (hb : (A.arrow A).rel b b) :
    ∃ it : Tree, (natPER.arrow A).rel it it
      ∧ Eval it (num 0) a
      ∧ ∀ n r, Eval it (num n) r → ∃ r', Eval b r r' ∧ Eval it (num (n + 1)) r' := by
  obtain ⟨it, h0, h1, _⟩ := cata a b leaf
  have key : ∀ n, ∃ r, Eval it (num n) r ∧ A.rel r r := by
    intro n
    induction n with
    | zero => exact ⟨a, h0, ha⟩
    | succ n ih =>
      obtain ⟨r, hr, hrr⟩ := ih
      obtain ⟨c, d, hc, hd, hcd⟩ := hb r r hrr
      have e := hc.det hd
      subst e
      exact ⟨c, h1 _ _ _ hr hc, hcd⟩
  refine ⟨it, ?_, h0, ?_⟩
  · rintro x y ⟨n, rfl, rfl⟩
    obtain ⟨r, hr, hrr⟩ := key n
    exact ⟨r, r, hr, hr, hrr⟩
  · intro n r hr
    obtain ⟨r0, hr0, hrr0⟩ := key n
    have e := hr.det hr0
    subst e
    obtain ⟨c, d, hc, _, _⟩ := hb r r hrr0
    exact ⟨c, hc, h1 _ _ _ hr hc⟩

end Tree


/-! ## Closures as a function, and the impossibility of canonical codes -/

namespace Tree
namespace Expr
variable {V : Type}

/-- The closure of an abstraction, computed directly from the environment. -/
def lam (ρ : V → Tree) : Expr (Option V) → Tree
  | var none => fork (stem (stem leaf)) leaf
  | var (some x) => fork leaf (ρ x)
  | const a => fork leaf a
  | app p q => fork (stem (lam ρ p)) (lam ρ q)

theorem lam_ev (ρ : V → Tree) : ∀ e : Expr (Option V), Ev ρ (abs e) (lam ρ e)
  | var none => .const _
  | var (some x) => .app (.const _) (.var x) (Eval.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) (.app (.const _) (lam_ev ρ p) (Eval.leaf _)) (Eval.leaf _))
      (lam_ev ρ q) (Eval.stem _ _)

/-- Applying a closure runs its body. -/
theorem lam_spec {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree}
    (h : Ev (ext ρ v) e r) : Eval (lam ρ e) v r :=
  abs_spec (lam_ev ρ e) h

theorem lam_spec_conv {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree}
    (h : Eval (lam ρ e) v r) : Ev (ext ρ v) e r :=
  abs_spec_conv (lam_ev ρ e) h

end Expr

open Expr

theorem BehEq.symm {t s : Tree} (h : BehEq t s) : BehEq s t := fun v r => (h v r).symm

theorem BehEq.trans {t s u : Tree} (h1 : BehEq t s) (h2 : BehEq s u) : BehEq t u :=
  fun v r => (h1 v r).trans (h2 v r)

/-- **There is no quote for behaviours.** No tree chooses, for every tree, a
canonical representative of its behaviour. So the map from code to behaviour
has no computable section: `□A → A` cannot be split. -/
theorem no_canonical_code :
    ¬ ∃ q : Tree, (∀ t, ∃ c, Eval q t c ∧ BehEq c t)
      ∧ (∀ t s c c', BehEq t s → Eval q t c → Eval q s c' → c = c') := by
  rintro ⟨q, hq1, hq2⟩
  obtain ⟨eq, heq⟩ := exists_eq
  obtain ⟨c0, hc0, hb0⟩ := hq1 leaf
  obtain ⟨p0, hp0, hspec⟩ := heq c0
  -- `d t` tests whether the canonical code of `t` is that of `leaf`.
  let dE : Expr (Option Empty) :=
    .app (.app (.const eq) (.const c0)) (.app (.const q) (.var none))
  have hyes : ∀ t c, Eval q t c → c0 = c → Eval (lam ρ0 dE) t tt := fun t c hc he =>
    lam_spec (Ev.app (Ev.app (.const eq) (.const c0) hp0)
      (Ev.app (.const q) (Ev.var none) hc) ((hspec c).1 he))
  have hno : ∀ t c, Eval q t c → c0 ≠ c → Eval (lam ρ0 dE) t ff := fun t c hc he =>
    lam_spec (Ev.app (Ev.app (.const eq) (.const c0) hp0)
      (Ev.app (.const q) (Ev.var none) hc) ((hspec c).2 he))
  have hchar : ∀ t c, Eval q t c → (Eval (lam ρ0 dE) t tt ↔ c0 = c) := by
    intro t c hc
    constructor
    · intro h
      apply Classical.byContradiction
      intro hne
      cases h.det (hno t c hc hne)
    · exact hyes t c hc
  have htot : ∀ t, Eval (lam ρ0 dE) t tt ∨ Eval (lam ρ0 dE) t ff := by
    intro t
    obtain ⟨c, hc, _⟩ := hq1 t
    cases Classical.em (c0 = c) with
    | inl h => exact .inl (hyes t c hc h)
    | inr h => exact .inr (hno t c hc h)
  have hext : ∀ t s, BehEq t s → (Eval (lam ρ0 dE) t tt ↔ Eval (lam ρ0 dE) s tt) := by
    intro t s hts
    obtain ⟨c, hc, _⟩ := hq1 t
    obtain ⟨c', hc', _⟩ := hq1 s
    have e := hq2 t s c c' hts hc hc'
    subst e
    exact (hchar t c hc).trans (hchar s c hc').symm
  have hall : ∀ t, Eval (lam ρ0 dE) t tt := by
    cases rice _ htot hext with
    | inl h => exact h
    | inr h => cases (hyes leaf c0 hc0 rfl).det (h leaf)
  -- Hence every tree behaves like `leaf`, which is false.
  obtain ⟨c, hc, hb⟩ := hq1 (stem leaf)
  have e : c0 = c := (hchar _ c hc).mp (hall _)
  subst e
  have hbe : BehEq (stem leaf) leaf := hb.symm.trans hb0
  have := (hbe leaf (fork leaf leaf)).mp (Eval.stem _ _)
  cases this

end Tree


/-! ## First-order programs over trees

A small first-order, call-by-value language with recursion over the tree
datatype. Its definable functions are exactly the functions represented by
trees: every program compiles to a tree, and application is itself a program. -/

namespace Tree

/-- Expressions of the first-order language. Variables are de Bruijn indices.
`case e e0 e1 e2` inspects `e`: on a leaf it runs `e0`; on `stem u` it runs
`e1` with `u` bound; on `fork u v` it runs `e2` with `u` and `v` bound. -/
inductive FO where
  | var : Nat → FO
  | leaf : FO
  | stem : FO → FO
  | fork : FO → FO → FO
  | case : FO → FO → FO → FO → FO
  | call : Nat → FO → FO

/-- Big-step semantics. A program `P` is a list of function bodies; a body
has one free variable, its argument. -/
inductive Run (P : List FO) : List Tree → FO → Tree → Prop where
  | var {env i t} : env[i]? = some t → Run P env (.var i) t
  | leaf {env} : Run P env .leaf Tree.leaf
  | stem {env e t} : Run P env e t → Run P env (.stem e) (Tree.stem t)
  | fork {env e1 e2 t1 t2} : Run P env e1 t1 → Run P env e2 t2 →
      Run P env (.fork e1 e2) (Tree.fork t1 t2)
  | caseLeaf {env e e0 e1 e2 r} : Run P env e Tree.leaf → Run P env e0 r →
      Run P env (.case e e0 e1 e2) r
  | caseStem {env e e0 e1 e2 u r} : Run P env e (Tree.stem u) → Run P (u :: env) e1 r →
      Run P env (.case e e0 e1 e2) r
  | caseFork {env e e0 e1 e2 u v r} : Run P env e (Tree.fork u v) →
      Run P (v :: u :: env) e2 r → Run P env (.case e e0 e1 e2) r
  | call {env f e a body r} : Run P env e a → P[f]? = some body → Run P [a] body r →
      Run P env (.call f e) r

open Expr

/-! ### Compiling programs to trees -/

/-- An environment as a tree. -/
def encEnv : List Tree → Tree
  | [] => leaf
  | v :: vs => fork v (encEnv vs)

theorem fstT_eval (a b : Tree) : Eval fstT (fork a b) a :=
  Eval.tfork (Eval.stem _ _) (Eval.k _ _)

theorem sndT_eval (a b : Tree) : Eval sndT (fork a b) b :=
  Eval.tfork (Eval.k _ _) (idT_eval _)

/-- Lookup of the `i`-th entry of an encoded environment. -/
def nthT : Nat → Tree
  | 0 => fstT
  | i + 1 => lam ρ0 (.app (.const (nthT i)) (.app (.const sndT) (.var none)))

theorem nthT_spec : ∀ (i : Nat) (env : List Tree) (t : Tree),
    env[i]? = some t → Eval (nthT i) (encEnv env) t
  | 0, [], t, h => by cases h
  | 0, v :: vs, t, h => by
    cases h
    exact fstT_eval _ _
  | i + 1, [], t, h => by cases h
  | i + 1, v :: vs, t, h =>
    lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (sndT_eval _ _))
      (nthT_spec i vs t h))

/-- The closure for a one-variable branch: given `u`, then the state
`fork self env`, run `c` on `fork self (fork u env)`. -/
def branch1 (c : Tree) : Tree :=
  lam ρ0 (abs (.app (.const c)
    (.app (.app (.const leaf) (.app (.const fstT) (.var none)))
      (.app (.app (.const leaf) (.var (some none))) (.app (.const sndT) (.var none))))))

theorem branch1_spec {c s u envT r : Tree} (h : Eval c (fork s (fork u envT)) r) :
    ∃ m, Eval (branch1 c) u m ∧ Eval m (fork s envT) r := by
  refine ⟨_, lam_spec (lam_ev (ext ρ0 u) _), lam_spec ?_⟩
  exact Ev.app (.const c)
    (Ev.app (Ev.app (.const leaf) (Ev.app (.const fstT) (Ev.var none) (fstT_eval _ _))
        (Eval.leaf _))
      (Ev.app (Ev.app (.const leaf) (Ev.var (some none)) (Eval.leaf _))
        (Ev.app (.const sndT) (Ev.var none) (sndT_eval _ _)) (Eval.stem _ _))
      (Eval.stem _ _)) h

/-- The closure for a two-variable branch. -/
def branch2 (c : Tree) : Tree :=
  lam ρ0 (abs (abs (.app (.const c)
    (.app (.app (.const leaf) (.app (.const fstT) (.var none)))
      (.app (.app (.const leaf) (.var (some none)))
        (.app (.app (.const leaf) (.var (some (some none))))
          (.app (.const sndT) (.var none))))))))

theorem branch2_spec {c s u v envT r : Tree}
    (h : Eval c (fork s (fork v (fork u envT))) r) :
    ∃ m1 m2, Eval (branch2 c) u m1 ∧ Eval m1 v m2 ∧ Eval m2 (fork s envT) r := by
  refine ⟨_, _, lam_spec (lam_ev (ext ρ0 u) _), lam_spec (lam_ev (ext (ext ρ0 u) v) _),
    lam_spec ?_⟩
  exact Ev.app (.const c)
    (Ev.app (Ev.app (.const leaf) (Ev.app (.const fstT) (Ev.var none) (fstT_eval _ _))
        (Eval.leaf _))
      (Ev.app (Ev.app (.const leaf) (Ev.var (some none)) (Eval.leaf _))
        (Ev.app (Ev.app (.const leaf) (Ev.var (some (some none))) (Eval.leaf _))
          (Ev.app (.const sndT) (Ev.var none) (sndT_eval _ _)) (Eval.stem _ _))
        (Eval.stem _ _))
      (Eval.stem _ _)) h

/-- Compile an expression to a tree that expects the state `fork self env`,
where `self` maps function indices to their closures. -/
def comp : FO → Tree
  | .var i => lam ρ0 (.app (.const (nthT i)) (.app (.const sndT) (.var none)))
  | .leaf => fork leaf leaf
  | .stem e => lam ρ0 (.app (.const leaf) (.app (.const (comp e)) (.var none)))
  | .fork e1 e2 =>
    lam ρ0 (.app (.app (.const leaf) (.app (.const (comp e1)) (.var none)))
      (.app (.const (comp e2)) (.var none)))
  | .case e e0 e1 e2 =>
    lam ρ0 (.app
      (.app (tri (.const (comp e0)) (.const (branch1 (comp e1))) (.const (branch2 (comp e2))))
        (.app (.const (comp e)) (.var none)))
      (.var none))
  | .call f e =>
    lam ρ0 (.app (.app (.app (.const fstT) (.var none)) (.const (num f)))
      (.app (.const (comp e)) (.var none)))

/-- The closure of a function body: given `self`, then the argument. -/
def bodyT (b : FO) : Tree :=
  lam ρ0 (abs (.app (.const (comp b))
    (.app (.app (.const leaf) (.var (some none)))
      (.app (.app (.const leaf) (.var none)) (.const leaf)))))

/-- Dispatch on a function index. -/
def sel : List FO → Tree
  | [] => leaf
  | b :: bs => fork (fork (bodyT b) (sel bs)) leaf

theorem sel_spec : ∀ (P : List FO) (f : Nat) (body : FO),
    P[f]? = some body → Eval (sel P) (num f) (bodyT body)
  | [], f, body, h => by cases h
  | b :: bs, 0, body, h => by
    cases h
    exact Eval.tleaf _ _ _
  | b :: bs, f + 1, body, h => Eval.tstem (sel_spec bs f body h)

/-- Compiled code simulates the source, given a correct function table. -/
theorem comp_sound {P : List FO} {x : Tree}
    (hx : ∀ f body, P[f]? = some body → ∃ C, Eval x (num f) C
      ∧ ∀ a r, Eval (comp body) (fork x (fork a leaf)) r → Eval C a r)
    {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    Eval (comp e) (fork x (encEnv env)) r := by
  induction h with
  | var hv =>
    exact lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (sndT_eval _ _))
      (nthT_spec _ _ _ hv))
  | leaf => exact Eval.k _ _
  | stem _ ih =>
    exact lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) ih) (Eval.leaf _))
  | fork _ _ ih1 ih2 =>
    exact lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) ih1) (Eval.leaf _))
      (Ev.app (.const _) (Ev.var none) ih2) (Eval.stem _ _))
  | caseLeaf _ _ ih ih0 =>
    exact lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) ih) (Eval.tleaf _ _ _))
      (Ev.var none) ih0)
  | caseStem _ _ ih ih1 =>
    obtain ⟨m, hm1, hm2⟩ := branch1_spec ih1
    exact lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) ih) (Eval.tstem hm1))
      (Ev.var none) hm2)
  | caseFork _ _ ih ih2 =>
    obtain ⟨m1, m2, h1, h2, h3⟩ := branch2_spec ih2
    exact lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) ih) (Eval.tfork h1 h2))
      (Ev.var none) h3)
  | call _ hP _ ih ihb =>
    obtain ⟨C, hC1, hC2⟩ := hx _ _ hP
    exact lam_spec (Ev.app
      (Ev.app (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (.const _) hC1)
      (Ev.app (.const _) (Ev.var none) ih) (hC2 _ _ ihb))

/-- **Every first-order program is represented by a tree.** For each program
there is a tree `x` that maps the index of a function to a closure computing
it. -/
theorem fo_representable (P : List FO) :
    ∃ x : Tree, ∀ f body, P[f]? = some body →
      ∃ C, Eval x (num f) C ∧ ∀ a r, Run P [a] body r → Eval C a r := by
  let FE : Expr (Option (Option Empty)) :=
    .app (.app (.const (sel P)) (.var none)) (.var (some none))
  obtain ⟨x, hx⟩ := second_recursion (lam ρ0 (abs FE))
  have hFx : Eval (lam ρ0 (abs FE)) x (lam (ext ρ0 x) FE) := lam_spec (lam_ev _ _)
  have table : ∀ f body, P[f]? = some body → ∃ C, Eval x (num f) C
      ∧ ∀ a r, Eval (comp body) (fork x (fork a leaf)) r → Eval C a r := by
    intro f body hP
    refine ⟨_, (hx _ hFx _ _).mpr (lam_spec (Ev.app
      (Ev.app (.const _) (Ev.var none) (sel_spec P f body hP)) (Ev.var (some none))
      (lam_spec (lam_ev (ext ρ0 x) _)))), ?_⟩
    intro a r h
    exact lam_spec (Ev.app (.const _)
      (Ev.app (Ev.app (.const _) (Ev.var (some none)) (Eval.leaf _))
        (Ev.app (Ev.app (.const _) (Ev.var none) (Eval.leaf _)) (.const _) (Eval.stem _ _))
        (Eval.stem _ _)) h)
  refine ⟨x, fun f body hP => ?_⟩
  obtain ⟨C, hC1, hC2⟩ := table f body hP
  exact ⟨C, hC1, fun a r hrun => hC2 a r (comp_sound table hrun)⟩

end Tree


/-! ### Application is a first-order program -/

namespace Tree

/-- Semantics relative to a specification `Q` of what calls return. Used to
reason about recursive programs without induction on call depth. -/
inductive RunS (Q : Nat → Tree → Tree → Prop) : List Tree → FO → Tree → Prop where
  | var {env i t} : env[i]? = some t → RunS Q env (.var i) t
  | leaf {env} : RunS Q env .leaf Tree.leaf
  | stem {env e t} : RunS Q env e t → RunS Q env (.stem e) (Tree.stem t)
  | fork {env e1 e2 t1 t2} : RunS Q env e1 t1 → RunS Q env e2 t2 →
      RunS Q env (.fork e1 e2) (Tree.fork t1 t2)
  | caseLeaf {env e e0 e1 e2 r} : RunS Q env e Tree.leaf → RunS Q env e0 r →
      RunS Q env (.case e e0 e1 e2) r
  | caseStem {env e e0 e1 e2 u r} : RunS Q env e (Tree.stem u) → RunS Q (u :: env) e1 r →
      RunS Q env (.case e e0 e1 e2) r
  | caseFork {env e e0 e1 e2 u v r} : RunS Q env e (Tree.fork u v) →
      RunS Q (v :: u :: env) e2 r → RunS Q env (.case e e0 e1 e2) r
  | call {env f e a r} : RunS Q env e a → Q f a r → RunS Q env (.call f e) r

/-- If every function body meets the specification assuming its calls do,
then every run meets it. -/
theorem Run.toSpec {P : List FO} {Q : Nat → Tree → Tree → Prop}
    (hQ : ∀ f body a r, P[f]? = some body → RunS Q [a] body r → Q f a r)
    {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) : RunS Q env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih (hQ _ _ _ _ hP ihb)

theorem RunS.var_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {i : Nat} {t : Tree}
    (h : RunS Q env (.var i) t) : env[i]? = some t := by
  cases h; assumption

theorem RunS.stem_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {e : FO} {r : Tree}
    (h : RunS Q env (.stem e) r) : ∃ t, r = Tree.stem t ∧ RunS Q env e t := by
  cases h with | stem h' => exact ⟨_, rfl, h'⟩

theorem RunS.fork_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {e1 e2 : FO} {r : Tree}
    (h : RunS Q env (.fork e1 e2) r) :
    ∃ t1 t2, r = Tree.fork t1 t2 ∧ RunS Q env e1 t1 ∧ RunS Q env e2 t2 := by
  cases h with | fork h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem RunS.call_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {f : Nat} {e : FO}
    {r : Tree} (h : RunS Q env (.call f e) r) : ∃ a, RunS Q env e a ∧ Q f a r := by
  cases h with | call h1 h2 => exact ⟨_, h1, h2⟩

theorem RunS.case_var_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {i : Nat}
    {e0 e1 e2 : FO} {r : Tree} (h : RunS Q env (.case (.var i) e0 e1 e2) r) :
    (env[i]? = some Tree.leaf ∧ RunS Q env e0 r)
    ∨ (∃ u, env[i]? = some (Tree.stem u) ∧ RunS Q (u :: env) e1 r)
    ∨ (∃ u v, env[i]? = some (Tree.fork u v) ∧ RunS Q (v :: u :: env) e2 r) := by
  cases h with
  | caseLeaf hs h0 => exact .inl ⟨hs.var_inv, h0⟩
  | caseStem hs h1 => exact .inr (.inl ⟨_, hs.var_inv, h1⟩)
  | caseFork hs h2 => exact .inr (.inr ⟨_, _, hs.var_inv, h2⟩)

/-- The triage case of application: environment `[x, w, y, _, z, …]`. -/
def appL4 : FO :=
  .case (.var 4) (.var 1) (.call 0 (.fork (.var 1) (.var 0)))
    (.call 0 (.fork (.call 0 (.fork (.var 4) (.var 1))) (.var 0)))

/-- The fork case of application: environment `[y, q, z, …]`. -/
def appL3 : FO :=
  .case (.var 1) (.var 0)
    (.call 0 (.fork (.call 0 (.fork (.var 0) (.var 3))) (.call 0 (.fork (.var 1) (.var 3)))))
    appL4

/-- Application once the pair is opened: environment `[z, a, …]`. -/
def appL2 : FO :=
  .case (.var 1) (.stem (.var 0)) (.fork (.var 0) (.var 1)) appL3

/-- **Application as a first-order program.** The argument is the pair
`fork a z`; the five rules and the two constructor cases appear as branches. -/
def appBody : FO := .case (.var 0) .leaf .leaf appL2

theorem app_run {P : List FO} (h0 : P[0]? = some appBody) {a b r : Tree}
    (h : Eval a b r) : Run P [fork a b] appBody r := by
  induction h with
  | leaf z =>
    exact Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) (Run.stem (Run.var rfl)))
  | stem u z =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseStem (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
  | k y z =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) (Run.var rfl)))
  | s _ _ _ ih1 ih2 ih3 =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
        (Run.call
          (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1)
            (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih2))
          h0 ih3)))
  | tleaf w x y =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseLeaf (Run.var rfl) (Run.var rfl))))
  | tstem _ ih =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseStem (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih))))
  | tfork _ _ ih1 ih2 =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseFork (Run.var rfl)
          (Run.call
            (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1) (Run.var rfl))
            h0 ih2))))

theorem appBody_spec {Q : Nat → Tree → Tree → Prop}
    (hQ : ∀ p r, Q 0 p r → ∀ a b, p = fork a b → Eval a b r)
    {a b r : Tree} (h : RunS Q [fork a b] appBody r) : Eval a b r := by
  rcases RunS.case_var_inv h with ⟨hv, _⟩ | ⟨u, hv, _⟩ | ⟨u, v, hv, h2⟩
  · simp at hv
  · simp at hv
  · simp at hv
    obtain ⟨rfl, rfl⟩ := hv
    rcases RunS.case_var_inv h2 with ⟨hv, h0⟩ | ⟨u, hv, h1⟩ | ⟨q, y, hv, h3⟩
    · simp at hv
      subst hv
      obtain ⟨t, rfl, ht⟩ := RunS.stem_inv h0
      have e := ht.var_inv
      simp at e
      subst e
      exact Eval.leaf _
    · simp at hv
      subst hv
      obtain ⟨t1, t2, rfl, ha, hb⟩ := RunS.fork_inv h1
      have e1 := ha.var_inv
      have e2 := hb.var_inv
      simp at e1 e2
      subst e1 e2
      exact Eval.stem _ _
    · simp at hv
      subst hv
      rcases RunS.case_var_inv h3 with ⟨hv, h0⟩ | ⟨x, hv, h1⟩ | ⟨w, x, hv, h4⟩
      · simp at hv
        subst hv
        have e := h0.var_inv
        simp at e
        subst e
        exact Eval.k _ _
      · simp at hv
        subst hv
        obtain ⟨p, hp, hq⟩ := RunS.call_inv h1
        obtain ⟨t1, t2, rfl, hc1, hc2⟩ := RunS.fork_inv hp
        obtain ⟨p1, hp1, hq1⟩ := RunS.call_inv hc1
        obtain ⟨p2, hp2, hq2⟩ := RunS.call_inv hc2
        obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv hp1
        obtain ⟨s3, s4, rfl, hs3, hs4⟩ := RunS.fork_inv hp2
        have e1 := hs1.var_inv
        have e2 := hs2.var_inv
        have e3 := hs3.var_inv
        have e4 := hs4.var_inv
        simp at e1 e2 e3 e4
        subst e1 e2 e3 e4
        exact Eval.s (hQ _ _ hq1 _ _ rfl) (hQ _ _ hq2 _ _ rfl) (hQ _ _ hq _ _ rfl)
      · simp at hv
        subst hv
        rcases RunS.case_var_inv h4 with ⟨hv, h0⟩ | ⟨u, hv, h1⟩ | ⟨u, v, hv, h2⟩
        · simp at hv
          subst hv
          have e := h0.var_inv
          simp at e
          subst e
          exact Eval.tleaf _ _ _
        · simp at hv
          subst hv
          obtain ⟨p, hp, hq⟩ := RunS.call_inv h1
          obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv hp
          have e1 := hs1.var_inv
          have e2 := hs2.var_inv
          simp at e1 e2
          subst e1 e2
          exact Eval.tstem (hQ _ _ hq _ _ rfl)
        · simp at hv
          subst hv
          obtain ⟨p, hp, hq⟩ := RunS.call_inv h2
          obtain ⟨t1, t2, rfl, hc1, hc2⟩ := RunS.fork_inv hp
          obtain ⟨p1, hp1, hq1⟩ := RunS.call_inv hc1
          obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv hp1
          have e1 := hs1.var_inv
          have e2 := hs2.var_inv
          have e3 := hc2.var_inv
          simp at e1 e2 e3
          subst e1 e2 e3
          exact Eval.tfork (hQ _ _ hq1 _ _ rfl) (hQ _ _ hq _ _ rfl)

/-- **Application is exactly the first-order program `appBody`.** -/
theorem app_definable {P : List FO} (h0 : P[0]? = some appBody) {a b r : Tree} :
    Run P [fork a b] appBody r ↔ Eval a b r := by
  constructor
  · intro h
    let Q : Nat → Tree → Tree → Prop := fun f p r => f = 0 → ∀ a b, p = fork a b → Eval a b r
    have hQ : ∀ f body a r, P[f]? = some body → RunS Q [a] body r → Q f a r := by
      intro f body a r hP hrun hf a' b' hp
      subst hf hp
      rw [h0] at hP
      cases hP
      exact appBody_spec (fun p r hq a b hp => hq rfl a b hp) hrun
    exact appBody_spec (fun p r hq a b hp => hq rfl a b hp) (Run.toSpec hQ h)
  · exact app_run h0

/-- A tree as a constant expression. -/
def quoteFO : Tree → FO
  | leaf => .leaf
  | stem t => .stem (quoteFO t)
  | fork t s => .fork (quoteFO t) (quoteFO s)

theorem quoteFO_run (P : List FO) (env : List Tree) : ∀ t : Tree, Run P env (quoteFO t) t
  | leaf => .leaf
  | stem t => .stem (quoteFO_run P env t)
  | fork t s => .fork (quoteFO_run P env t) (quoteFO_run P env s)

theorem quoteFO_inv {P : List FO} {env : List Tree} : ∀ {t s : Tree},
    Run P env (quoteFO t) s → s = t := by
  intro t
  induction t with
  | leaf => intro s h; cases h; rfl
  | stem t ih => intro s h; cases h with | stem h' => rw [ih h']
  | fork t u iht ihu => intro s h; cases h with | fork h1 h2 => rw [iht h1, ihu h2]

/-- **Every tree-represented function is first-order definable.** For each
tree `t` there is a program whose second function computes exactly `v ↦ t v`. -/
theorem representable_definable (t : Tree) :
    ∃ (P : List FO) (main : FO), P[1]? = some main ∧ ∀ v r, Run P [v] main r ↔ Eval t v r := by
  refine ⟨[appBody, .call 0 (.fork (quoteFO t) (.var 0))], _, rfl, fun v r => ?_⟩
  constructor
  · intro h
    cases h with
    | call harg hP hbody =>
      cases hP
      cases harg with
      | fork h1 h2 =>
        have e1 := quoteFO_inv h1
        cases h2 with
        | var hv =>
          cases hv
          subst e1
          exact (app_definable rfl).mp hbody
  · intro h
    exact Run.call (Run.fork (quoteFO_run _ _ t) (Run.var rfl)) rfl (app_run rfl h)

end Tree


/-! ## Dependent types over trees

Dependent function types, dependent pairs, identity types and refinements, as
partial equivalence relations. A family indexed by behaviour must respect
equality; a family indexed by code need not. -/

namespace Tree
open Expr

/-- A family of types over `A` that respects the equality of `A`. -/
structure Fam (A : PER) where
  fib : Tree → PER
  resp : ∀ {a a'}, A.rel a a' → ∀ c d, (fib a).rel c d ↔ (fib a').rel c d

/-- A constant family. -/
def Fam.const (A B : PER) : Fam A where
  fib := fun _ => B
  resp := fun _ _ _ => Iff.rfl

/-- **Families over code are unconstrained.** Any assignment of types to trees
is a family over `□A`: a type may depend on the code of a program in any way. -/
def Fam.ofBox (A : PER) (fib : Tree → PER) : Fam A.box where
  fib := fib
  resp := by
    rintro a a' ⟨h, _⟩ c d
    subst h
    exact Iff.rfl

/-- Dependent function type. -/
def PER.pi (A : PER) (B : Fam A) : PER where
  rel := fun f g => ∀ a a', A.rel a a' →
    ∃ c d, Eval f a c ∧ Eval g a' d ∧ (B.fib a).rel c d
  symm := by
    intro f g h a a' haa'
    obtain ⟨c, d, h1, h2, h3⟩ := h a' a (A.symm haa')
    exact ⟨d, c, h2, h1, (B.resp haa' d c).mpr ((B.fib a').symm h3)⟩
  trans := by
    intro f g k hfg hgk a a' haa'
    obtain ⟨c, d, h1, h2, h3⟩ := hfg a a' haa'
    obtain ⟨d', e, h4, h5, h6⟩ := hgk a' a' (A.trans (A.symm haa') haa')
    have e1 := h2.det h4
    subst e1
    exact ⟨c, e, h1, h5, (B.fib a).trans h3 ((B.resp haa' d e).mpr h6)⟩

/-- The simple function type is the dependent one at a constant family. -/
theorem pi_const (A B : PER) (f g : Tree) :
    (A.pi (Fam.const A B)).rel f g ↔ (A.arrow B).rel f g := Iff.rfl

/-- **Introduction for dependent functions.** If a body sends related
arguments to results related in the fibre, its closure is a dependent
function. -/
theorem pi_intro {V : Type} {A : PER} {B : Fam A} {ρ ρ' : V → Tree} {e : Expr (Option V)}
    (h : ∀ a a', A.rel a a' →
      ∃ r r', Ev (ext ρ a) e r ∧ Ev (ext ρ' a') e r' ∧ (B.fib a).rel r r') :
    (A.pi B).rel (lam ρ e) (lam ρ' e) := by
  intro a a' haa'
  obtain ⟨r, r', hr, hr', hB⟩ := h a a' haa'
  exact ⟨r, r', lam_spec hr, lam_spec hr', hB⟩

/-- **Elimination for dependent functions.** -/
theorem pi_elim {A : PER} {B : Fam A} {f g a a' : Tree}
    (hf : (A.pi B).rel f g) (ha : A.rel a a') :
    ∃ c d, Eval f a c ∧ Eval g a' d ∧ (B.fib a).rel c d := hf a a' ha

/-- Dependent pair type. -/
def PER.sigma (A : PER) (B : Fam A) : PER where
  rel := fun p q => ∃ a b a' b', p = fork a b ∧ q = fork a' b' ∧ A.rel a a'
    ∧ (B.fib a).rel b b'
  symm := by
    rintro p q ⟨a, b, a', b', rfl, rfl, h1, h2⟩
    exact ⟨a', b', a, b, rfl, rfl, A.symm h1, (B.resp h1 b' b).mp ((B.fib a).symm h2)⟩
  trans := by
    rintro p q r ⟨a, b, a', b', rfl, rfl, h1, h2⟩ ⟨a2, b2, a3, b3, e, rfl, h3, h4⟩
    injection e with e1 e2
    subst e1 e2
    exact ⟨a, b, a3, b3, rfl, rfl, A.trans h1 h3,
      (B.fib a).trans h2 ((B.resp h1 b' b3).mpr h4)⟩

theorem sigma_intro {A : PER} {B : Fam A} {a a' b b' : Tree}
    (ha : A.rel a a') (hb : (B.fib a).rel b b') :
    (A.sigma B).rel (fork a b) (fork a' b') :=
  ⟨a, b, a', b', rfl, rfl, ha, hb⟩

theorem sigma_fst (A : PER) (B : Fam A) : ((A.sigma B).arrow A).rel fstT fstT := by
  rintro p q ⟨a, b, a', b', rfl, rfl, h1, _⟩
  exact ⟨a, a', fstT_eval _ _, fstT_eval _ _, h1⟩

/-- The second projection lands in the fibre over the first. -/
theorem sigma_snd {A : PER} {B : Fam A} {p q : Tree} (h : (A.sigma B).rel p q) :
    ∃ a b b', Eval fstT p a ∧ Eval sndT p b ∧ Eval sndT q b' ∧ (B.fib a).rel b b' := by
  obtain ⟨a, b, a', b', rfl, rfl, _, h2⟩ := h
  exact ⟨a, b, b', fstT_eval _ _, sndT_eval _ _, sndT_eval _ _, h2⟩

/-- Identity type: inhabited, by `△`, exactly when the two points are equal. -/
def PER.eqv (A : PER) (a b : Tree) : PER where
  rel := fun p q => p = leaf ∧ q = leaf ∧ A.rel a b
  symm := by rintro p q ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  trans := by rintro p q r ⟨h1, _, h3⟩ ⟨_, h5, _⟩; exact ⟨h1, h5, h3⟩

theorem eqv_refl {A : PER} {a : Tree} (h : A.rel a a) : (A.eqv a a).rel leaf leaf :=
  ⟨rfl, rfl, h⟩

/-- Equality reflection: an inhabitant of the identity type gives equality. -/
theorem eqv_reflect {A : PER} {a b p q : Tree} (h : (A.eqv a b).rel p q) : A.rel a b := h.2.2

/-- Transport along an identity. -/
theorem eqv_transport {A : PER} (B : Fam A) {a b p q c d : Tree}
    (h : (A.eqv a b).rel p q) (hc : (B.fib a).rel c d) : (B.fib b).rel c d :=
  (B.resp h.2.2 c d).mp hc

/-- **Function extensionality.** Functions that agree on related arguments are
equal in the dependent function type. -/
theorem pi_funext {A : PER} {B : Fam A} {f g : Tree}
    (h : ∀ a a', A.rel a a' → ∃ c d, Eval f a c ∧ Eval g a' d ∧ (B.fib a).rel c d) :
    ((A.pi B).eqv f g).rel leaf leaf := ⟨rfl, rfl, h⟩

/-- Refinement: the inhabitants of `A` that satisfy an extensional property. -/
def PER.refine (A : PER) (φ : Tree → Prop) (hφ : ∀ a a', A.rel a a' → (φ a ↔ φ a')) : PER where
  rel := fun a b => A.rel a b ∧ φ a
  symm := by rintro a b ⟨h, ha⟩; exact ⟨A.symm h, (hφ a b h).mp ha⟩
  trans := by rintro a b c ⟨h1, ha⟩ ⟨h2, _⟩; exact ⟨A.trans h1 h2, ha⟩

/-- Refining code needs no extensionality: any property of trees refines `□A`. -/
def PER.refineCode (A : PER) (φ : Tree → Prop) : PER :=
  A.box.refine φ (by rintro a a' ⟨h, _⟩; subst h; exact Iff.rfl)

end Tree


/-! ## Cost: evaluation with an exact count of rule applications -/

namespace Tree
open Expr

/-- `EvalC a b r n`: applying `a` to `b` yields `r` using exactly `n` rule
applications. -/
inductive EvalC : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalC leaf z (stem z) 1
  | stem (u z) : EvalC (stem u) z (fork u z) 1
  | k (y z) : EvalC (fork leaf y) z y 1
  | s {x y z xz yz r n1 n2 n3} :
      EvalC x z xz n1 → EvalC y z yz n2 → EvalC xz yz r n3 →
      EvalC (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | tleaf (w x y) : EvalC (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : EvalC x u r n → EvalC (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} :
      EvalC y u yu n1 → EvalC yu v r n2 →
      EvalC (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)

theorem EvalC.cast {a b r : Tree} {n m : Nat} (h : EvalC a b r n) (e : n = m) :
    EvalC a b r m := e ▸ h

theorem EvalC.eval {a b r : Tree} {n : Nat} (h : EvalC a b r n) : Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- Every evaluation has a cost. -/
theorem Eval.cost {a b r : Tree} (h : Eval a b r) : ∃ n, EvalC a b r n := by
  induction h with
  | leaf z => exact ⟨1, .leaf z⟩
  | stem u z => exact ⟨1, .stem u z⟩
  | k y z => exact ⟨1, .k y z⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    exact ⟨_, .s h1 h2 h3⟩
  | tleaf w x y => exact ⟨1, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **Cost is deterministic.** The result and the number of steps are both
determined by the two trees. -/
theorem EvalC.det {a b r r' : Tree} {n m : Nat} (h : EvalC a b r n) (h' : EvalC a b r' m) :
    r = r' ∧ n = m := by
  induction h generalizing r' m with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | s _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e2 e1' e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, e'⟩ := ih h1
      subst e e'
      exact ⟨rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      subst e1 e1'
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e2 e2'
      exact ⟨rfl, rfl⟩

/-- More fuel never changes an answer. -/
theorem ap_mono : ∀ (n : Nat) (a b r : Tree), ap n a b = some r → ap (n + 1) a b = some r := by
  intro n
  induction n with
  | zero => intro a b r h; simp [ap] at h
  | succ n ih =>
    intro a b r h
    match a, b with
    | leaf, z => simpa [ap] using h
    | stem u, z => simpa [ap] using h
    | fork leaf y, z => simpa [ap] using h
    | fork (stem x) y, z =>
      simp only [ap] at h ⊢
      cases hx : ap n x z with
      | none => simp [hx] at h
      | some xz =>
        cases hy : ap n y z with
        | none => simp [hx, hy] at h
        | some yz =>
          simp [hx, hy] at h
          simp [ih _ _ _ hx, ih _ _ _ hy, ih _ _ _ h]
    | fork (fork w x) y, leaf => simpa [ap] using h
    | fork (fork w x) y, stem u =>
      simp only [ap] at h ⊢
      exact ih _ _ _ h
    | fork (fork w x) y, fork u v =>
      simp only [ap] at h ⊢
      cases hy : ap n y u with
      | none => simp [hy] at h
      | some yu =>
        simp [hy] at h
        simp [ih _ _ _ hy, ih _ _ _ h]

theorem ap_mono_le {n m : Nat} (hnm : n ≤ m) {a b r : Tree} (h : ap n a b = some r) :
    ap m a b = some r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ap_mono _ _ _ _ ih

/-- **The cost bounds the fuel.** The evaluator finds the answer with fuel
equal to the cost. -/
theorem EvalC.ap {a b r : Tree} {n : Nat} (h : EvalC a b r n) : ap n a b = some r := by
  induction h with
  | leaf z => rfl
  | stem u z => rfl
  | k y z => rfl
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    have e1 := ap_mono_le (show n1 ≤ n1 + n2 + n3 by omega) ih1
    have e2 := ap_mono_le (show n2 ≤ n1 + n2 + n3 by omega) ih2
    have e3 := ap_mono_le (show n3 ≤ n1 + n2 + n3 by omega) ih3
    simp [Tree.ap, e1, e2, e3]
  | tleaf w x y => rfl
  | tstem _ ih => simpa [Tree.ap] using ih
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    have e1 := ap_mono_le (show n1 ≤ n1 + n2 by omega) ih1
    have e2 := ap_mono_le (show n2 ≤ n1 + n2 by omega) ih2
    simp [Tree.ap, e1, e2]

/-- **The evaluator is correct and complete.** -/
theorem eval_iff_ap {a b r : Tree} : Eval a b r ↔ ∃ n, ap n a b = some r := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    exact ⟨n, hn.ap⟩
  · rintro ⟨n, hn⟩
    exact ap_sound n a b r hn

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with its exact cost. -/
inductive EvC (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvC ρ (var x) (ρ x) 0
  | const (t) : EvC ρ (const t) t 0
  | app {e1 e2 a b r n1 n2 n3} : EvC ρ e1 a n1 → EvC ρ e2 b n2 → EvalC a b r n3 →
      EvC ρ (app e1 e2) r (n1 + n2 + n3)

/-- The static overhead of bracket abstraction: one step per application node
and per constant or outer variable, four for the bound variable. -/
def overhead : Expr (Option V) → Nat
  | var none => 4
  | var (some _) => 1
  | const _ => 1
  | app p q => overhead p + overhead q + 1

/-- **Abstraction has an exact, static cost.** Running a closure costs exactly
what its body costs, plus an overhead that depends only on the shape of the
body. -/
theorem lam_cost {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvC (ext ρ v) e r n → EvalC (lam ρ e) v r (n + overhead e) := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      cases h
      exact (EvalC.s (EvalC.stem _ _) (EvalC.leaf _) (EvalC.k _ _)).cast (by simp [overhead])
    | some x =>
      cases h
      exact (EvalC.k _ _).cast (by simp [overhead])
  | const a =>
    intro v r n h
    cases h
    exact (EvalC.k _ _).cast (by simp [overhead])
  | app p q ihp ihq =>
    intro v r n h
    cases h with
    | app h1 h2 h3 =>
      exact (EvalC.s (ihp h1) (ihq h2) h3).cast (by simp [overhead]; omega)

end Expr
end Tree


/-! ## Application on trees is genuinely partial, and eager evaluation is
strictly less defined than reduction -/

namespace Tree
open Expr

theorem ne_stem_self : ∀ t : Tree, t ≠ stem t
  | leaf => fun h => by cases h
  | stem t => fun h => by
    injection h with h'
    exact ne_stem_self t h'
  | fork _ _ => fun h => by cases h

/-- **A divergent tree.** There is a tree whose application to any argument
has no value. -/
theorem exists_divergent : ∃ x : Tree, ∀ v r, ¬ Eval x v r := by
  let inner : Expr (Option (Option Empty)) :=
    .app (.const leaf) (.app (.var (some none)) (.var none))
  obtain ⟨x, hx⟩ := second_recursion (lam ρ0 (abs inner))
  have hfx : Eval (lam ρ0 (abs inner)) x (lam (ext ρ0 x) inner) := lam_spec (lam_ev _ _)
  refine ⟨x, fun v r h => ?_⟩
  have h' : Ev (ext (ext ρ0 x) v)
      (.app (.const leaf) (.app (.var (some none)) (.var none))) r :=
    lam_spec_conv ((hx _ hfx v r).mp h)
  cases h' with
  | app h1 h2 h3 =>
    cases h1
    cases h2 with
    | app h4 h5 h6 =>
      cases h4; cases h5
      have e := h6.det h
      subst e
      cases h3

open Tm in
/-- **Eager evaluation is incomplete for reduction.** Some application of
trees reduces to a value in the calculus but has no value under `Eval`,
because eager evaluation runs an argument that reduction discards. -/
theorem eager_incomplete :
    ∃ f v : Tree, Red (toTm f ∙ toTm v : Tm Empty) L ∧ ¬ ∃ r, Eval f v r := by
  obtain ⟨x, hx⟩ := exists_divergent
  refine ⟨fork (stem (fork leaf (fork leaf leaf))) x, leaf, ?_, ?_⟩
  · have s1 : Par (toTm (fork (stem (fork leaf (fork leaf leaf))) x) ∙ toTm leaf : Tm Empty)
        ((L ∙ L ∙ (L ∙ L ∙ L)) ∙ L ∙ (toTm x ∙ L)) :=
      Par.s (Par.refl _) (Par.refl _) (Par.refl _)
    have s2 : Par ((L ∙ L ∙ (L ∙ L ∙ L)) ∙ L ∙ (toTm x ∙ L) : Tm Empty)
        ((L ∙ L ∙ L) ∙ (toTm x ∙ L)) :=
      Par.app (Par.k _ (Par.refl _)) (Par.refl _)
    have s3 : Par ((L ∙ L ∙ L) ∙ (toTm x ∙ L) : Tm Empty) L := Par.k _ Par.leaf
    exact ((Red.single s1).trans (Red.single s2)).trans (Red.single s3)
  · rintro ⟨r, h⟩
    cases h with
    | s _ h2 _ => exact hx _ _ h2

end Tree


/-! ## Behaviours form a cartesian closed structure

Identity, composition, currying and uncurrying are realized by trees and
respect the partial equivalence relations. Together with products and
function spaces this is cartesian closure at the level of behaviour. -/

namespace Tree
open Expr

theorem id_typed (R : PER) : (R.arrow R).rel idT idT :=
  fun a b hab => ⟨a, b, idT_eval a, idT_eval b, hab⟩

/-- Composition of realizers. -/
def compT (g f : Tree) : Tree :=
  lam ρ0 (.app (.const g) (.app (.const f) (.var none)))

theorem comp_typed {R S T : PER} {f f' g g' : Tree}
    (hf : (R.arrow S).rel f f') (hg : (S.arrow T).rel g g') :
    (R.arrow T).rel (compT g f) (compT g' f') := by
  intro a a' ha
  obtain ⟨b, b', h1, h2, hb⟩ := hf a a' ha
  obtain ⟨c, c', h3, h4, hc⟩ := hg b b' hb
  exact ⟨c, c', lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) h1) h3),
    lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) h2) h4), hc⟩

/-- Currying of a realizer. -/
def curryT (f : Tree) : Tree :=
  lam ρ0 (abs (.app (.const f) (.app (.app (.const leaf) (.var (some none))) (.var none))))

/-- The closure obtained by supplying the first argument. -/
def curryAt (f a : Tree) : Tree :=
  lam (ext ρ0 a) (.app (.const f) (.app (.app (.const leaf) (.var (some none))) (.var none)))

theorem curry_eval (f a : Tree) : Eval (curryT f) a (curryAt f a) :=
  lam_spec (lam_ev (ext ρ0 a) _)

/-- The β-law for currying, on the nose. -/
theorem curry_beta (f a b r : Tree) : Eval (curryAt f a) b r ↔ Eval f (fork a b) r := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1
      cases h2 with
      | app h4 h5 h6 =>
        cases h5
        cases h4 with
        | app h7 h8 h9 =>
          cases h7; cases h8; cases h9; cases h6
          exact h3
  · intro h
    exact lam_spec (Ev.app (.const _)
      (Ev.app (Ev.app (.const _) (Ev.var (some none)) (Eval.leaf _)) (Ev.var none)
        (Eval.stem _ _)) h)

theorem curry_typed {R S T : PER} {f f' : Tree} (hf : ((R.prod S).arrow T).rel f f') :
    (R.arrow (S.arrow T)).rel (curryT f) (curryT f') := by
  intro a a' ha
  refine ⟨_, _, curry_eval f a, curry_eval f' a', ?_⟩
  intro b b' hb
  obtain ⟨c, d, h1, h2, h3⟩ := hf (fork a b) (fork a' b') ⟨a, b, a', b', rfl, rfl, ha, hb⟩
  exact ⟨c, d, (curry_beta _ _ _ _).mpr h1, (curry_beta _ _ _ _).mpr h2, h3⟩

/-- Uncurrying of a realizer. -/
def uncurryT (g : Tree) : Tree :=
  lam ρ0 (.app (.app (.const g) (.app (.const fstT) (.var none)))
    (.app (.const sndT) (.var none)))

theorem uncurry_typed {R S T : PER} {g g' : Tree} (hg : (R.arrow (S.arrow T)).rel g g') :
    ((R.prod S).arrow T).rel (uncurryT g) (uncurryT g') := by
  rintro p q ⟨a, b, a', b', rfl, rfl, ha, hb⟩
  obtain ⟨c, c', h1, h2, hc⟩ := hg a a' ha
  obtain ⟨r, r', h3, h4, hr⟩ := hc b b' hb
  exact ⟨r, r',
    lam_spec (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) h1)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) h3),
    lam_spec (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) h2)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) h4), hr⟩

/-- **Currying is a bijection up to equality of behaviours.** Uncurrying the
curried map gives back a map equal to the original. -/
theorem uncurry_curry {R S T : PER} {f f' : Tree} (hf : ((R.prod S).arrow T).rel f f') :
    ((R.prod S).arrow T).rel (uncurryT (curryT f)) f' := by
  rintro p q ⟨a, b, a', b', rfl, rfl, ha, hb⟩
  obtain ⟨c, d, h1, h2, h3⟩ := hf (fork a b) (fork a' b') ⟨a, b, a', b', rfl, rfl, ha, hb⟩
  exact ⟨c, d,
    lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (curry_eval f a))
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) ((curry_beta _ _ _ _).mpr h1)),
    h2, h3⟩

end Tree


end TreeCalculus
