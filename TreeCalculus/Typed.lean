import TreeCalculus.Kleene

namespace TreeCalculus

universe u v

/-! ## A typed calculus with a code modality

A simply typed calculus with booleans, numbers with iteration, pairs, and a
modality `□` for code. Its one intensional primitive is equality of code,
typed `□A → □A → Bool`. Types are a syntax of their own and are interpreted
as partial equivalence relations; every typing rule is sound. The iteration
constant is chosen to satisfy the iteration equations as well as its type
(`exists_iter`), so the typed calculus computes iteration
(`HasType.iter_computes`); the type alone would not force this
(`iter_type_not_enough`). -/

namespace Tree
open Expr

/-- A tree deciding equality of trees. -/
noncomputable def eqT : Tree := Classical.choose exists_eq

theorem eqT_spec : ∀ t : Tree, ∃ p, Eval eqT t p
    ∧ ∀ s, (t = s → Eval p s tt) ∧ (t ≠ s → Eval p s ff) :=
  Classical.choose_spec exists_eq

/-- Equality of code is typable: both arguments must be boxed. -/
theorem eq_typed (A : PER) : (A.box.arrow (A.box.arrow boolPER)).rel eqT eqT := by
  rintro a a' ⟨h, _⟩
  subst h
  obtain ⟨p, hp, hs⟩ := eqT_spec a
  refine ⟨p, p, hp, hp, ?_⟩
  rintro b b' ⟨h, _⟩
  subst h
  cases Classical.em (a = b) with
  | inl e => exact ⟨tt, tt, (hs b).1 e, (hs b).1 e, .inl ⟨rfl, rfl⟩⟩
  | inr e => exact ⟨ff, ff, (hs b).2 e, (hs b).2 e, .inr ⟨rfl, rfl⟩⟩

/-- The body of the conditional: variables are `else`, `then`, `test`. -/
def condE : Expr (Option (Option (Option Empty))) :=
  .app (tri (.var none) (.app (.const (stem leaf)) (.var (some none))) (.const leaf))
    (.var (some (some none)))

/-- The conditional. -/
def condT : Tree := lam ρ0 (abs (abs condE))

theorem cond_typed (A : PER) : (boolPER.arrow (A.arrow (A.arrow A))).rel condT condT := by
  intro c c' hc
  refine ⟨lam (ext ρ0 c) (abs condE), lam (ext ρ0 c') (abs condE),
    lam_spec (lam_ev _ _), lam_spec (lam_ev _ _), ?_⟩
  intro x x' hx
  refine ⟨lam (ext (ext ρ0 c) x) condE, lam (ext (ext ρ0 c') x') condE,
    lam_spec (lam_ev _ _), lam_spec (lam_ev _ _), ?_⟩
  intro y y' hy
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, x',
      lam_spec (Ev.app
        (tri_ev (Ev.var none) (Ev.app (.const _) (Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Ev.var (some (some none))) (Eval.tstem (Eval.k _ _))),
      lam_spec (Ev.app
        (tri_ev (Ev.var none) (Ev.app (.const _) (Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Ev.var (some (some none))) (Eval.tstem (Eval.k _ _))), hx⟩
  · exact ⟨y, y',
      lam_spec (Ev.app
        (tri_ev (Ev.var none) (Ev.app (.const _) (Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Ev.var (some (some none))) (Eval.tleaf _ _ _)),
      lam_spec (Ev.app
        (tri_ev (Ev.var none) (Ev.app (.const _) (Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Ev.var (some (some none))) (Eval.tleaf _ _ _)), hy⟩

/-- **A uniform iterator.** One tree has the type `A → (A → A) → ℕ → A` at
every type `A`, and computes iteration on all trees: applied to a start value
`a` and then to a step `s` it gives a function `q` with `q 0 = a` and
`q (n+1) = s (q n)`. The second equation is exact: `q (n+1)` has the value `r'`
precisely when `q n` has a value `r` and `s r` has the value `r'`. -/
theorem exists_iter : ∃ it : Tree,
    (∀ A : PER, (A.arrow ((A.arrow A).arrow (natPER.arrow A))).rel it it)
    ∧ ∀ a s : Tree, ∃ p q, Eval it a p ∧ Eval p s q ∧ Eval q (num 0) a
      ∧ ∀ n r', Eval q (num (n + 1)) r' ↔ ∃ r, Eval q (num n) r ∧ Eval s r r' := by
  -- variables of `stepE`: m, n, b, a, self;  of `bodyE`: n, b, a, self
  let stepE : Expr (Option (Option (Option (Option (Option Empty))))) :=
    .app (.var (some (some none)))
      (.app (.app (.app (.var (some (some (some (some none)))))
        (.var (some (some (some none))))) (.var (some (some none)))) (.var none))
  let bodyE : Expr (Option (Option (Option (Option Empty)))) :=
    .app (tri (.var (some (some none))) (abs stepE) (.const leaf)) (.var none)
  obtain ⟨x, hx⟩ := second_recursion (lam ρ0 (abs (abs (abs bodyE))))
  have hFx : Eval (lam ρ0 (abs (abs (abs bodyE)))) x (lam (ext ρ0 x) (abs (abs bodyE))) :=
    lam_spec (lam_ev _ _)
  have h1 : ∀ a, Eval x a (lam (ext (ext ρ0 x) a) (abs bodyE)) :=
    fun a => (hx _ hFx _ _).mpr (lam_spec (lam_ev _ _))
  have h2 : ∀ a b, Eval (lam (ext (ext ρ0 x) a) (abs bodyE)) b
      (lam (ext (ext (ext ρ0 x) a) b) bodyE) := fun a b => lam_spec (lam_ev _ _)
  have hz : ∀ a b, Eval (lam (ext (ext (ext ρ0 x) a) b) bodyE) (num 0) a := fun a b =>
    lam_spec (Ev.app (tri_ev (Ev.var (some (some none))) (lam_ev _ _) (.const _))
      (Ev.var none) (Eval.tleaf _ _ _))
  have hs : ∀ a b k rk r, Eval (lam (ext (ext (ext ρ0 x) a) b) bodyE) (num k) rk →
      Eval b rk r → Eval (lam (ext (ext (ext ρ0 x) a) b) bodyE) (num (k + 1)) r :=
    fun a b k rk r hk hb =>
      lam_spec (Ev.app (tri_ev (Ev.var (some (some none))) (lam_ev _ _) (.const _))
        (Ev.var none)
        (Eval.tstem (lam_spec (Ev.app (Ev.var (some (some none)))
          (Ev.app (Ev.app (Ev.app (Ev.var (some (some (some (some none)))))
            (Ev.var (some (some (some none)))) (h1 a)) (Ev.var (some (some none))) (h2 a b))
            (Ev.var none) hk) hb))))
  have hs' : ∀ a b k r', Eval (lam (ext (ext (ext ρ0 x) a) b) bodyE) (num (k + 1)) r' →
      ∃ rk, Eval (lam (ext (ext (ext ρ0 x) a) b) bodyE) (num k) rk ∧ Eval b rk r' := by
    intro a b k r' h
    have h' := lam_spec_conv h
    simp only [bodyE] at h'
    cases h' with
    | app h1' h2' h3' =>
      cases h2'
      have e := h1'.det (tri_ev (Ev.var (some (some none))) (lam_ev _ _) (.const _))
      subst e
      cases h3' with
      | tstem h4 =>
        have h5 := lam_spec_conv h4
        simp only [stepE] at h5
        cases h5 with
        | app g1 g2 g3 =>
          cases g1
          cases g2 with
          | app g4 g5 g6 =>
            cases g5
            cases g4 with
            | app g7 g8 g9 =>
              cases g8
              cases g7 with
              | app g10 g11 g12 =>
                cases g10
                cases g11
                have e1 := g12.det (h1 a)
                subst e1
                have e2 := g9.det (h2 a b)
                subst e2
                exact ⟨_, g6, g3⟩
  refine ⟨x, fun A => ?_, fun a b => ⟨_, _, h1 a, h2 a b, hz a b, fun k r' =>
    ⟨hs' a b k r', fun ⟨rk, hk, hb⟩ => hs a b k rk r' hk hb⟩⟩⟩
  intro a a' ha
  refine ⟨_, _, h1 a, h1 a', ?_⟩
  intro b b' hb
  refine ⟨_, _, h2 a b, h2 a' b', ?_⟩
  rintro n n' ⟨k, rfl, rfl⟩
  induction k with
  | zero => exact ⟨a, a', hz a b, hz a' b', ha⟩
  | succ k ih =>
    obtain ⟨r, r', hr, hr', hrr⟩ := ih
    obtain ⟨s, s', hs1, hs2, hss⟩ := hb r r' hrr
    exact ⟨s, s', hs a b k r s hr hs1, hs a' b' k r' s' hr' hs2, hss⟩

/-- The iterator, chosen from `exists_iter`, so it satisfies both the typing
and the iteration equations. -/
noncomputable def iterT : Tree := Classical.choose exists_iter

theorem iter_typed (A : PER) : (A.arrow ((A.arrow A).arrow (natPER.arrow A))).rel iterT iterT :=
  (Classical.choose_spec exists_iter).1 A

/-- The iteration equations of `iterT`, for every start value and step. -/
theorem iterT_eqns (a s : Tree) : ∃ p q, Eval iterT a p ∧ Eval p s q ∧ Eval q (num 0) a
    ∧ ∀ n r', Eval q (num (n + 1)) r' ↔ ∃ r, Eval q (num n) r ∧ Eval s r r' :=
  (Classical.choose_spec exists_iter).2 a s

/-- `NIter s a n r`: applying `s` to `a` `n` times in succession ends in `r`. -/
inductive NIter (s a : Tree) : Nat → Tree → Prop where
  | zero : NIter s a 0 a
  | succ {n r r'} : NIter s a n r → Eval s r r' → NIter s a (n + 1) r'

/-- **`iterT` computes iteration.** `iterT a s n` has the value `r` exactly
when `n` applications of `s`, starting from `a`, end in `r`. -/
theorem iterT_iff (a s : Tree) : ∃ p q, Eval iterT a p ∧ Eval p s q
    ∧ ∀ n r, Eval q (num n) r ↔ NIter s a n r := by
  obtain ⟨p, q, hp, hq, h0, hS⟩ := iterT_eqns a s
  refine ⟨p, q, hp, hq, fun n => ?_⟩
  induction n with
  | zero =>
    intro r
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h.det h0
      exact .zero
    · cases h
      exact h0
  | succ n ih =>
    intro r'
    rw [hS n r']
    refine ⟨fun ⟨r, hr, hs⟩ => .succ ((ih r).mp hr) hs, fun h => ?_⟩
    cases h with
    | succ hr hs => exact ⟨_, (ih _).mpr hr, hs⟩

/-- The iterator applied to three expressions, in any environment: once the
arguments have values `a`, `s` and the numeral `n`, the application has the
value `r` exactly when `NIter s a n r`. -/
theorem iterT_ev {V : Type} {ρ : V → Tree} {ea es en : Expr V} {a s : Tree} {n : Nat}
    (ha : Ev ρ ea a) (hs : Ev ρ es s) (hn : Ev ρ en (num n)) (r : Tree) :
    Ev ρ (.app (.app (.app (.const iterT) ea) es) en) r ↔ NIter s a n r := by
  obtain ⟨p, q, hp, hq, hiff⟩ := iterT_iff a s
  constructor
  · intro h
    cases h with
    | app h1 h2 h3 =>
      cases h2.det hn
      cases h1 with
      | app g1 g2 g3 =>
        cases g2.det hs
        cases g1 with
        | app k1 k2 k3 =>
          cases k1
          cases k2.det ha
          cases k3.det hp
          cases g3.det hq
          exact (hiff n r).mp h3
  · intro h
    exact .app (.app (.app (.const _) ha hp) hs hq) hn ((hiff n r).mpr h)

/-- Types. -/
inductive Ty where
  | bool : Ty
  | nat : Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  | box : Ty → Ty

/-- The meaning of a type. -/
def Ty.den : Ty → PER
  | .bool => boolPER
  | .nat => natPER
  | .arr A B => (Ty.den A).arrow (Ty.den B)
  | .prod A B => (Ty.den A).prod (Ty.den B)
  | .box A => (Ty.den A).box

/-- Extend a typing context. -/
def extTy {V : Type} (Γ : V → Ty) (A : Ty) : Option V → Ty
  | none => A
  | some x => Γ x

/-- **The typing rules.** A variable is a code variable when its type is
boxed. `boxI` requires every variable in scope to be one. -/
inductive HasType : {V : Type} → (V → Ty) → Expr V → Ty → Prop where
  | var {V : Type} (Γ : V → Ty) (x : V) : HasType Γ (.var x) (Γ x)
  | app {V : Type} {Γ : V → Ty} {e1 e2 : Expr V} {A B : Ty} :
      HasType Γ e1 (.arr A B) → HasType Γ e2 A → HasType Γ (.app e1 e2) B
  | lam {V : Type} {Γ : V → Ty} {e : Expr (Option V)} {A B : Ty} :
      HasType (extTy Γ A) e B → HasType Γ (abs e) (.arr A B)
  | boxI {V : Type} {Γ : V → Ty} {e : Expr V} {A : Ty} :
      (∀ x, ∃ B, Γ x = .box B) → HasType Γ e A → HasType Γ e (.box A)
  | boxE {V : Type} {Γ : V → Ty} {e : Expr V} {A : Ty} :
      HasType Γ e (.box A) → HasType Γ e A
  | tt {V : Type} (Γ : V → Ty) : HasType Γ (.const tt) .bool
  | ff {V : Type} (Γ : V → Ty) : HasType Γ (.const ff) .bool
  | cond {V : Type} (Γ : V → Ty) (A : Ty) :
      HasType Γ (.const condT) (.arr .bool (.arr A (.arr A A)))
  | zero {V : Type} (Γ : V → Ty) : HasType Γ (.const leaf) .nat
  | succ {V : Type} (Γ : V → Ty) : HasType Γ (.const leaf) (.arr .nat .nat)
  | iter {V : Type} (Γ : V → Ty) (A : Ty) :
      HasType Γ (.const iterT) (.arr A (.arr (.arr A A) (.arr .nat A)))
  | pair {V : Type} (Γ : V → Ty) (A B : Ty) :
      HasType Γ (.const leaf) (.arr A (.arr B (.prod A B)))
  | fst {V : Type} (Γ : V → Ty) (A B : Ty) : HasType Γ (.const fstT) (.arr (.prod A B) A)
  | snd {V : Type} (Γ : V → Ty) (A B : Ty) : HasType Γ (.const sndT) (.arr (.prod A B) B)
  | eq {V : Type} (Γ : V → Ty) (A : Ty) :
      HasType Γ (.const eqT) (.arr (.box A) (.arr (.box A) .bool))

/-- Every syntactic derivation is a semantic one. -/
theorem HasType.typed {V : Type} {Γ : V → Ty} {e : Expr V} {A : Ty} (h : HasType Γ e A) :
    Typed (fun x => (Γ x).den) e A.den := by
  induction h with
  | var Γ x => exact Typed.var _ x
  | app _ _ ih1 ih2 => exact Typed.app ih1 ih2
  | @lam V Γ e A B _ ih =>
    have e' : (fun x => (extTy Γ A x).den) = extΓ (fun x => (Γ x).den) A.den :=
      funext fun x => by cases x <;> rfl
    rw [e'] at ih
    exact Typed.lam ih
  | @boxI V Γ e A hbox _ ih =>
    refine Typed.boxI (fun x a b hab => ?_) ih
    obtain ⟨B, hB⟩ := hbox x
    have e' : (Γ x).den = B.den.box := by rw [hB]; rfl
    rw [e'] at hab
    exact hab.1
  | boxE _ ih => exact Typed.boxE ih
  | tt Γ => exact Typed.const _ (.inl ⟨rfl, rfl⟩)
  | ff Γ => exact Typed.const _ (.inr ⟨rfl, rfl⟩)
  | cond Γ A => exact Typed.const _ (cond_typed A.den)
  | zero Γ => exact Typed.const _ ⟨0, rfl, rfl⟩
  | succ Γ => exact Typed.const _ succ_typed
  | iter Γ A => exact Typed.const _ (iter_typed A.den)
  | pair Γ A B => exact Typed.const _ (pair_typed A.den B.den)
  | fst Γ A B => exact Typed.const _ (fst_typed A.den B.den)
  | snd Γ A B => exact Typed.const _ (snd_typed A.den B.den)
  | eq Γ A => exact Typed.const _ (eq_typed A.den)

/-- **Soundness.** A typed expression sends related environments to related
results. -/
theorem HasType.sound {V : Type} {Γ : V → Ty} {e : Expr V} {A : Ty} (h : HasType Γ e A) :
    Sem (fun x => (Γ x).den) e A.den := abstraction h.typed

/-- The empty context. -/
def Γ0 : Empty → Ty := fun x => nomatch x

/-- **Termination.** Every closed typed expression has a value. -/
theorem HasType.terminates {e : Expr Empty} {A : Ty} (h : HasType Γ0 e A) :
    ∃ r, Ev ρ0 e r ∧ A.den.rel r r := by
  obtain ⟨r, r', hr, hr', hrel⟩ := h.sound ρ0 ρ0 (fun x => nomatch x)
  cases hr.det hr'
  exact ⟨r, hr, hrel⟩

/-- **Canonicity for booleans.** -/
theorem HasType.canonical_bool {e : Expr Empty} (h : HasType Γ0 e .bool) :
    Ev ρ0 e Tree.tt ∨ Ev ρ0 e Tree.ff := by
  obtain ⟨r, hr, hrel⟩ := h.terminates
  rcases hrel with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl hr
  · exact .inr hr

/-- **Canonicity for numbers.** -/
theorem HasType.canonical_nat {e : Expr Empty} (h : HasType Γ0 e .nat) :
    ∃ n, Ev ρ0 e (num n) := by
  obtain ⟨r, hr, n, rfl, _⟩ := h.terminates
  exact ⟨n, hr⟩

/-- **The iteration construct computes iteration.** For closed typed
arguments, `iter a s n` has a value, and it is the result of applying the
value of `s` to the value of `a`, as many times as the value of `n` says. -/
theorem HasType.iter_computes {ea es en : Expr Empty} {A : Ty} (ha : HasType Γ0 ea A)
    (hs : HasType Γ0 es (.arr A A)) (hn : HasType Γ0 en .nat) :
    ∃ a s n r, Ev ρ0 ea a ∧ Ev ρ0 es s ∧ Ev ρ0 en (num n) ∧ NIter s a n r
      ∧ Ev ρ0 (.app (.app (.app (.const iterT) ea) es) en) r := by
  obtain ⟨a, hea, _⟩ := ha.terminates
  obtain ⟨s, hes, _⟩ := hs.terminates
  obtain ⟨n, hen⟩ := hn.canonical_nat
  obtain ⟨r, hr, _⟩ := (HasType.app (HasType.app (HasType.app (.iter Γ0 A) ha) hs) hn).terminates
  exact ⟨a, s, n, r, hea, hes, hen, (iterT_ev hea hes hen r).mp hr, hr⟩

/-- `iter 0 succ 3`, as a closed expression of the calculus. -/
noncomputable def iterThreeE : Expr Empty :=
  .app (.app (.app (.const iterT) (.const leaf)) (.const leaf))
    (.app (.const leaf) (.app (.const leaf) (.app (.const leaf) (.const leaf))))

theorem iterThreeE_typed : HasType Γ0 iterThreeE .nat :=
  .app (.app (.app (.iter Γ0 .nat) (.zero Γ0)) (.succ Γ0))
    (.app (.succ Γ0) (.app (.succ Γ0) (.app (.succ Γ0) (.zero Γ0))))

/-- **A check.** `iter 0 succ 3` evaluates to `3`, and to nothing else; an
iterator that returned its start value would give `0`. -/
theorem iterThreeE_ev : Ev ρ0 iterThreeE (num 3) ∧ ¬ Ev ρ0 iterThreeE (num 0) := by
  have hn : Ev ρ0 (.app (.const leaf) (.app (.const leaf) (.app (.const leaf) (.const leaf))) :
      Expr Empty) (num 3) :=
    .app (.const _) (.app (.const _) (.app (.const _) (.const _) (Eval.leaf _)) (Eval.leaf _))
      (Eval.leaf _)
  have h3 : Ev ρ0 iterThreeE (num 3) :=
    (iterT_ev (.const _) (.const _) hn (num 3)).mpr
      (.succ (.succ (.succ .zero (Eval.leaf _)) (Eval.leaf _)) (Eval.leaf _))
  exact ⟨h3, fun h0 => by cases h0.det h3⟩

/-- **The type alone does not determine iteration.** A tree that ignores its
step and its count, `λ a s n. a`, has the iterator's type at every type, yet
`it 0 succ 1` does not evaluate to `1`. This is why `exists_iter` states the
iteration equations as well. -/
theorem iter_type_not_enough : ∃ it : Tree,
    (∀ A : PER, (A.arrow ((A.arrow A).arrow (natPER.arrow A))).rel it it)
    ∧ ¬ ∃ p q, Eval it (num 0) p ∧ Eval p leaf q ∧ Eval q (num 1) (num 1) := by
  let body : Expr (Option (Option (Option Empty))) := .var (some (some none))
  have h1 : ∀ a, Eval (lam ρ0 (abs (abs body))) a (lam (ext ρ0 a) (abs body)) :=
    fun a => lam_spec (lam_ev _ _)
  have h2 : ∀ a b, Eval (lam (ext ρ0 a) (abs body)) b (lam (ext (ext ρ0 a) b) body) :=
    fun a b => lam_spec (lam_ev _ _)
  have h3 : ∀ a b n, Eval (lam (ext (ext ρ0 a) b) body) n a :=
    fun a b n => lam_spec (Ev.var (some (some none)))
  refine ⟨lam ρ0 (abs (abs body)), fun A => ?_, ?_⟩
  · intro a a' ha
    refine ⟨_, _, h1 a, h1 a', fun b b' _ => ⟨_, _, h2 a b, h2 a' b', ?_⟩⟩
    intro n n' _
    exact ⟨a, a', h3 a b n, h3 a' b' n', ha⟩
  · rintro ⟨p, q, hp, hq, h⟩
    cases hp.det (h1 _)
    cases hq.det (h2 _ _)
    cases h.det (h3 _ _ _)

/-- **Rewriting in a behaviour position is sound.** In a typed program with
one free variable, two implementations equal at the variable's type give
results equal at the result type. -/
theorem HasType.rewrite {e : Expr (Option Empty)} {A B : Ty} (h : HasType (extTy Γ0 A) e B)
    {v v' : Tree} (hv : A.den.rel v v') :
    ∃ r r', Ev (ext ρ0 v) e r ∧ Ev (ext ρ0 v') e r' ∧ B.den.rel r r' := by
  apply h.sound
  intro x
  cases x with
  | none => exact hv
  | some x => exact nomatch x

/-- **Code is projective.** A map from code into behaviours is already a map
from code into code: nothing needs to be chosen. -/
theorem box_lift (A R : PER) (g : Tree) (h : (A.box.arrow R).rel g g) :
    (A.box.arrow R.box).rel g g := by
  rw [box_arrow_iff] at h ⊢
  intro a ha
  obtain ⟨b, hb, hR⟩ := h a ha
  exact ⟨b, hb, rfl, hR⟩

end Tree

/-! ## Closed normal forms are exactly the trees -/

namespace Tm

/-- Number of nodes of a term. -/
def size {α : Type u} : Tm α → Nat
  | L => 1
  | V _ => 1
  | f ∙ a => size f + size a + 1

/-- **Progress.** A closed term that cannot be reduced is a tree. So the
values of the calculus are exactly the finite trees. -/
theorem normal_closed : ∀ t : Tm Empty, Normal t → ∃ s : Tree, t = Tree.toTm s := by
  intro t
  induction t with
  | L => intro _; exact ⟨.leaf, rfl⟩
  | V x => exact nomatch x
  | A f a ihf iha =>
    intro hn
    have hnf : Normal f := fun f' hf => by
      have := hn _ (Par.app hf (Par.refl a))
      injection this
    have hna : Normal a := fun a' ha => by
      have := hn _ (Par.app (Par.refl f) ha)
      injection this
    obtain ⟨s1, rfl⟩ := ihf hnf
    obtain ⟨s2, rfl⟩ := iha hna
    cases s1 with
    | leaf => exact ⟨.stem s2, rfl⟩
    | stem u => exact ⟨.fork u s2, rfl⟩
    | fork p y =>
      exfalso
      cases p with
      | leaf =>
        have := congrArg size (hn _ (Par.k _ (Par.refl _)))
        simp [size, Tree.toTm] at this
        omega
      | stem x =>
        have h := hn _ (Par.s (Par.refl _) (Par.refl _) (Par.refl _))
        injection h with _ h2
        have := congrArg size h2
        simp [size] at this
        omega
      | fork w x =>
        cases s2 with
        | leaf =>
          have := congrArg size (hn _ (Par.tl _ _ (Par.refl _)))
          simp [size, Tree.toTm] at this
          omega
        | stem u =>
          have := congrArg size (hn _ (Par.ts _ _ (Par.refl _) (Par.refl _)))
          simp [size, Tree.toTm] at this
          omega
        | fork u v =>
          have := congrArg size (hn _ (Par.tf _ _ (Par.refl _) (Par.refl _) (Par.refl _)))
          simp [size, Tree.toTm] at this
          omega

end Tm


/-! ## Runnable types live on the code side -/

namespace Tree

/-- Equality of code is not a map on behaviours: at an unboxed function type
it tells apart two implementations of the same function. -/
theorem eq_not_extensional (R : PER) :
    ¬ ((R.arrow R).arrow ((R.arrow R).arrow boolPER)).rel eqT eqT := by
  intro h
  obtain ⟨p, p', hp, hp', hpp⟩ := h idT idT (id_typed R)
  cases hp.det hp'
  obtain ⟨c, d, hc, hd, hcd⟩ := hpp idT idT' (idT_rel_idT' R)
  obtain ⟨q, hq, hs⟩ := eqT_spec idT
  cases hp.det hq
  have e1 := hc.det ((hs idT).1 rfl)
  have e2 := hd.det ((hs idT').2 (fun e => by cases e))
  subst e1 e2
  rcases hcd with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

/-- The type carved out by a checker: the trees it accepts, compared by
identity. This is a type as a runnable predicate. -/
def PER.ofChecker (c : Tree) : PER where
  rel := fun a b => a = b ∧ Eval c a tt
  symm := by rintro a b ⟨h, ha⟩; subst h; exact ⟨rfl, ha⟩
  trans := by rintro a b d ⟨h1, ha⟩ ⟨h2, _⟩; exact ⟨h1.trans h2, ha⟩

/-- A runnable type is its own type of code. -/
theorem ofChecker_box (c a b : Tree) :
    (PER.ofChecker c).box.rel a b ↔ (PER.ofChecker c).rel a b :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rfl, h.2⟩⟩

/-- Runnable types are closed under intersection: run both checkers. -/
theorem ofChecker_inter (c d : Tree) : ∃ e : Tree, ∀ a,
    (Eval c a tt ∨ Eval c a ff) → (Eval d a tt ∨ Eval d a ff) →
    ((Eval e a tt ↔ (Eval c a tt ∧ Eval d a tt)) ∧ (Eval e a tt ∨ Eval e a ff)) := by
  -- `e a = cond (c a) (d a) ff`
  let eE : Expr (Option Empty) :=
    .app (.app (.app (.const condT) (.app (.const c) (.var none)))
      (.app (.const d) (.var none))) (.const ff)
  have run_tt : ∀ a y, Eval c a tt → Eval d a y → Eval (Expr.lam ρ0 eE) a y := by
    intro a y hx hy
    exact Expr.lam_spec (Expr.Ev.app (Expr.Ev.app (Expr.Ev.app (.const _)
      (Expr.Ev.app (.const _) (Expr.Ev.var none) hx) (Expr.lam_spec (Expr.lam_ev _ _)))
      (Expr.Ev.app (.const _) (Expr.Ev.var none) hy) (Expr.lam_spec (Expr.lam_ev _ _)))
      (.const _)
      (Expr.lam_spec (Expr.Ev.app
        (Expr.tri_ev (Expr.Ev.var none)
          (Expr.Ev.app (.const _) (Expr.Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Expr.Ev.var (some (some none))) (Eval.tstem (Eval.k _ _)))))
  have run_ff : ∀ a y, Eval c a ff → Eval d a y → Eval (Expr.lam ρ0 eE) a ff := by
    intro a y hx hy
    exact Expr.lam_spec (Expr.Ev.app (Expr.Ev.app (Expr.Ev.app (.const _)
      (Expr.Ev.app (.const _) (Expr.Ev.var none) hx) (Expr.lam_spec (Expr.lam_ev _ _)))
      (Expr.Ev.app (.const _) (Expr.Ev.var none) hy) (Expr.lam_spec (Expr.lam_ev _ _)))
      (.const _)
      (Expr.lam_spec (Expr.Ev.app
        (Expr.tri_ev (Expr.Ev.var none)
          (Expr.Ev.app (.const _) (Expr.Ev.var (some none)) (Eval.stem _ _)) (.const _))
        (Expr.Ev.var (some (some none))) (Eval.tleaf _ _ _))))
  refine ⟨Expr.lam ρ0 eE, fun a hca hda => ?_⟩
  have ne : tt ≠ ff := fun h => by cases h
  rcases hca with hc | hc <;> rcases hda with hd | hd
  · have h := run_tt a tt hc hd
    exact ⟨⟨fun _ => ⟨hc, hd⟩, fun _ => h⟩, .inl h⟩
  · have h := run_tt a ff hc hd
    exact ⟨⟨fun h' => absurd (h'.det h) ne, fun h' => absurd (h'.2.det hd) ne⟩, .inr h⟩
  · have h := run_ff a tt hc hd
    exact ⟨⟨fun h' => absurd (h'.det h) ne, fun h' => absurd (h'.1.det hc) ne⟩, .inr h⟩
  · have h := run_ff a ff hc hd
    exact ⟨⟨fun h' => absurd (h'.det h) ne, fun h' => absurd (h'.1.det hc) ne⟩, .inr h⟩

/-- **A runnable type is never a nontrivial function type.** If the trees a
total checker accepts are exactly the inhabitants of `R → S`, then `R → S`
contains every tree or none. -/
theorem checker_not_arrow (R S : PER) (c : Tree) (htot : ∀ t, Eval c t tt ∨ Eval c t ff)
    (h : ∀ t, (PER.ofChecker c).rel t t ↔ (R.arrow S).rel t t) :
    (∀ t, (R.arrow S).rel t t) ∨ (∀ t, ¬ (R.arrow S).rel t t) := by
  apply arrow_not_decidable R S c
  intro t
  refine ⟨fun ht => ((h t).mpr ht).2, fun hn => ?_⟩
  cases htot t with
  | inl ht => exact absurd ((h t).mp ⟨rfl, ht⟩) hn
  | inr hf => exact hf

end Tree


end TreeCalculus
