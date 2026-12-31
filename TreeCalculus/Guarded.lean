/-
# Guarded recursion: a typing judgement with a Löb rule

`Tree.lob` proves the Löb rule for one tree and one pair of predicates. This
module folds it into a typing judgement. Types are step-indexed predicates on
trees: `A.P n t` says that `t` behaves as an inhabitant of `A` for as long as
`n` steps of `EvalC` can observe. Function types are dependent, the later
modality `▷` shifts the index by one, and the fixed-point rule types the
recursive variable at `▷ (Π a : A. B a)`. The step that pays for the `▷` is
the unfolding of the fixed point, as in `Tree.second_recursion_cost`, now with
one closed combinator `fixT` in place of a fixed point built per function.

The model is one of partial correctness: a function type says what a call
returns if it returns. `Tree.lob_total_fails` shows that no Löb rule holds for
the total types of the PER model; this judgement does not touch that model.

* `SType`, `SType.later`, `SType.pi`   step-indexed types, `▷`, dependent functions
* `EvalC.pos`                          every application costs at least one step
* `fixT_eval`, `fixT_unfold`, `fixT_fold`   one fixed-point combinator, with its cost
* `slob_now_le`                        for function types the `▷` can be dropped:
                                       the unfolding step pays
* `slob`                               the Löb rule in the model: `▷T → T` gives `T`
* `GTyped`, `GTyped.sound`             the judgement, and its soundness
* `loop_typed`                         an example derivation through `fix` and `▷`
* `GTyped.adequate`, `GTyped.partial_correct`   what a closed derivation guarantees
* `approx_iff_pi`, `lob_of_slob`       the earlier `Tree.lob` is the instance with
                                       constant predicates
-/
import TreeCalculus.Exponential

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Step-indexed types -/

/-- A step-indexed type: a predicate on trees at each index, closed downwards. -/
structure SType where
  P : Nat → Tree → Prop
  mono : ∀ {n t}, P (n + 1) t → P n t

theorem SType.mono_le (A : SType) {m n : Nat} {t : Tree} (h : m ≤ n) (ht : A.P n t) :
    A.P m t := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact ht
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact ih (by omega) (A.mono ht)
    · rw [Nat.le_antisymm h hge]; exact ht

/-- A predicate that does not depend on the index. -/
def SType.ofPred (C : Tree → Prop) : SType where
  P := fun _ t => C t
  mono := id

/-- **Later.** At index `n`, an inhabitant of `▷A` is an inhabitant of `A` at
every smaller index. At `0` every tree inhabits it. -/
def SType.later (A : SType) : SType where
  P := fun n t => ∀ m, m < n → A.P m t
  mono := fun h m hm => h m (by omega)

theorem SType.later_of (A : SType) {n : Nat} {t : Tree} (h : A.P n t) : A.later.P n t :=
  fun _ hm => A.mono_le (Nat.le_of_lt hm) h

/-- **Dependent functions.** At index `n`, a tree `f` sends every argument of
`A` at an index `j ≤ n` to a result of `B a`, at the index left over once the
call has spent its cost. -/
def SType.pi (A : SType) (B : Tree → SType) : SType where
  P := fun n f => ∀ j, j ≤ n → ∀ a, A.P j a → ∀ r m, EvalC f a r m → m ≤ j → (B a).P (j - m) r
  mono := fun h j hj => h j (by omega)

/-- Non-dependent functions. -/
def SType.arr (A B : SType) : SType := A.pi fun _ => B

/-- Every application costs at least one step. -/
theorem EvalC.pos {a b r : Tree} {m : Nat} (h : EvalC a b r m) : 1 ≤ m := by
  cases h <;> omega

/-- Nothing is observable at index `0`. -/
theorem SType.pi_zero (A : SType) (B : Tree → SType) (f : Tree) : (A.pi B).P 0 f := by
  intro j hj a _ r m hm hmj
  have := hm.pos
  omega

/-! ## A closed fixed-point combinator, with its cost

`fixT f` evaluates to `X = λv. ω ω v` with `ω = λw. f (λv. w w v)`, so that
`X v` runs `ω ω`, which runs `f X`, and then applies the result to `v`. This is
the shape of disp's `fix` (`lib/prelude.disp`), where `wait` plays the part of
the outer `λv`. -/

/-- `w w v`, under the binders `f`, `w`, `v` (innermost last). -/
def selfApp : Expr (Option (Option (Option Empty))) :=
  .app (.app (.var (some none)) (.var (some none))) (.var none)

/-- `f (λv. w w v)`, under the binders `f`, `w`. -/
def omegaBody : Expr (Option (Option Empty)) :=
  .app (.var (some none)) (abs selfApp)

/-- `(λw. λv. w w v) (λw. f (λv. w w v))`, under the binder `f`. -/
def fixBody : Expr (Option Empty) :=
  .app (abs (abs selfApp)) (abs omegaBody)

/-- The fixed-point combinator. -/
def fixT : Tree := lam ρ0 fixBody

/-- `ω` for a given `f`. -/
def omegaOf (f : Tree) : Tree := lam (ext ρ0 f) omegaBody

/-- The fixed point of `f`. -/
def fixOf (f : Tree) : Tree := lam (ext (ext ρ0 f) (omegaOf f)) selfApp

theorem fixT_eval (f : Tree) : Eval fixT f (fixOf f) :=
  lam_spec (.app (lam_ev _ _) (lam_ev _ _) (lam_spec (lam_ev _ selfApp)))

/-- **Unfolding, with cost.** A call of the fixed point runs `f` on the fixed
point and then calls the result, which costs strictly less than the call. -/
theorem fixT_unfold {f v r : Tree} {m : Nat} (h : EvalC (fixOf f) v r m) :
    ∃ fx m', Eval f (fixOf f) fx ∧ EvalC fx v r m' ∧ m' < m := by
  obtain ⟨m0, hev, hm0⟩ := lam_cost_conv h
  cases hev with
  | app h1 h2 h3 =>
    cases h2
    cases h1 with
    | app h4 h5 h6 =>
      cases h4; cases h5
      obtain ⟨k, hk, _⟩ := lam_cost_conv h6
      cases hk with
      | app h7 h8 h9 =>
        cases h7
        have e := h8.ev.det (lam_ev _ selfApp)
        subst e
        exact ⟨_, _, h9.eval, h3, by omega⟩

/-- **Folding.** The fixed point behaves as `f` applied to it. -/
theorem fixT_fold {f fx v r : Tree} (hf : Eval f (fixOf f) fx) (h : Eval fx v r) :
    Eval (fixOf f) v r :=
  lam_spec (.app (.app (.var _) (.var _) (lam_spec (.app (.var _) (lam_ev _ selfApp) hf)))
    (.var _) h)

/-! ## The Löb rule in the model -/

/-- **The fixed point, up to an index.** If `f` maps functions of type
`Π A B` to functions of type `Π A B` at every index up to `N`, then so is its
fixed point. No `▷` is needed: every call of the fixed point costs strictly
more than the corresponding call of `f` applied to it (`fixT_unfold`), and
that step pays for the induction. -/
theorem slob_now_le {A : SType} {B : Tree → SType} {f : Tree} {N : Nat}
    (hf : ∀ n, n ≤ N → ∀ X, (A.pi B).P n X → ∃ fx, Eval f X fx ∧ (A.pi B).P n fx) :
    ∀ n, n ≤ N → (A.pi B).P n (fixOf f) := by
  intro n
  induction n with
  | zero => intro _; exact SType.pi_zero A B _
  | succ n ih =>
    intro hn
    obtain ⟨fx, hfx, hP⟩ := hf n (by omega) _ (ih (by omega))
    intro j hj a ha r m hev hmj
    obtain ⟨fx', m', hfx', hev', hm'⟩ := fixT_unfold hev
    cases hfx.det hfx'
    have := hev'.pos
    exact (B a).mono_le (by omega)
      (hP (j - 1) (by omega) a (A.mono_le (by omega) ha) r m' hev' (by omega))

/-- **Löb, up to an index.** The same with the hypothesis weakened to the
modal form: `f` need only turn a function that has type `Π A B` later into
one that has it now. -/
theorem slob_le {A : SType} {B : Tree → SType} {f : Tree} {N : Nat}
    (hf : ∀ n, n ≤ N → ∀ X, (A.pi B).later.P n X → ∃ fx, Eval f X fx ∧ (A.pi B).P n fx) :
    ∀ n, n ≤ N → (A.pi B).P n (fixOf f) :=
  slob_now_le fun n hn X hX => hf n hn X ((A.pi B).later_of hX)

/-- **The Löb rule in the model.** `▷ T → T` gives `T`, for `T` a dependent
function type, and the inhabitant is the fixed point. -/
theorem slob {A : SType} {B : Tree → SType} {f : Tree}
    (hf : ∀ n X, (A.pi B).later.P n X → ∃ fx, Eval f X fx ∧ (A.pi B).P n fx) :
    ∃ X, Eval fixT f X ∧ ∀ n, (A.pi B).P n X ∧ ∀ fx, Eval f X fx → ∀ v r, Eval fx v r → Eval X v r :=
  ⟨fixOf f, fixT_eval f, fun n =>
    ⟨slob_le (N := n) (fun n _ X hX => hf n X hX) n (Nat.le_refl n),
     fun _ hfx _ _ h => fixT_fold hfx h⟩⟩

/-! ## The judgement -/

/-- A type that may depend on the environment. -/
def GTy (V : Type) : Type := (V → Tree) → SType

/-- Extend a context with a type for the newest variable. -/
def extS {V : Type} (Γ : V → SType) (A : SType) : Option V → SType
  | none => A
  | some x => Γ x

/-- An environment inhabits a context at an index. -/
def CtxOk {V : Type} (Γ : V → SType) (n : Nat) (ρ : V → Tree) : Prop :=
  ∀ x, (Γ x).P n (ρ x)

theorem CtxOk.mono_le {V : Type} {Γ : V → SType} {m n : Nat} {ρ : V → Tree} (h : m ≤ n)
    (hρ : CtxOk Γ n ρ) : CtxOk Γ m ρ :=
  fun x => (Γ x).mono_le h (hρ x)

theorem CtxOk.ext {V : Type} {Γ : V → SType} {A : SType} {n : Nat} {ρ : V → Tree} {a : Tree}
    (hρ : CtxOk Γ n ρ) (ha : A.P n a) : CtxOk (extS Γ A) n (ext ρ a)
  | none => ha
  | some x => hρ x

/-- The family `B` at the value of an expression. -/
def SType.atExpr {V : Type} (B : Tree → SType) (e : Expr V) : GTy V := fun ρ =>
  { P := fun n r => ∃ a, Ev ρ e a ∧ (B a).P n r
    mono := fun ⟨a, ha, h⟩ => ⟨a, ha, (B a).mono h⟩ }

/-- Semantic typing: in an environment that inhabits the context at `n`, an
evaluation costing `m < n` returns an inhabitant at `n - m`. -/
def SemG {V : Type} (Γ : V → SType) (e : Expr V) (T : GTy V) : Prop :=
  ∀ n ρ, CtxOk Γ n ρ → ∀ r m, EvC ρ e r m → m < n → (T ρ).P (n - m) r

/-- The fixed point of a two-argument body: the recursive call, then the
argument. -/
def fixE {V : Type} (e : Expr (Option (Option V))) : Expr V :=
  .app (.const fixT) (abs (abs e))

/-- Typing rules with dependent functions, `▷` and a Löb rule. In `fix`, the
body sees the recursive call at `▷ (Π A B)` and its argument at `A`. A body
may return its result later: the call that enters it pays for the `▷`. -/
inductive GTyped : {V : Type} → (V → SType) → Expr V → GTy V → Prop where
  | var {V : Type} (Γ : V → SType) (x : V) : GTyped Γ (.var x) (fun _ => Γ x)
  | const {V : Type} (Γ : V → SType) {t : Tree} {A : SType} :
      (∀ n, A.P n t) → GTyped Γ (.const t) (fun _ => A)
  | app {V : Type} {Γ : V → SType} {e1 e2 : Expr V} {A : SType} {B : Tree → SType} :
      GTyped Γ e1 (fun _ => A.pi B) → GTyped Γ e2 (fun _ => A) →
      GTyped Γ (.app e1 e2) (SType.atExpr B e2)
  | lapp {V : Type} {Γ : V → SType} {e1 e2 : Expr V} {A : SType} {B : Tree → SType} :
      GTyped Γ e1 (fun _ => (A.pi B).later) → GTyped Γ e2 (fun _ => A) →
      GTyped Γ (.app e1 e2) (fun ρ => (SType.atExpr B e2 ρ).later)
  | lam {V : Type} {Γ : V → SType} {e : Expr (Option V)} {A : SType} {B : Tree → SType} :
      GTyped (extS Γ A) e (fun ρ => (B (ρ none)).later) → GTyped Γ (abs e) (fun _ => A.pi B)
  | fix {V : Type} {Γ : V → SType} {e : Expr (Option (Option V))} {A : SType}
      {B : Tree → SType} :
      GTyped (extS (extS Γ (A.pi B).later) A) e (fun ρ => (B (ρ none)).later) →
      GTyped Γ (fixE e) (fun _ => A.pi B)
  | sub {V : Type} {Γ : V → SType} {e : Expr V} {T T' : GTy V} :
      (∀ ρ n r, (T ρ).P n r → (T' ρ).P n r) → GTyped Γ e T → GTyped Γ e T'

/-! ## Soundness -/

theorem Expr.EvC.abs_val {V : Type} {ρ : V → Tree} {e : Expr (Option V)} {r : Tree} {k : Nat}
    (h : EvC ρ (abs e) r k) : r = lam ρ e :=
  h.ev.det (lam_ev ρ e)

/-- Every evaluation of an expression has a cost. -/
theorem Expr.Ev.cost {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} (h : Ev ρ e r) :
    ∃ m, EvC ρ e r m := by
  induction h with
  | var x => exact ⟨0, .var x⟩
  | const t => exact ⟨0, .const t⟩
  | app _ _ h3 ih1 ih2 =>
    obtain ⟨m1, h1⟩ := ih1
    obtain ⟨m2, h2⟩ := ih2
    obtain ⟨m3, h3⟩ := h3.cost
    exact ⟨_, .app h1 h2 h3⟩

/-- A closure whose body returns later has the function type: the call into
the body pays for the `▷`. -/
theorem lam_pi {V : Type} {Γ : V → SType} {e : Expr (Option V)} {A : SType}
    {B : Tree → SType} (h : SemG (extS Γ A) e (fun ρ => (B (ρ none)).later))
    {n : Nat} {ρ : V → Tree} (hρ : CtxOk Γ n ρ) : (A.pi B).P n (lam ρ e) := by
  intro j hj a ha r m hev hmj
  obtain ⟨m', hev', hm'⟩ := lam_cost_conv hev
  exact h j (ext ρ a) ((hρ.mono_le hj).ext ha) r m' hev' (by omega) (j - m) (by omega)

theorem SemG.var {V : Type} (Γ : V → SType) (x : V) : SemG Γ (.var x) (fun _ => Γ x) := by
  intro n ρ hρ r m h _
  cases h
  exact hρ x

theorem SemG.const {V : Type} (Γ : V → SType) {t : Tree} {A : SType} (ht : ∀ n, A.P n t) :
    SemG Γ (.const t) (fun _ => A) := by
  intro n ρ _ r m h _
  cases h
  exact ht _

theorem SemG.app {V : Type} {Γ : V → SType} {e1 e2 : Expr V} {A : SType} {B : Tree → SType}
    (h1 : SemG Γ e1 (fun _ => A.pi B)) (h2 : SemG Γ e2 (fun _ => A)) :
    SemG Γ (.app e1 e2) (SType.atExpr B e2) := by
  intro n ρ hρ r m h hm
  cases h with
  | @app _ _ a b _ m1 m2 m3 he1 he2 h3 =>
    have hf := h1 n ρ hρ a m1 he1 (by omega)
    have ha := h2 n ρ hρ b m2 he2 (by omega)
    refine ⟨b, he2.ev, ?_⟩
    have := hf (n - m1 - m2) (by omega) b (A.mono_le (by omega) ha) r m3 h3 (by omega)
    rwa [show n - m1 - m2 - m3 = n - (m1 + m2 + m3) by omega] at this

theorem SemG.lapp {V : Type} {Γ : V → SType} {e1 e2 : Expr V} {A : SType} {B : Tree → SType}
    (h1 : SemG Γ e1 (fun _ => (A.pi B).later)) (h2 : SemG Γ e2 (fun _ => A)) :
    SemG Γ (.app e1 e2) (fun ρ => (SType.atExpr B e2 ρ).later) := by
  intro n ρ hρ r m h hm
  cases h with
  | @app _ _ a b _ m1 m2 m3 he1 he2 h3 =>
    have hpos := h3.pos
    have hf := h1 n ρ hρ a m1 he1 (by omega) (n - m1 - m2 - 1) (by omega)
    have ha := h2 n ρ hρ b m2 he2 (by omega)
    intro k hk
    refine ⟨b, he2.ev, ?_⟩
    exact (B b).mono_le (by omega)
      (hf (n - m1 - m2 - 1) (Nat.le_refl _) b (A.mono_le (by omega) ha) r m3 h3 (by omega))

theorem SemG.lam {V : Type} {Γ : V → SType} {e : Expr (Option V)} {A : SType}
    {B : Tree → SType} (h : SemG (extS Γ A) e (fun ρ => (B (ρ none)).later)) :
    SemG Γ (abs e) (fun _ => A.pi B) := by
  intro n ρ hρ r m hev hm
  cases hev.abs_val
  exact lam_pi h (hρ.mono_le (by omega))

theorem SemG.fix {V : Type} {Γ : V → SType} {e : Expr (Option (Option V))} {A : SType}
    {B : Tree → SType}
    (h : SemG (extS (extS Γ (A.pi B).later) A) e (fun ρ => (B (ρ none)).later)) :
    SemG Γ (fixE e) (fun _ => A.pi B) := by
  intro n ρ hρ r m hev hm
  cases hev with
  | @app _ _ a F _ m1 m2 m3 he1 he2 h3 =>
    cases he1
    cases he2.abs_val
    cases h3.eval.det (fixT_eval _)
    refine slob_le (N := n) (fun k hk X hX => ?_) _ (by omega)
    have hk' : CtxOk (extS Γ (A.pi B).later) k (ext ρ X) := (hρ.mono_le hk).ext hX
    exact ⟨Expr.lam (ext ρ X) e, lam_spec (lam_ev _ e), lam_pi h hk'⟩

theorem SemG.sub {V : Type} {Γ : V → SType} {e : Expr V} {T T' : GTy V}
    (hs : ∀ ρ n r, (T ρ).P n r → (T' ρ).P n r) (h : SemG Γ e T) : SemG Γ e T' :=
  fun n ρ hρ r m hev hm => hs ρ _ r (h n ρ hρ r m hev hm)

/-- **Soundness.** Every derivation is a semantic typing. -/
theorem GTyped.sound {V : Type} {Γ : V → SType} {e : Expr V} {T : GTy V}
    (h : GTyped Γ e T) : SemG Γ e T := by
  induction h with
  | var Γ x => exact SemG.var Γ x
  | const Γ ht => exact SemG.const Γ ht
  | app _ _ ih1 ih2 => exact SemG.app ih1 ih2
  | lapp _ _ ih1 ih2 => exact SemG.lapp ih1 ih2
  | lam _ ih => exact SemG.lam ih
  | fix _ ih => exact SemG.fix ih
  | sub hs _ ih => exact SemG.sub hs ih

/-- `A` is a subtype of `▷A`. -/
theorem GTyped.next {V : Type} {Γ : V → SType} {e : Expr V} {T : GTy V}
    (h : GTyped Γ e T) : GTyped Γ e (fun ρ => (T ρ).later) :=
  .sub (fun ρ _ _ h => (T ρ).later_of h) h

/-- A body that returns now types a closure. -/
theorem GTyped.lam' {V : Type} {Γ : V → SType} {e : Expr (Option V)} {A : SType}
    {B : Tree → SType} (h : GTyped (extS Γ A) e (fun ρ => B (ρ none))) :
    GTyped Γ (abs e) (fun _ => A.pi B) :=
  .lam h.next

/-- The family at a variable is the family at its value. -/
theorem SType.atExpr_var {V : Type} (B : Tree → SType) (x : V) (ρ : V → Tree) {n : Nat}
    {r : Tree} (h : (SType.atExpr B (.var x) ρ).P n r) : (B (ρ x)).P n r := by
  obtain ⟨a, ha, h⟩ := h
  cases ha
  exact h

/-- **An example derivation.** The recursive function that calls itself on its
argument, `fix g y. g y`, has every function type: partial correctness asks
nothing of a call that never returns. The recursive call goes through `▷`. -/
theorem loop_typed {V : Type} (Γ : V → SType) (A : SType) (B : Tree → SType) :
    GTyped Γ (fixE (.app (.var (some none)) (.var none))) (fun _ => A.pi B) :=
  .fix (.sub (T := fun ρ => (SType.atExpr B (.var none) ρ).later)
    (fun ρ _ _ h k hk => SType.atExpr_var B none ρ (h k hk))
    (.lapp (.var _ (some none)) (.var _ none)))

/-! ## What a closed derivation guarantees -/

/-- **Adequacy.** The value of a closed typed expression inhabits its type at
every index. -/
theorem GTyped.adequate {e : Expr Empty} {A : SType} (h : GTyped (fun x => nomatch x) e (fun _ => A))
    {r : Tree} {m : Nat} (hev : EvC ρ0 e r m) : ∀ n, A.P n r := by
  intro n
  have := h.sound (n + m + 1) ρ0 (fun x => nomatch x) r m hev (by omega)
  exact A.mono_le (by omega) this

/-- At every index, a function type between index-free predicates is partial
correctness. -/
theorem pi_ofPred_iff {C : Tree → Prop} {D : Tree → Tree → Prop} {f : Tree} :
    (∀ n, ((SType.ofPred C).pi fun a => SType.ofPred (D a)).P n f)
      ↔ ∀ a r, C a → Eval f a r → D a r := by
  constructor
  · intro h a r ha hev
    obtain ⟨m, hm⟩ := hev.cost
    exact h m m (Nat.le_refl m) a ha r m hm (Nat.le_refl m)
  · intro h n j _ a ha r m hm _
    exact h a r ha hm.eval

/-- **Partial correctness.** A closed expression typed at `Π C D`, with `C`
and `D` index-free, evaluates to a tree whose every result on an argument
satisfying `C` satisfies `D`. -/
theorem GTyped.partial_correct {e : Expr Empty} {C : Tree → Prop} {D : Tree → Tree → Prop}
    (h : GTyped (fun x => nomatch x) e
      (fun _ => (SType.ofPred C).pi fun a => SType.ofPred (D a)))
    {f : Tree} (hev : Ev ρ0 e f) : ∀ a r, C a → Eval f a r → D a r := by
  obtain ⟨m, hm⟩ := hev.cost
  exact pi_ofPred_iff.mp (h.adequate hm)

/-! ## The earlier Löb rule is an instance -/

/-- `Tree.Approx` at `n + 1` is the function type between constant predicates
at `n`. -/
theorem approx_iff_pi {B C : Tree → Prop} {n : Nat} {t : Tree} :
    Approx B C (n + 1) t ↔ ((SType.ofPred B).arr (SType.ofPred C)).P n t := by
  constructor
  · intro h j hj a ha r m hm hmj
    exact h a r m ha hm (by omega)
  · intro h b r m hb hm hmn
    exact h m (by omega) b hb r m hm (Nat.le_refl m)

/-- **`Tree.lob` from `slob_now_le`,** with the closed combinator `fixT` as
the witness. -/
theorem lob_of_slob {B C : Tree → Prop} {f : Tree}
    (hf : ∀ n t, Approx B C n t → ∃ ft, Eval f t ft ∧ Approx B C n ft) :
    ∃ x, Eval fixT f x ∧ (∀ b r, B b → Eval x b r → C r)
      ∧ ∀ fx, Eval f x fx → ∀ v r, Eval fx v r → Eval x v r := by
  have hall : ∀ n, ((SType.ofPred B).arr (SType.ofPred C)).P n (fixOf f) := fun N =>
    slob_now_le (N := N) (fun n _ X hX => by
      obtain ⟨fx, hfx, hA⟩ := hf (n + 1) X (approx_iff_pi.mpr hX)
      exact ⟨fx, hfx, approx_iff_pi.mp hA⟩) N (Nat.le_refl N)
  refine ⟨fixOf f, fixT_eval f, fun b r hb hev => ?_, fun _ hfx _ _ h => fixT_fold hfx h⟩
  exact pi_ofPred_iff.mp hall b r hb hev

end Tree
end TreeCalculus
