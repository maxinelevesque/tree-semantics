import TreeCalculus.Complexity

/-!
# A typing discipline that bounds copies

`Tree.EvalP.cost_le` bounds the work of every strict evaluation by
`2^copies · (2 · size of input + 1)`, and triage, the rule by which a program
inspects code, makes no copies. This module gives a type system for tree
programs under which the copies of a run are bounded by a number read off the
program, whatever the input. For a well-typed closed program `p` of type
`data ⊸ A` and every input tree `x`, the run of `p` on `x` exists and makes at
most `cost p` copies, so its work is at most
`2^(cost p) · (2 · (|P| + |x|) + 1)`: linear in `|x|` for fixed `p`.

The language is a λ-calculus over trees compiled by bracket abstraction
(`Tree.Expr.abs`, `Tree.Expr.lam`). It has one base type `data` (any tree)
and affine function types: a variable of function type is used at most once
in the body of its binder; a variable of type `data` may be used freely,
since copying data is paid for statically by the compiled closure. Data is
never applied: the only way to look into a tree is triage, either as the term
former `tri w x y`, which compiles to the triage closure `△ (△ w x) y`, or
through constants. Constants are drawn from `Inert`: at type `data` any tree
(data is never applied), and at function types a syntactic class of trees
built from leaf, stem, K and triage, which make no copies on any argument
(`Inert.no_copies`); it contains `Tree.isForkT`. There is no recursion.

The proof is a realizability argument with potentials, in the manner of
quantitative realizability: `Real A n t` says that `t` realizes `A` and that
`n` pays for every copy made by using `t` once, together with the potential
of what it returns. The fundamental lemma `Typed.sound` is proved for open
terms, with the potential of a context counted once per occurrence; affinity
at function type is what lets a closure's potential be paid once.

* `Ty`, `Tm`, `Tm.compile`        types, terms, and compilation to applicative expressions
* `Real`                          realizability with a copy potential
* `Inert`, `Inert.real`, `Inert.no_copies`   the copy-free constants; `isForkT_inert`
* `pot`, `uses`, `cost`           the potential of a context, the uses of a bound variable,
                                  and the static copy budget of a term
* `Typed`                         the typing judgement: affine at function type, free at `data`
* `Typed.sound`                   **the fundamental lemma**: a typed term evaluates, and its
                                  copies plus the potential of its value are at most
                                  `cost e + pot μ e`
* `closed_copies`                 **a typed closed program of type `data ⊸ A` runs on every
                                  input with at most `cost p` copies**; `closed_lam_copies`
                                  the same for an abstraction, whose tree is its closure
* `closed_work`, `closed_linear`  **and so in work at most `2^(cost p) · (2 (|P| + |x|) + 1)`**
* `classify`, `classify_typed`, `classify_copies`, `classify_spec`   a typed reflective
                                  program that reads which rule a tree fires as a function:
                                  at most 76 copies on any input, checked by evaluation
* `applyIsFork_typed`             a typed program with a function-typed variable
* `twice_untypable`               `λ f x. f (f x)` is not typable
* `blowup`, `blowup_not_linear`, `blowup_copies_unbounded`, `blowup_untyped`   an untyped
                                  program whose work on inputs of linear size is at least
                                  `2^n`, so whose copies are unbounded, and which therefore is
                                  not the tree of any typed program

Not proved here. The discipline has no iteration or recursion, so it captures
only programs whose copies are bounded by a constant; an iteration construct
with copies logarithmic in the input, which would give polynomial time through
`Tree.poly_of_log_copies`, is not given. (Iteration over the structure of a
tree seems to need at least one copy per level, since a finite tree cannot
contain itself, which would make copies linear in the input and the bound
exponential; this is argued, not proved.) The bound `2^(cost p)` is far from
tight: `cost` charges every application node of every compiled closure. Typing
is a relation, not a checker, and there is no type inference. The model is
strict evaluation (`Tree.EvalS`, `Tree.EvalC`), not disp's evaluator. The
result is of the known kind (affine λ-calculi without recursion normalize in
a number of steps bounded by the term), transported to tree calculus with
triage; it is not claimed to be new.
-/

namespace TreeCalculus
namespace Tree
namespace CopyTyped
open Expr

/-! ## Types, terms and compilation -/

/-- Types: trees as data, and functions. -/
inductive Ty where
  | data : Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Terms over the variables `V`: variables, tree constants, application,
abstraction, and the triage closure `tri w x y`, which inspects its argument
and continues with `w` on a leaf, `x u` on `stem u` and `y u v` on `fork u v`. -/
inductive Tm : Type → Type 1 where
  | var {V : Type} : V → Tm V
  | const {V : Type} : Tree → Tm V
  | app {V : Type} : Tm V → Tm V → Tm V
  | lam {V : Type} : Tm (Option V) → Tm V
  | tri {V : Type} : Tm V → Tm V → Tm V → Tm V

/-- Compilation to applicative expressions by bracket abstraction. -/
def Tm.compile : {V : Type} → Tm V → Expr V
  | _, .var x => .var x
  | _, .const t => .const t
  | _, .app a b => .app a.compile b.compile
  | _, .lam e => abs e.compile
  | _, .tri w x y => Expr.tri w.compile x.compile y.compile

/-! ## Realizability with a copy potential -/

/-- `Real A n t`: the tree `t` realizes `A`, and the potential `n` pays for
the copies made by using `t` once, together with the potential of what that
use returns. Data is any tree. -/
def Real : Ty → Nat → Tree → Prop
  | .data, _, _ => True
  | .arr A B, n, f => ∀ m v, Real A m v →
      ∃ r k m', EvalS f v r k ∧ Real B m' r ∧ k + m' ≤ n + m

theorem Real.mono : ∀ {A : Ty} {n n' : Nat} {t : Tree}, Real A n t → n ≤ n' → Real A n' t
  | .data, _, _, _, _, _ => trivial
  | .arr _ _, _, _, _, h, hn => fun m v hv => by
    obtain ⟨r, k, m', hr, hR, hk⟩ := h m v hv
    exact ⟨r, k, m', hr, hR, by omega⟩

theorem real_data (n : Nat) (t : Tree) : Real .data n t := trivial

/-! ## Constants that never copy -/

/-- The constants of the discipline: any tree at type `data` (data is never
applied), and at function types a syntactic class of trees built from the
constructors, K and triage, which make no copies on any argument
(`Inert.no_copies`). -/
inductive Inert : Ty → Tree → Prop where
  | data (t) : Inert .data t
  | leaf1 : Inert (.arr .data .data) leaf
  | leaf2 : Inert (.arr .data (.arr .data .data)) leaf
  | stem (u) : Inert (.arr .data .data) (stem u)
  | k {A B y} : Inert B y → Inert (.arr A B) (fork leaf y)
  | tri {B w x y} : Inert B w → Inert (.arr .data B) x →
      Inert (.arr .data (.arr .data B)) y → Inert (.arr .data B) (fork (fork w x) y)

/-- **Copy-free constants realize their type with potential zero.** -/
theorem Inert.real {A : Ty} {t : Tree} (h : Inert A t) : Real A 0 t := by
  induction h with
  | data t => trivial
  | leaf1 => exact fun m v _ => ⟨Tree.stem v, 0, 0, .leaf v, trivial, by omega⟩
  | leaf2 =>
    exact fun m v _ => ⟨Tree.stem v, 0, 0, .leaf v,
      fun m' w _ => ⟨Tree.fork v w, 0, 0, .stem v w, trivial, by omega⟩, by omega⟩
  | stem u => exact fun m v _ => ⟨Tree.fork u v, 0, 0, .stem u v, trivial, by omega⟩
  | k _ ih => exact fun m v _ => ⟨_, 0, 0, .k _ v, ih, by omega⟩
  | @tri B w x y _ _ _ ihw ihx ihy =>
    intro m v _
    cases v with
    | leaf => exact ⟨w, 0, 0, .tleaf _ _ _, ihw, by omega⟩
    | stem u =>
      obtain ⟨r, k, m', hr, hR, hk⟩ := ihx 0 u trivial
      exact ⟨r, k, m', .tstem hr, hR, by omega⟩
    | fork u v =>
      obtain ⟨r1, k1, m1, h1, hR1, hk1⟩ := ihy 0 u trivial
      obtain ⟨r, k2, m2, h2, hR, hk2⟩ := hR1 0 v trivial
      exact ⟨r, k1 + k2, m2, .tfork h1 h2, hR, by omega⟩

/-- A copy-free constant of type `data ⊸ B` runs on every tree without
copying. -/
theorem Inert.no_copies {B : Ty} {t : Tree} (h : Inert (.arr .data B) t) (x : Tree) :
    ∃ r, EvalS t x r 0 := by
  obtain ⟨r, k, m', hr, _, hk⟩ := h.real 0 x trivial
  have : k = 0 := by omega
  subst this
  exact ⟨r, hr⟩

/-- The reflective test `Tree.isForkT` is a copy-free constant. -/
theorem isForkT_inert : Inert (.arr .data .data) isForkT :=
  .tri (.data _) (.k (.data _)) (.k (.k (.data _)))

/-! ## Potentials, uses and the static budget -/

/-- Extend an assignment of potentials. -/
def extN {V : Type} (μ : V → Nat) (a : Nat) : Option V → Nat
  | none => a
  | some x => μ x

/-- Extend a context. -/
def extT {V : Type} (Γ : V → Ty) (A : Ty) : Option V → Ty
  | none => A
  | some x => Γ x

/-- The potential a term draws from its context: the potential of each free
variable, once per occurrence. -/
def pot : {V : Type} → (V → Nat) → Tm V → Nat
  | _, μ, .var x => μ x
  | _, _, .const _ => 0
  | _, μ, .app a b => pot μ a + pot μ b
  | _, μ, .lam e => pot (extN μ 0) e
  | _, μ, .tri w x y => pot μ w + pot μ x + pot μ y

/-- Occurrences of the newest variable. -/
def uses {V : Type} (e : Tm (Option V)) : Nat := pot (extN (fun _ => 0) 1) e

/-- The static copy budget of a term: the copies made by the compiled
closures, one per application node and per use of the bound variable
(`Tree.Expr.copies`), summed over all abstractions. -/
def cost : {V : Type} → Tm V → Nat
  | _, .var _ => 0
  | _, .const _ => 0
  | _, .app a b => cost a + cost b
  | _, .lam e => cost e + copies e.compile
  | _, .tri w x y => cost w + cost x + cost y

theorem pot_congr {V : Type} {μ ν : V → Nat} (h : ∀ x, μ x = ν x) (e : Tm V) :
    pot μ e = pot ν e := by
  rw [funext h]

theorem pot_add : ∀ {V : Type} (μ ν : V → Nat) (e : Tm V),
    pot (fun x => μ x + ν x) e = pot μ e + pot ν e
  | _, _, _, .var _ => rfl
  | _, _, _, .const _ => rfl
  | _, μ, ν, .app a b => by
    simp only [pot, pot_add μ ν a, pot_add μ ν b]; omega
  | _, μ, ν, .lam e => by
    simp only [pot]
    rw [pot_congr (ν := fun x => extN μ 0 x + extN ν 0 x) (by intro x; cases x <;> rfl),
      pot_add]
  | _, μ, ν, .tri w x y => by
    simp only [pot, pot_add μ ν w, pot_add μ ν x, pot_add μ ν y]; omega

theorem pot_mul : ∀ {V : Type} (a : Nat) (μ : V → Nat) (e : Tm V),
    pot (fun x => a * μ x) e = a * pot μ e
  | _, _, _, .var _ => rfl
  | _, a, _, .const _ => by simp [pot]
  | _, a, μ, .app p q => by
    simp only [pot, pot_mul a μ p, pot_mul a μ q, Nat.mul_add]
  | _, a, μ, .lam e => by
    simp only [pot]
    rw [pot_congr (ν := fun x => a * extN μ 0 x)
      (by intro x; cases x <;> simp [extN]), pot_mul]
  | _, a, μ, .tri w x y => by
    simp only [pot, pot_mul a μ w, pot_mul a μ x, pot_mul a μ y, Nat.mul_add]

theorem pot_zero {V : Type} (e : Tm V) : pot (fun _ => 0) e = 0 := by
  have := pot_mul 0 (fun _ => 0) e
  simpa using this

/-- The potential drawn through the newest variable is its potential times
its uses. -/
theorem pot_extN {V : Type} (μ : V → Nat) (a : Nat) (e : Tm (Option V)) :
    pot (extN μ a) e = pot (extN μ 0) e + a * uses e := by
  rw [uses, ← pot_mul, ← pot_add]
  exact pot_congr (by intro x; cases x <;> simp [extN]) e

/-! ## The typing judgement -/

/-- The typing judgement. A bound variable of function type is used at most
once in the body of its binder; one of type `data` may be used freely.
Constants are copy-free trees. -/
inductive Typed : {V : Type} → (V → Ty) → Tm V → Ty → Prop where
  | var {V : Type} {Γ : V → Ty} (x : V) : Typed Γ (.var x) (Γ x)
  | const {V : Type} {Γ : V → Ty} {t : Tree} {A : Ty} : Inert A t → Typed Γ (.const t) A
  | app {V : Type} {Γ : V → Ty} {e1 e2 : Tm V} {A B : Ty} :
      Typed Γ e1 (.arr A B) → Typed Γ e2 A → Typed Γ (.app e1 e2) B
  | lam {V : Type} {Γ : V → Ty} {e : Tm (Option V)} {A B : Ty} :
      Typed (extT Γ A) e B → (A = .data ∨ uses e ≤ 1) → Typed Γ (.lam e) (.arr A B)
  | tri {V : Type} {Γ : V → Ty} {w x y : Tm V} {B : Ty} :
      Typed Γ w B → Typed Γ x (.arr .data B) → Typed Γ y (.arr .data (.arr .data B)) →
      Typed Γ (.tri w x y) (.arr .data B)

/-! ## The fundamental lemma -/

theorem evS_cast {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} {n m : Nat}
    (h : EvS ρ e r n) (h' : n = m) : EvS ρ e r m := h' ▸ h

/-- Building a closure copies nothing. -/
theorem abs_evS {V : Type} (ρ : V → Tree) : ∀ e : Expr (Option V), EvS ρ (abs e) (lam ρ e) 0
  | .var none => .const _
  | .var (some x) => .app (.const _) (.var x) (EvalS.stem _ _)
  | .const _ => .const _
  | .app p q =>
    .app (.app (.const _) (.app (.const _) (abs_evS ρ p) (EvalS.leaf _)) (EvalS.leaf _))
      (abs_evS ρ q) (EvalS.stem _ _)

/-- Building a triage closure copies only what building its branches does. -/
theorem tri_evS {V : Type} {ρ : V → Tree} {w x y : Expr V} {w' x' y' : Tree} {kw kx ky : Nat}
    (hw : EvS ρ w w' kw) (hx : EvS ρ x x' kx) (hy : EvS ρ y y' ky) :
    EvS ρ (Expr.tri w x y) (fork (fork w' x') y') (kw + kx + ky) :=
  evS_cast (.app (.app (.const _) (.app (.app (.const _) hw (EvalS.leaf _)) hx (EvalS.stem _ _))
    (EvalS.leaf _)) hy (EvalS.stem _ _)) (by omega)

/-- A triage closure whose branches realize their types realizes `data ⊸ B`
with the sum of their potentials. -/
theorem tri_real {B : Ty} {w x y : Tree} {mw mx my : Nat} (hw : Real B mw w)
    (hx : Real (.arr .data B) mx x) (hy : Real (.arr .data (.arr .data B)) my y) :
    Real (.arr .data B) (mw + mx + my) (fork (fork w x) y) := by
  intro m v _
  cases v with
  | leaf => exact ⟨w, 0, mw, .tleaf _ _ _, hw, by omega⟩
  | stem u =>
    obtain ⟨r, k, m', hr, hR, hk⟩ := hx 0 u trivial
    exact ⟨r, k, m', .tstem hr, hR, by omega⟩
  | fork u v =>
    obtain ⟨r1, k1, m1, h1, hR1, hk1⟩ := hy 0 u trivial
    obtain ⟨r, k2, m2, h2, hR, hk2⟩ := hR1 0 v trivial
    exact ⟨r, k1 + k2, m2, .tfork h1 h2, hR, by omega⟩

/-- **The fundamental lemma.** If every variable's value realizes its type
with the given potential, a typed term evaluates, and its copies plus the
potential of its value are at most its static budget plus the potential it
draws from the context. -/
theorem Typed.sound {V : Type} {Γ : V → Ty} {e : Tm V} {A : Ty} (h : Typed Γ e A) :
    ∀ (ρ : V → Tree) (μ : V → Nat), (∀ x, Real (Γ x) (μ x) (ρ x)) →
      ∃ r k m, EvS ρ e.compile r k ∧ Real A m r ∧ k + m ≤ cost e + pot μ e := by
  induction h with
  | var x =>
    intro ρ μ hρ
    exact ⟨ρ x, 0, μ x, .var x, hρ x, by simp [cost, pot]⟩
  | const hi =>
    intro ρ μ hρ
    exact ⟨_, 0, 0, .const _, hi.real, by omega⟩
  | app _ _ ih1 ih2 =>
    intro ρ μ hρ
    obtain ⟨f, k1, m1, h1, hf, hk1⟩ := ih1 ρ μ hρ
    obtain ⟨v, k2, m2, h2, hv, hk2⟩ := ih2 ρ μ hρ
    obtain ⟨r, k3, m3, h3, hr, hk3⟩ := hf m2 v hv
    refine ⟨r, k1 + k2 + k3, m3, .app h1 h2 h3, hr, ?_⟩
    simp only [cost, pot]
    omega
  | @lam V Γ e A B _ hA ih =>
    intro ρ μ hρ
    refine ⟨Expr.lam ρ e.compile, 0, cost e + copies e.compile + pot (extN μ 0) e,
      abs_evS ρ e.compile, ?_, by simp [cost, pot]⟩
    intro mv v hv
    -- the potential given to the bound variable: none if it is data
    have key : ∃ a, Real A a v ∧ pot (extN μ a) e ≤ pot (extN μ 0) e + mv := by
      rcases hA with hA | hA
      · subst hA
        exact ⟨0, trivial, by omega⟩
      · refine ⟨mv, hv, ?_⟩
        rw [pot_extN]
        have := Nat.mul_le_mul_left mv hA
        omega
    obtain ⟨a, ha, hpot⟩ := key
    have henv : ∀ x, Real (extT Γ A x) (extN μ a x) (ext ρ v x) := by
      intro x
      cases x with
      | none => exact ha
      | some x => exact hρ x
    obtain ⟨r, k, m', hr, hR, hk⟩ := ih (ext ρ v) (extN μ a) henv
    exact ⟨r, k + copies e.compile, m', lam_copies hr, hR, by omega⟩
  | tri _ _ _ ihw ihx ihy =>
    intro ρ μ hρ
    obtain ⟨w', kw, mw, hw, hRw, hkw⟩ := ihw ρ μ hρ
    obtain ⟨x', kx, mx, hx, hRx, hkx⟩ := ihx ρ μ hρ
    obtain ⟨y', ky, my, hy, hRy, hky⟩ := ihy ρ μ hρ
    refine ⟨_, kw + kx + ky, mw + mx + my, tri_evS hw hx hy, tri_real hRw hRx hRy, ?_⟩
    simp only [cost, pot]
    omega

/-! ## Closed programs: a static copy bound, and so linear work -/

/-- The empty context. -/
def Γ0 : Empty → Ty := fun e => nomatch e

/-- Every run that counts copies also has a cost. -/
theorem evalS_evalC {a b r : Tree} {k : Nat} (h : EvalS a b r k) : ∃ n, EvalC a b r n := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    obtain ⟨_, h3⟩ := ih3
    exact ⟨_, .s h1 h2 h3⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨_, h1⟩ := ih
    exact ⟨_, .tstem h1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- Evaluation of expressions with copies is deterministic. -/
theorem evS_det {V : Type} {ρ : V → Tree} {e : Expr V} {r r' : Tree} {n n' : Nat}
    (h : EvS ρ e r n) (h' : EvS ρ e r' n') : r = r' ∧ n = n' := by
  induction h generalizing r' n' with
  | var x => cases h'; exact ⟨rfl, rfl⟩
  | const t => cases h'; exact ⟨rfl, rfl⟩
  | app _ _ h3 ih1 ih2 =>
    cases h' with
    | app h1' h2' h3' =>
      obtain ⟨e1, e1'⟩ := ih1 h1'
      obtain ⟨e2, e2'⟩ := ih2 h2'
      subst e1 e2 e1' e2'
      obtain ⟨e3, e3'⟩ := h3.count_det h3'
      subst e3 e3'
      exact ⟨rfl, rfl⟩

theorem pot_closed (μ : Empty → Nat) (p : Tm Empty) : pot μ p = 0 :=
  (pot_congr (ν := fun _ => 0) (fun e => nomatch e) p).trans (pot_zero p)

/-- **A typed closed program makes a bounded number of copies.** Its compiled
expression evaluates to a tree `P` with `k0` copies, and `P` runs on every
input tree with `k` copies, where `k0 + k ≤ cost p`. -/
theorem closed_copies {p : Tm Empty} {A : Ty} (h : Typed Γ0 p (.arr .data A)) :
    ∃ P k0, EvS ρ0 p.compile P k0 ∧ ∀ x, ∃ r k, EvalS P x r k ∧ k0 + k ≤ cost p := by
  obtain ⟨P, k0, m, hP, hR, hk⟩ := h.sound ρ0 (fun e => nomatch e) (fun e => nomatch e)
  rw [pot_closed] at hk
  refine ⟨P, k0, hP, fun x => ?_⟩
  obtain ⟨r, k, m', hr, _, hk'⟩ := hR 0 x trivial
  exact ⟨r, k, hr, by omega⟩

/-- For an abstraction the program's tree is the compiled closure, built
without copies. -/
theorem closed_lam_copies {e : Tm (Option Empty)} {A : Ty}
    (h : Typed Γ0 (.lam e) (.arr .data A)) (x : Tree) :
    ∃ r k, EvalS (Expr.lam ρ0 e.compile) x r k ∧ k ≤ cost (.lam e) := by
  obtain ⟨P, k0, hP, hx⟩ := closed_copies h
  obtain ⟨eP, _⟩ := evS_det hP (abs_evS ρ0 e.compile)
  subst eP
  obtain ⟨r, k, hr, hk⟩ := hx x
  exact ⟨r, k, hr, by omega⟩

/-- **So it runs in linear time.** Work plus twice the size of the result is
at most `2^(cost p) · (2 · (|P| + |x|) + 1)`. -/
theorem closed_work {p : Tm Empty} {A : Ty} (h : Typed Γ0 p (.arr .data A)) :
    ∃ P, (∃ k0, EvS ρ0 p.compile P k0) ∧ ∀ x, ∃ r n, EvalC P x r n ∧
      n + 2 * size r ≤ 2 ^ cost p * (2 * (size P + size x) + 1) := by
  obtain ⟨P, k0, hP, hx⟩ := closed_copies h
  refine ⟨P, ⟨k0, hP⟩, fun x => ?_⟩
  obtain ⟨r, k, hr, hk⟩ := hx x
  obtain ⟨n, hn⟩ := evalS_evalC hr
  have hb := cost_le_copies hn hr
  have hpow : 2 ^ k ≤ 2 ^ cost p := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨r, n, hn, Nat.le_trans hb (Nat.mul_le_mul_right _ hpow)⟩

/-- The same bound, written as a linear function of the input's size. -/
theorem closed_linear {p : Tm Empty} {A : Ty} (h : Typed Γ0 p (.arr .data A)) :
    ∃ P, (∃ k0, EvS ρ0 p.compile P k0) ∧ ∀ x, ∃ r n, EvalC P x r n ∧
      n ≤ 2 ^ (cost p + 1) * size x + 2 ^ cost p * (2 * size P + 1) := by
  obtain ⟨P, hP, hx⟩ := closed_work h
  refine ⟨P, hP, fun x => ?_⟩
  obtain ⟨r, n, hn, hb⟩ := hx x
  refine ⟨r, n, hn, ?_⟩
  have e : 2 ^ cost p * (2 * (size P + size x) + 1)
      = 2 ^ (cost p + 1) * size x + 2 ^ cost p * (2 * size P + 1) := by
    simp only [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  omega

/-! ## A typed program that inspects code -/

/-- Which rule a tree fires when applied, read off its shape:

    classify = λx. case x of
      leaf ⇒ 0 | stem _ ⇒ 1
      | fork u _ ⇒ case u of leaf ⇒ 2 (K) | stem _ ⇒ 3 (S) | fork _ _ ⇒ 4 (triage)

with the numerals `Tree.num`. -/
def classifyBody : Tm (Option Empty) :=
  .app
    (.tri (.const (num 0)) (.lam (.const (num 1)))
      (.lam (.lam (.app
        (.tri (.const (num 2)) (.lam (.const (num 3))) (.lam (.lam (.const (num 4)))))
        (.var (some none))))))
    (.var none)

def classify : Tm Empty := .lam classifyBody

theorem classify_typed : Typed Γ0 classify (.arr .data .data) :=
  .lam (.app
    (.tri (.const (.data _)) (.lam (.const (.data _)) (.inl rfl))
      (.lam (.lam (.app
        (.tri (.const (.data _)) (.lam (.const (.data _)) (.inl rfl))
          (.lam (.lam (.const (.data _)) (.inl rfl)) (.inl rfl)))
        (.var _)) (.inl rfl)) (.inl rfl)))
    (.var _)) (.inl rfl)

/-- The compiled program. -/
def classifyT : Tree := Expr.lam ρ0 classifyBody.compile

theorem classify_cost : cost classify = 76 := by decide

/-- **The bound for `classify`**: at most 76 copies on any input. -/
theorem classify_copies (x : Tree) : ∃ r k, EvalS classifyT x r k ∧ k ≤ 76 :=
  classify_cost ▸ closed_lam_copies classify_typed x

/-- It reads which rule fires: checked by evaluation on a leaf, a stem, a
K-closure, an S-closure, a triage closure, and on `Tree.isForkT` and its own
code. -/
theorem classify_spec :
    ap 100 classifyT leaf = some (num 0) ∧ ap 100 classifyT (stem leaf) = some (num 1)
    ∧ ap 100 classifyT (fork leaf (stem leaf)) = some (num 2)
    ∧ ap 100 classifyT (fork (stem leaf) leaf) = some (num 3)
    ∧ ap 100 classifyT (fork (fork leaf leaf) leaf) = some (num 4)
    ∧ ap 100 classifyT isForkT = some (num 4)
    ∧ ap 100 classifyT classifyT = some (num 3) := by
  decide

/-- A higher-order example: `λx. (λf. f x) isForkT`, where the function
variable `f` is used once. -/
def applyIsFork : Tm Empty :=
  .lam (.app (.lam (.app (.var none) (.var (some none)))) (.const isForkT))

theorem applyIsFork_typed : Typed Γ0 applyIsFork (.arr .data .data) :=
  .lam (.app (.lam (.app (.var none) (.var _)) (.inr (by decide)))
    (.const isForkT_inert)) (.inl rfl)

/-! ## What the discipline excludes -/

theorem Typed.var_inv {V : Type} {Γ : V → Ty} {x : V} {T : Ty} (h : Typed Γ (.var x) T) :
    T = Γ x := by
  cases h; rfl

theorem Typed.app_inv {V : Type} {Γ : V → Ty} {e1 e2 : Tm V} {B : Ty}
    (h : Typed Γ (.app e1 e2) B) : ∃ A, Typed Γ e1 (.arr A B) ∧ Typed Γ e2 A := by
  cases h with
  | app h1 h2 => exact ⟨_, h1, h2⟩

theorem Typed.lam_inv {V : Type} {Γ : V → Ty} {e : Tm (Option V)} {T : Ty}
    (h : Typed Γ (.lam e) T) :
    ∃ A B, T = .arr A B ∧ Typed (extT Γ A) e B ∧ (A = .data ∨ uses e ≤ 1) := by
  cases h with
  | lam h1 hA => exact ⟨_, _, rfl, h1, hA⟩

/-- **`λ f x. f (f x)` is not typable**: its function variable is used twice. -/
theorem twice_untypable (T : Ty) :
    ¬ Typed Γ0 (.lam (.lam (.app (.var (some none)) (.app (.var (some none)) (.var none))))) T := by
  intro h
  obtain ⟨A, B, _, h1, hA⟩ := h.lam_inv
  obtain ⟨A2, B2, _, h2, _⟩ := h1.lam_inv
  obtain ⟨A3, hf, _⟩ := h2.app_inv
  have e := hf.var_inv
  have hu : uses (V := Empty)
      (.lam (.app (.var (some none)) (.app (.var (some none)) (.var none)))) = 2 := by decide
  rcases hA with hA | hA
  · subst hA
    cases e
  · omega

/-! ## Outside the discipline: copies that grow with the input

The untyped program `blowup = λx. x DBL I leaf` applies its input, which no
typed program does to data. On the iterator `it n`, a tree of size `69 n + 7`
with `it n f z = f (f (⋯ (f z)))`, it builds by copying the `2^n`-fold
composite of the identity and runs it. -/

/-- The triage identity `△ (△ △ △) △`. -/
def idTr : Tree := fork (fork leaf leaf) leaf

theorem abs_evC {V : Type} (ρ : V → Tree) : ∀ e : Expr (Option V), ∃ n, EvC ρ (abs e) (lam ρ e) n
  | .var none => ⟨_, .const _⟩
  | .var (some x) => ⟨_, .app (.const _) (.var x) (EvalC.stem _ _)⟩
  | .const _ => ⟨_, .const _⟩
  | .app p q => by
    obtain ⟨_, hp⟩ := abs_evC ρ p
    obtain ⟨_, hq⟩ := abs_evC ρ q
    exact ⟨_, .app (.app (.const _) (.app (.const _) hp (EvalC.leaf _)) (EvalC.leaf _))
      hq (EvalC.stem _ _)⟩

/-- `λz. g (g z)`, with `g` the outer variable. -/
def dblBody : Expr (Option (Option Empty)) :=
  .app (.var (some none)) (.app (.var (some none)) (.var none))

/-- The composite of `g` with itself, as a closure. -/
def dbl (g : Tree) : Tree := Expr.lam (ext ρ0 g) dblBody

/-- `DBL g = dbl g`. -/
def DBL : Tree := Expr.lam ρ0 (abs dblBody)

theorem DBL_eval (g : Tree) : ∃ n, EvalC DBL g (dbl g) n := by
  obtain ⟨n, hn⟩ := abs_evC (ext ρ0 g) dblBody
  exact ⟨_, lam_cost hn⟩

theorem dbl_eval {g z : Tree} {w : Nat} (h : EvalC g z z w) :
    ∃ w', EvalC (dbl g) z z w' ∧ 2 * w ≤ w' := by
  have hb : EvC (ext (ext ρ0 g) z) dblBody z (0 + (0 + 0 + w) + w) :=
    .app (.var _) (.app (.var _) (.var _) h) h
  exact ⟨_, lam_cost hb, by omega⟩

/-- The body of the iterator: `λz. f (t f z)`, with `f` the outer variable. -/
def itBody (t : Tree) : Expr (Option (Option Empty)) :=
  .app (.var (some none)) (.app (.app (.const t) (.var (some none))) (.var none))

/-- The iterator `it n = λf z. f^n z`, of size linear in `n`. -/
def it : Nat → Tree
  | 0 => fork leaf idTr
  | n + 1 => Expr.lam ρ0 (abs (itBody (it n)))

/-- The `2^n`-fold composite of the identity. -/
def cn : Nat → Tree
  | 0 => idTr
  | n + 1 => dbl (cn n)

theorem size_it : ∀ n, size (it n) = 69 * n + 7
  | 0 => by decide
  | n + 1 => by
    simp only [it, itBody, abs, lam, size, size_it n]
    omega

theorem it_run : ∀ n, ∃ F w1 w2, EvalC (it n) DBL F w1 ∧ EvalC F idTr (cn n) w2
  | 0 => ⟨idTr, _, _, .k _ _, .tfork (.leaf _) (.stem _ _)⟩
  | n + 1 => by
    obtain ⟨F, w1, w2, h1, h2⟩ := it_run n
    obtain ⟨_, ha⟩ := abs_evC (ext ρ0 DBL) (itBody (it n))
    obtain ⟨_, hd⟩ := DBL_eval (cn n)
    have hb : EvC (ext (ext ρ0 DBL) idTr) (itBody (it n)) (cn (n + 1)) _ :=
      .app (.var _) (.app (.app (.const _) (.var _) h1) (.var _) h2) hd
    exact ⟨_, _, _, lam_cost ha, lam_cost hb⟩

theorem cn_cost : ∀ n, ∃ w, EvalC (cn n) leaf leaf w ∧ 2 ^ n ≤ w
  | 0 => ⟨1, .tleaf _ _ _, by decide⟩
  | n + 1 => by
    obtain ⟨w, hw, hle⟩ := cn_cost n
    obtain ⟨w', hw', hle'⟩ := dbl_eval hw
    exact ⟨w', hw', by rw [Nat.pow_succ]; omega⟩

/-- `λx. x DBL I leaf`. -/
def blowBody : Expr (Option Empty) :=
  .app (.app (.app (.var none) (.const DBL)) (.const idTr)) (.const leaf)

/-- The untyped program. -/
def blowup : Tree := Expr.lam ρ0 blowBody

/-- **On `it n` the program does at least `2^n` steps.** -/
theorem blowup_work (n : Nat) {r : Tree} {w : Nat} (h : EvalC blowup (it n) r w) : 2 ^ n ≤ w := by
  obtain ⟨F, w1, w2, h1, h2⟩ := it_run n
  obtain ⟨w3, h3, hle⟩ := cn_cost n
  have hb : EvC (ext ρ0 (it n)) blowBody leaf (0 + 0 + w1 + 0 + w2 + 0 + w3) :=
    .app (.app (.app (.var _) (.const _) h1) (.const _) h2) (.const _) h3
  obtain ⟨_, e⟩ := (lam_cost hb).det h
  omega

theorem blowup_runs (n : Nat) : ∃ r w, EvalC blowup (it n) r w := by
  obtain ⟨F, w1, w2, h1, h2⟩ := it_run n
  obtain ⟨w3, h3, _⟩ := cn_cost n
  exact ⟨_, _, lam_cost (EvC.app (.app (.app (.var _) (.const _) h1) (.const _) h2) (.const _) h3)⟩

theorem exists_lt_two_pow (K L : Nat) : ∃ n, K * n + L < 2 ^ n := by
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * K + L + 1 := ⟨_, rfl⟩
  refine ⟨j + j, ?_⟩
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 := Nat.mul_self_lt_mul_self h1
  rw [Nat.pow_add]
  have e1 : j * j = j * (2 * K) + j * L + j := by
    calc j * j = j * (2 * K + L + 1) := by rw [← hj]
      _ = j * (2 * K) + j * L + j := by simp only [Nat.mul_add, Nat.mul_one]
  have e2 : j * (2 * K) = 2 * (K * j) := by rw [Nat.mul_comm j, Nat.mul_assoc]
  have e3 : K * (j + j) = 2 * (K * j) := by rw [Nat.mul_add]; omega
  have e4 : L ≤ j * L := Nat.le_mul_of_pos_left L (by omega)
  omega

/-- **Its work is not linear in the size of its input.** -/
theorem blowup_not_linear :
    ¬ ∃ a b : Nat, ∀ x r w, EvalC blowup x r w → w ≤ a * size x + b := by
  rintro ⟨a, b, hab⟩
  obtain ⟨n, hn⟩ := exists_lt_two_pow (a * 69) (a * 7 + b)
  obtain ⟨r, w, h⟩ := blowup_runs n
  have h1 := hab _ _ _ h
  have h2 := blowup_work n h
  rw [size_it, Nat.mul_add, ← Nat.mul_assoc] at h1
  omega

/-- **So its copies are not bounded by any constant.** -/
theorem blowup_copies_unbounded : ¬ ∃ K, ∀ x r k, EvalS blowup x r k → k ≤ K := by
  rintro ⟨K, hK⟩
  apply blowup_not_linear
  refine ⟨2 ^ (K + 1), 2 ^ K * (2 * size blowup + 1), fun x r w h => ?_⟩
  obtain ⟨s, k, hp⟩ := h.evalP
  have hk := hK _ _ _ hp.evalS
  have hb := cost_le_copies h hp.evalS
  have hpow : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk
  have hb' := Nat.le_trans hb (Nat.mul_le_mul_right (2 * (size blowup + size x) + 1) hpow)
  have e : 2 ^ K * (2 * (size blowup + size x) + 1)
      = 2 ^ (K + 1) * size x + 2 ^ K * (2 * size blowup + 1) := by
    simp only [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  omega

/-- **No typed program compiles to it.** -/
theorem blowup_untyped {p : Tm Empty} {A : Ty} (h : Typed Γ0 p (.arr .data A)) {P : Tree}
    {k0 : Nat} (hP : EvS ρ0 p.compile P k0) : P ≠ blowup := by
  intro e
  subst e
  obtain ⟨P', k0', hP', hx⟩ := closed_copies h
  obtain ⟨e, _⟩ := evS_det hP hP'
  subst e
  apply blowup_copies_unbounded
  refine ⟨cost p, fun x r k hr => ?_⟩
  obtain ⟨r', k', hr', hk'⟩ := hx x
  obtain ⟨_, e⟩ := hr.count_det hr'
  omega

end CopyTyped
end Tree
end TreeCalculus
