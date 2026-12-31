/-
# Essential copies: which uses of the S rule duplicate data

`Tree.Expr.lam_copies` shows that a compiled closure fires the S rule at every
application node of its body, whatever the body does with its argument. A
tree applied to an argument can only build a value, discard the argument (K),
copy it (S) or inspect it (triage), so a closure that computes anything
without inspecting its argument has to copy it. Most of those copies are
routing: one branch never looks at its copy. In a net, the duplicator of a
routing copy has one side erased. Only a copy whose two branches both depend
on the argument duplicates data.

This module counts those copies exactly and shows that bracket abstraction
makes them only where the source uses the variable on both sides of an
application.

* `Ignores`                     a tree whose evaluation does not depend on its argument
* `EvalE`                       evaluation that counts an S step exactly when neither branch
                                ignores the argument
* `EvalE.det`, `Eval.evalE`     **the count is determined, and exists whenever strict
                                evaluation terminates**
* `EvalE.le_copies`, `EvalE.le_evalS`, `EvalS.evalE`   essential copies are among the copies
* `Expr.lamA`                   bracket abstraction with the S-free identity of
                                `Tree.id_affine` for the bound variable
* `Expr.ignores_of_occ`         a closure whose body does not use the variable ignores
                                its argument
* `Expr.lamA_ecopies`           **a closure adds at most one essential copy per application
                                node that uses the variable on both sides, and removes none**
* `Expr.lamA_ecopies_strict`    the bound can be strict: syntactic sharing can be routing
* `Expr.ecopies_affine`, `Expr.lamA_ecopies_affine`   **a closure that uses its variable at
                                most once makes exactly the essential copies of its body**
* `Expr.lamA_spec`              the compiled closure computes the body

`Ignores` asks for the same result and the same `EvalC` cost on every
argument, so the count depends on a property that is not decidable in
general; `EvalE` is a relation, not an algorithm. Not proved: an exact formula
for the essential copies of a compiled closure in terms of its source (the
counted nodes are those whose two compiled branches both depend on the
argument, which `ecopies` only over-approximates).
-/
import TreeCalculus.Usage

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Essential copies -/

/-- `t` ignores its argument: its result and cost are the same for every
argument. -/
def Ignores (t : Tree) : Prop := ∀ z z' r n, EvalC t z r n → EvalC t z' r n

/-- Evaluation with the exact count of essential copies. An S step on `z`
counts when neither branch ignores `z` (`s`); when one branch ignores it the
copy is routing and is free (`sr`). The two side conditions are
complementary, so the count is determined (`EvalE.det`). -/
inductive EvalE : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalE leaf z (stem z) 0
  | stem (u z) : EvalE (stem u) z (fork u z) 0
  | k (y z) : EvalE (fork leaf y) z y 0
  | s {x y z xz yz r n1 n2 n3} : ¬ Ignores x → ¬ Ignores y →
      EvalE x z xz n1 → EvalE y z yz n2 → EvalE xz yz r n3 →
      EvalE (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | sr {x y z xz yz r n1 n2 n3} : Ignores x ∨ Ignores y →
      EvalE x z xz n1 → EvalE y z yz n2 → EvalE xz yz r n3 →
      EvalE (fork (stem x) y) z r (n1 + n2 + n3)
  | tleaf (w x y) : EvalE (fork (fork w x) y) leaf w 0
  | tstem {w x y u r n} : EvalE x u r n → EvalE (fork (fork w x) y) (stem u) r n
  | tfork {w x y u v yu r n1 n2} :
      EvalE y u yu n1 → EvalE yu v r n2 → EvalE (fork (fork w x) y) (fork u v) r (n1 + n2)


theorem EvalE.eval {a b r : Tree} {n : Nat} (h : EvalE a b r n) : Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | sr _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **The count of essential copies is determined**: the result and the
count are functions of the two trees. -/
theorem EvalE.det {a b r r' : Tree} {n n' : Nat} (h : EvalE a b r n) (h' : EvalE a b r' n') :
    r = r' ∧ n = n' := by
  induction h generalizing r' n' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | s hx hy _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s _ _ h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
    | sr hig => exact (hig.elim hx hy).elim
  | sr hig _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s hx hy => exact (hig.elim hx hy).elim
    | sr _ h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => exact ih h1
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      subst e1 e1'
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e2 e2'
      exact ⟨rfl, rfl⟩

/-- **Every strict evaluation has a count of essential copies.** -/
theorem Eval.evalE {a b r : Tree} (h : Eval a b r) : ∃ n, EvalE a b r n := by
  induction h with
  | leaf z => exact ⟨0, .leaf z⟩
  | stem u z => exact ⟨0, .stem u z⟩
  | k y z => exact ⟨0, .k y z⟩
  | @s x y z _ _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    by_cases hig : Ignores x ∨ Ignores y
    · exact ⟨_, .sr hig h1 h2 h3⟩
    · exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) h1 h2 h3⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **Essential copies are among the copies.** -/
theorem EvalE.le_copies {a b r : Tree} {n : Nat} (h : EvalE a b r n) :
    ∃ k, EvalS a b r k ∧ n ≤ k := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨0, .k y z, Nat.le_refl _⟩
  | s _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨k1, h1, l1⟩ := ih1
    obtain ⟨k2, h2, l2⟩ := ih2
    obtain ⟨k3, h3, l3⟩ := ih3
    exact ⟨_, .s h1 h2 h3, by omega⟩
  | sr _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨k1, h1, l1⟩ := ih1
    obtain ⟨k2, h2, l2⟩ := ih2
    obtain ⟨k3, h3, l3⟩ := ih3
    exact ⟨_, .s h1 h2 h3, by omega⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨k, h, l⟩ := ih
    exact ⟨k, .tstem h, l⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨k1, h1, l1⟩ := ih1
    obtain ⟨k2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

/-- **The essential copies of an evaluation are at most its copies.** -/
theorem EvalE.le_evalS {a b r r' : Tree} {n k : Nat} (h : EvalE a b r n)
    (h' : EvalS a b r' k) : n ≤ k := by
  obtain ⟨k', hk', l⟩ := h.le_copies
  rw [(hk'.count_det h').2] at l
  exact l

/-- Wherever copies are counted, essential copies are, and there are at most
as many. -/
theorem EvalS.evalE {a b r : Tree} {k : Nat} (h : EvalS a b r k) :
    ∃ n, EvalE a b r n ∧ n ≤ k := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨0, .k y z, Nat.le_refl _⟩
  | @s x y z _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1, l1⟩ := ih1
    obtain ⟨n2, h2, l2⟩ := ih2
    obtain ⟨n3, h3, l3⟩ := ih3
    by_cases hig : Ignores x ∨ Ignores y
    · exact ⟨_, .sr hig h1 h2 h3, by omega⟩
    · exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) h1 h2 h3, by omega⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨n, h, l⟩ := ih
    exact ⟨n, .tstem h, l⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1, l1⟩ := ih1
    obtain ⟨n2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

theorem EvalC.evalE {a b r : Tree} {n : Nat} (h : EvalC a b r n) : ∃ k, EvalE a b r k :=
  h.eval.evalE

/-- `△` does not ignore its argument: `△ z` is `△ z`. -/
theorem not_ignores_leaf : ¬ Ignores leaf := by
  intro h
  have := (h leaf (stem leaf) _ _ (.leaf leaf)).det (.leaf (stem leaf))
  cases this.1

/-- `K △` ignores its argument. -/
theorem ignores_kleaf : Ignores (fork leaf leaf) := by
  intro z z' r n h
  cases h
  exact .k _ _

/-- **The count is exact on both sides.** `S △ △`, both of whose branches use
the argument, makes one essential copy and not zero; `S (K △) (K △)`, whose
copy is routing, makes none and not one. -/
theorem evalE_exact_examples :
    EvalE (fork (stem leaf) leaf) leaf (fork leaf (stem leaf)) 1 ∧
    ¬ EvalE (fork (stem leaf) leaf) leaf (fork leaf (stem leaf)) 0 ∧
    EvalE (fork (stem (fork leaf leaf)) (fork leaf leaf)) leaf (stem leaf) 0 ∧
    ¬ EvalE (fork (stem (fork leaf leaf)) (fork leaf leaf)) leaf (stem leaf) 1 := by
  have h1 : EvalE (fork (stem leaf) leaf) leaf (fork leaf (stem leaf)) 1 :=
    .s not_ignores_leaf not_ignores_leaf (.leaf _) (.leaf _) (.stem _ _)
  have h0 : EvalE (fork (stem (fork leaf leaf)) (fork leaf leaf)) leaf (stem leaf) 0 :=
    .sr (.inl ignores_kleaf) (.k _ _) (.k _ _) (.leaf _)
  refine ⟨h1, fun h => ?_, h0, fun h => ?_⟩
  · cases (EvalE.det h h1).2
  · cases (EvalE.det h h0).2


/-! ## Bracket abstraction that copies only where the source shares -/

namespace Expr
variable {V : Type}

/-- Bracket abstraction, with the bound variable compiled to the triage
identity `△ (△ △ △) △` of `Tree.id_affine`, which uses no S step. -/
def lamA (ρ : V → Tree) : Expr (Option V) → Tree
  | var none => fork (fork leaf leaf) leaf
  | var (some x) => fork leaf (ρ x)
  | const a => fork leaf a
  | app p q => fork (stem (lamA ρ p)) (lamA ρ q)

/-- Uses of the bound variable. -/
def occ : Expr (Option V) → Nat
  | var none => 1
  | var (some _) => 0
  | const _ => 0
  | app p q => occ p + occ q

/-- Application nodes that use the bound variable on both sides. -/
def ecopies : Expr (Option V) → Nat
  | var _ => 0
  | const _ => 0
  | app p q => ecopies p + ecopies q + (if 0 < occ p ∧ 0 < occ q then 1 else 0)

theorem lamA_eq_lam {ρ : V → Tree} : ∀ {e : Expr (Option V)}, occ e = 0 → lamA ρ e = lam ρ e
  | var none, h => by simp [occ] at h
  | var (some _), _ => rfl
  | const _, _ => rfl
  | app p q, h => by
    simp only [occ] at h
    simp only [lamA, lam, lamA_eq_lam (e := p) (by omega), lamA_eq_lam (e := q) (by omega)]

/-- A body that does not use the variable evaluates the same way whatever
the variable holds. -/
theorem EvC.indep {ρ : V → Tree} {z z' : Tree} : ∀ {e : Expr (Option V)} {r : Tree} {m : Nat},
    occ e = 0 → EvC (ext ρ z) e r m → EvC (ext ρ z') e r m
  | Expr.var none, _, _, h, _ => by simp [occ] at h
  | Expr.var (some x), _, _, _, hev => by cases hev; exact .var (some x)
  | Expr.const _, _, _, _, hev => by cases hev; exact .const _
  | Expr.app p q, _, _, h, hev => by
    simp only [occ] at h
    cases hev with
    | app h1 h2 h3 => exact .app (EvC.indep (by omega) h1) (EvC.indep (by omega) h2) h3

/-- **A closure whose body does not use the variable ignores its argument.** -/
theorem ignores_of_occ {ρ : V → Tree} {e : Expr (Option V)} (h : occ e = 0) :
    Ignores (lamA ρ e) := by
  rw [lamA_eq_lam h]
  intro z z' r n hev
  obtain ⟨m, hm, _⟩ := lam_cost_conv hev
  have e := (lam_cost hm).det hev
  rw [← e.2]
  exact lam_cost (EvC.indep h hm)

/-- Evaluation of an expression with the count of essential copies. -/
inductive EvE (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvE ρ (var x) (ρ x) 0
  | const (t) : EvE ρ (const t) t 0
  | app {e1 e2 a b r n1 n2 n3} : EvE ρ e1 a n1 → EvE ρ e2 b n2 → EvalE a b r n3 →
      EvE ρ (app e1 e2) r (n1 + n2 + n3)

/-- The value and the count of essential copies of an expression are
determined. -/
theorem EvE.det {ρ : V → Tree} {e : Expr V} {r r' : Tree} {n n' : Nat} (h : EvE ρ e r n)
    (h' : EvE ρ e r' n') : r = r' ∧ n = n' := by
  induction h generalizing r' n' with
  | var x => cases h'; exact ⟨rfl, rfl⟩
  | const t => cases h'; exact ⟨rfl, rfl⟩
  | app _ _ h3 ih1 ih2 =>
    cases h' with
    | app h1 h2 h3' =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
      obtain ⟨e3, e3'⟩ := h3.det h3'
      exact ⟨e3, by omega⟩

theorem EvC.evE {ρ : V → Tree} {e : Expr V} {r : Tree} {m : Nat} (h : EvC ρ e r m) :
    ∃ n, EvE ρ e r n := by
  induction h with
  | var x => exact ⟨0, .var x⟩
  | const t => exact ⟨0, .const t⟩
  | app _ _ h3 ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := h3.evalE
    exact ⟨_, .app h1 h2 h3⟩

theorem id_evalE (v : Tree) : EvalE (fork (fork leaf leaf) leaf) v v 0 := by
  cases v with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u w => exact .tfork (.leaf u) (.stem u w)

/-- A compiled closure whose two branches both depend on the argument comes
from an application node that uses the variable on both sides. -/
theorem occ_pos_of_not_ignores {ρ : V → Tree} {p q : Expr (Option V)}
    (hig : ¬ (Ignores (lamA ρ p) ∨ Ignores (lamA ρ q))) : 0 < occ p ∧ 0 < occ q := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => hig (.inl (ignores_of_occ h0)),
    Nat.pos_of_ne_zero fun h0 => hig (.inr (ignores_of_occ h0))⟩

/-- **A closure adds at most one essential copy per application node that
uses the variable on both sides, and never removes one.** If the body makes
`n` essential copies, the compiled closure, run on the same argument, makes
`m` of them with `n ≤ m ≤ n + ecopies e`. By `EvalE.det` that `m` is the
closure's exact count. The upper bound can be strict (`lamA_ecopies_strict`):
an application node can use the variable on both sides syntactically while
the compiled branch on one side ignores its argument. -/
theorem lamA_ecopies {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvE (ext ρ v) e r n → ∃ m, EvalE (lamA ρ e) v r m ∧ n ≤ m ∧ m ≤ n + ecopies e := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none => cases h; exact ⟨0, id_evalE v, Nat.le_refl _, Nat.zero_le _⟩
    | some x => cases h; exact ⟨0, .k _ _, Nat.le_refl _, Nat.zero_le _⟩
  | const a =>
    intro v r n h
    cases h
    exact ⟨0, .k _ _, Nat.le_refl _, Nat.zero_le _⟩
  | app p q ihp ihq =>
    intro v r n h
    cases h with
    | @app _ _ a b _ n1 n2 n3 h1 h2 h3 =>
      obtain ⟨m1, hp, l1, u1⟩ := ihp h1
      obtain ⟨m2, hq, l2, u2⟩ := ihq h2
      have hge : ecopies p + ecopies q ≤ ecopies (app p q) := by
        simp only [ecopies]; split <;> omega
      by_cases hig : Ignores (lamA ρ p) ∨ Ignores (lamA ρ q)
      · exact ⟨_, .sr hig hp hq h3, by omega, by omega⟩
      · have he : ecopies (app p q) = ecopies p + ecopies q + 1 := by
          simp only [ecopies, ite_eq_left (occ_pos_of_not_ignores hig)]
        exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) hp hq h3,
          by omega, by omega⟩

theorem ecopies_le : ∀ e : Expr (Option V), ecopies e + 1 ≤ occ e ∨ (occ e = 0 ∧ ecopies e = 0)
  | var none => .inl (by simp [ecopies, occ])
  | var (some _) => .inr (by simp [ecopies, occ])
  | const _ => .inr (by simp [ecopies, occ])
  | app p q => by
    have ihp := ecopies_le p
    have ihq := ecopies_le q
    simp only [ecopies, occ]
    by_cases hb : 0 < occ p ∧ 0 < occ q
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_right hb]; omega

/-- **A body that uses its variable at most once has no application node that
uses it on both sides.** -/
theorem ecopies_affine {e : Expr (Option V)} (h : occ e ≤ 1) : ecopies e = 0 := by
  rcases ecopies_le e with h' | h' <;> omega

/-- **A closure with no application node that uses the variable on both
sides makes exactly the essential copies of its body**, on every argument. -/
theorem lamA_ecopies_zero {ρ : V → Tree} {e : Expr (Option V)} (h0 : ecopies e = 0)
    {v r : Tree} {n : Nat} (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r n := by
  obtain ⟨m, hm, l, u⟩ := lamA_ecopies hb
  rw [h0, Nat.add_zero] at u
  exact (Nat.le_antisymm u l) ▸ hm

/-- **A closure that uses its variable at most once adds no essential copy**:
it makes exactly the essential copies of its body. -/
theorem lamA_ecopies_affine {ρ : V → Tree} {e : Expr (Option V)} (h : occ e ≤ 1)
    {v r : Tree} {n : Nat} (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r n :=
  lamA_ecopies_zero (ecopies_affine h) hb

/-- The compiled closure computes its body. -/
theorem lamA_spec {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree} (h : Ev (ext ρ v) e r) :
    Eval (lamA ρ e) v r := by
  obtain ⟨m, hm⟩ := h.cost
  obtain ⟨n, hn⟩ := hm.evE
  obtain ⟨_, hk, _⟩ := lamA_ecopies hn
  exact hk.eval

end Expr

/-! ## The bound of `lamA_ecopies` can be strict

The body `p p` below uses the variable on both sides of its top application
node, so `ecopies (p p) = 1`, but the compiled closure of `p` returns `△` in
twelve steps on every argument: it ignores its argument, the copy is routing,
and the closure of `p p` makes no essential copy. (The example is due to the
audit of this module.) -/

namespace RoutingShare
open Expr

/-- `△ (△ △ (△ △)) △`: `△ ↦ △` in one step, `△ a ↦ △` in two. -/
def c : Tree := fork (fork leaf (fork leaf leaf)) leaf
def a : Tree := fork (stem (fork leaf c)) (fork leaf leaf)
def d : Tree := fork (stem (fork leaf c)) (fork leaf (stem leaf))
def w : Tree := fork (fork leaf d) leaf
/-- The function in the body: costs are padded so that `lamA ρ0 p` takes
twelve steps on every argument. -/
def f : Tree := fork (fork w (fork leaf a)) (fork leaf (fork leaf c))
/-- `f x (△ △)`, one use of the variable. -/
def p : Expr (Option Empty) := .app (.app (.const f) (.var none)) (.const (stem leaf))
/-- `p p`: the variable on both sides. -/
def e : Expr (Option Empty) := .app p p

theorem c_leaf : EvalC c leaf leaf 1 := .tleaf _ _ _
theorem c_stem : EvalC c (stem leaf) leaf 2 := .tstem (.k _ _)
theorem a_stem : EvalC a (stem leaf) leaf 4 := .s (.k _ _) (.k _ _) c_leaf
theorem d_leaf : EvalC d leaf leaf 5 := .s (.k _ _) (.k _ _) c_stem
theorem w_stem : EvalC w (stem leaf) leaf 6 := .tstem d_leaf

theorem p_cost (z : Tree) : EvalC (lamA ρ0 p) z leaf 12 := by
  cases z with
  | leaf =>
    exact .s (.s (.k _ _) (.tleaf _ _ _) (.tleaf _ _ _)) (.k _ _) w_stem
  | stem u =>
    exact .s (.s (.k _ _) (.tstem (.leaf _)) (.tstem (.k _ _))) (.k _ _) a_stem
  | fork u v =>
    exact .s (.s (.k _ _) (.tfork (.leaf _) (.stem _ _)) (.tfork (.k _ _) (.k _ _)))
      (.k _ _) c_stem

/-- The compiled closure of `p` ignores its argument, although `p` uses it. -/
theorem p_ignores : Ignores (lamA ρ0 p) := by
  intro z z' r n h
  obtain ⟨rfl, rfl⟩ := h.det (p_cost z)
  exact p_cost z'

theorem k_ignores (t : Tree) : Ignores (fork leaf t) := by
  intro z z' r n h
  cases h
  exact .k _ _

theorem c_stemE : EvalE c (stem leaf) leaf 0 := .tstem (.k _ _)
theorem d_leafE : EvalE d leaf leaf 0 := .sr (.inl (k_ignores _)) (.k _ _) (.k _ _) c_stemE
theorem w_stemE : EvalE w (stem leaf) leaf 0 := .tstem d_leafE

theorem p_body : EvE (ext ρ0 leaf) p leaf 0 :=
  .app (.app (.const (ρ := ext ρ0 leaf) f) (.var none) (EvalE.tleaf w (fork leaf a) _))
    (.const (stem leaf)) w_stemE

theorem e_body : EvE (ext ρ0 leaf) e (stem leaf) 0 := .app p_body p_body (.leaf _)

theorem p_closure : EvalE (lamA ρ0 p) leaf leaf 0 :=
  .sr (.inr (k_ignores _)) (.sr (.inl (k_ignores _)) (.k _ _) (.tleaf _ _ _) (.tleaf _ _ _))
    (.k _ _) w_stemE

theorem e_ecopies : ecopies e = 1 := by decide

theorem e_closure : EvalE (lamA ρ0 e) leaf (stem leaf) 0 :=
  .sr (.inl p_ignores) p_closure p_closure (.leaf _)

end RoutingShare

/-- **The bound of `lamA_ecopies` can be strict.** The body `p p` makes no
essential copy and has one application node that uses the variable on both
sides, yet its compiled closure makes no essential copy, and no other count
is possible. -/
theorem Expr.lamA_ecopies_strict :
    EvE (ext ρ0 leaf) RoutingShare.e (stem leaf) 0 ∧ ecopies RoutingShare.e = 1 ∧
      EvalE (lamA ρ0 RoutingShare.e) leaf (stem leaf) 0 ∧
      ∀ m, EvalE (lamA ρ0 RoutingShare.e) leaf (stem leaf) m → m = 0 :=
  ⟨RoutingShare.e_body, RoutingShare.e_ecopies, RoutingShare.e_closure,
    fun _ h => (h.det RoutingShare.e_closure).2⟩

end Tree
end TreeCalculus
