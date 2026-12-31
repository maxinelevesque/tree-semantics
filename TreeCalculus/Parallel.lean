/-
# Work and span: copying is the only source of parallelism

The S rule `△ (△ x) y z = x z (y z)` is the one rule with two premises that
do not depend on each other: `x z` and `y z` can run side by side. It is also
the one rule that copies (`Tree.EvalS`, `Tree.EvalS.size_le`). This module
gives eager evaluation a work-span cost: work counts every step, as
`Tree.EvalC` does; span counts the longest chain of steps that must run one
after another, with the two premises of S in parallel. Then:

* `EvalP`                         evaluation with work, span and copies
* `EvalP.evalC`, `EvalC.evalP`    work is exactly the cost of `EvalC`
* `EvalP.evalS`, `EvalP.det`      copies are exactly those of `EvalS`; all three are determined
* `EvalP.span_le_work`            span never exceeds work
* `EvalP.work_le`                 **work ≤ (copies + 1) × span**: the parallelism an
                                  evaluation offers is at most one more than its copies
* `EvalP.span_eq_work`            without copies there is no parallelism at all
* `parallelism_bound`             the same, stated for any evaluation
* `Expr.EvP`, `Expr.lam_span`     at the source, the two sides of an application run in
                                  parallel; a compiled closure keeps the span of its body
                                  up to the height of the body

The model is strict: both premises of S are always evaluated. disp's
evaluators discard `y z` when `x z` is a K-closure (`Tree.EvalD`), so running
`y z` early is speculation; when that is safe is a question about
strictness, not settled here.
-/
import TreeCalculus.Guarded

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Work, span and copies -/

/-- Eager evaluation with its work `w`, span `s` and copies `k`. The premises
`x z` and `y z` of the S rule run in parallel; the premises of the fork rule
run one after the other, since the second applies the result of the first. -/
inductive EvalP : Tree → Tree → Tree → Nat → Nat → Nat → Prop where
  | leaf (z) : EvalP leaf z (stem z) 1 1 0
  | stem (u z) : EvalP (stem u) z (fork u z) 1 1 0
  | k (y z) : EvalP (fork leaf y) z y 1 1 0
  | s {x y z xz yz r w1 w2 w3 s1 s2 s3 k1 k2 k3} :
      EvalP x z xz w1 s1 k1 → EvalP y z yz w2 s2 k2 → EvalP xz yz r w3 s3 k3 →
      EvalP (fork (stem x) y) z r (w1 + w2 + w3 + 1) (max s1 s2 + s3 + 1) (k1 + k2 + k3 + 1)
  | tleaf (w x y) : EvalP (fork (fork w x) y) leaf w 1 1 0
  | tstem {w x y u r n s k} :
      EvalP x u r n s k → EvalP (fork (fork w x) y) (stem u) r (n + 1) (s + 1) k
  | tfork {w x y u v yu r n1 n2 s1 s2 k1 k2} :
      EvalP y u yu n1 s1 k1 → EvalP yu v r n2 s2 k2 →
      EvalP (fork (fork w x) y) (fork u v) r (n1 + n2 + 1) (s1 + s2 + 1) (k1 + k2)

theorem EvalP.evalC {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) : EvalC a b r w := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalP.evalS {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) : EvalS a b r k := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalC.evalP {a b r : Tree} {w : Nat} (h : EvalC a b r w) : ∃ s k, EvalP a b r w s k := by
  induction h with
  | leaf z => exact ⟨_, _, .leaf z⟩
  | stem u z => exact ⟨_, _, .stem u z⟩
  | k y z => exact ⟨_, _, .k y z⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    obtain ⟨_, _, h3⟩ := ih3
    exact ⟨_, _, .s h1 h2 h3⟩
  | tleaf w x y => exact ⟨_, _, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨_, _, h1⟩ := ih
    exact ⟨_, _, .tstem h1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    exact ⟨_, _, .tfork h1 h2⟩

/-- **Work, span and copies are determined** by the two trees. -/
theorem EvalP.det {a b r r' : Tree} {w s k w' s' k' : Nat} (h : EvalP a b r w s k)
    (h' : EvalP a b r' w' s' k') : r = r' ∧ w = w' ∧ s = s' ∧ k = k' := by
  induction h generalizing r' w' s' k' with
  | leaf z => cases h'; exact ⟨rfl, rfl, rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl, rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl, rfl, rfl⟩
  | s _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨e1, e1', e1'', e1'''⟩ := ih1 h1
      obtain ⟨e2, e2', e2'', e2'''⟩ := ih2 h2
      subst e1 e1' e1'' e1''' e2 e2' e2'' e2'''
      obtain ⟨e3, e3', e3'', e3'''⟩ := ih3 h3
      subst e3 e3' e3'' e3'''
      exact ⟨rfl, rfl, rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl, rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, e', e'', e'''⟩ := ih h1
      subst e e' e'' e'''
      exact ⟨rfl, rfl, rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, e1', e1'', e1'''⟩ := ih1 h1
      subst e1 e1' e1'' e1'''
      obtain ⟨e2, e2', e2'', e2'''⟩ := ih2 h2
      subst e2 e2' e2'' e2'''
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Copies are determined: two counts of the same evaluation agree. -/
theorem EvalS.count_det {a b r r' : Tree} {k k' : Nat} (h : EvalS a b r k)
    (h' : EvalS a b r' k') : r = r' ∧ k = k' := by
  induction h generalizing r' k' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | s _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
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

/-! ## Span against work -/

theorem EvalP.span_pos {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) : 1 ≤ s := by
  cases h <;> omega

/-- Span never exceeds work. -/
theorem EvalP.span_le_work {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) : s ≤ w := by
  induction h with
  | s _ _ _ ih1 ih2 ih3 => omega
  | tstem _ ih => omega
  | tfork _ _ ih1 ih2 => omega
  | _ => omega

theorem work_span_s {w1 w2 w3 s1 s2 s3 k1 k2 k3 : Nat} (h1 : w1 ≤ (k1 + 1) * s1)
    (h2 : w2 ≤ (k2 + 1) * s2) (h3 : w3 ≤ (k3 + 1) * s3) :
    w1 + w2 + w3 + 1 ≤ (k1 + k2 + k3 + 1 + 1) * (max s1 s2 + s3 + 1) := by
  have m1 : k1 * s1 ≤ k1 * max s1 s2 := Nat.mul_le_mul_left k1 (Nat.le_max_left s1 s2)
  have m2 : k2 * s2 ≤ k2 * max s1 s2 := Nat.mul_le_mul_left k2 (Nat.le_max_right s1 s2)
  have l1 : s1 ≤ max s1 s2 := Nat.le_max_left s1 s2
  have l2 : s2 ≤ max s1 s2 := Nat.le_max_right s1 s2
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h1 h2 h3 ⊢
  omega

theorem work_span_fork {n1 n2 s1 s2 k1 k2 : Nat} (h1 : n1 ≤ (k1 + 1) * s1)
    (h2 : n2 ≤ (k2 + 1) * s2) : n1 + n2 + 1 ≤ (k1 + k2 + 1) * (s1 + s2 + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h1 h2 ⊢
  omega

/-- **Work is at most copies plus one, times span.** An evaluation with `k`
uses of the S rule never has more than `k + 1` steps running at once on
average: the parallelism `w / s` it offers is bounded by its copies. -/
theorem EvalP.work_le {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) :
    w ≤ (k + 1) * s := by
  induction h with
  | leaf z => simp
  | stem u z => simp
  | k y z => simp
  | s _ _ _ ih1 ih2 ih3 => exact work_span_s ih1 ih2 ih3
  | tleaf w x y => simp
  | tstem _ ih =>
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega
  | tfork _ _ ih1 ih2 => exact work_span_fork ih1 ih2

/-- **Without copies there is no parallelism.** -/
theorem EvalP.span_eq_work {a b r : Tree} {w s : Nat} (h : EvalP a b r w s 0) : s = w := by
  have h1 := h.work_le
  have h2 := h.span_le_work
  simp only [Nat.zero_add, Nat.one_mul] at h1
  omega

/-- **The parallelism bound, for any evaluation.** If evaluation costs `w`
steps and makes `k` copies, some schedule finishes it in `s` parallel steps,
and no schedule can do better than `w / (k + 1)`. -/
theorem parallelism_bound {a b r : Tree} {w k : Nat} (hw : EvalC a b r w) (hk : EvalS a b r k) :
    ∃ s, EvalP a b r w s k ∧ s ≤ w ∧ w ≤ (k + 1) * s := by
  obtain ⟨s, k', h⟩ := hw.evalP
  obtain ⟨_, e⟩ := h.evalS.count_det hk
  subst e
  exact ⟨s, h, h.span_le_work, h.work_le⟩

/-! ## At the source: application in parallel, and the span of a closure -/

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with work, span and copies. The two sides of
an application are independent and run in parallel; the call waits for both. -/
inductive EvP (ρ : V → Tree) : Expr V → Tree → Nat → Nat → Nat → Prop where
  | var (x) : EvP ρ (var x) (ρ x) 0 0 0
  | const (t) : EvP ρ (const t) t 0 0 0
  | app {e1 e2 a b r w1 w2 w3 s1 s2 s3 k1 k2 k3} :
      EvP ρ e1 a w1 s1 k1 → EvP ρ e2 b w2 s2 k2 → EvalP a b r w3 s3 k3 →
      EvP ρ (app e1 e2) r (w1 + w2 + w3) (max s1 s2 + s3) (k1 + k2 + k3)

theorem EvP.evC {ρ : V → Tree} {e : Expr V} {r : Tree} {w s k : Nat} (h : EvP ρ e r w s k) :
    EvC ρ e r w := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 => exact .app ih1 ih2 h3.evalC

theorem EvC.evP {ρ : V → Tree} {e : Expr V} {r : Tree} {w : Nat} (h : EvC ρ e r w) :
    ∃ s k, EvP ρ e r w s k := by
  induction h with
  | var x => exact ⟨_, _, .var x⟩
  | const t => exact ⟨_, _, .const t⟩
  | app _ _ h3 ih1 ih2 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    obtain ⟨_, _, h3⟩ := h3.evalP
    exact ⟨_, _, .app h1 h2 h3⟩

/-- The static height of bracket abstraction: the longest chain of steps the
compiled closure adds to its body. -/
def height : Expr (Option V) → Nat
  | var none => 3
  | var (some _) => 1
  | const _ => 1
  | app p q => max (height p) (height q) + 1

/-- **A closure keeps the span of its body.** Running the compiled closure
costs the work of the body plus `overhead e`, copies its argument `copies e`
more times, and adds at most `height e` to the span: bracket abstraction does
not serialize the parallelism of the source. -/
theorem lam_span {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {w s k : Nat},
    EvP (ext ρ v) e r w s k →
      ∃ s', EvalP (lam ρ e) v r (w + overhead e) s' (k + copies e) ∧ s' ≤ s + height e := by
  intro e
  induction e with
  | var x =>
    intro v r w s k h
    cases x with
    | none =>
      cases h
      exact ⟨_, EvalP.s (EvalP.stem _ _) (EvalP.leaf _) (EvalP.k _ _), by simp [height]⟩
    | some x =>
      cases h
      exact ⟨_, EvalP.k _ _, by simp [height]⟩
  | const a =>
    intro v r w s k h
    cases h
    exact ⟨_, EvalP.k _ _, by simp [height]⟩
  | app p q ihp ihq =>
    intro v r w s k h
    cases h with
    | @app _ _ _ _ _ w1 w2 w3 s1 s2 s3 k1 k2 k3 h1 h2 h3 =>
      obtain ⟨sp, hp, hsp⟩ := ihp h1
      obtain ⟨sq, hq, hsq⟩ := ihq h2
      have hs := EvalP.s hp hq h3
      rw [show w1 + overhead p + (w2 + overhead q) + w3 + 1
            = w1 + w2 + w3 + overhead (app p q) by simp only [overhead]; omega,
        show k1 + copies p + (k2 + copies q) + k3 + 1
            = k1 + k2 + k3 + copies (app p q) by simp only [copies]; omega] at hs
      exact ⟨_, hs, by simp only [height]; omega⟩

end Expr

end Tree
end TreeCalculus
