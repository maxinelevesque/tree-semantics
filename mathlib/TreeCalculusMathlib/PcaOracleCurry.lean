/-
# Exact and effective specialization of oracle programs

**`pco14Eval_curry`** identifies specialization with literal pairing of its
fixed and variable arguments, as equality of partial values, not only a
definedness-preservation implication. **`pco14Smn`** combines that equation
with the ordinary primitive recursiveness of the index transformation.

Not proved here. Specialization alone is not oracle universality or a PCA;
the universal evaluator must still be proved recursive relative to the
actual total Boolean oracle, and K/S indices must then be constructed.
-/
import TreeCalculusMathlib.PcaOracleSemantics

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- An explicit eta-expanded Part bind avoids hiding its function behind PFun. -/
theorem pco14Eval_comp_some (O : Nat → Bool) (f g n x : Nat)
    (hg : pco14Eval O g n = Part.some x) :
    pco14Eval O (pco14Comp f g) n = pco14Eval O f x := by
  rw [pco14Eval_comp, hg]
  change Part.bind (Part.some x) (fun y : Nat => pco14Eval O f y) = pco14Eval O f x
  exact Part.bind_some x (fun y : Nat => pco14Eval O f y)

theorem pco14Eval_comp_mem (O : Nat → Bool) (f g n r : Nat) :
    r ∈ pco14Eval O (pco14Comp f g) n ↔
      ∃ x, x ∈ pco14Eval O g n ∧ r ∈ pco14Eval O f x := by
  rw [pco14Eval_comp]
  change r ∈ Part.bind (pco14Eval O g n) (fun y : Nat => pco14Eval O f y) ↔ _
  exact Part.mem_bind_iff

@[simp] theorem pco14Eval_const (O : Nat → Bool) (a n : Nat) :
    pco14Eval O (pco14Const a) n = Part.some a := by
  induction a with
  | zero => simp [pco14Const]
  | succ a ha =>
    rw [pco14Const]
    exact (pco14Eval_comp_some O pco14Succ (pco14Const a) n a ha).trans
      (pco14Eval_succ O a)

@[simp] theorem pco14Eval_id (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Id n = Part.some n := by
  rw [pco14Id, pco14Eval_pair, pco14Eval_left, pco14Eval_right]
  simp [Seq.seq, Nat.pair_unpair]

/-- **Exact specialization, preserving the whole partial result.** -/
theorem pco14Eval_curry (O : Nat → Bool) (e a n : Nat) :
    pco14Eval O (pco14Curry e a) n = pco14Eval O e (Nat.pair a n) := by
  rw [pco14Curry]
  apply pco14Eval_comp_some
  rw [pco14Eval_pair, pco14Eval_const, pco14Eval_id]
  simp [Seq.seq]

/-- The actual ordinary-computable s-m-n transformation for this oracle semantics. -/
theorem pco14Smn (O : Nat → Bool) :
    ∃ f : Nat → Nat → Nat, Computable₂ f ∧
      ∀ e a n, pco14Eval O (f e a) n = pco14Eval O e (Nat.pair a n) :=
  ⟨pco14Curry, pco14Curry_primrec.to_comp, pco14Eval_curry O⟩

/-- A concrete inhabited query: the even oracle answers differently at zero and one. -/
theorem pco14Oracle_example :
    pco14App (fun n => n % 2 == 0) pco14Oracle 0 1 ∧
      pco14App (fun n => n % 2 == 0) pco14Oracle 1 0 := by
  simp [pco14App]

end Bridge
end TreeCalculus
