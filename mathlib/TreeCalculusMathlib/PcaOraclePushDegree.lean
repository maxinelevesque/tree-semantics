/-
# Tagged joins with actual reduction programs

The tag zero selects A and any other tag selects B. `popJoinProgram` uses
actual primitive recursion, retaining the defined prefix, to combine supplied
A-to-C and B-to-C implementations. `popJoin_lub` is an order-theoretic least
upper bound for the accepted relative-recursion convention. The accepted
decidable-morphism theorem connects the same construction to PCA arrows.

Not proved here. This is neither a categorical coproduct nor uniqueness of
individual morphisms. It is standard degree theory, not a new classification
or a bridge to an independently defined oracle Turing machine model.
-/
import TreeCalculusMathlib.PcaOraclePushNat

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popJoin (A B : Nat → Bool) (n : Nat) : Bool :=
  if n.unpair.1 = 0 then A n.unpair.2 else B n.unpair.2

def popJoinLeft : Nat := pco14Comp pco14Oracle (pco14Pair pco14Zero pco14Id)

def popJoinRight : Nat := pco14Comp pco14Oracle (pco14Pair (pco14Const 1) pco14Id)

theorem popJoinLeft_correct (A B : Nat → Bool) : popRealizes A (popJoin A B) popJoinLeft := by
  intro n
  have hp : pco14Eval (popJoin A B) (pco14Pair pco14Zero pco14Id) n =
      Part.some (Nat.pair 0 n) := by simp [pco14Eval_pair, Seq.seq]
  rw [popJoinLeft, pco14Eval_comp_some _ _ _ n _ hp, pco14Eval_oracle]
  simp [popJoin, pco14OracleFn, Nat.unpair_pair]

theorem popJoinRight_correct (A B : Nat → Bool) : popRealizes B (popJoin A B) popJoinRight := by
  intro n
  have hp : pco14Eval (popJoin A B) (pco14Pair (pco14Const 1) pco14Id) n =
      Part.some (Nat.pair 1 n) := by simp [pco14Eval_pair, Seq.seq]
  rw [popJoinRight, pco14Eval_comp_some _ _ _ n _ hp, pco14Eval_oracle]
  simp [popJoin, pco14OracleFn, Nat.unpair_pair]

def popJoinProgram (q r : Nat) : Nat :=
  pco14Comp (pco14Prec q (pco14Comp r pco14Left)) (pco14Pair pco14Right pco14Left)

theorem popJoinRec_correct {A B C : Nat → Bool} (q r : Nat)
    (hq : popRealizes A C q) (hr : popRealizes B C r) (a k : Nat) :
    pco14Eval C (pco14Prec q (pco14Comp r pco14Left)) (Nat.pair a k) =
      Part.some (if k = 0 then popBit A a else popBit B a) := by
  induction k with
  | zero => simpa [pco14Eval_prec_zero, popBit, pco14OracleFn] using hq a
  | succ k ih =>
    rw [pco14Eval_prec_succ, ih]
    change Part.bind (Part.some (if k = 0 then popBit A a else popBit B a))
      (fun i => pco14Eval C (pco14Comp r pco14Left) (Nat.pair a (Nat.pair k i))) = _
    rw [Part.bind_some]
    rw [pco14Eval_comp_some C r pco14Left _ a (by simp [Nat.unpair_pair]), hr]
    simp [popBit, pco14OracleFn]

/-- Supplied witness programs are returned compositionally, without Prop selection. -/
theorem popJoinProgram_correct {A B C : Nat → Bool} (q r : Nat)
    (hq : popRealizes A C q) (hr : popRealizes B C r) :
    popRealizes (popJoin A B) C (popJoinProgram q r) := by
  intro n
  have hp : pco14Eval C (pco14Pair pco14Right pco14Left) n =
      Part.some (Nat.pair n.unpair.2 n.unpair.1) := by simp [pco14Eval_pair, Seq.seq]
  rw [popJoinProgram, pco14Eval_comp_some C _ _ n _ hp, popJoinRec_correct q r hq hr]
  by_cases hh : n.unpair.1 = 0 <;> simp [popJoin, popBit, pco14OracleFn, hh]

theorem popJoin_left (A B : Nat → Bool) : pco15Reducible A (popJoin A B) :=
  (pco15Reducible_iff_index _ _).mpr ⟨popJoinLeft, popJoinLeft_correct A B⟩

theorem popJoin_right (A B : Nat → Bool) : pco15Reducible B (popJoin A B) :=
  (pco15Reducible_iff_index _ _).mpr ⟨popJoinRight, popJoinRight_correct A B⟩

theorem popJoin_lub (A B C : Nat → Bool) :
    pco15Reducible (popJoin A B) C ↔ pco15Reducible A C ∧ pco15Reducible B C := by
  constructor
  · intro h
    exact ⟨pco15Reducible_trans (popJoin_left A B) h,
      pco15Reducible_trans (popJoin_right A B) h⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨q, hq⟩ := (pco15Reducible_iff_index _ _).mp hA
    obtain ⟨r, hr⟩ := (pco15Reducible_iff_index _ _).mp hB
    exact (pco15Reducible_iff_index _ _).mpr
      ⟨popJoinProgram q r, popJoinProgram_correct q r hq hr⟩

theorem popJoin_decidable_mor_iff (A B C : Nat → Bool) :
    (∃ γ : Pk1Mor (pco14Pca (popJoin A B)) (pco14Pca C), pcn14Decidable γ) ↔
      pco15Reducible A C ∧ pco15Reducible B C := by
  rw [← pco15Reducible_iff_decidable_mor, popJoin_lub]

/-- The accepted construction supplies all FOUR composite/identity comparisons. -/
theorem popJoin_comm_equiv (A B : Nat → Bool) :
    Pk1Equiv (pco14Pca (popJoin A B)) (pco14Pca (popJoin B A)) := by
  apply pco15Mutual_equiv
  · exact (popJoin_lub A B _).mpr ⟨popJoin_right B A, popJoin_left B A⟩
  · exact (popJoin_lub B A _).mpr ⟨popJoin_right A B, popJoin_left A B⟩

/-- The least-upper-bound construction retains a genuine strict halting control. -/
theorem popJoin_halting_strict :
    pco15Reducible (popJoin (fun _ => false) pco14HaltingOracle) pco14HaltingOracle ∧
      ¬ pco15Reducible (popJoin (fun _ => false) pco14HaltingOracle) (fun _ => false) := by
  constructor
  · exact (popJoin_lub _ _ _).mpr
      ⟨pco15Computable_reducible _ _ (Computable.const false), pco15Reducible_refl _⟩
  · intro h
    exact pco15Halting_not_reducible _ (Computable.const false)
      (pco15Reducible_trans (popJoin_right _ _) h)

end TreeCalculus.Bridge
