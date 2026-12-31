/-
# Actual representability and a universal oracle program

**`pco14Recursive_representable`** assigns a concrete raw program index
to every derivation from Mathlib's specified relative-recursion basis.
**`pco14Universal_index`** applies this construction to the previously
proved joint relative evaluator, obtaining its actual universal index.

Not proved here. The universal index is not a field assumption. Its
construction alone does not yet prove the PCA laws or the oracle separation.
-/
import TreeCalculusMathlib.PcaOracleRelative

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

theorem pco14Recursive_representable (O : Nat → Bool) {f : Nat →. Nat}
    (hf : Nat.RecursiveIn (pco14OracleSet O) f) :
    ∃ e, ∀ n, pco14Eval O e n = f n := by
  induction hf with
  | zero => exact ⟨pco14Zero, fun n => pco14Eval_zero O n⟩
  | succ => exact ⟨pco14Succ, fun n => pco14Eval_succ O n⟩
  | left => exact ⟨pco14Left, fun n => pco14Eval_left O n⟩
  | right => exact ⟨pco14Right, fun n => pco14Eval_right O n⟩
  | oracle g hg =>
    have he : g = pco14OracleFn O := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨pco14Oracle, fun n => pco14Eval_oracle O n⟩
  | pair _ _ ihf ihg =>
    obtain ⟨e, he⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    exact ⟨pco14Pair e d, fun n => by rw [pco14Eval_pair, he, hd]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨e, he⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨pco14Comp e d, fun n => ?_⟩
    rw [pco14Eval_comp, hd, funext he]
  | prec _ _ ihf ihg =>
    obtain ⟨e, he⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨pco14Prec e d, fun n => ?_⟩
    simp only [pco14Eval_prec, Nat.unpaired, he, hd]
  | rfind _ ihf =>
    obtain ⟨e, he⟩ := ihf
    refine ⟨pco14Comp (pco14Rfind e) (pco14Pair pco14Id pco14Zero), fun n => ?_⟩
    simp [pco14Eval_comp, pco14Eval_pair, pco14Eval_id, Seq.seq,
      pco14Eval_rfind, he]
    exact Part.map_id' (fun _ => rfl) _

/-- **An actual universal raw index exists for the independently defined application.** -/
theorem pco14Universal_index (O : Nat → Bool) :
    ∃ u, ∀ e n, pco14Eval O u (Nat.pair e n) = pco14Eval O e n := by
  obtain ⟨u, hu⟩ := pco14Recursive_representable O (pco14Universal_recursiveIn O)
  exact ⟨u, fun e n => by simpa using hu (Nat.pair e n)⟩

end Bridge
end TreeCalculus
