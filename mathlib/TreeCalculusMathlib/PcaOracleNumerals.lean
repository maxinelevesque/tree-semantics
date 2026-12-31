/-
# Raw-index decoding of canonical oracle PCA numerals

**`pco14DecodeNum_spec`** decodes each canonical Curry numeral to the
corresponding raw natural by the delayed canonical iterator and the actual
raw successor instruction. **`pco14Oracle_characteristic`** combines this
decoder with the oracle instruction and an ordinary Boolean selector,
returning the actual chosen PCA Booleans.

Not proved here. Raw indices are not identified with canonical numerals.
The separation argument still requires transporting and decoding all
representatives through a hypothetical applicative equivalence.
-/
import TreeCalculusMathlib.PcaOraclePca
import TreeCalculus.PcaCanonicalForward

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

noncomputable def pco14DecodeNum (O : Nat → Bool) : Nat :=
  pcn14Iter (pco14Pca O) 0 pco14Succ

theorem pco14DecodeNum_spec (O : Nat → Bool) (n : Nat) :
    (pco14Pca O).app (pco14DecodeNum O) (pcn14Num (pco14Pca O) n) n := by
  induction n with
  | zero => exact pcn14Iter_zero (pco14Pca O) 0 pco14Succ
  | succ n ih =>
    apply pcn14Iter_succ (pco14Pca O) 0 pco14Succ ih
    simp [pco14App]

def pco14Characteristic (P : Pk1Pca) (O : Nat → Bool) : Prop :=
  ∃ q : P.A, ∀ n, P.app q (pcn14Num P n) (pcn14Bool P (O n))

/-- The specified oracle is represented on canonical numerals by actual PCA Booleans. -/
theorem pco14Oracle_characteristic (O : Nat → Bool) :
    pco14Characteristic (pco14Pca O) O := by
  have hselect : Primrec (fun n : Nat =>
      if n = 1 then (pco14Pca O).k else (pco14Pca O).ffE) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const _) (Primrec.const _)
  obtain ⟨b, hb⟩ := pco14Computable_representable O hselect.to_comp
  refine ⟨pco14Comp b (pco14Comp pco14Oracle (pco14DecodeNum O)), fun n => ?_⟩
  change pcn14Bool (pco14Pca O) (O n) ∈ pco14Eval O _ _
  apply (pco14Eval_comp_mem O b (pco14Comp pco14Oracle (pco14DecodeNum O))
    (pcn14Num (pco14Pca O) n) _).mpr
  refine ⟨if O n then 1 else 0, ?_, ?_⟩
  · apply (pco14Eval_comp_mem O pco14Oracle (pco14DecodeNum O)
      (pcn14Num (pco14Pca O) n) _).mpr
    exact ⟨n, pco14DecodeNum_spec O n, by simp⟩
  · rw [hb]
    cases ho : O n <;> simp [pcn14Bool]

end Bridge
end TreeCalculus
