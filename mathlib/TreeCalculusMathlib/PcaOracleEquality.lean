/-
# Decidable equality and internal enumeration in the oracle PCA

**`pco14Pca_decidable`** constructs a genuine equality decider returning
the oracle PCA's actual chosen Booleans. **`pco14Pca_enumerates`** gives
one internal operation mapping canonical numeral n to the raw element n,
and hence an actual surjective internal enumeration of the carrier.

Not proved here. These properties do not imply ordinary effectivity of
application or equivalence with K1. The nonrecursive oracle example retains
both properties while failing that equivalence.
-/
import TreeCalculusMathlib.PcaOracleNumerals

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

theorem pco14Pca_decidable (O : Nat → Bool) : Pk1Decidable (pco14Pca O) := by
  have heq : Primrec (fun p : Nat => if p.unpair.1 = p.unpair.2 then
      (pco14Pca O).k else (pco14Pca O).ffE) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const _) (Primrec.const _)
  obtain ⟨c, hc⟩ := pco14Computable_representable O heq.to_comp
  have hcur : Primrec (pco14Curry c) :=
    pco14Curry_primrec.comp (Primrec.const c) Primrec.id
  obtain ⟨E, hE⟩ := pco14Computable_representable O hcur.to_comp
  refine ⟨E, fun a b => ⟨pco14Curry c a, ?_, ?_, ?_⟩⟩
  · change pco14Curry c a ∈ pco14Eval O E a
    simp [hE]
  · intro hab
    change (pco14Pca O).k ∈ pco14Eval O (pco14Curry c a) b
    simp [pco14Eval_curry, hc, hab]
  · intro hab
    change (pco14Pca O).ffE ∈ pco14Eval O (pco14Curry c a) b
    simp [pco14Eval_curry, hc, hab]

theorem pco14Pca_enumerates (O : Nat → Bool) :
    ∃ E : (pco14Pca O).A, ∀ a : (pco14Pca O).A,
      ∃ n, (pco14Pca O).app E (pcn14Num (pco14Pca O) n) a :=
  ⟨pco14DecodeNum O, fun a => ⟨a, pco14DecodeNum_spec O a⟩⟩

end Bridge
end TreeCalculus
