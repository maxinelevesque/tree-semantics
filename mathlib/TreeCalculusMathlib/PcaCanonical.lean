/-
# Canonical Curry numeral initiality for the Kleene-algebra bridge

**pcn14Kleene_canonical** supplies a canonical-numeral Gödel package for
every existing Kleene algebra. **pcn14Kleene_initiality** instantiates both
uniform comparisons with every decidable K1-to-Kleene-algebra morphism.

Not proved here. Oracle-relative universality and nonrecursive-oracle
separation are separate components. The weak PCA's application remains
exactly the existing Kleene algebra application.
-/
import TreeCalculus.PcaCanonicalExamples
import TreeCalculusMathlib.PcaK1More

namespace TreeCalculus.Bridge

theorem pcn14Kleene_canonical (K : Tree.KleeneAlg) :
    Nonempty (pcn14CanonicalGodel (pk2KleenePca K)) :=
  (pcn14_equiv_iff (pk2KleenePca K)
    (pk1_nontrivial_of_equiv (pk2Kleene_equiv_K1 K))).mp (pk2Kleene_equiv_K1 K)

theorem pcn14Kleene_initiality (K : Tree.KleeneAlg)
    (γ : Pk1Mor pk1K1 (pk2KleenePca K)) (hγ : pcn14Decidable γ) :
    Pk1Le (pk2KleenePca K) (pcn14Nu (pk2KleenePca K)).rel γ.rel ∧
      Pk1Le (pk2KleenePca K) γ.rel (pcn14Nu (pk2KleenePca K)).rel :=
  pcn14Initiality (pk2KleenePca K) γ hγ

end TreeCalculus.Bridge
