/-
# GoI, K1, and tree application: separation and existing morphisms

**`pk1Goi_not_equiv_k1`**, **`pk1Goi_not_equiv_tree`**, and
**`pk1Goi_not_equiv_net`** are the inexpensive totality obstruction.
**`pk1Goi_not_decidable`** and **`pk1Goi_no_godel`** identify its consequence
for internal equality and a complete quote/unquote numbering package.
**`treeToGoi`** is nevertheless a decidable applicative morphism, through
K1's canonical Curry numerals. **`fullMor`** supplies morphisms in the
opposite direction, and indeed between any two PCAs, without a decoder.

Prior work. Applicative morphisms and their Boolean-decoding notion are
Longley's, Realizability Toposes and Language Semantics, thesis (1995),
Definitions 2.1.1 and 2.4.14; K1 initiality is Proposition 2.4.18 and the
totality obstruction is Corollary 3.1.9. These arguments and the tree/K1
equivalence are committed library results; no novel non-equivalence result
is claimed. The GoI algebra is the AHS02 algebra cited in `PcaGoi`.

Not proved here. Morphisms in both directions do not supply a retract or
an equivalence. No individual failure of quote or unquote in isolation is
claimed: the complete `Pk1Godel` package is excluded. Assembly comparisons
and full realizability toposes are not established in this module.
-/
import TreeCalculus.PcaGoi
import TreeCalculus.PcaCanonicalNuDec
import TreeCalculus.PcaCanonicalEquiv
import TreeCalculus.AsmGenNetPca

namespace TreeCalculus.Goi

noncomputable section

/-- Full relations are applicative morphisms, with application tracked by K. -/
def fullMor (P Q : Pk1Pca) : Pk1Mor P Q where
  rel _ _ := True
  total _ := ⟨Q.k, trivial⟩
  realized := ⟨Q.k, fun _ _ _ b b' _ _ _ =>
    ⟨Q.kv b, b, Q.kv_app b, Q.kv_app2 b b', trivial⟩⟩

/-- The total nontrivial algebra cannot decide equality of all of its maps. -/
theorem pk1Goi_not_decidable : ¬ Pk1Decidable pk1Goi :=
  pk1_total_not_decidable pk1Goi pk1Goi_total pk1Goi_nontrivial

/-- The cheap totality obstruction to applicative equivalence with K1. -/
theorem pk1Goi_not_equiv_k1 : ¬ Pk1Equiv pk1Goi pk1K1 :=
  pk1_total_not_equiv pk1Goi pk1Goi_total

/-- There is no complete internal numbering with computable application,
quote, and unquote. In particular, the library criterion does not apply. -/
theorem pk1Goi_no_godel : ¬ Nonempty (Pk1Godel pk1Goi) :=
  fun h => pk1Goi_not_equiv_k1 ((pk1_equiv_iff pk1Goi pk1Goi_nontrivial).mpr h)

/-- Tree values are K1-equivalent, whereas the total GoI algebra is not. -/
theorem pk1Goi_not_equiv_tree : ¬ Pk1Equiv pk1Goi pk1Tree :=
  fun h => pk1Goi_not_equiv_k1 (pk2Equiv_trans h pk1Tree_equiv)

/-- The compiled eager-net PCA is separated from the GoI algebra too.
This uses the operational net PCA, not arbitrary interaction nets. -/
theorem pk1Goi_not_equiv_net : ¬ Pk1Equiv pk1Goi AsmGen.Net.pk1Net :=
  fun h => pk1Goi_not_equiv_k1 (pk2Equiv_trans h AsmGen.Net.pk1Net_equiv)

/-- The forward leg of the committed tree/K1 equivalence. -/
def treeToK1 : Pk1Mor pk1Tree pk1K1 := Classical.choose pk1Tree_equiv

/-- The reverse leg of the same specified equivalence. -/
def k1ToTree : Pk1Mor pk1K1 pk1Tree :=
  Classical.choose (Classical.choose_spec pk1Tree_equiv)

/-- The tree-to-K1 leg decodes every representative of both booleans. -/
theorem treeToK1_decidable : pcn14Decidable treeToK1 :=
  pcn14Decidable_retraction k1ToTree treeToK1
    (Classical.choose_spec (Classical.choose_spec pk1Tree_equiv)).2.2.2

/-- K1 maps decidably to GoI by the canonical Curry numerals. -/
def k1ToGoi : Pk1Mor pk1K1 pk1Goi := pcn14Nu pk1Goi

/-- This is decidability of a morphism, not equality of arbitrary maps. -/
theorem k1ToGoi_decidable : pcn14Decidable k1ToGoi := pcn14Nu_decidable pk1Goi

/-- Trees map to GoI through K1 and canonical Curry numerals. -/
def treeToGoi : Pk1Mor pk1Tree pk1Goi := pk2MorComp treeToK1 k1ToGoi

/-- Every boolean representative of the tree-to-GoI morphism is decoded. -/
theorem treeToGoi_decidable : pcn14Decidable treeToGoi :=
  pcn14Decidable_comp treeToK1 k1ToGoi treeToK1_decidable k1ToGoi_decidable

/-- A morphism back exists without yielding any inverse comparison. -/
def goiToTree : Pk1Mor pk1Goi pk1Tree := fullMor pk1Goi pk1Tree

/-- A full-relation morphism to K1 exists on the whole GoI carrier. -/
def goiToK1 : Pk1Mor pk1Goi pk1K1 := fullMor pk1Goi pk1K1

end

end TreeCalculus.Goi
