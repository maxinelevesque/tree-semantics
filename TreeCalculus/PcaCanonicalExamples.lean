/-
# Canonical numeral initiality: concrete K1, tree, and one-point instances

**pcn14TreeNu_comparisons** uniformly translates in both directions between
the existing tree numeral morphism and the canonical Curry numeral morphism.
**pcn14K1_comparisons** compares internal K1 Curry numerals with raw numbers.
**pcn14Tree_canonical**, **pcn14Tree_equiv**, **pcn14K1_canonical** recover
the canonical Gödel criterion instances. **pcn14One_canonical** and
**pcn14One_not_equiv** retain the necessary nontriviality exclusion.

Not proved here. Neither comparison identifies numeral representatives as
equal elements or relations. Oracle-relative separation is a separate task.
-/
import TreeCalculus.PcaCanonicalGodel

namespace TreeCalculus

theorem pcn14TreeNu_decidable : pcn14Decidable pk1TreeNu :=
  pcn14GodelNu_decidable pk1TreeGodel

theorem pcn14TreeNu_comparisons :
    Pk1Le pk1Tree (pcn14Nu pk1Tree).rel pk1TreeNu.rel ∧
      Pk1Le pk1Tree pk1TreeNu.rel (pcn14Nu pk1Tree).rel :=
  pcn14Initiality pk1Tree pk1TreeNu pcn14TreeNu_decidable

theorem pcn14Tree_translations :
    (∃ t : Tree, ∀ n, Tree.Eval t (pcn14Num pk1Tree n) (Tree.num n)) ∧
      (∃ u : Tree, ∀ n, Tree.Eval u (Tree.num n) (pcn14Num pk1Tree n)) := by
  constructor
  · obtain ⟨t, ht⟩ := pcn14Forward pk1Tree pk1TreeNu
    refine ⟨t, fun n => ?_⟩
    obtain ⟨b, hb, he⟩ := ht n
    change b = Tree.num n at he
    exact he ▸ hb
  · obtain ⟨u, hu⟩ := pcn14Reverse pk1Tree pk1TreeNu pcn14TreeNu_decidable
    exact ⟨u, fun n => hu n (Tree.num n) rfl⟩

theorem pcn14K1_comparisons :
    Pk1Le pk1K1 (pcn14Nu pk1K1).rel (pk1MorId pk1K1).rel ∧
      Pk1Le pk1K1 (pk1MorId pk1K1).rel (pcn14Nu pk1K1).rel :=
  pcn14Initiality pk1K1 (pk1MorId pk1K1) (pcn14Decidable_id pk1K1)

theorem pcn14K1_translations :
    (∃ t : Nat, ∀ n, Tree.KNat t (pcn14Num pk1K1 n) n) ∧
      (∃ u : Nat, ∀ n, Tree.KNat u n (pcn14Num pk1K1 n)) := by
  constructor
  · obtain ⟨t, ht⟩ := pcn14Forward pk1K1 (pk1MorId pk1K1)
    refine ⟨t, fun n => ?_⟩
    obtain ⟨b, hb, he⟩ := ht n
    change n = b at he
    exact he.symm ▸ hb
  · obtain ⟨u, hu⟩ := pcn14Reverse pk1K1 (pk1MorId pk1K1)
      (pcn14Decidable_id pk1K1)
    exact ⟨u, fun n => hu n n rfl⟩

theorem pcn14Tree_canonical : Nonempty (pcn14CanonicalGodel pk1Tree) :=
  pcn14Godel_canonical pk1TreeGodel

theorem pcn14Tree_equiv : Pk1Equiv pk1Tree pk1K1 :=
  (pcn14_equiv_iff pk1Tree pk1Tree_nontrivial).mpr pcn14Tree_canonical

theorem pcn14K1_canonical : Nonempty (pcn14CanonicalGodel pk1K1) := by
  obtain ⟨G⟩ := pk1K1_godel
  exact pcn14Godel_canonical G

theorem pcn14One_canonical : Nonempty (pcn14CanonicalGodel pk1One) := by
  obtain ⟨G⟩ := pk1One_godel
  exact pcn14Godel_canonical G

theorem pcn14One_not_equiv : ¬ Pk1Equiv pk1One pk1K1 := pk1One_not_equiv

end TreeCalculus
