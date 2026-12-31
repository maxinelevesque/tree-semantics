/-
# Kleene algebras are partial combinatory algebras

The inclusion form of parametrization already supplies the weak PCA axioms.
This is a formalization of the standard construction in Longley's theory;
Mathlib supplies the partial-recursive pairing used for three arguments.

* **`pk2KleenePca`**: every `Tree.KleeneAlg` is a `Pk1Pca` with the same
  carrier and application relation.
* **`pk2KleenePca_app`**: its application is exactly the original `K.app`.
* **`pk2Kleene_equiv_K1`**: `Pk1Equiv (pk2KleenePca K) pk1K1`.

Not proved here. This does not establish Curry numeral initiality or the
nonrecursive oracle example.
-/
import TreeCalculus.PcaK1More
import TreeCalculus.PcaK1Crit
import TreeCalculusMathlib.PcaK1Exact

open TreeCalculus TreeCalculus.Tree

namespace TreeCalculus.Bridge

/-- A Kleene algebra has weak PCA combinators. -/
theorem pk2Kleene_combinators (K : KleeneAlg) :
    (∃ k, ∀ a b, ∃ ka, K.app k a ka ∧ K.app ka b a) ∧
    (∃ s, ∀ a b, ∃ sa sab, K.app s a sa ∧ K.app sa b sab ∧
      ∀ c ac bc r, K.app a c ac → K.app b c bc → K.app ac bc r → K.app sab c r) := by
  constructor
  · obtain ⟨k, hk⟩ := K.smn (.proj 0)
    exact ⟨k, fun a b => by
      obtain ⟨ka, hka, hka'⟩ := hk a
      exact ⟨ka, hka, hka' b a (PRec.proj0 _ _)⟩⟩
  · have hA : Partrec fun p : ℕ × ℕ => denote K.univ [p.1.unpair.1, p.2] :=
      (pk1_denote₂ K.univ).comp
        (Computable.fst.comp (Computable.unpair.comp Computable.fst)) Computable.snd
    have hB : Partrec fun x : (ℕ × ℕ) × ℕ => denote K.univ [x.1.1.unpair.2, x.1.2] :=
      (pk1_denote₂ K.univ).comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst)
    have hR : Partrec₂ fun (x : (ℕ × ℕ) × ℕ) (z : ℕ) => denote K.univ [x.2, z] :=
      (pk1_denote₂ K.univ).comp (Computable.snd.comp Computable.fst) Computable.snd
    have hC : Partrec₂ fun p c : ℕ =>
        (denote K.univ [p.unpair.1, c]).bind (fun ac =>
          (denote K.univ [p.unpair.2, c]).bind (fun bc => denote K.univ [ac, bc])) :=
      Partrec.bind hA (Partrec.bind hB hR)
    obtain ⟨C, hC⟩ := pk1_prec_of_partrec₂ hC
    obtain ⟨q, hq⟩ := K.smn C
    have hD : Partrec₂ fun a b : ℕ => denote K.univ [q, Nat.pair a b] :=
      (pk1_denote₂ K.univ).comp (Computable.const q)
        (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
    obtain ⟨D, hD⟩ := pk1_prec_of_partrec₂ hD
    obtain ⟨s, hs⟩ := K.smn D
    refine ⟨s, fun a b => ?_⟩
    obtain ⟨sa, hsa, hsa'⟩ := hs a
    obtain ⟨sab, hsab, hsab'⟩ := hq (Nat.pair a b)
    refine ⟨sa, sab, hsa, hsa' b sab ((hD a b sab).mpr ((pk1_app_iff K _ _ _).mp hsab)), ?_⟩
    intro c ac bc r hac hbc hr
    apply hsab' c r
    apply (hC _ _ _).mpr
    simp only [Nat.unpair_pair]
    exact Part.mem_bind ((pk1_app_iff K _ _ _).mp hac)
      (Part.mem_bind ((pk1_app_iff K _ _ _).mp hbc) ((pk1_app_iff K _ _ _).mp hr))

/-- Regard a Kleene algebra as a PCA without changing its application. -/
noncomputable def pk2KleenePca (K : KleeneAlg) : Pk1Pca where
  A := ℕ
  app := K.app
  det := pk1_app_det K
  k := Classical.choose (pk2Kleene_combinators K).1
  s := Classical.choose (pk2Kleene_combinators K).2
  k_ax := Classical.choose_spec (pk2Kleene_combinators K).1
  s_ax := Classical.choose_spec (pk2Kleene_combinators K).2

theorem pk2KleenePca_app (K : KleeneAlg) : (pk2KleenePca K).app = K.app := rfl

/-- Every Kleene algebra is applicatively equivalent to the tree PCA. -/
theorem pk2Kleene_equiv_tree (K : KleeneAlg) : Pk1Equiv pk1Tree (pk2KleenePca K) := by
  obtain ⟨hf, hg, hgf, hfg⟩ := pk1_trees_iso_kleeneAlg K
  exact pk2Equiv_of_exact Tree.code Tree.uncode hf hg hgf hfg

/-- Every Kleene algebra is applicatively equivalent to K1. -/
theorem pk2Kleene_equiv_K1 (K : KleeneAlg) : Pk1Equiv (pk2KleenePca K) pk1K1 :=
  pk2Equiv_trans (pk1Equiv_symm (pk2Kleene_equiv_tree K)) pk1Tree_equiv

end TreeCalculus.Bridge
