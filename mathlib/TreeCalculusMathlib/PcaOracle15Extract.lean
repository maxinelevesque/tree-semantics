/-
# Relative extraction from all representatives

`pco15Characteristic_relative_index` transports a characteristic operation
through any decidable applicative morphism into the existing B-oracle PCA.
Its input representatives are produced uniformly from raw numbers; every
possible Boolean representative produced by the application tracker is
handled by the decoder. `pco15Characteristic_extract` obtains A ≤T B.

Together with the actual instruction compiler, this proves the stated
decidable-morphism and mutual-reduction characterizations for this specific
family of oracle PCAs. It retains the existing halting separation.

Not proved here. This is not a classification of arbitrary PCA presentations
or arbitrary applicative morphisms. There is no claim of a geometric
morphism, equivalence of topoi, or resource-preserving compilation.
-/
import TreeCalculusMathlib.PcaOracle15Collapse
import TreeCalculusMathlib.PcaOracleHalting

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Encode raw numbers as canonical target numerals using the constructed decidable K1 morphism. -/
theorem pco15EncodeNum_exists (B : Nat → Bool) :
    ∃ u : Nat, ∀ n, (pco14Pca B).app u n (pcn14Num (pco14Pca B) n) := by
  obtain ⟨u, hu⟩ := pcn14Reverse (pco14Pca B) (pco15K1_mor B) (pco15K1_mor_decidable B)
  exact ⟨u, fun n => hu n n rfl⟩

/-- No computable choice of representatives of γ is assumed. -/
theorem pco15Characteristic_relative_index (P : Pk1Pca) (A B : Nat → Bool)
    (hA : pco14Characteristic P A)
    (γ : Pk1Mor P (pco14Pca B)) (hd : pcn14Decidable γ) :
    ∃ H : Nat, ∀ n, (pco14Pca B).app H n (pcn14Bool (pco14Pca B) (A n)) := by
  obtain ⟨q, hq⟩ := hA
  obtain ⟨qΓ, hqΓ⟩ := γ.total q
  obtain ⟨r, hr⟩ := γ.realized
  obtain ⟨d, hdT, hdF⟩ := hd
  let δ := pk2MorComp (pcn14Nu P) γ
  obtain ⟨t, ht⟩ := pcn14Forward (pco14Pca B) δ
  obtain ⟨u, hu⟩ := pco15EncodeNum_exists B
  let body : Pk1Tm Nat (Option Empty) :=
    .app (.const d) (.app (.app (.const r) (.const qΓ))
      (.app (.const t) (.app (.const u) (.var none))))
  refine ⟨pcn14Lam (pco14Pca B) (pcn14Empty (pco14Pca B)) body, fun n => ?_⟩
  obtain ⟨b, htb, hb⟩ := ht n
  rcases hb with ⟨m, hm, hmb⟩
  change m = pcn14Num P n at hm
  subst m
  obtain ⟨rq, out, h1, h2, hout⟩ := hr q (pcn14Num P n)
    (pcn14Bool P (A n)) qΓ b (hq n) hqΓ hmb
  have hdec : (pco14Pca B).app d out (pcn14Bool (pco14Pca B) (A n)) := by
    cases ha : A n
    · exact hdF out (by simpa [pcn14Bool, ha] using hout)
    · exact hdT out (by simpa [pcn14Bool, ha] using hout)
  exact pcn14Lam_spec (pco14Pca B) (.app (.const _)
    (.app (.app (.const _) (.const _) h1)
      (.app (.const _) (.app (.const _) (.var none) (hu n)) htb) h2) hdec)

/-- Relative characteristic extraction, with the Boolean decoder applied to every image. -/
theorem pco15Characteristic_extract (P : Pk1Pca) (A B : Nat → Bool)
    (hA : pco14Characteristic P A)
    (γ : Pk1Mor P (pco14Pca B)) (hd : pcn14Decidable γ) :
    pco15Reducible A B := by
  obtain ⟨H, hH⟩ := pco15Characteristic_relative_index P A B hA γ hd
  have hsel : Primrec (fun m : Nat => if m = (pco14Pca B).k then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.const 1) (Primrec.const 0)
  apply ((pco14Relative_ordinary hsel).comp (pco15Eval_recursiveIn B H)).of_eq
  intro n
  change Part.bind (pco14Eval B H n)
    (fun m : Nat => Part.some (if m = (pco14Pca B).k then 1 else 0)) = pco14OracleFn A n
  have he : pco14Eval B H n = Part.some (pcn14Bool (pco14Pca B) (A n)) :=
    Part.eq_some_iff.mpr (hH n)
  rw [he, Part.bind_some]
  cases ha : A n <;>
    simp [pco14OracleFn, pcn14Bool, ha, Ne.symm (pco15Oracle_booleans_ne B)]

/-- The forward direction constructs a tracker; the converse extracts the actual oracle. -/
theorem pco15Reducible_iff_decidable_mor (A B : Nat → Bool) :
    pco15Reducible A B ↔
      ∃ γ : Pk1Mor (pco14Pca A) (pco14Pca B), pcn14Decidable γ := by
  constructor
  · intro h
    exact ⟨pco15Reduction_mor A B h, pco15Reduction_mor_decidable A B h⟩
  · rintro ⟨γ, hd⟩
    exact pco15Characteristic_extract (pco14Pca A) A B (pco14Oracle_characteristic A) γ hd

/-- Comparisons are the four existing Pk1Le comparisons, not equality of raw applications. -/
theorem pco15Equiv_iff_mutual (A B : Nat → Bool) :
    Pk1Equiv (pco14Pca A) (pco14Pca B) ↔
      pco15Reducible A B ∧ pco15Reducible B A := by
  constructor
  · rintro ⟨γ, δ, _, hA, _, hB⟩
    have hd := pcn14Equiv_decidable γ δ hA hB
    exact ⟨pco15Characteristic_extract (pco14Pca A) A B
        (pco14Oracle_characteristic A) γ hd.1,
      pco15Characteristic_extract (pco14Pca B) B A
        (pco14Oracle_characteristic B) δ hd.2⟩
  · rintro ⟨hAB, hBA⟩
    exact pco15Mutual_equiv A B hAB hBA

theorem pco15Reducible_to_computable {A B : Nat → Bool}
    (hAB : pco15Reducible A B) (hB : Computable B) : Computable A := by
  have hf : Nat.Partrec (pco14OracleFn A) := by
    apply hAB.partrec_of_oracle
    intro g hg
    have he : g = pco14OracleFn B := Set.mem_singleton_iff.mp hg
    subst g
    exact pco15OracleFn_partrec B hB
  have htotal : Computable (fun n => if A n then (1 : Nat) else 0) :=
    (Partrec.nat_iff.mpr hf).of_eq_tot (fun n => Part.mem_some _)
  have htest : Primrec (fun n : Nat => n == 1) :=
    Primrec.beq.comp Primrec.id (Primrec.const 1)
  apply (htest.to_comp.comp htotal).of_eq
  intro n
  cases A n <;> simp

/-- A genuinely noncomputable oracle cannot reduce to any computable oracle. -/
theorem pco15Halting_not_reducible (B : Nat → Bool) (hB : Computable B) :
    ¬ pco15Reducible pco14HaltingOracle B := fun h =>
  pco14HaltingOracle_not_computable (pco15Reducible_to_computable h hB)

theorem pco15Halting_no_decidable_mor (B : Nat → Bool) (hB : Computable B) :
    ¬ ∃ γ : Pk1Mor (pco14Pca pco14HaltingOracle) (pco14Pca B), pcn14Decidable γ := by
  rw [← pco15Reducible_iff_decidable_mor]
  exact pco15Halting_not_reducible B hB

/-- Both the new reduction control and the preexisting K1 separation concern the same oracle. -/
theorem pco15Halting_strict :
    pco15Reducible (fun _ => false) pco14HaltingOracle ∧
    ¬ pco15Reducible pco14HaltingOracle (fun _ => false) ∧
    ¬ Pk1Equiv (pco14Pca pco14HaltingOracle) pk1K1 :=
  ⟨pco15Computable_reducible _ _ (Computable.const false),
    pco15Halting_not_reducible _ (Computable.const false), pco14Halting_not_equiv⟩

/-- A nonidentity oracle compiler really changes the query instruction. -/
theorem pco15True_compiler_example :
    pco14Eval (fun _ => false)
      (pco15Subst (pco14Const 1) (pco14Comp pco14Succ pco14Oracle)) 37 = Part.some 2 := by
  rw [pco15Subst_eval (fun _ => true) (fun _ => false) (pco14Const 1)
    (fun n => by simp [pco14OracleFn])]
  exact (pco14Eval_comp_some (fun _ => true) pco14Succ pco14Oracle 37 1
    (by simp)).trans (pco14Eval_succ _ 1)

/-- Replacing a true oracle by zero fails the preceding specification. -/
theorem pco15Wrong_compiler_control :
    pco14Eval (fun _ => false)
      (pco15Subst pco14Zero (pco14Comp pco14Succ pco14Oracle)) 37 ≠ Part.some 2 := by
  simp only [pco15Subst_comp, pco15Subst_succ, pco15Subst_oracle]
  rw [pco14Eval_comp_some (fun _ => false) pco14Succ pco14Zero 37 0
    (pco14Eval_zero _ _), pco14Eval_succ]
  simp

end Bridge
end TreeCalculus
