/-
# Oracle reductions with constructed application trackers

`pco15Reducible` uses Mathlib's relative computation basis for the actual
Boolean characteristic oracle. `pco15Subst_tracker` realizes the effective
instruction compiler in the target PCA. `pco15Reduction_exact` and
`pco15Reduction_mor` therefore construct exact and decidable applicative
morphisms from the A-oracle algebra to the B-oracle algebra when A ≤T B.

Not proved here. The converse for arbitrary decidable morphisms needs
all-representatives extraction. No topos morphism or complexity theorem is
inferred from the applicative morphisms constructed here.
-/
import TreeCalculusMathlib.PcaOracle15Substitution
import TreeCalculusMathlib.PcaOracleEquality
import TreeCalculus.PcaCanonicalDecidable

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- A's total characteristic bit is computable with oracle B. -/
def pco15Reducible (A B : Nat → Bool) : Prop :=
  Nat.RecursiveIn (pco14OracleSet B) (pco14OracleFn A)

theorem pco15Reducible_iff_index (A B : Nat → Bool) :
    pco15Reducible A B ↔ ∃ q, ∀ n, pco14Eval B q n = pco14OracleFn A n := by
  constructor
  · exact pco14Recursive_representable B
  · rintro ⟨q, hq⟩
    have h := (pco14Universal_recursiveIn B).comp (pco14Relative_ordinary
      (Primrec₂.natPair.comp (Primrec.const q) Primrec.id))
    apply h.of_eq
    intro n
    simpa using hq n

theorem pco15Eval_recursiveIn (B : Nat → Bool) (e : Nat) :
    Nat.RecursiveIn (pco14OracleSet B) (pco14Eval B e) := by
  apply ((pco14Universal_recursiveIn B).comp (pco14Relative_ordinary
    (Primrec₂.natPair.comp (Primrec.const e) Primrec.id))).of_eq
  intro n
  simp

theorem pco15Reducible_refl (A : Nat → Bool) : pco15Reducible A A :=
  Nat.RecursiveIn.oracle (pco14OracleFn A) (Set.mem_singleton _)

/-- Substitution of relative recursion derivations has the same orientation. -/
theorem pco15Recursive_subst {A B : Nat → Bool} (h : pco15Reducible A B)
    {f : Nat →. Nat} (hf : Nat.RecursiveIn (pco14OracleSet A) f) :
    Nat.RecursiveIn (pco14OracleSet B) f := by
  apply hf.subst
  intro g hg
  have he : g = pco14OracleFn A := Set.mem_singleton_iff.mp hg
  subst g
  exact h

theorem pco15Reducible_trans {A B C : Nat → Bool}
    (hAB : pco15Reducible A B) (hBC : pco15Reducible B C) : pco15Reducible A C :=
  pco15Recursive_subst hBC hAB

/-- At the index level, composing reductions is actual instruction substitution. -/
theorem pco15Reduction_compiler {A B C : Nat → Bool} {q r : Nat}
    (hq : ∀ n, pco14Eval B q n = pco14OracleFn A n)
    (hr : ∀ n, pco14Eval C r n = pco14OracleFn B n) :
    ∀ n, pco14Eval C (pco15Subst r q) n = pco14OracleFn A n := by
  intro n
  rw [pco15Subst_eval B C r hr, hq]

theorem pco15OracleFn_partrec (A : Nat → Bool) (hA : Computable A) :
    Nat.Partrec (pco14OracleFn A) :=
  Partrec.nat_iff.mp (((Primrec.dom_bool (fun b => if b then 1 else 0)).to_comp.comp hA).partrec)

theorem pco15Computable_reducible (A B : Nat → Bool) (hA : Computable A) :
    pco15Reducible A B := (pco15OracleFn_partrec A hA).recursiveIn

/-- A target index compiles every raw source index and specializes its target evaluator. -/
theorem pco15Subst_tracker (B : Nat → Bool) (q : Nat) :
    ∃ r, ∀ e, ∃ s, pco14App B r e s ∧
      ∀ n, pco14Eval B s n = pco14Eval B (pco15Subst q e) n := by
  obtain ⟨u, hu⟩ := pco14Universal_index B
  have hc : Primrec (fun e => pco14Curry u (pco15Subst q e)) :=
    pco14Curry_primrec.comp (Primrec.const u)
      (pco15Subst_primrec.comp (Primrec.const q) Primrec.id)
  obtain ⟨r, hr⟩ := pco14Computable_representable B hc.to_comp
  refine ⟨r, fun e => ⟨pco14Curry u (pco15Subst q e), ?_, ?_⟩⟩
  · simp [pco14App, hr]
  · intro n
    rw [pco14Eval_curry, hu]

/-- The identity carrier map has an actual compiler as an exact application tracker. -/
theorem pco15Reduction_exact (A B : Nat → Bool) (h : pco15Reducible A B) :
    Tree.ExactMor (pco14Pca A).app (pco14Pca B).app id := by
  obtain ⟨q, hq⟩ := (pco15Reducible_iff_index A B).mp h
  obtain ⟨r, hr⟩ := pco15Subst_tracker B q
  refine ⟨r, fun e => ?_⟩
  obtain ⟨s, hs, hsim⟩ := hr e
  refine ⟨s, hs, fun n y => ?_⟩
  change (y ∈ pco14Eval B s n) ↔ ∃ c, pco14App A e n c ∧ y = c
  rw [hsim, pco15Subst_eval A B q hq]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact hc

noncomputable def pco15Reduction_mor (A B : Nat → Bool) (h : pco15Reducible A B) :
    Pk1Mor (pco14Pca A) (pco14Pca B) :=
  pk2MorOfExact id (pco15Reduction_exact A B h)

@[simp] theorem pco15Reduction_mor_rel (A B : Nat → Bool)
    (h : pco15Reducible A B) (a b : Nat) :
    (pco15Reduction_mor A B h).rel a b ↔ b = a := Iff.rfl

theorem pco15Oracle_booleans_ne (A : Nat → Bool) :
    (pco14Pca A).k ≠ (pco14Pca A).ffE := by
  intro h
  exact Nat.zero_ne_one ((pco14Pca A).trivial_of_k_eq_ff h (0 : Nat) (1 : Nat))

/-- Decidability means decoding the images of the actual chosen source Booleans. -/
theorem pco15Reduction_mor_decidable (A B : Nat → Bool) (h : pco15Reducible A B) :
    pcn14Decidable (pco15Reduction_mor A B h) := by
  have hsel : Primrec (fun n : Nat =>
      if n = (pco14Pca A).k then (pco14Pca B).k else (pco14Pca B).ffE) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.const _) (Primrec.const _)
  obtain ⟨d, hd⟩ := pco14Computable_representable B hsel.to_comp
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    change b = (pco14Pca A).k at hb
    subst b
    change (pco14Pca B).k ∈ pco14Eval B d (pco14Pca A).k
    simp [pco14App, hd]
  · intro b hb
    change b = (pco14Pca A).ffE at hb
    subst b
    change (pco14Pca B).ffE ∈ pco14Eval B d (pco14Pca A).ffE
    simp [pco14App, hd, Ne.symm (pco15Oracle_booleans_ne A)]

theorem pco15Reduction_identity (A : Nat → Bool) :
    Pk1Le (pco14Pca A) (pco15Reduction_mor A A (pco15Reducible_refl A)).rel
      (pk1MorId (pco14Pca A)).rel ∧
    Pk1Le (pco14Pca A) (pk1MorId (pco14Pca A)).rel
      (pco15Reduction_mor A A (pco15Reducible_refl A)).rel := by
  constructor <;> apply pk2Le_of_subset <;> intro a b hb
  · exact hb.symm
  · exact hb.symm

/-- Composition agrees as a relation; the composed tracker is furnished by pk2MorComp. -/
theorem pco15Reduction_composition (A B C : Nat → Bool)
    (hAB : pco15Reducible A B) (hBC : pco15Reducible B C) :
    (pk2MorComp (pco15Reduction_mor A B hAB) (pco15Reduction_mor B C hBC)).rel =
      (pco15Reduction_mor A C (pco15Reducible_trans hAB hBC)).rel := by
  funext a c
  apply propext
  change (∃ b, b = a ∧ c = b) ↔ c = a
  simp

theorem pco15Reduction_composition_decidable (A B C : Nat → Bool)
    (hAB : pco15Reducible A B) (hBC : pco15Reducible B C) :
    pcn14Decidable (pk2MorComp (pco15Reduction_mor A B hAB) (pco15Reduction_mor B C hBC)) :=
  pcn14Decidable_comp _ _ (pco15Reduction_mor_decidable A B hAB)
    (pco15Reduction_mor_decidable B C hBC)

/-- Mutual reductions give equivalence with both composites compared to identity. -/
theorem pco15Mutual_equiv (A B : Nat → Bool)
    (hAB : pco15Reducible A B) (hBA : pco15Reducible B A) :
    Pk1Equiv (pco14Pca A) (pco14Pca B) :=
  pk2Equiv_of_exact id id (pco15Reduction_exact A B hAB)
    (pco15Reduction_exact B A hBA) (fun _ => rfl) (fun _ => rfl)

end Bridge
end TreeCalculus
