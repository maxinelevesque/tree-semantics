/-
# Extraction from every representative of a characteristic operation

**`pco14Characteristic_extract`** proves that a characteristic operation
on canonical numerals becomes ordinarily computable under any decidable
applicative morphism into K1. Uniform representatives come from canonical
initiality; the Boolean decoder is applied to every image produced by the
application realizer. **`pco14Oracle_not_equiv`** applies this extraction to
the constructed oracle PCA for every noncomputable Boolean oracle.

Not proved here. This theorem requires genuine noncomputability of its
specified oracle; a concrete halting oracle is supplied separately. No
classification of oracle PCAs by Turing degree is asserted.
-/
import TreeCalculusMathlib.PcaOracleNumerals
import TreeCalculusMathlib.PcaK1Exact
import TreeCalculus.PcaCanonicalExamples

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

theorem pco14K1_booleans_ne : pk1K1.k ≠ pk1K1.ffE := by
  intro h
  exact Nat.zero_ne_one (pk1K1.trivial_of_k_eq_ff h (0 : Nat) (1 : Nat))

/-- Decoding uses every representative, without choosing a computable image relation. -/
theorem pco14Characteristic_K1_index (P : Pk1Pca) (O : Nat → Bool)
    (hO : pco14Characteristic P O) (γ : Pk1Mor P pk1K1) (hd : pcn14Decidable γ) :
    ∃ H : Nat, ∀ n, pk1K1.app H n (pcn14Bool pk1K1 (O n)) := by
  obtain ⟨q, hq⟩ := hO
  obtain ⟨qΓ, hqΓ⟩ := γ.total q
  obtain ⟨r, hr⟩ := γ.realized
  obtain ⟨d, hdT, hdF⟩ := hd
  let δ := pk2MorComp (pcn14Nu P) γ
  obtain ⟨t, ht⟩ := pcn14Forward pk1K1 δ
  obtain ⟨u, hu⟩ := pcn14K1_translations.2
  let body : Pk1Tm Nat (Option Empty) :=
    .app (.const d) (.app (.app (.const r) (.const qΓ))
      (.app (.const t) (.app (.const u) (.var none))))
  refine ⟨pcn14Lam pk1K1 (pcn14Empty pk1K1) body, fun n => ?_⟩
  obtain ⟨b, htb, hb⟩ := ht n
  rcases hb with ⟨m, hm, hmb⟩
  change m = pcn14Num P n at hm
  subst m
  obtain ⟨rq, out, h1, h2, hout⟩ := hr q (pcn14Num P n)
    (pcn14Bool P (O n)) qΓ b (hq n) hqΓ hmb
  have hdec : pk1K1.app d out (pcn14Bool pk1K1 (O n)) := by
    cases ho : O n
    · exact hdF out (by simpa [pcn14Bool, ho] using hout)
    · exact hdT out (by simpa [pcn14Bool, ho] using hout)
  exact pcn14Lam_spec pk1K1 (.app (.const _)
    (.app (.app (.const _) (.const _) h1)
      (.app (.const _) (.app (.const _) (.var none) (hu n)) htb) h2) hdec)

/-- **A decidable morphism into K1 extracts an ordinary computable characteristic function.** -/
theorem pco14Characteristic_extract (P : Pk1Pca) (O : Nat → Bool)
    (hO : pco14Characteristic P O) (γ : Pk1Mor P pk1K1) (hd : pcn14Decidable γ) :
    Computable O := by
  obtain ⟨H, hH⟩ := pco14Characteristic_K1_index P O hO γ hd
  have hpart : Partrec (fun n : Nat => denote Tree.evalP [H, n]) :=
    (pk1_denote₂ Tree.evalP).comp (Computable.const H) Computable.id
  let boolIndex : Nat → Nat := fun n => pcn14Bool pk1K1 (O n)
  have htotal : Computable boolIndex := by
    apply hpart.of_eq_tot (g := boolIndex)
    intro n
    exact (denote_spec _ _ _).mp (hH n)
  have htest : Primrec (fun n : Nat => n == pk1K1.k) :=
    Primrec.beq.comp Primrec.id (Primrec.const _)
  apply (htest.to_comp.comp htotal).of_eq
  intro n
  cases ho : O n <;> simp [boolIndex, pcn14Bool, ho, Ne.symm pco14K1_booleans_ne]

/-- **A genuinely noncomputable oracle yields a genuine PCA not equivalent to K1.** -/
theorem pco14Oracle_not_equiv (O : Nat → Bool) (hO : ¬ Computable O) :
    ¬ Pk1Equiv (pco14Pca O) pk1K1 := by
  rintro ⟨γ, δ, _, hP, _, hK⟩
  have hd := (pcn14Equiv_decidable γ δ hP hK).1
  exact hO (pco14Characteristic_extract (pco14Pca O) O
    (pco14Oracle_characteristic O) γ hd)

end Bridge
end TreeCalculus
