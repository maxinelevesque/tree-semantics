/-
# Distinct Curry numerals remain distinct GoI denotations

**`curryNumeral_injective`** separates the canonical Curry numerals in
every nontrivial weak PCA, using the zero test and predecessor projection.
**`goi_numeral_injective`** and **`goiClosed_numeral_injective`** specialize
this to the full and closed GoI algebras. Thus identification of distinct
numerals is not an obstruction to either proposed decoder.

Prior work. Curry numerals and their equations are the committed
`PcaCanonicalNum` construction used in Longley's K1-initiality argument
(thesis, 1995, Proposition 2.4.18). The GoI instances use the AHS02
ordinary algebra; the separation proof needs only nontriviality.

Not proved here. Injectivity supplies no effective recognition of a
numeral's denotation from an arbitrary representing term. No semantic
equality procedure, numeral decoder, unconditional retract, or theorem
about full realizability toposes is established here.
-/
import TreeCalculus.PcaGoiClosedCode

namespace TreeCalculus.Goi

noncomputable section

/-- The zero test separates zero from every successor in a nontrivial PCA. -/
theorem curryNumeral_zero_ne_succ (P : Pk1Pca) (hnt : ∃ a b : P.A, a ≠ b) (n : Nat) :
    pcn14Num P 0 ≠ pcn14Num P (n + 1) := by
  intro h
  have hz := pcn14Zero_spec P 0
  rw [h] at hz
  have hb : P.k = P.ffE := by
    simpa [pcn14Bool] using P.det hz (pcn14Zero_spec P (n + 1))
  obtain ⟨a, b, hab⟩ := hnt
  exact hab (P.trivial_of_k_eq_ff hb a b)

/-- In a nontrivial weak PCA, equal canonical Curry numerals have equal indices. -/
theorem curryNumeral_injective (P : Pk1Pca) (hnt : ∃ a b : P.A, a ≠ b) :
    ∀ n m, pcn14Num P n = pcn14Num P m → n = m
  | 0, 0, _ => rfl
  | 0, m + 1, h => False.elim (curryNumeral_zero_ne_succ P hnt m h)
  | n + 1, 0, h => False.elim (curryNumeral_zero_ne_succ P hnt n h.symm)
  | n + 1, m + 1, h => by
    have hn := pcn14Pair_snd P P.ffE (pcn14Num P n)
    change P.app (pcn14Num P (n + 1)) P.ffE (pcn14Num P n) at hn
    rw [h] at hn
    exact congrArg Nat.succ (curryNumeral_injective P hnt n m
      (P.det hn (pcn14Pair_snd P P.ffE (pcn14Num P m))))

/-- Distinct canonical numerals denote distinct maps in full GoI. -/
theorem goi_numeral_injective (n m : Nat)
    (h : pcn14Num pk1Goi n = pcn14Num pk1Goi m) : n = m :=
  curryNumeral_injective pk1Goi pk1Goi_nontrivial n m h

/-- The underlying partial injections of distinct closed numerals differ too. -/
theorem goiClosed_numeral_injective (n m : Nat)
    (h : (pcn14Num pk1GoiClosed n).val = (pcn14Num pk1GoiClosed m).val) : n = m :=
  curryNumeral_injective pk1GoiClosed pk1GoiClosed_nontrivial n m (Subtype.ext h)

end

end TreeCalculus.Goi
