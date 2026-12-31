/-
# Syntactic inversion of arbitrary recognized original numeric term codes

Every accepted numeric input reconstructs an expression in the original
two-generator grammar. The proof uses the actual parity, operation-index
and arity tests, then recursively reconstructs both original child codes.
No decoder equality or flattened-word equality is a premise.

* **`gsa14MonTOKG_invert`**: arbitrary numeric recognition yields an actual
  original monoid syntax code with tree height below the same fuel.
* **`gsa14MonTOKG_iff`**: recognition is exactly the bounded original-code
  image of the specified two-generator term grammar.

Not proved here. This is external syntactic inversion, not a substitute for
the uniform internal numeric certificate soundness derivation.
-/
import TreeCalculus.GatSelfAcceptMonSyntaxCode

namespace TreeCalculus
namespace Gat

/-- Pairing advances by one along the literal diagonal-enumeration step. -/
theorem gsa14Pair_step (p : Nat × Nat) : ginPair (ginStep p).1 (ginStep p).2 = ginPair p.1 p.2 + 1 := by
  rcases p with ⟨x, y⟩
  cases x with
  | zero => simp [ginStep, ginPair, ginTri]
  | succ x =>
    have e : x + (y + 1) = (x + 1) + y := by omega
    simp only [ginStep, ginPair]
    rw [e]
    omega

/-- The literal numeric unpair operation also has the reverse inverse law. -/
theorem gsa14Pair_unpair (n : Nat) : ginPair (ginUnpair n).1 (ginUnpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [ginUnpair, gsa14Pair_step] using congrArg Nat.succ ih

theorem gsa14Nice_pair_unpair (n : Nat) : ginPair (gskNice.l n) (gskNice.r n) = n :=
  gsa14Pair_unpair n

theorem gsa14Nice_list_recompose (n : Nat) (h : n ≠ 0) :
    ginPair (gskNice.hd n) (gskNice.tl n) + 1 = n := by
  change ginPair (ginUnpair (n - 1)).1 (ginUnpair (n - 1)).2 + 1 = n
  rw [gsa14Pair_unpair]
  omega

/-- Recognition reconstructs the original syntax, on arbitrary numeric inputs. -/
theorem gsa14MonTOKG_invert : ∀ n t : Nat, gsa14MonTOKG n t = true →
    ∃ a : gsa14MonT, ginCodeTm (gsa14MonTerm a) = t ∧ gsa14MonTHt a < n
  | 0, _, h => by cases h
  | n + 1, t, h => by
    by_cases ho : t % 2 = 1
    · by_cases h1 : gskNice.l (t / 2) = 1
      · have hz : gskNice.r (t / 2) = 0 := by
          simpa [gsa14MonTOKG, gsa14MonTStepA, gskAlgOf, gskNice_odd, gskNice_half, ho, h1] using h
        have hp : ginPair 1 0 = t / 2 := by
          simpa only [h1, hz] using gsa14Nice_pair_unpair (t / 2)
        refine ⟨.unit, ?_, by simp [gsa14MonTHt]⟩
        simp only [gsa14MonTerm, Examples.Mon.e, gskCodeTm_op, gskCodeL_nil]
        omega
      · by_cases h2 : gskNice.l (t / 2) = 2
        · have hs : gskNice.r (t / 2) ≠ 0 ∧ gskNice.tl (gskNice.r (t / 2)) ≠ 0 ∧
              gskNice.tl (gskNice.tl (gskNice.r (t / 2))) = 0 ∧
              gsa14MonTOKG n (gskNice.hd (gskNice.r (t / 2))) = true ∧
              gsa14MonTOKG n (gskNice.hd (gskNice.tl (gskNice.r (t / 2)))) = true := by
            simpa [gsa14MonTOKG, gsa14MonTStepA, gskAlgOf, gskNice_odd, gskNice_half,
              gskAnd, gskNand, ho, h1, h2] using h
          obtain ⟨a, ha, hHA⟩ := gsa14MonTOKG_invert n _ hs.2.2.2.1
          obtain ⟨b, hb, hHB⟩ := gsa14MonTOKG_invert n _ hs.2.2.2.2
          have hTail : ginPair (ginCodeTm (gsa14MonTerm b)) 0 + 1 = gskNice.tl (gskNice.r (t / 2)) := by
            simpa only [hb, hs.2.2.1] using gsa14Nice_list_recompose (gskNice.tl (gskNice.r (t / 2))) hs.2.1
          have hArgs : ginPair (ginCodeTm (gsa14MonTerm a))
              (ginPair (ginCodeTm (gsa14MonTerm b)) 0 + 1) + 1 = gskNice.r (t / 2) := by
            rw [ha, hTail]
            exact gsa14Nice_list_recompose _ hs.1
          have hp : ginPair 2 (gskNice.r (t / 2)) = t / 2 := by
            simpa only [h2] using gsa14Nice_pair_unpair (t / 2)
          refine ⟨.mul a b, ?_, ?_⟩
          · simp only [gsa14MonTerm, Examples.Mon.mul, gskCodeTm_op, gskCodeL_cons, gskCodeL_nil]
            rw [hArgs, hp]
            omega
          · simp only [gsa14MonTHt]
            omega
        · have : False := by
            simpa [gsa14MonTOKG, gsa14MonTStepA, gskAlgOf, gskNice_odd, gskNice_half, ho, h1, h2] using h
          exact this.elim
    · by_cases h0 : t = 0
      · subst t
        exact ⟨.x, rfl, by simp [gsa14MonTHt]⟩
      · have h2 : t = 2 := by
          simpa [gsa14MonTOKG, gsa14MonTStepA, gskAlgOf, gskNice_odd, gskNice_half, ho, h0] using h
        subst t
        exact ⟨.y, rfl, by simp [gsa14MonTHt]⟩

theorem gsa14MonTOKG_iff (n t : Nat) : gsa14MonTOKG n t = true ↔
    ∃ a : gsa14MonT, ginCodeTm (gsa14MonTerm a) = t ∧ gsa14MonTHt a < n := by
  constructor
  · exact gsa14MonTOKG_invert n t
  · rintro ⟨a, rfl, ha⟩
    exact gsa14MonTOKG_code a n ha

end Gat
end TreeCalculus
