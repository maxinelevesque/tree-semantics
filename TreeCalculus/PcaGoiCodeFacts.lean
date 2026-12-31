/-
# Countability of closed denotations and an exact fixed-leg retract criterion

**`CombTerm.fromCode_code`** decodes every encoded BCIKW term, and
**`CombTerm.code_injective`** proves that its natural-number syntax codes
are injective. **`closedEnumeration_surjective`** proves that the closed
denotational subalgebra is countable, with no test for equality of its
partial injections. The enumeration uses the committed choice of a tree
with a given code; no effectiveness claim about that choice is needed.

**`closedCode_roundTrip_iff`** shows that the two comparisons for the
specified forward leg `k1ToClosed` and backward leg `closedToK1` hold
exactly when `ClosedCodeDecoder` exists. The outward comparison already
holds unconditionally. Thus the decoder is the sole missing obligation
for this particular proposed retraction.

Prior work. The outward comparison is K1 initiality from Longley's
thesis (1995), Proposition 2.4.18; the denotational algebra is AHS02.

Not proved here. The all-representative semantic numeral decoder is
not supplied. The criterion concerns these fixed legs; it does not
assert that every possible closed-algebra retract must use the term-code
backward morphism, or settle the full-carrier GoI retract question.
-/
import TreeCalculus.PcaGoiClosedCode

namespace TreeCalculus.Goi

/-- Parse encoded closed terms. Forks are parsed recursively; unrecognized
non-fork trees map to the B constant. -/
def CombTerm.fromTree : Tree → CombTerm
  | .fork t u => .app (fromTree t) (fromTree u)
  | .stem (.stem (.stem (.stem .leaf))) => .w
  | .stem (.stem (.stem .leaf)) => .k
  | .stem (.stem .leaf) => .i
  | .stem .leaf => .c
  | _ => .b

/-- The tree encoding has a left inverse on every syntax constructor. -/
theorem CombTerm.fromTree_toTree (t : CombTerm) : fromTree t.toTree = t := by
  induction t with
  | b => rfl
  | c => rfl
  | i => rfl
  | k => rfl
  | w => rfl
  | app t u ih ih' =>
    change CombTerm.app (fromTree t.toTree) (fromTree u.toTree) = .app t u
    rw [ih, ih']

noncomputable section

/-- Decode a natural-number syntax code using the library's inverse tree coding. -/
def CombTerm.fromCode (n : Nat) : CombTerm := fromTree (Tree.uncode n)

/-- Every term is recovered from its natural-number code. -/
theorem CombTerm.fromCode_code (t : CombTerm) : fromCode t.code = t := by
  unfold fromCode code
  rw [Tree.uncode_code]
  exact fromTree_toTree t

/-- Codes distinguish terms, without claiming to distinguish denotations. -/
theorem CombTerm.code_injective {t u : CombTerm} (h : t.code = u.code) : t = u :=
  (fromCode_code t).symm.trans ((congrArg fromCode h).trans (fromCode_code u))

/-- An enumeration of the actual closed denotations, allowing repetitions. -/
def closedEnumeration (n : Nat) : pk1GoiClosed.A := closeTerm (CombTerm.fromCode n)

/-- The term-generated GoI algebra is countable. -/
theorem closedEnumeration_surjective (a : pk1GoiClosed.A) :
    ∃ n, closedEnumeration n = a := by
  obtain ⟨t, ht⟩ := a.property
  refine ⟨t.code, Subtype.ext ?_⟩
  change (CombTerm.fromCode t.code).denote = a.val
  rw [CombTerm.fromCode_code, ht]

/-- With these specified legs, the semantic numeral decoder is exactly
the remaining condition for an applicative retract of the closed algebra. -/
theorem closedCode_roundTrip_iff :
    (Pk1Le pk1K1 (fun a a' => a = a') (pk1Comp k1ToClosed.rel closedToK1.rel) ∧
      Pk1Le pk1K1 (pk1Comp k1ToClosed.rel closedToK1.rel) (fun a a' => a = a')) ↔
        ClosedCodeDecoder := by
  constructor
  · intro h
    exact closedCodeDecoder_iff.mpr ((numeralDecoder_iff_comparison closedToK1).mpr h.2)
  · intro h
    exact ⟨k1Endomorphism_outward (pk2MorComp k1ToClosed closedToK1),
      (numeralDecoder_iff_comparison closedToK1).mp (closedCodeDecoder_iff.mp h)⟩

end

end TreeCalculus.Goi
