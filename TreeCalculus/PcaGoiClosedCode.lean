/-
# Computable term-code application and the remaining GoI numeral decoder

**`closedToK1`** relates each closed GoI denotation to the tree code of
every BCIKW term denoting it. This is a total applicative morphism:
**`CombTerm.code_app`** makes syntactic application a partial-recursive
operation on codes. It uses no decision procedure for semantic equality.

**`ClosedCodeDecoder`** states the precise missing effective observation:
one K1 program, on the code of *any* term denoting the nth Curry numeral
in the closed denotational PCA, returns the raw number n.
**`closedCodeDecoder_iff`** identifies this with the all-representative
decoder for `closedToK1`. **`closed_retract_of_codeDecoder`** proves that
such a decoder suffices for K1 to be an applicative retract of the closed
GoI algebra.

Prior work. Relational term-code presentations and retract comparisons
belong to Longley's theory (thesis, 1995, chapter 2); the semantic model
is the AHS02 ordinary algebra. This module supplies a conditional
comparison and does not claim a new unconditional retract theorem.

Not proved here. `ClosedCodeDecoder` is not constructed or refuted.
No theorem says that every term with a numeral's GoI denotation reduces
syntactically to that numeral. `PcaGoiObserve` isolates a sufficient
effective observation: sound and complete finite-stage positive graph
searches at two fixed edges distinguishing the closed Booleans. Those
searches are not implemented. A decoder for closed denotations would not itself
extend `closedToK1` to all partial injections or prove a full-carrier
GoI retract. Full realizability toposes are out of scope.
-/
import TreeCalculus.PcaGoiClosed

namespace TreeCalculus.Goi

/-- Encode the five constants by stems and application by a fork. -/
def CombTerm.toTree : CombTerm → Tree
  | .b => .leaf
  | .c => .stem .leaf
  | .i => .stem (.stem .leaf)
  | .k => .stem (.stem (.stem .leaf))
  | .w => .stem (.stem (.stem (.stem .leaf)))
  | .app t u => .fork t.toTree u.toTree

/-- Natural-number tree codes of the closed syntax. -/
def CombTerm.code (t : CombTerm) : Nat := Tree.code t.toTree

/-- Syntactic application has exactly the committed recursive fork-code formula. -/
theorem CombTerm.code_app (t u : CombTerm) :
    (CombTerm.app t u).code = 2 * pr t.code u.code := rfl

noncomputable section

/-- A closed denotation is related to all codes of terms denoting it.
The tracker constructs the syntax of an application; it does not evaluate it. -/
def closedToK1 : Pk1Mor pk1GoiClosed pk1K1 where
  rel a n := ∃ t : CombTerm, t.denote = a.val ∧ n = t.code
  total a := by
    obtain ⟨t, ht⟩ := a.property
    exact ⟨t.code, t, ht, rfl⟩
  realized := by
    obtain ⟨e, he⟩ := Tree.knat_smn PRec.forkP
    refine ⟨e, ?_⟩
    rintro a a' c n n' hac ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
    obtain ⟨en, hen, hen'⟩ := he t.code
    have hc : (CombTerm.app t u).denote = c.val := by
      change Pinj.Lca.natCombinatoryAlgebra.apply t.denote u.denote = c.val
      rw [ht, hu]
      exact (closed_app_iff a a' c).mp hac
    exact ⟨en, (CombTerm.app t u).code, hen,
      hen' u.code _ (PRec.forkP_ev t.code u.code), .app t u, hc, rfl⟩

/-- Decoding must work for every syntactic representative of a denotational numeral. -/
def ClosedCodeDecoder : Prop :=
  ∃ d : Nat, ∀ (n : Nat) (t : CombTerm),
    t.denote = (pcn14Num pk1GoiClosed n).val → pk1K1.app d t.code n

/-- The syntactic obligation is exactly the canonical all-representative decoder. -/
theorem closedCodeDecoder_iff : ClosedCodeDecoder ↔ NumeralDecoder closedToK1 := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun n b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hb
    exact hd n t ht
  · rintro ⟨d, hd⟩
    exact ⟨d, fun n t ht => hd n t.code ⟨t, ht, rfl⟩⟩

/-- The missing decoder would make canonical numerals a K1 retract of
the closed GoI denotations, with `closedToK1` as backward leg. -/
theorem closed_retract_of_codeDecoder (h : ClosedCodeDecoder) :
    ApplicativeRetract pk1K1 pk1GoiClosed :=
  (k1Retract_iff_numeralDecoder pk1GoiClosed).mpr ⟨closedToK1, closedCodeDecoder_iff.mp h⟩

/-- The other direction exists unconditionally by K1's canonical numeral morphism. -/
def k1ToClosed : Pk1Mor pk1K1 pk1GoiClosed := pcn14Nu pk1GoiClosed

end

end TreeCalculus.Goi
