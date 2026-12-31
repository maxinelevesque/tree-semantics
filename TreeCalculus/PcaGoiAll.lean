/-
# GoI PCA comparisons and the assembly converse

This entry point collects the AHS02 GoI algebra as `pk1Goi`, its totality
and nontriviality, the inexpensive separations from K1, trees, and eager
tree-net application, and a decidable applicative morphism from trees.
**`pk1Equiv_iff_overSetEquivalence`** proves the assembly-level
correspondence for equivalences with specified compatible natural
bijections of underlying sets. **`tree_k1_overSetEquivalence`** supplies
an inhabited instance. **`goi_tree_no_overSetEquivalence`** excludes that
class of GoI/tree assembly equivalences. No preservation of a chosen
generic object is assumed.

**`goiRetract_iff_numeralDecoder`** isolates the full-carrier retract
question. The actual closed BCIKW denotations form `pk1GoiClosed`, with a
countable presentation and a term-code morphism to K1.
**`closedCode_roundTrip_iff`** identifies exactly the missing semantic
numeral decoder for the proposed fixed-leg retraction.
**`goiClosed_numeral_injective`** rules out identification of distinct
numeral denotations. **`closed_boolean_probes`** gives two separating
positive graph observations; **`closedCodeDecoder_of_pointProbes`**
shows that effective finite-stage searches for these observations
would suffice. No test for equality of arbitrary denotations is needed.

Prior work. The GoI algebra is Abramsky--Haghverdi--Scott (2002),
Theorem 3.7 and section 5. The morphism and assembly comparisons belong
to Longley's theory (thesis, 1995). Johnstone's 2013 geometric-morphism
theorem concerns a further level which is not invoked here.

Not proved here. No sound and complete effective stage probes are
constructed for the closed-term GoI graphs. Neither the full-carrier
GoI retract nor the semantic numeral decoder for all closed
representatives is decided. No
equivalence or non-equivalence of full realizability toposes, and no
geometric-morphism correspondence, is claimed.
-/
import TreeCalculus.PcaGoiOverSet
import TreeCalculus.PcaGoiObserve
import TreeCalculus.PcaGoiNumerals
