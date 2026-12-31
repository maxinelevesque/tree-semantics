/-
# Salikhmetov's interaction calculus: contribution-level results

This entry point collects the textual syntax, literal pre-indirection clash
predicate, fresh-name connectedness, the equation calculation of
[Sal18, Proposition 7], deterministic-table classification (Proposition 8),
and arity injectivity for complete nontrivial tables (Proposition 9).
The full six-rule combinator table fails both Definition 5 clauses;
the unary wire table satisfies both. The separate-contribution case of
Proposition 6 is a four-edge interaction diamond with explicit invariants.
All references are to A. Salikhmetov, “Upward confluence in the interaction
calculus”, arXiv:1806.07275v4, read directly at
https://arxiv.org/html/1806.07275v4 .

Configuration alpha equivalence fixes names occurring once and permits
bijective renaming of internal names. Steps preserve the free labels and
have compatible representatives at either endpoint. `AlphaStep` and
`AlphaStronglyUpwardConfluent` give reduction and the strict upward diamond
on alpha classes, while retaining the original literal API.

`separate_contribution_diamond_wf` derives the reconstructed predecessor's
well-formedness. `UnaryOverlap` exhibits a connected proper overlap between
fresh unary variants, with alpha-distinct sources, and closes that example
by two indirections. Thus Proposition 6's intermediate disconnectedness
inference requires care when fresh variants are explicit. The example does
not refute the main theorem.

Not proved here. Propositions 1–2 and 4–5, the general proper-overlap case of
Proposition 6, reversible iff strongly upward confluent, invariance of the
literal reversibility predicate under independently chosen scheme variants,
and correspondence with port-graph nets remain open. Eager tree and LTC
classifications are not supplied. The algebraic literal-table results must
not be advertised as the missing confluence theorem.
-/
import TreeCalculus.IxRevSalOverlap
import TreeCalculus.IxRevSalRepresentatives

namespace TreeCalculus.Ix.Rev.Sal

end TreeCalculus.Ix.Rev.Sal
