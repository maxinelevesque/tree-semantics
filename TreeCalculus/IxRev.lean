/-
# Rule graphs, signed footprint, and single-redex collisions

`TreeCalculus.Ix.Rev` contains independently developed graph components,
**`footprint_bound`**, exact step/run ledgers, and conditional history bounds.
The graph, footprint, and ledger modules are unchanged.

**`NetIso`** forgets present agent names while preserving kinds, local port
indices, fixed free labels, and scalar loops. **`SingleRedexCollision`**
exhibits nonisomorphic well-formed single-redex sources with isomorphic reducts;
it measures failure of whole-net predecessor uniqueness.
**`bodyClash_collision`** realizes every well-formed **`BodyClash`** witness
at a fixed free interface, allowing scalar loops and internal RHS redexes.
`BodyClash` and **`BodyReversible`** are decidable rule-local criteria;
the expected sufficiency of the body test for textual clashes is unproved.

**`gluing_collision`** uses equal positive boundary sizes, different kind
pairs, and `BoundaryPrincipals`. Its sources are reducts of `crossNet`;
`crossNet_fire_commute` completes a commuting diamond, including loops.
The combinator examples include annihilation/commutation collisions and
four self-collisions. **`comb_not_salConnected`** proves the independent
connectedness obstruction to Salikhmetov's reversibility: gamma/gamma and
delta/delta each have two components. `Connected` requires one component;
`SalConnected` allows the empty graph, which has zero components.

**`unary_collision`** checks disjoint inverse insertions for the connected
unary wire rule, which is expected reversible in Salikhmetov's sense.
Collisions are not his clash and do not establish failure of a backward diamond.
[Sal18] denotes Salikhmetov, arXiv:1806.07275v4; [disp] denotes
`docs/interaction-nets/disp-ic.md`, section 3.6.

Not proved here. Salikhmetov's textual clash (Definition 3, nonempty equation
multisets before indirection), its graph correspondence, Propositions 6 and 7,
and reversible iff strongly upward confluent are planned for W3. No predicate
for his reversibility is defined. Collision decidability, arbitrary self-gluing,
weaker gluing hypotheses, and step equivariance also remain open.
-/
import TreeCalculus.IxRevLedger
import TreeCalculus.IxRevSemanticGap
