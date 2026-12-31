# After the report: a family of tree calculi

These are notes from the conversation that followed the report. **Nothing here
is in the Lean development.** The numbers in the two tables are computed (the
script is `scripts/arity.py`); everything else is argument by hand. Each claim
is tagged:

- **[computed]** produced by the script, or elementary arithmetic.
- **[argued]** reasoned through in conversation; believed, not proved.
- **[expected]** follows the pattern of a proved result, but the proof was not
  redone for this case.
- **[open]** not known.

The idea first appeared early in the working session as one speculative
paragraph: tree calculus "looks like one member of a family", indexed by the
number of arguments at which the operator fires, and "may be the smallest case
where partial applications already give you pairing". It was not developed
until after the report was finished.


## 1. The family

Take one operator △ that computes only once it has k arguments.

- Its **values** are △ applied to fewer than k values, so the datatype of
  values satisfies D ≅ 1 + D + D² + … + D^(k−1). [argued; immediate]
- Applying a value with fewer than k−1 children adds a child. Applying a value
  with k−1 children completes a redex. So **an arity-k calculus is exactly one
  partial operation D^k ⇀ D** on that datatype. [argued; immediate]
- Tree calculus is the case **k = 3**: values 1 + D + D², and the five rules
  define the partial operation D³ ⇀ D.
- The polynomial is the geometric series cut off at the arity. Uncut,
  1 + D + D² + ⋯ = List(D) is the datatype of *terms* (every term is △ applied
  to a list of terms), where nothing computes. [argued; immediate]

Two neighbouring generalizations, for orientation:

- **More than one operator** changes the coefficients, not the exponents: the
  coefficient of D^j is the number of operators with arity greater than j.
  S and K together give 2 + 2D + D²; the SF-calculus gives 2 + 2D + 2D². One
  operator means every coefficient is 1, so shape alone carries everything.
  [argued]
- **Different rules at the same arity.** At k = 3 there are at least two rule
  sets in use; see section 5.

One caution about the original remark. It counted Kleene's first algebra as
the "1 + D" member. Kleene's algebra does live on the numbers, and the numbers
are 1 + D; but its application is not given by rules that read the 1 + D shape
to a bounded depth. Under the rule-based definition above it is not a member.


## 2. What the family shares

- **The polynomial is not an invariant of the model.** The coding theorems in
  the Lean file (`Tree.code_injective`, `Tree.code_surjective`,
  `Tree.knat_code`) already show that the tree algebra is, up to a computable
  bijection, an algebra on the numbers. What the polynomial fixes is what a
  single rule can see and hold. [proved for k = 3; this reading is argued]
- **Same computable maps, same topos.** For any arity with K, S and reflection
  (shape discrimination with recovery of the parts), the proofs of
  `Tree.church_turing` and `Tree.entK_iff_trees` use only K, S, quoting and
  the computability of application. [expected; proved only for k = 3]
- **No complexity class changes above k = 3.** Arity 3 can simulate one step
  of any fixed arity k with overhead bounded in k, and arity k can simulate
  arity 3 with constant overhead. [argued, not proved]
- S and K alone lack reflection; the semantics would change there. [expected]


## 3. Why three: the fit

A value about to fire has k−1 children, and (as in the triage form) its rule
branches on the shape of the first child. If that child has j children of its
own, the value holds j + k − 2 things in all, so the sizes available are
k−2, …, 2k−3. The three structural rules each need a fixed size: K holds 1
thing, S holds 2, and a case expression holds one branch per constructor,
which is k.

| Arity | Values | Sizes a value can hold | K, S, case need | Fit |
|---|---|---|---|---|
| 2 | 1 + D | 0, 1 | 1, 2, 2 | S has nowhere to keep two things |
| 3 | 1 + D + D² | 1, 2, 3 | 1, 2, 3 | Exact |
| 4 | 1 + D + D² + D³ | 2, 3, 4, 5 | 1, 2, 4 | Slack: a spare shape and spare fields |

So k = 3 is the smallest arity at which closures fit at all, and there the fit
is exact: three shapes of first child for three rules, and no field unused.
[argued; the counts are arithmetic]

Limits of this claim:

- **Arity 2.** Values are unary numerals, which cannot hold two components at
  any depth. It has *not* been shown that no cleverer encoding makes some
  arity-2 rule set universal. [open]
- **Exactness at 3** assumes rules look one level into the first child, as the
  triage rules do.
- It is a counting argument about fit. It is **not** a uniqueness theorem.


## 4. Efficiency across the family

### The large gain is from 2 to 3

Count the values with n nodes. At arity 2 there is one per size (unary
numerals). At arity 3 they are counted by the Motzkin numbers and grow like
3ⁿ. For any arity they are at most the Catalan numbers, which grow like 4ⁿ.
So representation becomes positional at arity 3, an exponential gain, and
everything above it is capped at a factor 2 / log₂3 ≈ 1.26 in density.
[computed]

### What the arity trades

Fanout is b = k − 1. "Lookup depth" and "inclusion-proof size" are relative to
arity 3 for the same number of stored items.

| Arity | Growth rate | Bits per node | Lookup depth | Inclusion-proof size | Copies to fill one node | Minimum rules |
|---|---|---|---|---|---|---|
| 2 | 1 | 0 | n/a | n/a | n/a | n/a |
| 3 | 3 | 1.585 | 1.00 | 1.00 | 1 | 5 |
| 4 | 3.611 | 1.852 | 0.63 | 1.26 | 3 | 6 |
| 5 | 3.834 | 1.939 | 0.50 | 1.50 | 6 | 7 |
| 6 | 3.925 | 1.973 | 0.43 | 1.72 | 10 | 8 |
| limit | 4 | 2 | falls | grows | grows | unbounded |

How each column is defined [computed from these definitions]:

- **Bits per node:** log₂ of the growth rate of the number of values of size n.
- **Lookup depth:** 1 / log₂ b, the depth of a balanced tree of fanout b.
- **Inclusion-proof size:** (b − 1) / log₂ b sibling hashes per unit of
  log₂ N, for a Merkle-style proof that one item is in a tree of N.
- **Copies to fill one node:** b(b − 1)/2 pointer copies when a node of b
  children is built one application at a time and partial applications are
  immutable values.
- **Minimum rules:** K, S, and one case branch per constructor: k + 2.

Gains from higher arity [argued]:

- **Shallower access.** Environments and data are trees of fanout k − 1. The
  arity is the base of the logarithm.
- **Fewer administrative steps.** At arity 3, S threads the argument through
  every application node; this is the overhead that `Tree.Expr.lam_copies`
  counts. Wider nodes allow a wide S that feeds a whole call at once, and
  spare shapes can hold primitives that avoid needless copying. Not
  quantified.
- **Denser nodes.** Most of the available density arrives by arity 4 or 5.

Costs of higher arity [argued]:

- **Building is quadratic in width**, since application is still one argument
  at a time.
- **Content addressing gets worse.** Inclusion proofs are smallest at arity 3,
  and wide nodes share less structure. This matters only if trees are hashed
  and shared; disp's notes suggest they are, but check.
- **The kernel grows:** at least k + 2 rules, the spare slots are design
  decisions, and a self-interpreter and a checker grow with them.
- **The search space grows**, from about 3ⁿ toward 4ⁿ programs of size n.

A reading for a language built on this, offered as an inference and nothing
stronger: arity 3 is the right *specification* (smallest rule set, exact fit,
smallest proofs, finest sharing), and higher arity is better treated as a
*runtime representation* under the same semantics, with chains of binary
nodes fused into wide ones. Theorems about meaning would be untouched; cost
theorems would shift by the simulation constant.

### Can an optimal arity be proved?

- **For a program: yes, in principle.** Fix one rule set per arity, a cost
  model that charges for width, and a compiler into each arity. The cost on an
  input is then one exact number per arity (this is what `Tree.EvalC.det`
  gives at arity 3), and the optimum is the smallest. [argued]
- **Illustration.** For a run dominated by lookups in a store of m items, one
  case step hands all b children to its branch, so a level costs about b
  applications plus a fixed overhead c:

      cost per lookup  ≈  (b + c) · log m / log b
      optimum where       b (ln b − 1) = c

  With c = 0 the optimum is b ≈ e: fanout 3 (arity 4) beats arity 3 by about
  5%, arity 5 ties with arity 3, and beyond that it gets worse. The value of c
  depends on the rule set, which has not been pinned down. [argued; the
  minimization is calculus]
- **A cost model that does not charge for width is useless here:** bigger
  steps always win and the optimum is infinite arity. [argued]
- **For a function: only case by case.** "The best arity for what this
  program computes" is a property of behaviour, so by Rice's theorem
  (`Tree.rice`) no program decides it; and by the classical speedup theorem
  some functions have no fastest program at any arity. [argued from standard
  results; the applicability of the speedup theorem was not checked in
  detail]
- Because all arities simulate each other within constants, this is a
  question about constants. Asymptotic complexity cannot see it; exact cost
  semantics can.

To make any of section 4 a theorem one would need to define the family in
Lean with a fixed rule set per arity, give each an exact cost relation, and
prove a compiler's cost formula. That is a new development alongside the
current one.


## 5. Two rule sets at arity 3

Both branch on the first child p of △ p y z.

| p | Jay's original | Triage form (the specification's; the one formalized) |
|---|---|---|
| leaf | y | y |
| stem x | y z (x z) | x z (y z) |
| fork w x | z w x | case on z: leaf → w; stem u → x u; fork u v → y u v |

- The second row differs only in argument order. The third row is the real
  difference: in the original, △(△wx)y hands its own parts to its argument,
  like a Church pair, and **y is discarded**; shape discrimination is not a
  rule but emerges from the three rules together. In the triage form,
  △(△wx)y *is* a case expression with branches w, x, y, and no field of any
  rule is unused.
- **Source check.** The original rules above were read from the documentation
  of `trlisp`, an implementation that follows Jay's book, and from the
  description of Jay's Coq library ("three evaluation rules, for leaves stems
  and forks"). They were **not** read from the book itself. Check them against
  *Reflective Programs in Tree Calculus* before printing them.
- The specification page says the triage rules were suggested by Johannes
  Bader as an alternative to the original rules. The `trlisp` documentation
  states that the two systems are equivalent. [read on those pages]
- What singles out the triage form: each rule is one structural principle
  (K discards the environment, S shares it, triage is the eliminator of the
  sum 1 + D + D×D). The checked theorems behind this reading are
  `TreeAlgebra.Poly.case_spec`, `Tree.app_definable` and
  `Tree.exact_correspondence`. This is a canonicity property, not a
  uniqueness theorem. [argued]
- Results about maps, types and the topos should carry over to the original
  rules; anything about specific trees, step counts or copy counts is
  particular to the triage form. [expected]

Sources for this section:
- https://treecalcul.us/specification/
- https://cljdoc.org/d/com.sagevisuals/trlisp/0
