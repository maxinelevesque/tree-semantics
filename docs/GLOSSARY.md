# Terms used in this project

[First tree program](START.md) · [Research by subject](research/README.md) · [Evidence](STATE.md)

## Where to learn the vocabulary

| If you encounter… | Start with |
| --- | --- |
| Leaf, stem, fork, application, K, S, triage | [The rule card](learn/application.md) |
| Set, relation, quantifier, induction, derivation | [Reading a mathematical claim](learn/proofs.md) |
| Term, reduction, normal form, confluence, divergence | [Comparing evaluators](learn/evaluation.md) |
| Numeral graph, closure, bracket abstraction, partial recursion | [Writing programs](learn/programs.md) |
| Behaviour, intensional observation, context | [A probe that reads code](learn/equality.md) |
| Partial equivalence relation (PER), code type, dependent function | [Types](learn/types.md) |
| Fixed point, later, productivity | [Recursion](learn/recursion.md) |
| Work, span, copying, usage, strictness | [Scheduling](learn/cost.md) |
| Bottom, adequacy, tree algebra, theory | [Models](learn/models.md) |
| Realizer, predicate, assembly, category, tripos, topos | [Computation as evidence](learn/realizability.md) |
| Sealing, filling, symbolic execution | [Unknown inputs](learn/symbolic.md) |
| Bounded provability, FairBot, Löb | [Proof budgets](learn/evidence.md) |
| Active pair, principal port, causal order | [Graph execution](learn/nets.md) |
| Amplitude, relative phase, adjoint | [Measurement](learn/quantum.md) |

## Programs and proofs

**Tree calculus** uses trees for both instructions and values. **Application** runs one tree on another. **Evaluation** relates the program, input and result. [Try two rules](START.md#run-it-by-hand).

**Lean** is the language used here to define mathematical objects and check proofs. A **declaration** is a named definition, theorem or other entry in Lean. A **module** usually corresponds to one Lean file. **Mathlib** is a library of mathematics for Lean.

**Host and object.** Lean is the host in which we describe a smaller language or proof system, the object of study. A Lean proof that an algorithm accepts a certificate and a program in the smaller language that checks it are different results. [Internal checking](research/item07.md)

**Judgement, derivation and checker.** A judgement is a claim made under specific assumptions. A derivation gives the steps justifying it. A checker tests the supplied steps. If they fail, there may still be a different proof. A **certificate** is evidence submitted for a particular check. [Example](research/N3.md)

**Reflection** lets a system represent and reason about its own programs or proofs. An **oracle** is a designated operation a program can query. Which questions it can answer and what a query costs depend on the model. [Oracle programs](research/item10.md)

## Costs

| Measure | What gets counted | What still needs a separate argument |
| --- | --- | --- |
| Evaluation cost (`EvalC`) | Uses of formal evaluation rules | Elapsed time on a computer |
| Fuel | Allowance for a bounded computation, sometimes recursion depth | Total work across branches |
| Proof size | Symbols or nodes under a stated representation | Work spent looking for the proof |
| Search work | Candidate generation and checks included in the model | Size of the accepted proof |
| Credit | Charges the protocol deducts from a balance | Implementation cost of enforcing the policy |
| Compiler weight | A measure assigned to program syntax | Steps taken by the resulting program |
| Serialized size | Units in an encoding, such as bits | Size after decoding |
| Allocation | Cumulative storage acquired | How much remains live at once |
| Peak live space | Largest simultaneous live footprint under a storage policy | Memory in bytes without a layout and unit size |

A **grade** is a bound assigned by a checker. A degree describes growth as input size changes. A large upper bound alone cannot show that an execution needs that much work. [Resource bounds](research/item11.md)

## Networks and change

**Agent** means a program with a state and a rule for responding. A **capability** is an operation that the state allows it to use. An **observation** is the part of the behavior we choose to compare. Two agents can answer the same queries while storing different states. [Network definitions](research/N0.md)

A **presentation** lists the sorts, operations and laws of a theory. A **migration** translates between presentations. A **generalized algebraic theory (GAT)** lets later declarations depend on earlier ones. A **telescope** lists assumptions in dependency order. **Arity** is the number of arguments an operation expects. [Changing languages](research/N3.md)

## Rewriting and quantum examples

An **interaction net** is a graph of cells joined by wires. A rule replaces a connected pair. A **representative** is one way of writing the graph. A **quotient** treats descriptions related by specified changes, such as renaming an internal wire, as the same object. [Two paths to one graph](research/IN.md)

An **amplitude** is a number whose squared magnitude gives a measurement probability. Its **phase** affects how it combines with other amplitudes. A **sector** is a designated part of the state space, such as the outcomes recording failure. A **unitary** transformation preserves inner products. Its **adjoint** reverses it. [Interference example](research/item12.md)
