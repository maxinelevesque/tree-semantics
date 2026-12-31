# Research questions in tree calculus

**[Start with five worked examples](EXAMPLES.md)** or pick a question below. Each topic describes the evidence, its limits and the next test.

This program studies how tree programs compute, reason about their own code and change through interaction. The questions below describe the research directions. Follow a topic to its library sources, scope, limitations and experimental continuations. See [how to read the evidence](../STATE.md) and the [machine-readable catalog](catalog.json).

A recurring distinction is between a mathematical description of what a program should do and the cost of a program that actually does it. For example, two computations can produce the same small tree while using very different amounts of temporary storage.

## Agents that check and change their own programs

- **[Item01](item01.md) · Delegation.** Which earlier checks can an agent reuse when it changes the procedure that will make future decisions?
- **[Item02](item02.md) · Mutual change.** Can agents using different reasoning systems accept each other's evidence and still perform a shared task?
- **[Item03](item03.md) · Proof budgets.** How does a fixed budget change the behavior of programs that search for proofs about one another?
- **[Item04](item04.md) · Shared recursion.** When does sharing a repeated computation save work, and how much storage does the implementation need at its busiest point?
- **[Item05](item05.md) · Incremental proof search.** Which search results can survive a change to the underlying theory, and which need to be checked again?
- **[Item06](item06.md) · Programs that inspect their code.** When does the cost of transforming and installing a program pay for itself over repeated queries?

## Limits of checking and computation

- **[Item07](item07.md) · Internal checking.** What can a reasoning system prove about the particular checker it runs?
- **[Item08](item08.md) · Adaptive decisions.** Where does simulation alone fail, and how does access to checked evidence or retained state change that boundary?
- **[Item09](item09.md) · Safe refusal.** Can a program afford to certify a successor whose safety depends on rejecting a proposal?
- **[Item10](item10.md) · Oracles.** Which computations can move between representations, and what changes when an oracle becomes available?
- **[Item11](item11.md) · Reflective computation.** What time, output and memory bounds survive compilation when programs run certified code in their own language?
- **[Item12](item12.md) · Quantum control.** How can branches with different evaluation times be synchronized without losing coherence?

## Networks

- **[N0](N0.md) · Common definitions.** What counts as an agent, a message, an update and a resource charge?
- **[N1](N1.md) · Local and global agreement.** If neighboring agents agree, what can still go wrong around a cycle?
- **[N2](N2.md) · Constructive tests.** Can a finite network produce a compatible assignment or evidence that one cannot exist?
- **[N3](N3.md) · Changing languages.** Which laws survive a change in the way agents express their reasoning?
- **[N4](N4.md) · Communication.** What can a receiver establish from a delivered message?
- **[N5](N5.md) · Learning from a message.** Can a receiver check, install and use a new operation within a stated budget?

## Interaction nets

- **[IN](IN.md) · Evaluation on nets.** How do reduction order, sharing, parallel execution and reversibility affect the result and cost of evaluating a tree program?

## Where to contribute

A good first contribution starts from one of the following comparisons. Each topic page links the existing definitions and states the limit that a new result would move.

- **Evidence and decisions.** Start with [two checked messages](N5.md). Can a receiver accept unfamiliar content without knowing the answer in advance [in an adaptive episode](item08.md)? Can it recognize a stale message after a second installation?
- **Work and memory.** Use [incremental proof search](item05.md) as a workload for the [heap reader](item04.md). Keep the input stream and outputs fixed while comparing total work, allocation and live storage.
- **Reversible computation.** Follow a single cell through the [two inverse peaks](IN.md), or follow a failure amplitude through [two coherent stages](item12.md). Specify which information the observer can still access.
