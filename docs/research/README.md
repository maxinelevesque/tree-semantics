# Research by subject

[Handbook](../README.md) · [Selected results](../RESULTS.md#selected-extensions) · [Five worked examples](EXAMPLES.md) · [Glossary](../GLOSSARY.md)

These investigations extend the five parts of the handbook. Each page links back to a prerequisite lesson and identifies what remains open. The [catalog](catalog.json) gives stable identifiers and source paths.

## Programs, time and memory

[Part III](../README.md#recursion-and-cost) explains how changing the evaluator changes what counts as work.

- [When is it worth replacing a program?](item06.md) Compare installation cost with savings on later queries.
- [When can a search reuse old work?](item05.md) Keep useful proofs while the underlying assumptions change.
- [How much memory does sharing save?](item04.md) Follow stored values from input to output and count what stays live.
- [Can a program check its own resource bounds?](item11.md) Separate predicted growth from the work and space actually used.
- [What changes when a program can ask an oracle?](item10.md) Compare the cost of a query with the cost of implementing the answer.

## Proofs and decisions

[Part IV](../README.md#checking-and-proofs) separates the cost of a proof from the work of finding it.

- [Can a program safely delegate a decision?](item01.md) Follow a commitment through several changes of procedure.
- [What fits in a proof budget?](item03.md) See why one expensive proof can hide a cheaper alternative.
- [What can a checker prove about itself?](item07.md) Distinguish an outside proof from one the system can express internally.
- [How much evidence does a refusal need?](item09.md) Locate the first budget that permits a safety proof.
- [How can a decision adapt to a reply?](item08.md) Compare a known answer with evidence learned during an exchange.

## Agents, messages and networks

Combine [observation in Part I](../learn/equality.md) with [evidence in Part IV](../learn/evidence.md). What can one participant infer from another’s message?

- [What counts as the same behavior?](N0.md) Choose what an observer can see before comparing two agents.
- [Can local agreements conflict around a cycle?](N1.md) Try to satisfy three constraints at once.
- [Can a network explain why a test stopped?](N2.md) Separate lack of credit from a failed condition.
- [Can different proof systems cooperate?](item02.md) Trace a request through three participants who translate and check it.
- [Can a proof survive a change of language?](N3.md) See why a rejected proof can still have a true conclusion.
- [What does receiving a message establish?](N4.md) An open question about what evidence travels with a message.
- [Can a message change what a receiver does?](N5.md) Install two different policies and compare their answers to the same call.

## Graphs and reversible computation

Start with [forward execution in Part V](../learn/nets.md) or the [phase and measurement extension](../learn/quantum.md).

- [Can two rewrites be undone together?](IN.md) Compare two graphs with competing explanations for the last step.
- [Can two transformations with identical probabilities be told apart?](item12.md) Recombine the outcomes before measuring.

[Open problems](https://github.com/maxinelevesque/tree-semantics/issues) · [Contributor guide](../../CONTRIBUTING.md)
