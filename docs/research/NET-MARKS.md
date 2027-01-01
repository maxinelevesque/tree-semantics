# Which cell did the last step produce?

[Two diagrams](EXAMPLES.md#why-can-two-failed-inverse-tests-have-different-outcomes) · [Interaction nets](IN.md) · [Experiment source](../../experiments/TreeCalculus/IxRevSalNetMarks.lean)

Two different rewrites end at the same graph. Each creates a cell called `f`. Do the histories point to the same `f`, or did each step create a different one?

Imagine coloring the new `f` blue and an earlier `f` in the argument orange. We will change the labels in the written outputs and follow the wires. Restoring the original labels gives the ordinary outputs again.

## When two histories share a cell

Read `z = f(x)` as a wire named `z` attached to a cell whose other end is named `x`. A second equation `x = e` connects that end to a terminal cell. We can remove the intermediate name and write `z = f(e)`. This change of description is called **indirection**.

In the two-rule example, the first rule, called the cap, produces `z = blue(e)` directly. The second, called the stem, produces `z = blue(x)` and `x = e`. Removing the intermediate wire leaves the same colored graph. Both histories place their new `f` in the same position.

**Now ask where the terminal cell came from.** The cap creates the `e` as well. The stem finds it in its input. Marking the new terminal too makes the histories distinguishable, even though they share the new `f`. This is the point of `cap_full_marks`. Different sets of newly produced cells can overlap.

## When two histories produce different cells

In the single-rule example, the final connection has two cells. Here `w` is the wire at the boundary. Take the left and right branches in the [diagram](EXAMPLES.md#why-can-two-failed-inverse-tests-have-different-outcomes) in the following order.

| Branch before the last step | After removing the intermediate wire |
| --- | --- |
| Left, `arm true` with `k(f(e)) = l(w)` | `orange(e) = blue(w)` |
| Right, `arm false` with `k(f(w)) = l(e)` | `orange(w) = blue(e)` |

The sides of an equation can trade places. With both colors replaced by `f`, the rows describe the same graph. With colors visible, the cell attached to `e` changes.

Try assigning a Boolean value to each wire. Let blue always give true, orange pass through the value of its child and `e` give false. An equation requires the same value on both sides.

- The left branch requires false to equal true. No assignment works.
- The right branch works if `w` is true.

[Wire.soluble_iff](../../experiments/TreeCalculus/IxRevSalNetWireValue.lean) proves that renaming bound wires, reordering equations and inserting or removing intermediate wires preserve the existence of an assignment. So no sequence of those changes identifies the two colored rows. This reuses the wire test that distinguished the starting branches. Blue and orange use the existing unary symbols `k` and `l`. Those symbols can interact in the original rules. The color comparison never fires that interaction.

## Could a count explain this?

Give each kind of cell any fixed nonnegative integer weight and add up the weights. The theorem `marks_same_counts` proves the two marked outputs of the single-rule example always have equal totals, even after independent changes of presentation. The test above can still tell them apart.

A smaller check adds an unused `f(e)` to the interface of both outputs. The comparisons of the marked `f` cells survive. This is expected because the Boolean test reads only the equations. We have not replayed the whole computation in every larger graph.

## Finding a common starting point

Here is a way to **verify a proposed reconstruction**. Write the final graph so the two complete outputs appear in separate groups of equations. Replacing just one group by its original pair must recover one branch, and replacing the other must recover the other branch. These comparisons allow changes of wire names and indirection.

The usual final description of the single-rule example has just one equation. Splitting its wires lets us display both groups together. In this display `x` and `y` are fresh, and `z` joins the groups.

```text
group 1       z = f(x)     w = x
group 2       z = f(y)     e = y
```

Eliminating the three internal names gives `f(w) = f(e)`. The theorem `square_separate` checks both intermediate graphs too.

The hard part is finding that display. It already specifies the equations of the candidate predecessor. Given well-formed endpoints and the rule and freshness conditions in `Separate`, [Separate.square](../../experiments/TreeCalculus/IxRevSalNetMarks.lean) derives its [well-formedness](../../TreeCalculus/IxRevSalCount.lean) and lifts the [four textual steps](../../TreeCalculus/IxRevSalOccurrences.lean) to graph classes. It concerns the given endpoints. It does not recover the identity of an arbitrary pair of executions. The two-rule example cannot admit such a display because even its first branch has no incoming step.

**Open question.** For a literally reversible table in which every rule produces at least one cell, suppose the sets of cells produced by the two last steps are disjoint. Can we always expose both complete outputs together? The two color tests above are specific to these examples. We still need a general way to follow individual cells through changes of presentation. [Discuss the problem](https://github.com/maxinelevesque/tree-semantics/issues/1)
