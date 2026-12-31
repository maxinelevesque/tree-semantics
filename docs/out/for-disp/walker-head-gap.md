# The walker reads the encoding of its symbolic values

> Historical study of disp at fe88a98. See [revisions and scope](../../DISP.md).

*Draft for disp's maintainer, 13 October 2026; corrected 14 October 2026.
The follow-up, with everything the wider search found, is
[kernel-soundness-note.md](kernel-soundness-note.md).*

I found places where disp's checker accepts something false. The fix is small
and cheap, but I wanted you to have the reproducers and the reasoning together.

## What happens

On disp at [`fe88a98`](https://github.com/libdither/disp/blob/fe88a98/lib/kernel/kernel.disp#L435)
(the walker is the same at `d57cfcf`), a module that `open use`s
`lib/kernel/prelude.disp` and declares

```
f : Nat -> Nat := {h} => t h (t t (t t t)) (t t t)
f_is_zero : Pi Guard Nat ({n} => Eq Nat (f n) zero) := {n} => refl
```

type-checks (`defs: 2, tests: 233, passed: 233`). But `f zero` is `2`, and
`(Eq Nat (f zero) zero) refl` is `false`. Similarly

```
bad : Nat -> Nat := {h} => t h (t (t t (t t t))) (t t t)
```

is accepted although `bad zero` is `t(t(t)(t(t)(t)))`, a stem, and
`Nat (bad zero)` is `false`. The control `{h} => t (t t (t t t))` is rejected,
as it should be.

The false equation travels under a binder:

```
moved : Nat -> Point zero := {n} => eq_subst Nat (f n) zero ({w} => Point w) (f_is_zero n) (f n)
```

is accepted, and `moved zero` is `2`. A closed definition is caught, because it
is checked by running it: `bogus : Point zero := eq_subst Nat (f zero) zero ({w} => Point w) (f_is_zero zero) 2`
is rejected.

It is not only the hypothesis itself, and not only the head of a fork. Writing
`g_is_zero : Pi Guard Nat ({n} => Eq Nat (g n) zero) := {n} => refl` after each `g`
below, each pair is accepted while `g zero` is not `zero`:

```
-- a value computed from the hypothesis, at the head
g := {h} => { let hh := elim_id h
  t hh (t t (t t t)) (t t t) }
g := {h} => { let hh := nat_rec Nat h zero ({k, ih} => succ ih)
  t hh (t t (t t t)) (t t t) }
-- a pending tree_eq at the head
g := {h} => ({r} => if (tree_eq r tree_eq_sig) { zero } else { false }) (t (tree_eq h) zero t)
-- a pending tree_eq, and a stuck eliminator, as the argument of a triage
g := {h} => (triage false ({_} => false) ({l, _} => if (tree_eq l tree_eq_sig) { zero } else { false })) (tree_eq h)
g := {h} => (triage false ({_} => false) ({l, _} => if (tree_eq l elim_stuck_sig) { zero } else { false })) (nat_rec Nat h)
```

(`g : Nat -> Nat` in each.) I ran all of these with `npx tsx src/run.ts` on
the TypeScript evaluator (no native build), each snippet in a `use`d module as
`scripts/probe.sh` does, without `systemd-run`, since I am on macOS.

## Why

The walker runs `f` on a hypothesis `h`, and along the way builds other
symbolic values out of it: a stuck eliminator (`nat_rec Nat h` before its arms
are supplied is `wait elim_stuck …`), a pending `tree_eq` (`tree_eq h` is
`wait tree_eq h`), an open chain, an invalid value. Each is a `wait` tree, a
fork, and none of them is the tree that the value it stands for would be: the
real `tree_eq zero`, for instance, is a fork whose left child is a closure, not
`tree_eq_sig`.

Two places in `w_fork` read a shape. `t a y x` reads the shape of the head `a`
(leaf: K; stem: S; fork: triage on `x`), and that triage reads the shape of
`x`. The walker guards the second against a bare hypothesis
(`if (is_neutral x) { invalid x }`), guards it against none of the other
symbolic values, and guards the first against nothing. So it takes the branch
the stand-in's encoding selects. For `h` at the head that is the fork branch,
the branch a successor takes: with `x = t t t` it gives `y t t`, which is
`zero` for `y = t t (t t t)`, while the real `zero` gives `y`, which is `2`.

## A fix

Refuse when either place holds a symbolic value. Every symbolic value is a
fork, so the check is only needed in the fork branches:

```diff
+  let is_symbolic := {v} =>
+    or (or (is_neutral v) (is_invalid v)) (or (or (has_sig elim_stuck_sig v) (is_open_chain v)) (has_sig tree_eq_sig v))
   let w_fork := {self, a, b, x} =>
     (triage
       b
       ({c} => w_s self c b x)
       ({tc, td} =>
-        if (is_neutral x) { invalid x }
-        else { triage tc ({ci} => self td ci) ({l, r} => w_tfk self b l r) x })
+        if (is_symbolic a) { invalid a }
+        else { triage tc ({ci} => self td ci) ({l, r} => if (is_symbolic x) { invalid x } else { w_tfk self b l r }) x })
       a)
```

`is_symbolic` lists the stand-ins the walker creates. Fixed points
(`fix_sig`) and eliminator heads (`elim_sig`) are also `wait` trees, but they
are the values themselves, built by ordinary code, so reading them is fine.

What I checked, on `fe88a98` with this patch:

- All seven false statements above, and `moved`, are rejected; without the
  patch all are accepted. `{h} => succ h`, `{h} => t (t h t) zero t` (a real
  fork with `h` inside it at the head), `{h} => nat_rec Nat h zero ({k, ih} => succ (succ ih))`
  and `{h} => tree_eq h h` are still accepted as `Nat -> Nat` (or `Nat -> Bool`),
  and `Pi Guard Nat ({n} => Eq Bool (tree_eq n n) true)` by `refl`. The patch
  also rejects `f : Nat -> Nat` itself, which is true (`f zero = 2`, and
  `zero` on successors) but needs a case analysis; before the patch it was
  accepted for the wrong reason.
- `lib/kernel/kernel.test.disp` passes, 1082 of 1082, and
  `npx vitest run test/disp.test.ts` passes, all nine files, at the default
  `--max-old-space-size=8192`.
- Cost: `--stats` on `kernel.test.disp` goes from 159.8M steps to 161.6M
  (about 1%); unique nodes from 59.6M to 59.3M. The same checks placed before
  the triage on the head, rather than in its fork branch, cost 184.3M steps
  (15%), and a head-only `is_neutral` check 173.6M; with either of those the
  vitest suite runs out of heap at 8192.

A correction: an earlier version of this note wrote the dependent types as
`Pi Nat ({n} => …)`. `Pi` takes three arguments, and that two-argument form is
a partial application that, used as an annotation, accepts anything (so
`Pi Nat ({n} => Eq Nat n (succ n))` checks too). Every statement here has been
rerun with `Pi Guard Nat`, with the same verdicts; the control
`add n zero = n` that this note used to list is not in fact accepted and is
removed.

## Open points

- `is_symbolic` comes from reading the kernel's `wait` markers; you will know
  whether anything else the walker builds stands for a value it is not.
- Refusing is sound but loses programs that are true by case analysis:
  `{h} => t h zero t` returns `zero` on every Nat and is rejected, today too.
  The alternative is to split `h` by its type's constructors and check each
  case (for Nat: `h = zero`, and `h = succ n'` with a fresh `n'`). I have now
  proved on a model that this works (below). In disp it would mean building an
  `Elim` frame with the constructor arms; the existing fallback for a neutral
  argument, `self x (Acc f)`, observes the argument through its type's
  observation rows, and `Nat` has none.
- Splitting has a price worth knowing before choosing it: a sealed run that
  succeeds without splitting stands for every input at one cost and is
  parametric for every relation; a split run has a cost per case and is
  parametric only for relations that keep related values in the same case.

## Where this came from

I have been proving things about tree calculus and disp's evaluator in Lean
([tree-semantics](https://github.com/maxinelevesque/tree-semantics)). There,
evaluators on trees with hypotheses are proved sound: a run they find stands
for the run on every way of filling the hypotheses in (for `runH` below), on
every filling whose recorded calls answer (`runN`), or on every filling that
meets the recorded assumptions of a branch and whose calls answer (`runA`).
The one for hypotheses that are only passed around (`runH`) refuses to apply a
hypothesis, triage on one, put one at the head of an applied fork, or run the
K-discard test on a value headed by one. The one for hypotheses that may be
called (`runN`) records calls instead of refusing them, treats the answers of
calls like hypotheses, and keeps the other refusals. A third (`runA`) splits
into cases at the K-discard test, recording an assumption, and still refuses
triage on a hypothesis and a hypothesis at the head of an applied fork. Your
walker records calls and refuses triage on a bare hypothesis; its own S rule
(`w_s`) runs both branches without the K-discard, while applications with no
hypotheses in them go to the evaluator, which keeps the K-discard but has
nothing symbolic to test. What was missing is the rest of the list: the head
of an applied fork, and every symbolic value, not only the bare hypothesis (the
answers of calls are symbolic in `runN` for the same reason your stuck
eliminators are).

Two results added since, in `TreeCalculus/SealingSplit.lean`:

- No tree can stand in for a Nat hypothesis at the head (`head_reads_encoding`):
  for every tree, `zero` or `succ zero` answers there while the tree does not
  answer the same. For a fork, as in disp, the head answers as a successor does
  (`fork_encoding_unsound`).
- Splitting by the type instead of refusing is sound for hypotheses of data
  type: each case is a sealed run that stands for all its instances at one
  cost; when the split finishes (it need not), every natural falls in exactly
  one case, and a function whose cases all answer naturals is `Nat -> Nat`
  (`runS_complete_fill`, `checkNat_sound`). `{h} => t h zero t` checks this
  way; split by raw tree shapes instead of by the type, it does not finish.
  For one Nat hole and a depth-one split, parametricity across cases needs the
  relation to keep related values in the same case, the results then being related through the predecessors in the
  successor case, and that condition cannot be dropped (`split_agree_needed`).
  This covers hypotheses that are passed around and inspected, not the answers
  of calls.
