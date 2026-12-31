# Conformance tests for disp's evaluator

> These are historical conformance results at the stated disp commit, not a current all-evaluator test claim. See [the build instructions](../docs/BUILDING.md) and [disp revisions](../docs/DISP.md).

Two files of test vectors for disp's eager evaluator, with the memo off. Each
vector says: apply `f` to `x`; the result should be `result`, and
`counters.steps` should be `steps` (`src/core/tree.ts`). Trees are written in
disp's syntax, `t` for `△`.

| File | What | How it is checked |
|---|---|---|
| `disp-vectors.json` | 10 hand-picked vectors: K, S, triage, the K-literal shortcut, the C fast-path, the K-discard of a divergent branch, a recursive count-down through the fixed point | each one by Lean's kernel (`vectors_ok`, `vectors_sound` in `TreeCalculus/Reference.lean`) |
| `disp-random.json` | 6,132 pseudo-random pairs, 132 of them runs of 20 to 62 steps | by the verified evaluator `runDisp`, run as compiled code (`evalDisp_iff_run` proves it equals the formal count) |

Regenerate them with

    lake build
    lake env lean tests/DispVectors.lean   > tests/disp-vectors.json
    lake env lean tests/RandomVectors.lean > tests/disp-random.json

Run them against disp (Node 22.7 or later, tested on 24.1; nothing to install,
since `src/core/tree.ts` imports nothing):

    node --experimental-transform-types tests/run-against-disp.ts \
      <disp>/src/core/tree.ts tests/disp-vectors.json

Result on 10 October 2026, against disp at `d57cfcf`: 10 of 10 and 6,132 of
6,132 pass, results and step counts. A harness fed two deliberately wrong
vectors reports exactly those two as failures.
