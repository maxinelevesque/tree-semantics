# Where the checker accepts false statements, and what to do about it

> Historical study of disp at fe88a98 and 6f66d2a. See [revisions and scope](../../DISP.md).

*Draft for disp's maintainer, 14 October 2026. Follows up
[walker-head-gap.md](walker-head-gap.md).*

## In short

In the campaign on the kernel's walker (the sections up to "Options"), all
but one of the false statements disp accepted come from one thing: the walkers build stand-ins for unknown values, and the stand-ins are
ordinary trees that differ from the values they stand for. Anything that can
see the difference leaks. (The exception, row D below, is a separate slip in
the walker's eliminator branch.) The ways of seeing it are:

- reading a stand-in's shape, by triage or at the head of an applied fork;
- comparing it with native `tree_eq`;
- asking `is_neutral` about it;
- comparing it for tree identity;
- writing a stand-in's tree yourself.

`OEQ_PLAN.md` step 3 already lists most of these ways of seeing for
*hypotheses*. The findings say the list has to cover:

- every stand-in, not only hypotheses;
- both walkers (the value walker and the `form` walker);
- building stand-ins, not only reading them.

There are four ways to close it, which can be combined:

1. Guard every way of seeing, everywhere. This is cheap per guard, but the list
   is long.
2. Make derived stand-ins *faithful*: represent them by the real tree, with the
   hypothesis inside. Then, where every derived value has such a
   representation, only hypotheses and call answers need guarding, and those
   two can never be represented faithfully.
3. Make hypotheses opaque in the evaluator itself, together with whatever is
   derived from them.
4. Split by type, to win back what refusing loses.

The Lean side proves (1), (2) and (4) sound on a model. It also proves the core
of a symbolic machine, the one `STREAM_TYPES_PLAN.md` Part 3 plans for the
confirmer, which combines (3) and (4) (section "A proved symbolic machine"
below). "Proved" below means a Lean theorem about a model of the walker,
"observed" means a run of disp, and "argued" means neither.

## How we looked

The kernel campaign ran on `fe88a98`, the confirmer test (added later) on
`6f66d2a`, both with the TypeScript evaluator, in scratch copies; nothing was
pushed to disp. The confirmer's holes are of other kinds, and are not part of
the root cause below.

- **A read of the kernel.** Every place in `kernel.disp`, `types.disp`,
  `decision.disp` and the prelude that reads a value's shape or signature, and
  could be handed a stand-in, was looked at. 101 probes were run.
- **A differential tester.** 12,000 random functions `{h} => …` were run on each
  copy, unpatched and patched. For each one, the tester compared both walkers'
  answers on a `Nat` hypothesis (substituting back) with concrete evaluation at
  0, 1, 2, 3 and 5. Every candidate gap was then confirmed by a real
  declaration through the checker, together with a concrete instance showing it
  is false.
- **A Lean model of `walk_with`** with stand-ins, in `TreeCalculus/WalkModel.lean`.

Every reproducer below has been confirmed with well-formed types: an arrow, or
the three-argument `Pi Guard Nat (…)`.

## Findings

"fix4" is the walker guard from walker-head-gap.md: `is_symbolic` on the head
and on the argument, checked in `w_fork`'s fork branches.

| | example (in a module that opens the kernel prelude) | false because | unpatched | fix4 | known? |
|---|---|---|---|---|---|
| **A** value walker reads a stand-in's shape | `c : Nat -> Nat := {h} => t h (t (t t (t t t))) (t t t)` | `c zero` is a stem | accepted | rejected | new |
| | `c : Pi Guard Nat ({n} => Eq Nat (({h} => t h (t t (t t t)) (t t t)) n) zero) := {n} => refl` | the left side is `2` at `zero` | accepted | rejected | new |
| | `c : Nat -> Nat := {h} => t (t (pair_fst (nat_rec Nat h))) t h` | no `c n` is a Nat | accepted | rejected | new |
| | `c : Nat -> Nat := {h} => (triage false ({_} => false) ({l, _} => if (tree_eq l tree_eq_sig) { zero } else { false })) (tree_eq h)` | `c zero` is `false` | accepted | rejected | new |
| | `c : Bool -> Bool := {b} => t b false (t t t)` | `c false` is not a Bool | accepted | rejected | new |
| | `c : (Nat -> Nat) -> Nat := {f} => t (f zero) (t (t t (t t t))) (t t t)` (a call answer at the head) | `c ({_} => zero)` is not a Nat | accepted | rejected | new |
| **B** `form` walker decides `tree_eq` natively | `c : Pi Guard Nat ({n} => Eq Bool (tree_eq n 1) false) := {n} => refl` | `tree_eq 1 1` is true | accepted | accepted | yes: the "codomain lie", tests 583/846 |
| | `c : Pi Guard Nat ({n} => Eq Bool (tree_eq n (elim_id n)) false) := {n} => refl` | false at every `n` | accepted | accepted | same family |
| | `c : Pi Guard Nat ({n} => if (tree_eq n zero) { False } else { Tree }) := {n} => t` | at `zero` the type is `False` | accepted | accepted | same family |
| | the same with `Pi Guard Bool ({b} => Eq Bool (tree_eq b true) false)`, `Pi Guard (List Nat) ({xs} => Eq Bool (tree_eq xs []) false)`, `Pi Guard (Nat -> Nat) ({f} => Eq Bool (tree_eq (f zero) zero) false)` | each is false at `true`, `[]`, `{_} => zero` | accepted | accepted | same family |
| **B′** `form` walker answers `is_neutral h = true` | `c : Pi Guard Nat ({n} => Eq Bool (is_neutral n) true) := {n} => refl` | `is_neutral zero` is false | accepted | accepted | yes ("the neutrality spelling") |
| **C** forging | `c : Nat -> Nat := {n} => make_hyp Nat (pair (pair_snd (pair_snd (Nat -> Nat).tele)) (t t t n))` | `c n` is a neutral, not a Nat | accepted | accepted | new: gets past the stem-forge check |
| | `c : Pi Guard Nat ({n} => Eq Tree (tree_eq n) (wait tree_eq n)) := {n} => refl` | the two trees differ at every `n` | accepted | accepted | new |
| | `c : Pi Guard Nat ({n} => Eq Tree (nat_rec Nat n) (wait elim_stuck (pair (nat_rec Nat) (pair n [])))) := {n} => refl` | they differ at `zero` | accepted | accepted | new |
| **D** walker builds a different tree from the real one (a separate slip) | `c : Pi Guard Nat ({n} => Eq Tree (nat_rec Nat (t n)) (Nat.elim (nat_rec Nat) (t n))) := {n} => refl` | they differ at `zero` | accepted | accepted | new |

Notes on the rows:

- **A** also covers heads computed from the hypothesis (`elim_id h`, a
  `nat_rec` identity), a pending `tree_eq` at the head, and a stuck eliminator
  as a triage argument. walker-head-gap.md has those.
- **D** is in `walk_with`'s eliminator branch: `self (self (elim_raw f) f) x`
  passes the eliminator head where `fix elim` is meant. Partial eliminators
  built by the walker are then different trees from the real ones. They agree
  as functions, so only tree identity sees the difference.
- **One more trap, not a kernel bug.** `Pi Nat ({n} => …)`, with two arguments,
  is a partial application. As an annotation it is silently accepted, and it
  accepts anything: `junk : Pi Nat ({n} => Eq Nat n (succ n)) := {n} => refl`
  checks. It fooled both of us while testing. The checker should refuse an
  annotation that is not a type.

From the tester, on 11,000 functions, unpatched against fix4. "Mismatch" is
the harness's category for a walker answer that, with the hypothesis filled
in, gives a different result from concrete evaluation; it counts separately
results that are different trees but agree on its four probe arguments
("intensional"), which is not a proof that they are the same function.

- **Value walker:** 173 → 9 mismatches (all row D), and 40 → 28 intensional.
- **`form` walker:** 283 → 81 mismatches (rows B, B′, C and D), and 45 → 33
  intensional.
- **`Nat -> Nat` typings that are wrong:** 9 → 0.
- **Answers the guard newly refuses:**
  - 164 that were wrong;
  - 86 that happened to be right on the samples, either because a stand-in's
    shape coincided with the real one, or because of a K-discarded argument;
  - 12 that differed only intensionally.

On the 3,000 functions per copy made of raw tree terms only (no kernel
operations), the walker was compared with the Lean reference evaluator `runH`
(fuel 3,000). Where both answer, they agree: 437 of 437. The walker also
answers 220 more, through its identity shortcut; an unverified copy of the
reference with that shortcut matches all 220.

## The root cause, in terms of OEQ_PLAN

Step 3's forbidden set lists, for a hypothesis: structural comparison, the
neutrality reader, raw shape inspection, and forging. It leaves out applying,
projecting and eliminating, because those route rather than inspect. The
findings refine this in four ways.

1. **Routing makes stand-ins, and stand-ins get inspected (row A).** Both
   `tree_eq h` and `nat_rec Nat h` route, and each returns a stand-in.
   Inspecting that stand-in is as bad as inspecting `h`. So the forbidden set
   has to apply to every symbolic value the walker creates, not only to
   hypotheses. Alternatively, routing has to return something faithful (option
   2 below).
2. **Both walkers.** The value walker uses `minting_teq`, and is honest about
   `tree_eq` once it is guarded. The `form` walker (`walk_open`, through
   `GuardAt`'s `form`, kernel.disp:945) uses `native_teq` and
   `honest_is_neutral`. That is rows B and B′, which step 3 already measures.
   One policy should run both.
3. **Building, not only reading (row C).**
   - The stem-forge check does not catch a forged `make_hyp` whose history
     embeds the real hypothesis.
   - Every other stand-in can simply be written out by the user (`wait tree_eq n`).
   - Legitimacy has to come from something user code cannot build, not from
     content it can assemble.
4. **Identity is a way of seeing too (rows C and D).** `Eq Tree` between a
   stand-in and a real value compares encodings.

## Options

### 1. Guard every way of seeing, in both walkers

Extend the forbidden set as above and check it at every inspection site.

- **Proved:** the guarded walker is sound for every filling of the hypotheses
  and every meaning of the pending operations, given that the calls it records
  terminate (`Walk.guarded_sound`, `guarded_fill`). A walker that reads a
  hypothesis at the head is not, whatever the hypothesis's tree
  (`leaky_head_unsound`, and disp's `f` in `leaky_twoT_unsound`), and neither
  is one that reads a pending operation as a triage argument under a schematic
  tagged encoding (`leaky_op_unsound`, a counterexample in the model).
- **Observed:**
  - fix4 closes row A for about 1% more steps on `kernel.test.disp` (159.8M →
    161.6M), and the vitest suite still passes at 8 GB.
  - Putting the checks before the triage instead costs 15%, and runs out of
    heap at 8 GB.
  - A candidate for row B: let `walk_open` mint a `Teq` neutral where it now
    calls `native_teq` (`forming_teq := {_st, a, x} => make_hyp Bool (pair "Teq" (pair a x))`).
    It rejects rows B and the `if` variant, and flips pins 583 and 846 the
    intended way. But it breaks three `ask` tests on type hypotheses
    (kernel.test.disp 360, 362, 369), so it needs more thought.
- **Costs:**
  - every new primitive or shortcut is a new site to guard;
  - refusing loses truths that need case analysis. `c : Nat -> Nat := {h} => t h (t t (t t t)) (t t t)`
    is true but refused after fix4; unpatched disp accepted it for the wrong
    reason.

### 2. Faithful stand-ins

Represent a derived symbolic value by the real tree it stands for, with the
hypothesis inside, instead of a tagged `wait` tree.

- **Proved:**
  - Reading a stand-in is sound if it is faithful, meaning its tree, once the
    hypotheses are filled in, is its real value (`Walk.sound`,
    `Walk.faithful_sound`). The converse is not proved.
  - A hypothesis is never faithful, whatever tree it is: for every tree, `zero`
    or `succ zero` behaves differently at the head (`head_reads_encoding`,
    `hole_not_faithful`).
  - Answers of calls rooted at a hypothesis are never faithful either
    (`neu_not_faithful`).
  - For a pending operation whose sealed run on a hole finishes with a fork
    (a *template*), that run gives a faithful representation (`tmpl_faithful`).
    A walker that reads every templated stand-in, and refuses hypotheses, call
    answers and operations without a template, is sound (`redesign_sound`).
- **What it buys:**
  - Where every operation the walker defers has a template, the forbidden set
    shrinks back to what OEQ_PLAN already says: hypotheses (and their call
    answers).
  - Row A for derived values and the `wait tree_eq n` part of row C disappear,
    because there is no second encoding to read or forge. Row D does not: it
    is the eliminator branch passing the eliminator head where the fixed point
    is meant (`self (self (elim_raw f) f) x`, kernel.disp:454, against
    `(fix (pair_fst payload)) arg` at :337), and it needs that argument
    corrected whatever the representation.
  - It matches OEQ_PLAN's own distinction: routing returns real trees, and only
    inspecting a hypothesis is forbidden.
- **Evidence it is available:** the real `tree_eq zero` and
  `nat_rec Nat zero` are closures that contain their argument (observed). So
  the walker's `wait tree_eq h` and `wait elim_stuck …` could plausibly be the
  partial applications themselves, with a stand-in made only when a saturated
  operation would inspect `h`. This is argued, not checked in disp: a closure
  at `zero` is not yet a template, which needs a sealed run on an arbitrary
  hole that finishes with a fork.

### 3. Opaque hypotheses

Give hypotheses a node the native evaluator cannot read, and that user code
cannot build: triage, `tree_eq` and `is_leaf` on it suspend or fail.

- **What it buys:** direct inspection of a hypothesis (shape, native `tree_eq`,
  `is_leaf`) is impossible by construction, in both walkers. It does not by
  itself close rows A to C: a derived `wait tree_eq h` around an opaque `h` is
  still an ordinary fork that can be read or written out, and the `form`
  walker's `is_neutral` callback still answers truthfully. Derived values must
  be opaque or faithful too, and neutrality, comparison and provenance need
  defining for both walkers.
- **Cost:** an evaluator change, and a value outside tree calculus proper,
  which is a design cost in a language whose point is that everything is a
  tree.
- **Proved:** not modelled separately. Its semantics is the guarded walker of
  option 1.

### 4. Split by type

Where the walker would refuse to inspect a hypothesis of a data type, split it
into its constructors and check each case. For `Nat` that is `zero`, and
`succ n'` with a fresh `n'`.

- **Proved** (`TreeCalculus/SealingSplit.lean`):
  - each case is a uniform run;
  - every natural falls in exactly one case;
  - a function whose cases all answer naturals is `Nat -> Nat`;
  - `{h} => t h zero t` checks this way.
- **The price:** a cost per case, and free theorems only for relations that
  keep related values in the same case. That condition provably cannot be
  dropped.
- **Observed:** on the 3,000 generated raw-term functions per copy, wherever
  disp's walker refused, the Lean walkers found an answer: the sealed run
  alone in 5 cases per copy, and splitting, at fuel 400, in the other 2,302
  (unpatched) and 2,338 (fix4).
- **In disp:** this would be an `Elim` frame with the constructor arms. It
  combines with any of 1–3.

## A proved symbolic machine (added 14 October 2026)

`STREAM_TYPES_PLAN.md` Part 3 (at 6f66d2a) plans a symbolic machine for the
confirmer: `lib/machine.disp` over the confirmer's partly-known values, with a
`Need` state, and a run lemma stated as a bisimulation. The plan treats the
kernel's checker as a separate thing and does not say this machine will
replace `walk_with`; that is our suggestion, below. Its unknowns are not trees,
so they cannot be read, compared or forged as trees, and it splits on demand.
It is, *argued*, options 3 and 4 together. Its core is now built and proved in
Lean, and transliterated to disp (`docs/out/for-disp/symbolic/`).

- **`lib/machine.disp` computes disp's evaluator at its count.**
  `DispMachine.lean` is a transliteration of it, and `evalDisp_iff_reach`
  proves it finishes with `r` after exactly `k` counted steps iff the formal
  `EvalDisp f x r k` holds.
- **The symbolic machine.** `SymMachine.lean` runs the same machine on the
  confirmer's values (`Known`, typed symbols, `HalfStem`/`HalfFork`, neutral
  `App`). It stops with `Need s` where a rule reads a symbol's shape:
  - at the head of an applied fork;
  - at a triage argument;
  - at the K-discard, `kc` and C fast-path tests, which it keeps from
    `lib/machine.disp` (the confirmer's strict S drops them);
  - where a data symbol is in function position.

  Since 16 October it has two rules for function hypotheses, each with its
  case of the run lemma:
  - **the identity rule:** disp's identity `t (t t t) t` passes a symbol or a
    call answer through, unseen, in its one dispatch (the confirmer's
    shortcut);
  - **the K-discard call:** a function symbol met by the K-discard test with
    a second branch `t t u` is called on `u`, charged as disp charges it.

  What is proved about it:
  - **The run lemma**, in the plan's shape, per rule and then along the trace
    (`smStep_sim`, `smRun_evalDisp`). It is a forward, cost-preserving
    simulation: every instance runs to the instance of the answer, at the
    symbolic count plus the calls' cost, given answers for the calls. With no
    calls, every instance takes the same count.
  - **Exact splits.** Each typed instance falls in some branch (`split_cover`)
    and in only one (`split_unique`).
  - **Renaming invariance.** Every step commutes with renaming symbols that
    keeps arrows arrows (`smRun_rename`), which is the formal version of "no
    rule reads an unknown's encoding".
- **The search.** `SymSearch.lean`: for a stable check (what it accepts
  stays acceptable once the symbols are filled in; proved for the supplied
  `memV` at every code, `natV`, `boolV`, `eqV`), `Proved` holds for every
  typed member wherever disp's evaluator finishes, and outright when no call
  was made. `Refuted` names a member on which disp's evaluator gives a
  rejected answer. The checks have the confirmer's arrow rule: a call answer
  `h x`, with `h : D -> C`, is accepted at `C` when `x` is accepted at `D`. A
  member of `D -> C` is a partially correct function (on members of `D` where
  it finishes, it answers members of `C`), which is also what `Proved` says,
  so a proved function is a member (`checkClaim_mem`).
- **Function hypotheses, as disp compiles them.** `{f} => f t` on an
  `f : Nat -> Nat` symbol runs to the call answer `f t` in two dispatches.
  "`{f} => f t` maps every `f : Nat -> Nat` to a Nat" is proved, as partial
  correctness, and false higher-order claims stay `Open`
  (`dispApply_symbolic`, `higher_order_open`).
- **Your `f`, as disp compiles it.** The machine needs `h` after two
  dispatches (`disp_compiled_examples`). The K-discard test on `△ h 2` is where
  it stops; that is shown by evaluation, not stated in the theorem. After the
  split it refutes `∀ n, f n = zero` with the witness `zero`, and proves
  `f : Nat -> Nat`.
- **The disp code.** `symbolic.disp` (435 lines) and its 56 tests transliterate
  the Lean rule for rule. On 38,965 random comparisons before the new rules,
  and 18,000 after, the two agree exactly: states, functions applied to
  symbols, claims, searches, and `m_advance` against `DispMachine`, both as
  disp code and natively. A deliberately broken copy is caught every time (19
  mutants, seven of them in the new rules).

Not covered yet:

- **Function hypotheses applied to computed arguments.** The regression of 14
  October (no identity rule, no arrow rule) is fixed for the cases the
  confirmer handles through its shortcut. Not yet handled: a function symbol
  met by the K-discard test when the second branch is not a constant
  function, as in disp's `{f} => f (f t)` (`S I (S I (K t))`). There the
  concrete count depends on the filling by a whole sub-run, so the machine is
  stuck and the claim ends `Open`. The confirmer's strict S has no such test.
  A split of the function symbol into "written `t t w`" and "not" would close
  it in the same style. Also not handled: curried hypotheses applied twice.
- **The confirmer's other features:** induction tokens, normalizers and
  quotients, recognizers run on symbols, and grounding.
- **The kernel's typing machinery:** `Elim`/`Acc` frames, the `form` walker and
  `Eq` types, and the equation ledger. Rows B, B′ and C are claims the
  machine cannot yet state. It removes their mechanism (stand-ins that are trees) but
  checks only row A's kind of claim.
- **Codes:** only Nat, Bool, Tree and arrows.
- **The simulation is forward only.** With calls, `Proved` is partial
  correctness.

## Rows B, C and D in the model, and the machine run backwards (added 16 October 2026)

Two further Lean modules (`FormWalk.lean`, `SymReverse.lean`):

- **Row B, codomains.** In a model with a small universe of types and dependent
  products, forming a codomain by running the family on a hypothesis's tree,
  with a two-valued `tree_eq`, accepts a claim false at `zero` or `1`, for
  every choice of that tree (`native_unsound`). Forming it with the symbolic
  machine is sound (`symPi_sound`) and refutes both row-B examples at `zero`. A
  three-valued `tree_eq` on partly-known values (equal, different, undecided)
  is sound (`teqV_sound`).
- **Row C, forging.** When stand-ins are trees, any check of trees that accepts
  the identity at `A -> A` also accepts a forged constant function
  (`forge_dilemma`). On the symbolic machine, no program creates a symbol
  (`program_syms`).
- **Row D.** Passing the eliminator itself where its fixed point is meant
  builds a different tree at every argument, with the same behaviour (`rowD`).
- **Backwards.** Given answers for the calls, each symbolic step is matched by
  the concrete machine, or stops at a split or on a function value. A symbolic
  answer is each instance's only evaluation (`smRun_evalDisp_iff`). This is a
  conditional correspondence, not the bisimulation the plan states: a diverging
  call has no concrete counterpart.

The model's simplifications are listed in `FormWalk.lean`:

- the types form a small universe;
- `tree_eq` inside programs is a zero test;
- the family and the body are checked in one run;
- the hypothesis's encoding is schematic.

## Induction tokens and quotients in the machine (added 16 October 2026)

`SymInduction.lean` and `SymQuotient.lean` add the confirmer's other main
features to the proved machine:

- **Induction.** An induction hypothesis is licensed only on proper pieces of
  the input. A proved claim about a recursive function holds wherever it
  finishes, by well-founded induction on input size (`checkInd_sound`). Every
  `nat_rec` with its base in `c` and its step in `c -> c` maps naturals into
  `c` (`natRec_sound`).
- **Quotients.** Quotient codes judge at their base. Equality at a quotient
  compares normal forms (`sameAt_sound`); this is the fix for confirmer hole
  H1. Respect claims are proved by induction over the base, whatever the base
  (`checkResp_sound`); this is the fix for H6.
- **Refutations** of these claims are genuine (`checkIndV_refuted`,
  `checkEq_refuted`, `checkResp_refuted`). An earlier version refuted falsely
  in two places: at a function-typed codomain, and when the normalizer ran out
  of fuel. Both were found in review and fixed.
- **The disp version** gains the quotient code and the normalizer clause. It
  passes 92 tests and agrees with the Lean on 14,997 random comparisons; all
  33 deliberate mutations were caught.

## Closing the machine's gaps (added 16 October 2026)

Five further results, each in Lean. The first is now in the disp version too
(17 October 2026, `symbolic/`); the others are not:

- **The K split.** A function hypothesis met at the K-discard test is split
  into a constant function `K w` or a function known not to be one. With it,
  `{f} => f (f t)` on `f : Nat -> Nat` is proved (`dispTwice_nat`), and so is
  a curried hypothesis applied twice, `{f} => f t t` (`dispCurry_nat`).
- **Quotients, further.** A respect claim at a quotient codomain compares
  normal forms, and needs both to finish (`checkRespAt_sound`). Equality and
  membership claims over a quotient domain split along its base
  (`checkEqQ_sound`, `checkMemQ_sound`).
- **The induction search settles.** For a class of steps defined by their
  runs (one layer costs at most `B`; `L` constructor levels are inspected), the
  verdict at every depth above `L` and every fuel from `5B + 5` is the verdict
  at depth `L + 1` and the same fuel, and is never "out of depth" or "out of
  fuel" (`NatStructural.terminates`, `Structural.terminates`). A proof or a
  refutation persists at more depth and fuel. The verdict may still be `Open`,
  and an `Open` may change with more fuel. The class asks for
  no decrease on the recursive call; it certifies the search, not the
  recursion. Searching each `nat_rec` member separately does not work: a
  member whose step never finishes is out of fuel at every fuel, although its
  claim holds (`natRec_member_open`). The one schematic search does work.
- **A bisimulation.** Under one filling, a step that calls a function which
  never finishes waits forever. With that, the symbolic run is a stuttering
  bisimulation (in well-founded form) with the concrete machine, on runs that
  never get stuck. The concrete machine finishes with `R` exactly when the run
  reaches `Done` with instance `R`, and diverges exactly when the run is
  infinite (`instR_wfBisim`, `instR_result`, `instR_diverge`). This is the
  run lemma of STREAM_TYPES_PLAN Part 3, for one filling at a time; how it
  relates to the search over all branches is not proved.
- **Forming in two phases, and Elim frames.** In the model, forming the
  codomain first and then judging the body, as `walk_open_at` does, is sound
  (`twoPi_sound`, `twoPi_refuted`). A walker that meets an eliminator on a
  neutral pushes one `Elim` frame with the arms (`walker_push`). With the arms
  judged at the gate's types, the model eliminators for Bool and Nat land in
  the motive (`elimFrame_sound`). One finding: judging the Nat step only as
  partial correctness is unsound under K-discard (`natElim_partial_unsound`).
  The step skips a recursive call that never finishes and answers outside the
  motive. This is shown for the model eliminator. Checked against disp on
  17 October 2026 (`elim-partial/`): disp's compiled `Nat.elim` does skip the
  call (`elim_of Nat B 2 t divArm` answers `t`, outside `B 2 = False`). But
  disp's checker judges the step by running it on hypotheses `k` and `ih`,
  uniformly in `k`, so the vacuous cases that the model's judgement grants are
  not granted, and the hole is not reachable. The one variant that disp accepts
  goes through row B (a motive written with `tree_eq`), not through the
  K-discard.

## Progress, depth and the search, derived (added 17 October 2026)

Three results remove hypotheses from the ones above:

- **The search's branches are the run under a filling.** Each branch of the
  search that a typed filling follows is a prefix of the run under that
  filling (`branch_run`). At enough fuel and depth, the instance finishes with
  `R` exactly when that branch ends at an answered `Done` leaf with instance
  `R` (`branch_result`). It diverges exactly when every branch it follows ends
  out of fuel, out of depth, or at an unanswered call (`branch_diverge`). This
  is the bisimulation above plus a prefix statement; no relation on the search
  tree's nodes is called a bisimulation.
- **Never stuck is decided, not assumed.** If every leaf of the search tree is
  `Done`, the run under a typed filling never gets stuck, and the bisimulation
  applies (`neverStuck_of_stuckFree`, `instR_of_stuckFree`). For a claim whose
  instances all finish within `N` steps, depth above `24N + 14` leaves no
  branch out of depth (`checkClaim_noDepth`). A decided "no `Stuck` leaf"
  check then replaces `checkClaim_complete`'s hypotheses
  (`checkClaim_complete_bounded`). The S rule's copying does not break the
  bound, because a split replaces every copy of a symbol at once.
- **The type of an `Elim` frame is formed symbolically** (`FormWalk3`), by
  running the motive on the hypothesis symbol, and judging the frame against it
  is sound (`judgeFrame_sound`).

The disp version now has the K split and the curried arrow rule: 131 tests;
16,999 random comparisons with the Lean, 0 mismatches; 49 of 49 mutants caught
(`harness/symtest/results-2026-10-17/`).

## The confirmer as it is (added 14 October 2026)

An adversarial and differential test of `lib/tests/confirmer.test.disp`
(about 80 targeted probes, and 2,000 random claims checked against concrete
evaluation wherever it finished) found its core sound:

- the evaluator, the canonical constructors and the judges;
- the split tables, the depth cut-off and fuel;
- the induction licence and grounding.

Among the random claims, every refutation whose re-run finished was genuine.
Six holes are at the edges:

- quotient codomains and quotient domains;
- recognizers run on unknowns;
- streams;
- how codes are encoded.

The targeted probes found wrong refutations there (H1, H6). One hole (H4) is a
missing check that a claim's stream relation is the pattern it is documented to
be. Another, H2, contains a design question: which relation applies at an
undeclared recognizer. Five come with tested fixes. Details, reproducers and
the fixes are in `docs/out/for-disp/confirmer/`.

## Suggested order

1. **Now:** fix4, which is cheap and proved sound on the model. Also refuse
   annotations that are not types (the two-argument `Pi` trap).
2. **Next:**
   - a `form`-side `tree_eq` fix that keeps the `ask` tests;
   - `is_neutral` in `form`;
   - provenance for `make_hyp` that user code cannot reproduce;
   - row D: pass the fixed point, not the eliminator head, as `self`.
3. **Then the rethink (our suggestion):** the symbolic machine above as the
   checking walker. It is the plan's design for the confirmer, proved on its
   core, with options 3 and 4 built in. It now has an identity rule and an
   arrow rule, and the K split for the K-discard case (`{f} => f (f t)`). What
   remains is
   to extend it to the kernel's features (tokens, quotients, `Elim` frames, the
   ledger), with the run lemma's per-rule statement as the check for each new
   rule. Option 2 stays useful wherever the machine hands values back to
   ordinary trees.

## What is not covered

- **Native backends.** The kernel campaign ran only on the TypeScript
  evaluator. The symbolic-machine comparisons ran `lib/machine.disp` both as
  disp code and through the TypeScript evaluator's native `m_advance`
  intercept. The Rust backends were never run. The walker is disp code, but
  the native fast paths for `tree_eq` and the K-discard are in
  `src/core/tree.ts` and in Rust.
- **Hypothesis types.** The tester used a `Nat` hypothesis. Rows A and B were
  also checked on Bool, `List Nat` and function hypotheses, with the results
  in the table. Sums, dependent pairs and `Eq` hypotheses were not checked
  with well-formed types.
- **The Lean model's scope.** It covers the tree-calculus core of `walk_with`.
  It has no `Elim`/`Acc` machinery and no typing, and its pending-operation
  example uses a schematic encoding.
- **Reruns.** The harnesses are in `docs/out/for-disp/harness/` (recovered
  after a reboot cleared `/tmp`; the raw logs are lost) and the patches in
  `docs/out/for-disp/patches/`.
