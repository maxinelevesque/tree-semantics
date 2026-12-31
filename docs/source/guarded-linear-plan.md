# Plan: a follow-up preprint on recursion and resources for scheduling

Status, 10 October 2026: the Löb half is formalized (`TreeCalculus/Guarded.lean`);
the linear half is formalized in five modules: work and span
(`Parallel.lean`), usage grades (`Usage.lean`), essential copies
(`Essential.lean`), the compiler that joins them (`Lowering.lean`) and
speculation under strictness certificates (`Strictness.lean`), strictness from
usage intervals (`Relevance.lean`), cost graphs and Brent's bound
(`Schedule.lean`) and disp's exact step count (`Disp.lean`); then total
recursion (`Total.lean`), reference implementations (`Reference.lean`),
relational Löb (`Relational.lean`) and general grades (`Graded.lean`); see
`CHANGES.md`. A first draft of the write-up is in
`docs/out/preprint-scheduling/` (10 October 2026). The write-up is an
arXiv-format preprint, built like `docs/out/preprint/` (same preamble, `\lean{}`
links through `gen_leanindex.py`, a `check_names.lean` compiled before release).
Nothing is to be posted or sent without Maxine's decision.

## Why this paper

disp's maintainer wants to schedule reduction across CPUs from type
information. disp's design (`RUST_IC_NET_DESIGN.md` §7, `research/OPTIMIZER.typ`
§4) carries a graded function type `(x :_{s,c} A) -> B`: the strictness grade
`s` decides which demands are seeded in parallel, the usage grade `c` decides
which duplicator the net uses. Each grade is a soundness claim. This paper
proves what can be proved of them over the tree semantics, starting with
recursion, which disp's prelude marks as open (`lib/prelude.disp:124`, "the
honest FUNCTION-space type for fix still needs the totality story").

## Part I: recursion (checked)

| Claim | Lean |
|---|---|
| Step-indexed types over trees, indexed by `EvalC` cost; `▷`; dependent `Π` in which a call spends its cost | `SType`, `SType.later`, `SType.pi` |
| One closed fixed-point combinator shaped like disp's `fix`; its call costs strictly more than the call it unfolds to | `fixT`, `fixT_eval`, `fixT_unfold`, `fixT_fold` |
| Löb in the model: `▷T → T` gives `T` for dependent function types | `slob`, `slob_le` |
| For function types the `▷` can be dropped: the unfolding pays | `slob_now_le` |
| An inductive judgement with dependent functions, `▷`, later application and a `fix` rule; every rule sound | `GTyped`, `GTyped.sound` |
| What a closed derivation guarantees: partial correctness | `GTyped.adequate`, `GTyped.partial_correct`, `pi_ofPred_iff` |
| The earlier `Tree.lob` is the instance with constant predicates | `approx_iff_pi`, `lob_of_slob` |
| No Löb rule for total types (earlier result, still the boundary) | `Tree.lob_total_fails` |

Points the prose must get right:

- This is **partial correctness**. It types `fix`; it does not give disp its
  "totality story". Say so in the abstract.
- `slob_now_le` makes the `▷` look redundant for functions. The paper should
  explain why (in a call-by-value cost model every call is a guard) and say
  where `▷` is still needed: guarded recursive data, and any cost unit in
  which unfolding is free.
- The cost is `EvalC` (seven step kinds, strict S). disp counts K, S and
  triage only and discards with K (`EvalD`, `EvalDC` in `Eager.lean`). Either
  port `fixT_unfold` and the model to `EvalDC` before writing, or state the
  gap.
- Relate to step-indexing and guarded recursion in the literature; verify each
  attribution against the source before citing, as `STATE.md` §8 requires.

## Part II: resources

### Layer 1: work and span (checked)

| Claim | Lean |
|---|---|
| Evaluation with work, span and copies; work is `EvalC`'s cost, copies are `EvalS`'s | `EvalP`, `EvalP.evalC`, `EvalC.evalP`, `EvalP.evalS`, `EvalP.det` |
| Work ≤ (copies + 1) × span; no copies, no parallelism | `EvalP.work_le`, `EvalP.span_eq_work`, `parallelism_bound` |
| A compiled closure keeps its body's span up to the body's height | `Expr.EvP`, `Expr.lam_span` |

The headline for the paper: in tree calculus the rule that copies and the
rule that offers parallelism are the same rule, so parallelism is paid for in
copies.

### Why the S count is not the linearity measure

A tree applied to an argument does one of five things: build a value (leaf,
stem), discard the argument (K), copy it (S) or inspect it (triage). So a
closure that computes anything without inspecting its argument must copy it,
and `lam_copies` counts those copies. Most are routing: one branch ignores the
argument, and these are the copies that buy parallelism. Only copies whose
two branches both depend on the argument duplicate data.

### Layer 2a: usage grades at the source (checked)

| Claim | Lean |
|---|---|
| A call-by-value language with closures, a heap and a log of reads; grades `0 ≤ 1 ≤ ω`; a QTT-style judgement, sound | `Usage.Tm`, `Usage.Ev`, `Usage.Gr`, `Usage.UTyped`, `Usage.UTyped.sound` |
| Each input is read at most as often as its grade allows, counting reads by closures however often called | `Usage.inputs_bounded` |
| A captured input read through a closure called twice cannot have grade 1 | `Usage.callTwice_reads_twice`, `Usage.twice_not_linear` |

### Layer 2b: essential copies in the substrate (checked)

| Claim | Lean |
|---|---|
| Essential copies: S steps where neither branch ignores the argument; among the copies | `Ignores`, `EvalE`, `EvalE.le_copies` |
| Bracket abstraction with the triage identity adds one essential copy per application node that uses the variable on both sides; none if the variable is used at most once | `Expr.lamA`, `Expr.lamA_ecopies`, `Expr.ecopies_affine`, `Expr.lamA_spec` |

### Layer 2c: the link (checked)

| Claim | Lean |
|---|---|
| A compiler from the graded language to trees, correct for the heap semantics | `Usage.tr`, `Usage.Sim`, `Usage.tr_sim` |
| Grades bound occurrences; a λ of grade ≤ 1 compiles to a closure with no essential copy | `Usage.UTyped.occ_le`, `Usage.lam_routes_only`, `Usage.graded_closure`, `Usage.twoUses_copies` |

The per-closure statement and the global one fit together: a closure's own
copies are routing when its grade is at most 1 (2b, 2c), and copies of a
closure made elsewhere happen at the binder of an ω variable, which
`inputs_bounded` (2a) rules out for an input of grade 1. The paper should say
that "routing copies are free" assumes a net that simplifies a duplicator
with an erased side.

### Layer 3: strictness (checked)

| Claim | Lean |
|---|---|
| Evaluation of disp's K-discard semantics under a speculation schedule, with work and span; computes what `EvalD` computes | `EvalSp`, `EvalSp.evalD`, `EvalSp.span_le_work` |
| With a correct certificate, speculation adds no divergence and no work (work is exactly `EvalDC`) | `CertOK`, `evalSp_of_evalDC`, `EvalSp.evalDC` |
| More correct speculation never lengthens the span | `EvalSp.span_antitone` |
| Speculating everywhere can hang on a program disp finishes | `speculation_can_diverge` |
| A function whose results are never forks is safe to speculate past | `rangeCert`, `certOK_of_range`, `returnsData_ok` |

Certificates now see the argument (`c x y z`), so they can rely on its type.

### Layer 3b: strictness from usage (checked)

| Claim | Lean |
|---|---|
| Usage intervals `[lo, hi]`; forgetting `lo` gives layer 2a | `Usage.ITy`, `Usage.ITyped`, `Usage.ITyped.toU`, `Usage.ITyped.inputs_bounded` |
| Typed programs compute typed values on disp's evaluator; `lo ≥ 1` values are never constant functions | `Expr.EvK`, `Expr.lamA_evalD_conv`, `Usage.TV`, `Usage.ITyped.tv` |
| The certificate "function position has `lo ≥ 1`, argument well typed" is correct; speculation there is free | `Usage.relCert`, `Usage.relCert_ok`, `Usage.relevant_speculation`, `Usage.compiled_node_certified` |

The headline: the strictness bit is the lower end of the usage grade. This
is disp's "one coeffect pair drives scheduler + sharing + GC", as a theorem.

### Layer 3c: disp's units and Brent's bound (checked)

| Claim | Lean |
|---|---|
| disp's step count exactly (memo off), with the K-literal shortcut and C fast-path of its S rule | `EvalDisp`, `EvalDisp.det`, `EvalDisp.le_evalDC` |
| Series-parallel cost graphs; work ≤ (forks + 1) × span; greedy scheduling within `work/(p+1) + span` and no faster than `span` or `work/(p+1)` | `SP`, `SP.work_le_pars`, `SP.brent`, `SP.span_le_greedy`, `SP.work_le_greedy` |
| Every disp run under a correct certificate has a graph whose work is disp's count; Brent for disp runs; typed version; no certificate means one chain | `EvalG`, `evalG_of_evalDisp`, `disp_schedule`, `typed_schedule`, `EvalG.never_sequential` |
| The Löb rule on disp's evaluator in disp's units | `fixT_unfold_disp`, `SType.piD`, `slob_disp`, `piD_ofPred_iff` |

Open: porting the judgement `GTyped` and the essential-copy count to
`EvalDisp`; lower bounds for arbitrary (not only greedy) schedules; the memo.

## Part III: totality, references, relations, generality (checked)

| Claim | Lean |
|---|---|
| The induction licence for `fix`, with a cost recurrence; recursion on subtrees; a linear-time example | `fix_total_cost`, `fix_total`, `fix_structural`, `fixT_fold_disp`, `count_total` |
| A verified evaluator for disp's count; kernel-checked conformance vectors in disp's syntax | `runDisp`, `evalDisp_iff_run`, `vectors_ok`, `vectors_sound`, `tests/disp-vectors.json` |
| A sound checker for usage-interval types | `Usage.chk`, `Usage.chk_sound`, `Usage.check_sound` |
| Relational Löb: related bodies give related fixed points; agreement both ways | `SRel.arr`, `rlob`, `arr_ofRel_iff`, `rlob_agree`, `count_variants_agree` |
| Usage soundness over any grade algebra, inputs of any type; exact counts; pairs | `Graded.GradeAlg`, `Graded.WTyped.sound`, `Graded.inputs_bounded`, `Graded.exact_counts` |

The paper's second half can now tell one story: grades (usage and its lower
end) drive both sharing and speculation; the cost of a disp run, in disp's
own units, schedules within Brent's bound; recursion is licensed partially
(Löb), totally (induction licence, with a cost recurrence) and relationally
(for the optimizer).

Open: a fundamental theorem for `SRel` over a calculus with hypotheses (the
sealing metatheorem of `archive/TOWER.md`); an improvement (cost) component
for the relation; a cost grade with a
cost-soundness theorem.

Checked against disp itself (10 October 2026, `d57cfcf`): the 10
kernel-checked vectors and 6,132 random vectors from `runDisp` agree with
disp's TypeScript evaluator in result and step count (`tests/README.md`).
The paper can say the formal step count is disp's, on everything tried.

## Part IV: seven further directions (checked)

| Claim | Lean |
|---|---|
| Speculation with fuel `k` never hangs and wastes at most `k` per fork | `EvalB`, `EvalB.bounds`, `evalB_of_evalDisp`, `bounded_schedule` |
| Sealing preserves parametricity: a symbolic run on holes stands for every run, same count; a sound runnable walker; the K-discard inspects | `EvalH.fill`, `sealed_free_theorem`, `sealed_related`, `runH_sound`, `kdiscard_inspects` |
| One unfolding costs exactly `m₁ + m₂ + 14`; improvement induction; a faster count-down | `fix_cost_exact`, `builder_cost`, `ilob`, `count_improves` |
| The later modality satisfies GL internally; contractive maps have unique fixed points | `valid_lob`, `valid_lob_GL`, `not_valid_refl`, `gfix_eq`, `gfix_unique` |
| Guarded streams are productive; the guard is necessary | `StrT_gfix`, `stream_lob`, `unguarded_fails`, `ones_productive` |
| `work + 2·size ≤ 2^copies · (2·size + 1)`; reflection is free | `EvalP.cost_le`, `poly_of_log_copies`, `isForkT_linear` |
| Every schedule's lower bounds, greedy 2-competitive; the memo; duplication cost | `SP.Sched.lower`, `SP.greedy_two_competitive`, `EvalM.le_disp`, `Usage.graded_dupcost` |

For the paper, these give: the sealing metatheorem in an operational form
(no step-indexing needed, because tree terms have no binders), with a
concrete correction for disp's walker; improvement induction with an exact
unfolding cost computed by a sealed run; the GL connection that makes the
"Löbian ceiling" and the Löb rule the same formula; the place where `▷` is
needed (data, not functions); and an implicit-complexity result in which
reflection is free.

### Layer 4: resource realizability (to do, longer term)

A cost-bound grade implies incurred cost ≤ the bound, the theorem
`OPTIMIZER.typ` §4 asks for.

## Not claimed

Nothing about TC-Net (the interaction-net reducer), its duplicator species,
or Brent-style speedups on a machine. Those need a formalization of the net,
which this repository does not have.
