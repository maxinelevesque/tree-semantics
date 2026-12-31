/-
# The claims index

Each entry is one takeaway for disp, with the declarations behind it. The
status of a claim is the status of its `statement`; what a claim says about
disp, and what it suggests, are readings (see `ProofIndex.Status`).

disp was read at commit `d57cfcf` (9 October 2026); file paths in `dispFiles`
are relative to that repository.
-/
import TreeCalculusMathlib
import ProofIndex.Schema

namespace ProofIndex
open Lean TreeCalculus TreeCalculus.Tree

def dispCommit : String := "d57cfcf"

private def docA : String := "docs/out/for-disp/tree-calculus-for-disp.md"
private def plan : String := "docs/source/guarded-linear-plan.md"

def claims : List Claim := [
  -- The checker
  { id := "checker.hypotheses-as-variables"
    area := .checker
    title := "A hypothesis should be a variable, not a tree"
    statement := "To check a function against a function type, something must stand for an \
      arbitrary argument. No tree can: every tree is a leaf, a stem or a fork, and triage \
      tells which. A variable in an open term is stuck under triage, reduction commutes \
      with substitution, and so a term that reduces to a tree with a variable in it reduces \
      to the same tree for every tree substituted for the variable."
    status := .checked
    evidence := [``Tm.par_triage_var, ``Tm.var_not_factorable, ``Tm.Par.subst, ``Tree.uniform]
    inDisp := "The current kernel encodes hypotheses as ordinary wait-form trees built by \
      make_hyp, recognised by signature, and defends them with the walker walk_with (no triage \
      on a neutral, no hypothesis-shaped stems) and a session ledger. Open problem K3, walker \
      sealing, is the cost of that encoding. The stream/confirmer design keeps symbols outside \
      the tree encoding, which is the variable reading."
    dispFiles := ["lib/kernel/kernel.disp", "lib/kernel/kernel.test.disp",
      "archive/ACTIVE_BUGS.md", "STREAM_TYPES_PLAN.md", "TYPES.html"]
    suggestion := "Prefer the stream design's symbols to sealed trees. The walker soundness \
      condition stated in STREAM_TYPES_PLAN.md (run symbolically then substitute = substitute \
      then run) is Tree.uniform; a representation that makes hypotheses values has to re-earn \
      it by sealing."
    caveats := "Do not reason about hypotheses in the lazy-tree model: it identifies a stuck \
      variable with a divergent program, and the five rules do not (Tm.conv_ne_bteq)."
    docs := [docA ++ "#1-a-hypothesis-that-is-a-tree-can-always-be-inspected"] },

  { id := "checker.function-types-need-evidence"
    area := .checker
    title := "A function type cannot be checked by running it"
    statement := "No tree decides membership in a nontrivial function type, because membership \
      respects behaviour and a total behaviour-respecting test is constant (Rice). Types can \
      be decided for data and for code; for functions a checker must examine evidence. A \
      type family indexed by code needs no side condition; one indexed by a behaviour type \
      must respect that type's equality."
    status := .checked
    evidence := [``Tree.arrow_not_decidable, ``Tree.checker_not_arrow, ``Tree.rice,
      ``Tree.Fam.ofBox]
    inDisp := "Acknowledged in TYPES.html (some true claims at Nat -> Nat stay Open). Both \
      kernels check a function by running its body on a hypothesis under the walker; that run \
      is the evidence, sound by substitutivity when the body does not inspect the hypothesis. \
      Live gaps S9 (a dependent codomain that inspects its bound variable) and S2 (a function \
      type over a quotient does not enforce respect) are the side condition of Fam.ofBox, \
      missing."
    dispFiles := ["TYPES.html", "archive/ACTIVE_BUGS.md", "lib/kernel/kernel.test.disp"]
    suggestion := "Close S9 and S2 by one rule: a codomain family, and a function over a \
      quotient, must respect the equality of its index type unless the index is code (□A)."
    docs := [docA ++ "#5-a-function-type-cannot-be-checked-by-running-it"] },

  { id := "checker.types-to-line-up"
    area := .checker
    title := "The proved fundamental lemma to line disp's type formers up against"
    statement := "Types are partial equivalence relations on trees. Function types relate \
      trees that send related inputs to related outputs, so function extensionality holds by \
      construction; dependent products, sums, identity and refinement types are PERs with \
      their rules. A typed program sends related substitutions to related results (the \
      abstraction theorem, i.e. the fundamental lemma of the logical relation). A typed \
      calculus with booleans, numbers, functions, pairs and □ is sound, terminating and \
      canonical."
    status := .checked
    evidence := [``Tree.PER.arrow, ``Tree.PER.pi, ``Tree.PER.sigma, ``Tree.PER.eqv,
      ``Tree.PER.refine, ``Tree.pi_funext, ``Tree.Typed, ``Tree.abstraction, ``Tree.HasType,
      ``Tree.HasType.sound, ``Tree.HasType.terminates, ``Tree.HasType.canonical_nat]
    inDisp := "TYPES.html says the stream design's fundamental lemma is tested rather than \
      proved. The Ambient table, which readmits the live kernel's certification gaps by \
      letting is_neutral answer honestly, is where a first mismatch is likely."
    dispFiles := ["TYPES.html", "CHECK.disp"]
    suggestion := "First experiment: line disp's type formers up against the rules of \
      Tree.Typed and Tree.HasType. Each former that fits inherits Tree.abstraction; each that \
      does not is a precise place where the walker's soundness needs its own argument."
    docs := [docA ++ "#the-two-suggestions-and-the-first-experiment-revisited",
      docA ++ "#the-mathematics-the-consequences-need"] },

  -- Equality
  { id := "equality.two-equalities"
    area := .equality
    title := "tree_eq and behavioural equality are different, and neither reduces to the other"
    statement := "In every nontrivial model, distinct trees stay distinct, so identity of trees is the only congruence on values with a nontrivial quotient, and a tree decides it. \
      Behavioural equality is a partial equivalence relation above it. Two programs for the \
      identity function are told apart by a third. No program maps behaviours to canonical \
      trees, and no total test respects behaviour except the constant ones."
    status := .checked
    evidence := [``Tree.embed_injective, ``Tree.exists_eq, ``Tree.intensional_observation,
      ``Tree.rice, ``Tree.no_canonical_code]
    inDisp := "The project's own crux: tree_eq as hash-consed identity against the licensing \
      relation ~_T (FOUNDATIONS.md), contextual equivalence = structural identity \
      (research/OPTIMIZER.typ), and the PER / realizability reading in archive/OEQ_PLAN.md, \
      on which TYPES.html builds."
    dispFiles := ["FOUNDATIONS.md", "research/OPTIMIZER.typ", "archive/OEQ_PLAN.md", "TYPES.html"]
    suggestion := "Keep tree_eq (and hash-consing) as the identity fast path, and do not look \
      for a normaliser that would make behavioural equality syntactic: Tree.no_canonical_code \
      rules it out."
    docs := [docA ++ "#2-two-equalities-and-neither-reduces-to-the-other"] },

  { id := "equality.decidable-fragment"
    area := .equality
    title := "No total behaviour-respecting test decides ~_T; usable tests check evidence"
    statement := "No nontrivial function type is decided by a tree, and a total test that \
      respects behaviour is constant. Both hypotheses range over all trees: on a restricted \
      domain of programs (constant programs, say) behavioural equality can be decidable, so \
      Rice rules out only tests that are total and behaviour-respecting everywhere. A \
      decidable test usable on arbitrary programs must therefore check evidence \
      (certificates, a ledger of typed equations) rather than behaviour. How rich that \
      evidence can be is not settled here."
    status := .partlyChecked
    evidence := [``Tree.arrow_not_decidable, ``Tree.rice]
    inDisp := "FOUNDATIONS.md §V, make-or-break question 1: whether a decidable fragment of \
      ~_T licenses real rewrites."
    dispFiles := ["FOUNDATIONS.md"]
    caveats := "The theorems are negative: they say where the fragment cannot come from. That \
      evidence-checking suffices is the reading, not a theorem."
    docs := [docA ++ "#2-two-equalities-and-neither-reduces-to-the-other"] },

  -- The optimizer
  { id := "optimizer.rewrite-positions"
    area := .optimizer
    title := "A rewrite is sound where the context only applies its hole; □ marks the others"
    statement := "Type two kinds of variable: behaviour variables of type A, and code \
      variables of type □A, whose inhabitants are those of A related only to themselves. \
      Replacing a subterm in a behaviour position by a related one gives a related program. \
      The two kinds cannot be merged: a total reflective probe on a behaviour variable is not \
      semantically typed. □ obeys □A → A, □A → □□A and □(A → B) → □A → □B; the identity does \
      not inhabit (A → A) → □(A → A), and no tree picks a canonical code for each behaviour \
      (maps A → □A exist at some types, ℕ for instance, where equality is already identity); \
      maps out of □A are exactly maps on code; the identity test has type □A → □A → Bool but \
      not (A → A) → (A → A) → Bool."
    status := .checked
    evidence := [``Tree.abstraction, ``Tree.rewrite_sound, ``Tree.probe_not_sem, ``Tree.box_T,
      ``Tree.box_4, ``Tree.box_K, ``Tree.id_not_quote, ``Tree.box_arrow_iff, ``Tree.eq_typed,
      ``Tree.eq_not_extensional]
    inDisp := "The two-sorted e-graph of research/THE_NATURE_OF_ABSTRACTION.typ \
      (code-as-data positions admit only tree_eq; code-in-application positions admit R with a \
      respects-certificate) and TYPES.html §8. The is_neutral counterexample recorded there is \
      the witness of Tree.probe_not_sem. No marker for the two sorts exists in the kernel."
    dispFiles := ["research/THE_NATURE_OF_ABSTRACTION.typ", "TYPES.html"]
    suggestion := "Make the two sorts a type former. An e-graph can key its rewrite licence on \
      whether a position's type is A or □A, and □ comes with its laws already proved."
    docs := [docA ++ "#3-a-rewrite-is-sound-in-behaviour-positions-and-nowhere-else"] },

  { id := "optimizer.rewrite-direction"
    area := .optimizer
    title := "Removing a discarded computation is safe; introducing a speculative one is not"
    statement := "A behaviour-preserving rewrite must also not make a terminating program \
      diverge under the evaluator. Eager evaluation is incomplete for reduction: some terms \
      reduce to a value and have no eager value, also with disp's K-discard. From this I infer \
      the direction rule: deleting work the evaluator would discard is safe, scheduling work \
      it would not have done is not."
    status := .argued
    evidence := [``Tree.eager_incomplete, ``Tree.evalD_incomplete]
    inDisp := "research/OPTIMIZER.typ leaves 'Refinement vs equivalence' open. The K-discard in \
      the S rule is already one such removal. The same rule governs speculative parallel \
      reduction (scheduling.strictness)."
    dispFiles := ["research/OPTIMIZER.typ", "EVALUATOR.md"]
    caveats := "The two incompleteness theorems are checked; the direction rule is an \
      inference from them."
    docs := [docA ++ "#3-a-rewrite-is-sound-in-behaviour-positions-and-nowhere-else"] },

  -- Evaluation
  { id := "evaluation.lazy-spec"
    area := .evaluation
    title := "Specify meaning by lazy normal form; run whatever strategy is cheapest"
    statement := "Reduction is confluent. The meaning of a term is its lazy normal form, the \
      possibly infinite tree reduction exposes, and this model is adequate. Its theory is the \
      largest consistent one that identifies all terms without a head normal form (which is \
      not the same as eager divergence), so it is the only candidate. A term means a finite tree exactly when it reduces to it, so any strategy \
      that reaches a value reaches the right one. Every closed typed program has a value, \
      which is its meaning."
    status := .checked
    evidence := [``Tm.church_rosser, ``Tm.den_eq_iff, ``Tm.bt_maximal, ``Tm.sensible_le_bt,
      ``Tm.den_eq_tree_iff, ``Tree.typed_den]
    inDisp := "EVALUATOR.md makes the eager reducer the canonical spec, and the differential \
      tests compare evaluators against it and against the lambada peers."
    dispFiles := ["EVALUATOR.md", "FOUNDATIONS.md"]
    suggestion := "State correctness as: whenever an evaluator returns a value, it is the \
      term's lazy normal form. Then the eager reference, the lambada peers and the net \
      reducers are checked against one property, and evaluators may differ in where they \
      diverge without either being wrong."
    docs := [docA ++ "#4-run-eagerly-specify-by-lazy-normal-form"] },

  { id := "evaluation.k-discard"
    area := .evaluation
    title := "disp's K-discard evaluator is correct, and changes nothing above the cost layer"
    statement := "disp's eager evaluation, which answers w without evaluating y z when x z \
      returns a K-closure, is a partial function; extends strict evaluation; takes only \
      reduction steps, so it is correct for the lazy meaning; is strictly more defined than \
      strict evaluation; and is still incomplete: △ (△ (K c)) Ω Ω reduces to △ △ and has no \
      value. Its application is a first-order program over trees, so a tree interprets it, \
      the trees under it form a partial combinatory algebra, and it has the same \
      realizability tripos (hence the same topos) as strict evaluation."
    status := .checked
    evidence := [``Tree.EvalD, ``Tree.EvalD.det, ``Tree.Eval.evalD, ``Tree.EvalD.den,
      ``Tree.evalD_same_meaning, ``Tree.evalD_strictly_more_defined, ``Tree.evalD_incomplete,
      ``Tree.appD_definable, ``Tree.evalD_interpreter, ``Tree.pcaD, ``Tree.entails_evalD_iff]
    inDisp := "src/core/tree.ts:581-593, evaluators/rust-eager/crate/src/reduce.rs:160-174 and \
      lib/machine.disp:27-29 implement the discard; EVALUATOR.md calls it parity-critical. The \
      lambada eager evaluators are strict, consistent with differential tests skipping terms \
      that diverge on one side."
    dispFiles := ["src/core/tree.ts", "evaluators/rust-eager/crate/src/reduce.rs",
      "lib/machine.disp", "EVALUATOR.md"]
    suggestion := "The term of Tree.evalD_incomplete is a ready regression test for any \
      evaluator meant to be lazier than the reference."
    caveats := "disp's C fast-path in S is not modelled; it has the same graph as the rule it \
      shortcuts."
    docs := [docA ++ "#4-run-eagerly-specify-by-lazy-normal-form", "TreeCalculus/Eager.lean"] },

  { id := "evaluation.totality"
    area := .evaluation
    title := "Totality is a property of typed programs, never of all trees"
    statement := "Every nontrivial model of the five rules has an element that is not a leaf, \
      stem or fork, so no nontrivial model consists of values only. In the typed fragment \
      every closed program terminates, and a closed program of type Nat evaluates to a \
      numeral."
    status := .checked
    evidence := [``TreeAlgebra.exists_not_factorable, ``Tree.HasType.terminates,
      ``Tree.HasType.canonical_nat, ``Tree.typed_den]
    inDisp := "FOUNDATIONS.md ties decidability to keeping evaluation total and eager; the \
      budget in src/elab/state.ts is 'a DIVERGENCE bound, not a semantic gate'."
    dispFiles := ["FOUNDATIONS.md", "src/elab/state.ts", "src/eval/types.ts"]
    suggestion := "Keep the budget as a divergence bound and attach totality to types."
    docs := [docA ++ "#4-run-eagerly-specify-by-lazy-normal-form"] },

  -- Cost
  { id := "cost.exact"
    area := .cost
    title := "Cost is exact, a budget equal to it always suffices, and only S grows a result"
    statement := "The result and the step count of an eager evaluation are functions of the \
      two trees, with or without the K-discard. A fuel-bounded evaluator succeeds for some fuel exactly \
      when the evaluation exists, and fuel equal to the cost always suffices (fuel bounds \
      recursion depth, so less may do). Only S duplicates: a result is at most the input times \
      two to the number of S steps (counting discarded S steps), and without S evaluation is \
      linear in the input."
    status := .checked
    evidence := [``Tree.EvalDC, ``Tree.EvalDC.det, ``Tree.evalD_iff_apD, ``Tree.EvalDS.size_le,
      ``Tree.EvalC.det, ``Tree.eval_iff_ap, ``Tree.EvalS.size_le, ``Tree.affine_linear]
    inDisp := "The resumable machine of lib/machine.disp is the fuel evaluator with its fuel \
      exposed; the budget that 'must admit every total program' is what evalD_iff_apD \
      justifies. Cost as a typing-level resource is listed in FOUNDATIONS.md as designed and \
      not built."
    dispFiles := ["lib/machine.disp", "src/elab/state.ts", "FOUNDATIONS.md", "AGENTS.md"]
    suggestion := "A cost grade can rest on EvalDC.det and EvalDS.size_le."
    caveats := "Unit: disp counts K, S and triage dispatches and treats leaf and stem steps as \
      free; EvalDC also counts the two building steps (re-weighting is mechanical). With the \
      memo on, disp's warm count is not a function of the trees (hence cold_equiv). \
      Tree.Expr.lam_cost is for plain bracket abstraction and does not transfer to \
      src/elab/cir.ts, which compiles with η-rules and K-composition."
    docs := [docA ++ "#6-cost-is-exact-and-only-s-makes-a-result-grow"] },

  -- Recursion
  { id := "recursion.lob"
    area := .recursion
    title := "fix can be typed for partial correctness, with evaluation cost as the step index"
    statement := "The Löb rule (from □A → A conclude A) is unsound for total types: the \
      empty type refutes it. It is sound for partial correctness. Call a tree correct up to \
      cost n if every call that finishes within n steps on a good input returns a good \
      output. If f preserves correctness up to every n, its fixed point is correct outright, \
      because unfolding the fixed point costs strictly more than the call it unfolds to."
    status := .checked
    evidence := [``Tree.lob_total_fails, ``Tree.lob, ``Tree.second_recursion_cost, ``fixT,
      ``fixT_unfold, ``slob, ``lob_of_slob]
    inDisp := "lib/prelude.disp:124: 'the honest FUNCTION-space type for fix still needs the \
      totality story'. The kernel routes recursion through eliminators and refuses raw fix on \
      a hypothesis; research/CLAIMS_OVER_TREES.md defines a claim as a test on bounded runs of \
      the machine."
    dispFiles := ["lib/prelude.disp", "research/CLAIMS_OVER_TREES.md", "FOUNDATIONS.md"]
    suggestion := "A checker with a budget and a step-indexed model of recursive types are one \
      object: bounded-run correctness of the body gives unbounded correctness of the fixed \
      point. This types fix in the partial-correctness sense only; it is not the totality \
      story."
    caveats := "Partial correctness: a typed fix says what a call returns if it returns. The \
      total version, with a measure that decreases on recursive calls, is recursion.total."
    docs := [docA ++ "#7-general-recursion-can-be-typed-by-partial-correctness-indexed-by-cost",
      plan] },

  { id := "recursion.guarded-judgement"
    area := .recursion
    title := "A typing judgement with dependent Π, a later modality ▷ and a fix rule, all sound"
    statement := "Types are step-indexed predicates on trees, indexed by evaluation cost; ▷ \
      shifts the index; Π is dependent and a call spends its cost from the index. One closed \
      fixed-point combinator, shaped like disp's fix, has the recursive variable typed at \
      ▷(Π a : A. B a). The inductive judgement (variables, constants, application, \
      application of a later function, abstraction, fix, subsumption) is sound, and a closed \
      derivation guarantees partial correctness. For function types the ▷ can be dropped, \
      since in a call-by-value cost model every call is a guard."
    status := .checked
    evidence := [``SType, ``SType.later, ``SType.pi, ``fixT, ``fixT_eval, ``fixT_fold,
      ``fixT_unfold, ``slob, ``slob_now_le, ``GTyped, ``GTyped.sound, ``GTyped.adequate,
      ``GTyped.partial_correct, ``loop_typed]
    inDisp := "No Löb rule appears in either kernel; the stream design has an induction \
      licence and guarded coinduction. This is the shape a fix rule in disp's checker could \
      take."
    dispFiles := ["lib/prelude.disp", "TYPES.html"]
    suggestion := "Type the recursive variable at ▷(Π a : A. B a). ▷ remains necessary for \
      guarded recursive data and in any cost unit where unfolding is free."
    caveats := "Partial correctness only. The judgement is indexed by the cost of EvalC \
      (strict S, seven step kinds). The semantic Löb rule and the unfolding step are also \
      proved on disp's evaluator in disp's units (recursion.disp-units); the judgement \
      itself is not ported."
    docs := [plan, "TreeCalculus/Guarded.lean"]
    newerThanDocA := true },

  -- Scheduling
  { id := "scheduling.work-span"
    area := .scheduling
    title := "Parallelism is paid for in copies: work ≤ (copies + 1) × span"
    statement := "Give eager evaluation a work-span cost in which the two premises of S \
      (x z and y z) run in parallel and everything else is sequential. Work is exactly the \
      cost of EvalC, copies are exactly the S steps, and all three are determined by the \
      trees. Then work ≤ (copies + 1) × span, and with no S step span equals work: S is both \
      the only rule that copies and the only rule with independent premises. At the source, \
      a closure compiled by bracket abstraction keeps the span of its body up to the body's \
      height, so compilation does not serialize the program."
    status := .checked
    evidence := [``EvalP, ``EvalP.evalC, ``EvalC.evalP, ``EvalP.evalS, ``EvalP.det,
      ``EvalP.span_le_work, ``EvalP.work_le, ``EvalP.span_eq_work, ``parallelism_bound,
      ``Expr.EvP, ``Expr.lam_span]
    inDisp := "RUST_IC_NET_DESIGN.md §7: a graded Pi (x :_{s,c} A) -> B whose strictness grade \
      s becomes the STRICT/LAZY bit (which demands are seeded into the parallel bag) and whose \
      usage grade c chooses the duplicator. The type-free sound floor leaves the S rule's \
      copied argument LAZY."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md",
      "research/OPTIMIZER.typ", "research/effects-and-coeffects.typ"]
    suggestion := "At the tree level, the parallelism a scheduler can find is bounded by the S \
      steps. Under the K-discard, y z is only demanded once x z is known not to be a \
      K-closure, so running it early is speculation: exactly the position the sound floor \
      keeps LAZY. A strictness certificate is what makes that parallelism non-speculative \
      (scheduling.strictness)."
    caveats := "The model is strict (both premises of S always evaluated). It is tree-level \
      evaluation, not TC-Net: nothing here is about interaction-net reduction, duplicator \
      species, sharing, or speedups on a machine."
    docs := [plan, "TreeCalculus/Parallel.lean"]
    newerThanDocA := true },

  { id := "scheduling.strictness"
    area := .scheduling
    title := "Speculating on y z is safe exactly where a certificate says x z is not a K-closure"
    statement := "Let a certificate mark the S nodes at which the scheduler starts y z together \
      with x z, waiting for x z everywhere else. If the certificate is correct (x z is never a \
      K-closure at a marked node), the schedule computes what disp's K-discard evaluation \
      computes, finishes exactly when it does, and does exactly its work; a larger correct \
      certificate never lengthens the span. Without a correct certificate it is unsafe: \
      speculating everywhere hangs on a program disp finishes. A function whose results are \
      never forks (numbers, booleans) gives a correct certificate."
    status := .checked
    evidence := [``EvalSp, ``CertOK, ``EvalSp.evalD, ``evalSp_of_evalDC, ``EvalSp.evalDC,
      ``EvalSp.span_antitone, ``speculation_can_diverge, ``returnsData_ok]
    inDisp := "The eager-safe bit of RUST_IC_NET_DESIGN.md §7 ('speculate exactly on \
      definitely-demanded positions'), lowered from the strictness grade s. This is the \
      soundness statement that bit needs, for the K-discard evaluation disp specifies."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Treat the strictness grade as a certificate in this sense: at a strict \
      position the function never returns a K-closure. Result types that are pure data \
      (numbers, booleans) discharge it by their shape."
    caveats := "Certificates from types: see scheduling.strictness-from-usage. Tree-level \
      evaluation, not TC-Net."
    docs := [plan, "TreeCalculus/Strictness.lean"]
    newerThanDocA := true },

  { id := "scheduling.usage-grades"
    area := .scheduling
    title := "A grade-1 input is read at most once and compiles to routing copies only"
    statement := "In a small call-by-value language with closures, whose constants are trees, \
      and a graded judgement with grades 0 ≤ 1 ≤ ω: every derivation is sound for a semantics \
      that logs each read of the heap, and each input is read at most as often as its grade \
      allows, counting reads made from inside closures however often they are called. A \
      closure that captures an input and is called twice cannot give that input grade 1. On \
      the tree side, an S step duplicates data only when neither branch ignores the argument \
      (an essential copy), and the count of essential copies is determined; affine bracket \
      abstraction adds at most one essential copy per application node that uses the variable \
      on both sides (possibly fewer), so exactly none for a variable used at most once. A \
      compiler from the graded language to trees is correct, and a λ whose binder has grade \
      at most 1 compiles to a closure that adds no essential copy."
    status := .checked
    evidence := [``Usage.UTyped, ``Usage.UTyped.sound, ``Usage.inputs_bounded,
      ``Usage.twice_not_linear, ``EvalE, ``EvalE.det, ``Expr.lamA_ecopies,
      ``Expr.lamA_ecopies_strict, ``Expr.lamA_ecopies_affine,
      ``Usage.tr_sim, ``Usage.graded_closure]
    inDisp := "The usage grade c lowers to the duplicator species (0 erase, 1 linear with no \
      duplicator, ω duplicate), RUST_IC_NET_DESIGN.md §7. inputs_bounded is the fact that \
      lowering grade 1 to 'no duplicator' relies on."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md", "FOUNDATIONS.md"]
    suggestion := "Grade-1 binders may be wired to their use with no duplicator; the copies \
      the tree compilation still makes for them are routing, with one side erased."
    caveats := "Proved for the model language and its compiler, not for disp's elaborator. \
      That routing copies are free assumes the net simplifies a duplicator one of whose \
      sides is erased. The S count alone is not the linearity measure (Expr.lam_copies)."
    docs := [plan, "TreeCalculus/Usage.lean", "TreeCalculus/Essential.lean",
      "TreeCalculus/Lowering.lean"]
    newerThanDocA := true },

  { id := "scheduling.strictness-from-usage"
    area := .scheduling
    title := "The strictness bit is the lower end of the usage grade"
    statement := "Give function types a usage interval [lo, hi]: hi is the upper bound of \
      scheduling.usage-grades, lo is checked on the source of each λ (its body mentions the \
      variable at least lo times). Forgetting lo gives the usage judgement back, so hi keeps \
      its meaning. On disp's K-discard evaluator, typed programs compute typed values, and a \
      value of a function type with lo ≥ 1 is never a constant function. So the certificate \
      'the function position has lo ≥ 1 and the argument is well typed' is correct, and \
      speculating there adds neither divergence nor work. The S node that compiles a relevant \
      application meets that certificate."
    status := .checked
    evidence := [``Usage.ITyped, ``Usage.ITyped.toU, ``Usage.ITyped.inputs_bounded,
      ``Expr.lamA_evalD_conv, ``Usage.TV, ``Usage.ITyped.tv, ``Usage.relCert,
      ``Usage.relCert_ok, ``Usage.relevant_speculation, ``Usage.compiled_node_certified]
    inDisp := "RUST_IC_NET_DESIGN.md §7: 'one coeffect pair drives scheduler + sharing + GC'; \
      the strictness grade s lowers to the STRICT/LAZY bit and the usage grade c to the \
      duplicator. The K-discard of src/core/tree.ts skips y z exactly when x z is a constant \
      function."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md", "src/core/tree.ts",
      "research/effects-and-coeffects.typ"]
    suggestion := "Lower s from the lower end of c: set STRICT on an application whose function \
      has usage at least 1. For a literal λ the lower end is a syntactic check the elaborator \
      can make for free; for abstract functions it comes from their type."
    caveats := "Proved for the model language compiled with affine bracket abstraction, not for \
      disp's elaborator. The certificate relies on the argument being well typed, which typed \
      code guarantees; untyped tree constants called from typed code are not certified."
    docs := [plan, "TreeCalculus/Relevance.lean"]
    newerThanDocA := true },

  { id := "scheduling.disp-cost"
    area := .cost
    title := "disp's step count, exactly, including its two S shortcuts"
    statement := "disp's eager evaluator, memo off, counts one step per K, S or triage dispatch; \
      leaf and stem are free; in an S step, a branch written as a constant function △ △ v is \
      read off without an application. This count is formalized as a cost relation on the \
      K-discard evaluation; it is determined, it never exceeds the count of every rule, and \
      every K-discard run has it."
    status := .checked
    evidence := [``EvalDisp, ``EvalDisp.evalD, ``EvalD.disp, ``EvalDisp.det,
      ``EvalDisp.le_evalDC]
    inDisp := "lib/machine.disp lines 4–6 define the step; src/core/tree.ts increments \
      counters.steps on fork heads and has the K-literal shortcut and the C fast-path in its \
      S rule."
    dispFiles := ["lib/machine.disp", "src/core/tree.ts"]
    suggestion := "Results stated in this count can be compared with disp's own counters on the \
      same programs."
    caveats := "Memo off, as lib/machine.disp pins it; native fast paths (tree_eq) and \
      suspensions are not modelled. Read from disp at d57cfcf."
    docs := [plan, "TreeCalculus/Disp.lean"]
    newerThanDocA := true },

  { id := "scheduling.brent"
    area := .scheduling
    title := "Greedy scheduling of a disp run on p cores is within a factor of two of optimal"
    statement := "Every run of disp's evaluator under a correct speculation certificate has a \
      series-parallel cost graph whose work is exactly disp's step count. A greedy scheduler \
      with p + 1 cores finishes it within work / (p + 1) + span rounds, and needs at least \
      span and work / (p + 1) rounds (Brent's bound); work ≤ (forks + 1) × span, so the \
      useful parallelism is bounded by the forks the certificate opens. Without a \
      certificate a disp run is a single chain. With the usage-interval certificate, typed \
      code gets the same guarantee."
    status := .checked
    evidence := [``SP, ``SP.work_le_pars, ``SP.greedy, ``SP.brent, ``SP.span_le_greedy,
      ``SP.work_le_greedy, ``SP.greedy_one, ``EvalG, ``EvalG.evalDisp, ``evalG_of_evalDisp,
      ``disp_schedule, ``typed_schedule, ``EvalG.never_sequential]
    inDisp := "RUST_IC_NET_DESIGN.md §7 seeds STRICT demands into a parallel bag and backs off \
      speculation adaptively; research/interaction-combinator/SPATIAL_IC.md treats the \
      scheduler as a rate policy over a confluent net."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md",
      "research/interaction-combinator/SPATIAL_IC.md"]
    suggestion := "With a correct certificate, any greedy policy is safe and within a factor \
      of two of optimal; adding certified speculation can only shorten the span. The bag \
      scheduler's freedom is in the policy, not in soundness."
    caveats := "A round model of greedy list scheduling on the evaluation's cost graph, not a \
      model of TC-Net or of a machine (no communication or memory costs). The lower bounds \
      are proved for greedy schedules."
    docs := [plan, "TreeCalculus/Schedule.lean", "TreeCalculus/Disp.lean"]
    newerThanDocA := true },

  { id := "recursion.disp-units"
    area := .recursion
    title := "The Löb rule holds on disp's evaluator, in disp's units"
    statement := "On the K-discard evaluator with disp's step count, a call of the fixed point \
      runs f on the fixed point and then calls the result, which costs strictly fewer steps. \
      So with function types indexed by disp's count, if f preserves correctness up to every \
      budget, its fixed point is correct up to every budget, which is partial correctness on \
      disp's evaluator."
    status := .checked
    evidence := [``Expr.lam_disp_conv, ``fixT_unfold_disp, ``SType.piD, ``slob_disp,
      ``piD_ofPred_iff]
    inDisp := "lib/prelude.disp defines fix through wait and omega; the budget is disp's step \
      count (src/eval/types.ts)."
    dispFiles := ["lib/prelude.disp", "src/eval/types.ts"]
    suggestion := "A budgeted check of a recursive definition in disp's own units is sound for \
      partial correctness, by the same induction as recursion.guarded-judgement."
    caveats := "Partial correctness only. The semantic rule is ported; the typing judgement of \
      recursion.guarded-judgement is still indexed by EvalC."
    docs := [plan, "TreeCalculus/Disp.lean"]
    newerThanDocA := true },

  { id := "recursion.total"
    area := .recursion
    title := "The induction licence for fix: termination with a cost recurrence"
    statement := "On disp's evaluator, in disp's units: if f, given any X correct on every \
      argument smaller than a (in a measure), produces a function correct on a, then the fixed \
      point is correct, and terminates, on every argument. With costs: if the calls fit a \
      recurrence T less one unfolding (at most 33 steps), so does the fixed point. Recursion \
      on proper subtrees is an instance. Example: a count-down on numerals terminates in \
      linear time."
    status := .checked
    evidence := [``Expr.abs_evKD, ``Expr.lam_disp_le, ``fixOverhead, ``fixOverhead_eq,
      ``fixT_fold_disp, ``fix_total_cost, ``fix_total, ``fix_structural, ``count_total]
    inDisp := "Deferred in disp's spec: wf_fix / Total (research/sequent.typ); \
      lib/prelude.disp: 'the honest FUNCTION-space type for fix still needs the totality \
      story'. The stream design has an induction licence."
    dispFiles := ["lib/prelude.disp", "research/sequent.typ", "STREAM_TYPES_PLAN.md"]
    suggestion := "Type a recursive definition as total when its recursive calls are on smaller \
      arguments; the same check yields a cost bound in disp's units, which is what a scheduler \
      needs to judge granularity."
    caveats := "A semantic licence, not yet a rule of the typing judgement. The measure and its \
      decrease are hypotheses the checker must establish."
    docs := [plan, "TreeCalculus/Total.lean"]
    newerThanDocA := true },

  { id := "evaluation.reference-evaluator"
    area := .evaluation
    title := "A verified evaluator for disp's step count, and conformance vectors"
    statement := "A fuel-bounded evaluator returns the result and disp's step count; it agrees \
      exactly with the formalized count (sound, and complete with enough fuel), and disp's own \
      evaluator agrees with it on every vector tried. Ten conformance vectors (K, S, triage, the K-literal shortcut, the C fast-path, the K-discard \
      of a divergent branch, and a recursive count-down through the fixed point) are checked \
      by the kernel and exported in disp's syntax to tests/disp-vectors.json."
    status := .checked
    evidence := [``runDisp, ``runDisp_sound, ``EvalDisp.run, ``evalDisp_iff_run, ``vectors,
      ``vectors_ok, ``vectors_sound, ``toDisp]
    inDisp := "EVALUATOR.md: backends are held to the eager reference by differential tests; \
      discard-laziness is parity-critical and termination on kernel loads should be tested, \
      not only normal forms."
    dispFiles := ["EVALUATOR.md", "src/core/tree.ts", "lib/machine.disp"]
    suggestion := "Add the vectors to the differential suite and check counters.steps with the \
      memo off; a backend that drops the K-literal shortcut or the C fast-path fails them."
    caveats := "Run against disp's src/core/tree.ts at d57cfcf on 10 October 2026 \
      (tests/run-against-disp.ts): all 10 kernel-checked vectors and 6,132 random vectors from \
      the verified evaluator agree in result and step count. Memo off; native fast paths are \
      not exercised; the Rust backends were not run."
    docs := [plan, "TreeCalculus/Reference.lean", "tests/disp-vectors.json", "tests/README.md"]
    newerThanDocA := true },

  { id := "checker.grade-checker"
    area := .checker
    title := "A checker for usage-interval types, sound for the graded judgement"
    statement := "A bidirectional checker computes the usage of a term at an expected usage-\
      interval type, and everything it accepts is derivable. So whatever it accepts gets the \
      read bounds, the strictness certificate and the scheduling theorems."
    status := .checked
    evidence := [``Usage.chk, ``Usage.chk_sound, ``Usage.check, ``Usage.check_sound]
    inDisp := "The elaborator is meant to lower grades to the net's controls \
      (RUST_IC_NET_DESIGN.md §7)."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Use it as a reference to compare the elaborator's grades with on the same \
      terms."
    caveats := "For the model language; sound, not complete (a λ in function position needs a \
      type annotation)."
    docs := [plan, "TreeCalculus/Reference.lean"]
    newerThanDocA := true },

  { id := "optimizer.relational-lob"
    area := .optimizer
    title := "Relational Löb: a rewrite of a recursive body is licensed by one unfolding"
    statement := "With a step-indexed approximation relation between trees, indexed by disp's \
      count: if two step functions turn related functions into related functions, their fixed \
      points are related. Between index-free relations that means every result of the first on \
      an argument is matched by the second on any related argument; approximation both ways \
      makes the two fixed points agree. Example: two different recursive count-downs agree on \
      every numeral, and the kernel checks that they differ on a fork."
    status := .checked
    evidence := [``SRel, ``SRel.arr, ``rlob, ``arr_ofRel_iff, ``rlob_agree,
      ``count_variants_agree, ``count_variants_differ]
    inDisp := "research/OPTIMIZER.typ: rewrites need a licence; the licensing relation ~_T; \
      improvement induction for recursive programs. archive/TOWER.md keeps 'sealing preserves \
      parametricity', via a step-indexed logical relation, outside the trusted fixpoint."
    dispFiles := ["research/OPTIMIZER.typ", "archive/TOWER.md"]
    suggestion := "To license rewriting a recursive definition, prove the new body related to \
      the old assuming the recursive calls are; relational Löb does the rest. Agreement is at \
      a type, not tree equality."
    caveats := "An approximation relation for first-order observations of whole programs. \
      Sealed hypotheses are treated in checker.sealing-parametricity and the cost component in \
      optimizer.improvement."
    docs := [plan, "TreeCalculus/Relational.lean"]
    newerThanDocA := true },

  { id := "scheduling.general-grades"
    area := .scheduling
    title := "Usage soundness holds in any grade algebra, for inputs of any type"
    statement := "The soundness of the usage judgement needs only an ordered semiring of \
      grades, a reading of counts and a call-by-value charge. Proved for any such algebra, with \
      inputs of any type that carries no footprint (trees, closed functions). Instances: 0 ≤ 1 \
      ≤ ω (the judgement of scheduling.usage-grades embeds), exact counts (an input of grade n \
      is read at most n times), and pairs of grades."
    status := .checked
    evidence := [``Graded.GradeAlg, ``Graded.WTyped, ``Graded.WTyped.sound,
      ``Graded.inputs_bounded, ``Graded.closed_fn_input, ``Graded.exact_counts,
      ``Usage.UTyped.toG]
    inDisp := "OPTIMIZER.typ §4: cost, usage, sharing and staging as axes of one semiring; \
      RUST_IC_NET_DESIGN.md §7: the usage grade picks the duplicator."
    dispFiles := ["research/OPTIMIZER.typ", "research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Exact counts size a duplicator's fan-out; a pair of grades tracks two \
      read-counting resources in one judgement."
    caveats := "All instances count reads; a cost grade with a cost-soundness theorem (OPTIMIZER.typ \
      §4's coeffect/effect pair) is not covered."
    docs := [plan, "TreeCalculus/Graded.lean"]
    newerThanDocA := true },

  { id := "scheduling.bounded-speculation"
    area := .scheduling
    title := "Speculation with a fuel bound finishes when disp does and wastes at most k per fork"
    statement := "Run the second branch of every S node alongside the first, on disp's evaluator \
      with a budget of k steps: it performs min(n, k) steps, where n is its cost as charged inside an S step (zero for a branch written as a constant function, as in disp's count), or k if it diverges; its work \
      is wasted if the first branch is a constant function, used if it finished and was needed, \
      and discarded (the branch rerun) if it did not finish. The result, cost graph and waste \
      are determined by the run; every disp run has exactly one run of the policy, so the policy \
      finishes exactly when disp does, where unbounded speculation can hang; its work is disp's \
      count plus the waste, at most k per fork; Brent's bound applies. With no fuel nothing is \
      wasted."
    status := .checked
    evidence := [``EvalB, ``EvalB.evalD, ``EvalB.bounds, ``evalB_of_evalDisp, ``bounded_schedule,
      ``EvalB.zero_waste, ``bounded_finishes_where_unbounded_hangs, ``specWork, ``EvalB.det,
      ``evalB_unique, ``evalB_iff_evalD, ``bounded_readOff, ``bounded_cut_diverges]
    inDisp := "RUST_IC_NET_DESIGN.md §7: adaptive granularity, 'speculate-measure-back-off', \
      throughput-only by confluence."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Where no strictness certificate is available, speculate with a fuel bound: \
      the waste is at most the fuel per fork and the scheduler cannot hang."
    caveats := "A round model of the policy on tree evaluation, not the net's bag scheduler."
    docs := [plan, "TreeCalculus/Bounded.lean"]
    newerThanDocA := true },

  { id := "checker.sealing-parametricity"
    area := .checker
    title := "Sealing preserves parametricity: one symbolic run stands for every run"
    statement := "Run disp's evaluator on trees with holes for sealed hypotheses, refusing to \
      apply a hole, triage on a hole, or test whether a value with a hole at its head is a \
      constant function. If the run finishes, filling the holes with any trees gives a run of \
      disp's evaluator with the result filled the same way and the same step count. Related \
      hypotheses therefore give results of the same skeleton at the same cost, and a sealed \
      function is related to itself for every relation. A sound fuel-bounded symbolic \
      evaluator finds such runs by computation. The K-discard test inspects the head child of \
      the value it tests, so a walker must refuse there too."
    status := .checked
    evidence := [``HTree, ``EvalH, ``EvalH.fill, ``runH, ``runH_sound, ``runH_fill,
      ``sealed_free_theorem, ``sealed_related, ``kdiscard_inspects]
    inDisp := "archive/TOWER.md keeps 'sealing preserves parametricity' outside the trusted \
      core, to be proved by a step-indexed logical relation; bind_hyp and the walker \
      (research/sequent.typ, move 4) refuse triage on a neutral."
    dispFiles := ["archive/TOWER.md", "research/sequent.typ", "lib/kernel/kernel.disp"]
    suggestion := "The metatheorem needs no step-indexing in tree calculus: it is a simulation \
      of disp's evaluator on trees with holes. The walker should also refuse when the first \
      branch of an S step returns a value whose head is a hypothesis, and when a hypothesis \
      is the head of an applied fork."
    caveats := "Hypotheses are holes in data; a function that applies its hypothesis is outside \
      the theorem (the run is refused). Observed on disp at fe88a98 (13 October 2026): its \
      walker evaluates S on open values without the K-discard test and refuses triage on a \
      neutral argument, but triages on a \
      neutral at the head of an applied fork, and so accepts a function typed Nat -> Nat that \
      returns a non-Nat at zero (docs/out/for-disp/walker-head-gap.md)."
    docs := [plan, "TreeCalculus/Sealing.lean"]
    newerThanDocA := true },

  { id := "optimizer.improvement"
    area := .optimizer
    title := "Improvement induction: a rewrite of a recursive body that is also no slower"
    statement := "One unfolding of the fixed point costs exactly m1 + m2 + 14 of disp's steps \
      (m1 for f on the fixed point, m2 for the call it unfolds to), when neither f nor what it \
      returns is a constant function; the constant comes from one sealed run. With an \
      improvement relation (the second program answers related arguments with related results \
      in no more steps), improvement induction holds: if the new step function turns \
      improvements into improvements at no greater cost, its fixed point improves on the old. \
      Example: a count-down improves on a slower variant on every numeral, 80 against 106 steps \
      on 3."
    status := .checked
    evidence := [``fixBuilder, ``builder_cost, ``fix_cost_fold, ``fix_cost_exact, ``SRel.arrI,
      ``ilob, ``arrI_ofRel_iff, ``count_improves, ``count_strictly_faster]
    inDisp := "research/OPTIMIZER.typ: Sands' strong improvement, improvement induction, needed \
      to certify asymptotic wins without regressions."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Certify a rewrite of a recursive definition as an improvement by one \
      unfolding: compare the new body with the old assuming the recursive calls are \
      improvements."
    caveats := "First-order observations of whole programs, in disp's count with the memo off."
    docs := [plan, "TreeCalculus/Improve.lean"]
    newerThanDocA := true },

  { id := "recursion.guarded-logic"
    area := .recursion
    title := "The later modality over trees satisfies the axioms of provability logic GL"
    statement := "With Kripke implication on step-indexed types over trees, the later modality \
      satisfies K, 4, necessitation and the Löb axiom (▷A ⇒ A) ⇒ A as an internal formula, and \
      ▷⊥ ⇒ ⊥ fails. Contractive predicate transformers have unique fixed points."
    status := .checked
    evidence := [``SType.imp, ``Valid, ``valid_K, ``valid_4, ``valid_nec, ``valid_lob,
      ``valid_lob_GL, ``not_valid_refl, ``Contractive, ``gfix, ``gfix_eq, ``gfix_unique]
    inDisp := "FOUNDATIONS.md names the 'Löbian ceiling' of self-verification, Löb's theorem \
      for provability; the same formula holds here for 'one step later'."
    dispFiles := ["FOUNDATIONS.md", "archive/TOWER.md"]
    suggestion := "Guarded recursive types can be defined as unique fixed points of contractive \
      transformers, as the stream type is (recursion.streams)."
    caveats := "The logic of the topos of trees for predicates on trees; the topos itself (over \
      the effective topos) is not constructed."
    docs := [plan, "TreeCalculus/Guard.lean"]
    newerThanDocA := true },

  { id := "recursion.streams"
    area := .recursion
    title := "Guarded recursive streams are productive; without the guard they are not"
    statement := "Streams on disp's evaluator are thunks answering a head and a tail; the stream \
      type is the unique fixed point of a contractive transformer. A generator that turns a \
      stream good for n elements into one good for n + 1 has a productive fixed point. Without \
      that guard the rule fails: the identity preserves 'good for n elements' and its fixed point \
      produces nothing. The stream of ones is productive."
    status := .checked
    evidence := [``StrT, ``Productive, ``StrT_gfix, ``Productive.unfold, ``stream_lob,
      ``unguarded_fails, ``ones_productive, ``ones_unfolds]
    inDisp := "STREAM_TYPES_PLAN.md and TYPES.html: stream types and the confirmer; guarded \
      coinduction."
    dispFiles := ["STREAM_TYPES_PLAN.md", "TYPES.html"]
    suggestion := "Type recursive stream definitions by the guarded rule; for data, unlike \
      functions, the later modality cannot be dropped."
    caveats := "Streams of trees answering the leaf; productivity counts elements, not steps."
    docs := [plan, "TreeCalculus/Streams.lean"]
    newerThanDocA := true },

  { id := "cost.copy-bound"
    area := .cost
    title := "Copies bound cost, and reflection is free"
    statement := "For every evaluation, work plus twice the size of the result is at most \
      2^copies times (2 · size of the input + 1). Triage makes no copies, so a program may \
      inspect code without paying in this bound; logarithmically many copies give polynomial \
      time, and a reflective program that copies nothing runs in linear time."
    status := .checked
    evidence := [``EvalP.cost_le, ``cost_le_copies, ``poly_of_log_copies, ``isForkT,
      ``isForkT_no_copies, ``isForkT_linear]
    inDisp := "OPTIMIZER.typ §4 wants cost bounds as grades; the copy count is the resource that \
      bounds cost here."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Bound the copies (essential or not) and the cost follows; inspection by \
      triage is free."
    caveats := "Strict evaluation (EvalC); a typing discipline that bounds copies is not given."
    docs := [plan, "TreeCalculus/Complexity.lean"]
    newerThanDocA := true },

  { id := "scheduling.two-competitive"
    area := .scheduling
    title := "Every schedule needs span and work/p rounds; greedy is within a factor of two"
    statement := "A schedule is any sequence of rounds, each running at most p steps whose \
      predecessors have run. Every schedule takes at least span and work/p rounds; greedy \
      scheduling is a schedule and is never more than twice as long as any schedule."
    status := .checked
    evidence := [``SP.Exec, ``SP.Sched, ``SP.Sched.lower, ``SP.greedy_sched,
      ``SP.greedy_two_competitive]
    inDisp := "SPATIAL_IC.md: confluence leaves the scheduler only a rate policy."
    dispFiles := ["research/interaction-combinator/SPATIAL_IC.md"]
    suggestion := "Any greedy policy is within a factor of two of the best possible on the same \
      cost graph."
    caveats := "Round model on series-parallel cost graphs."
    docs := [plan, "TreeCalculus/Optimal.lean"]
    newerThanDocA := true },

  { id := "evaluation.memo"
    area := .evaluation
    title := "With a correct cache, the memo changes no result and never adds cost"
    statement := "With a fixed cache whose entries are disp's results, a cached application must \
      be answered from the cache at cost 0, so the count is disp's count of the dispatches that miss (leaf and stem heads and K-literal branches cost nothing, as in disp's count); the \
      result and count are determined, the result is disp's, the count is exactly disp's with \
      the empty cache, never increases as the cache grows, and so is at most disp's. A \
      memoizing evaluator that records each application it dispatches keeps its table correct, \
      never costs more than the cache it starts from, and answers a repeated application at \
      no cost; from the empty table its count is exactly the number of distinct charged \
      applications of disp's run, which can be exponentially below disp's count."
    status := .checked
    evidence := [``EvalM, ``CacheOK, ``EvalM.le_disp, ``EvalM.evalD, ``EvalDisp.evalM,
      ``EvalM.det, ``EvalM.antitone, ``EvalM.noCache_iff, ``EvalDisp.memo, ``EvalMS,
      ``EvalMS.evalD, ``EvalMS.det, ``EvalMS.le_static, ``EvalMS.le_disp, ``EvalMS.twice, ``EvalMS.dispatches, ``EvalMS.nil_distinct, ``memo_tower, ``memo_skip,
      ``EvalDisp.memoS, ``memo_strict]
    inDisp := "src/core/tree.ts: with the memo on, steps count memo misses only."
    dispFiles := ["src/core/tree.ts"]
    suggestion := "Bounds proved in the memo-off count remain upper bounds with the memo on."
    caveats := "The cache is assumed correct; how disp keys and trims it is not modelled."
    docs := [plan, "TreeCalculus/Optimal.lean"]
    newerThanDocA := true },

  { id := "scheduling.duplication-cost"
    area := .scheduling
    title := "A grade-1 binder adds no duplication cost beyond its body"
    statement := "Charging each essential copy the size of the value copied and every other S \
      step nothing (a net that simplifies a duplicator with an erased output), the charge is \
      determined; a compiled closure pays at least its body's duplication cost and at most that \
      plus the argument's size per application node that uses the variable on both sides (the \
      upper bound can be strict); for a binder of grade at most 1, exactly its body's cost."
    status := .checked
    evidence := [``EvalW, ``EvalW.det, ``Expr.lamA_dupcost, ``Expr.lamA_dupcost_strict,
      ``Usage.graded_dupcost]
    inDisp := "RUST_IC_NET_DESIGN.md §7: the usage grade picks the duplicator species; \
      tc-net.typ: duplicators propagate through values."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md",
      "research/interaction-combinator/tc-net.typ"]
    suggestion := "The cost model in which grade one means 'no duplicator' is this one."
    caveats := "A cost model of duplicators, not a formalization of the net."
    docs := [plan, "TreeCalculus/Optimal.lean"]
    newerThanDocA := true },

  -- Interop
  { id := "interop.universality-price"
    area := .interop
    title := "A transpiler into disp should preserve PERs, not trees"
    statement := "Trees compute exactly the partial recursive functions, so every effective \
      language embeds. An embedding that sends source-equivalent programs to \
      behaviourally equal trees with different code is not fully abstract, since reflective \
      contexts tell such trees apart (two programs for the identity are distinguished by a \
      third). Source guarantees such as parametricity return for typed \
      programs only."
    status := .partlyChecked
    evidence := [``Tree.church_turing, ``Tree.app_partrec_iff, ``Bridge.kleeneFirst,
      ``Tree.intensional_observation, ``Tree.abstraction]
    inDisp := "The README wants other languages re-created in and transpiled to disp; \
      parametricity is false by design (research/THE_NATURE_OF_ABSTRACTION.typ). No \
      statement of what a translation should preserve was found."
    dispFiles := ["README.md", "research/THE_NATURE_OF_ABSTRACTION.typ", "FOUNDATIONS.md"]
    suggestion := "State a translation's correctness as preservation of the source type's PER, \
      and expose source guarantees only behind that type."
    caveats := "Non-full-abstraction is shown by the intensional observation, not as a \
      separate theorem about a particular source language; the recommendation is a reading."
    docs := [docA ++ "#8-universality-has-a-price-and-the-price-is-a-type"] },

  -- Foundations
  { id := "foundations.effective-topos"
    area := .foundations
    title := "Behavioural types over trees live in the effective topos"
    statement := "Predicates realized by trees form a tripos; it is the effective tripos, \
      proved against Mathlib's own enumeration of partial recursive functions. The category of \
      sets with a realized equality is an elementary topos in Mathlib's vocabulary (finite \
      limits, cartesian closure, a subobject classifier), equivalent to partitioned assemblies \
      with realized equivalence relations. The code modality □ is the projective cover. Tree \
      calculus picks out no new class of categories: its intensionality lives in the \
      presentation, not in a categorical invariant."
    status := .partlyChecked
    evidence := [``RObj.elementaryTopos, ``Bridge.kleeneFirst, ``Bridge.effective_tripos,
      ``Tree.entK_iff_trees, ``PartitionedRelation.equivalence, ``Asm.box_cover,
      ``Asm.partitioned_projective, ``RObj.per_discrete]
    inDisp := "archive/OEQ_PLAN.md: 'That is the realizability setting, and it is a genuine \
      topos.'"
    dispFiles := ["archive/OEQ_PLAN.md"]
    suggestion := "Results about type theory in the effective topos and about PER models apply \
      to disp's behavioural types unchanged; nothing about them needs re-deriving for trees."
    caveats := "Same tripos is checked; that the topos is the effective topos follows by the \
      standard tripos-to-topos construction, not formalized. Mathlib has no topos class at \
      this revision, so ElementaryTopos is stated in the bridge in Mathlib's terms."
    docs := [docA ++ "#the-mathematics-the-consequences-need"] },

  { id := "foundations.cheap-models"
    area := .foundations
    title := "Models are cheap and application is first-order"
    statement := "A model needs an object D ≅ (1 + D + D × D)⊥ with application defined by \
      recursion over that decomposition, not a reflexive object D ≅ D → D. Application is a \
      first-order program over trees, and the tree-computable and well-formed first-order \
      unary partial maps are the same class: defunctionalisation read backwards. Terms up to \
      convertibility are the free tree algebra and the closed ones the initial one; the \
      equational logic is complete."
    status := .checked
    evidence := [``TreeReflexive.toTreeAlgebra, ``Lazy.treeReflexive, ``Tree.app_definable,
      ``Tree.exact_correspondence, ``UnaryPartialMap.unary_correspondence,
      ``Tm.termModel_initial, ``Tm.conv_iff_valid, ``TreeAlgebra.not_extensional]
    suggestion := "A first-order IR over trees loses nothing: every well-formed first-order \
      program compiles exactly to a tree, and every tree is one."
    docs := [docA ++ "#the-mathematics-the-consequences-need"] },

  { id := "foundations.arity-three"
    area := .foundations
    title := "Arity 3 is the right specification; wider nodes are a representation"
    statement := "In the family of calculi with one operator that fires at k arguments, three \
      is the smallest arity at which closures fit, and there they fit exactly. Arity-3 values \
      grow like 3^n against a Catalan cap of 4^n for every arity, so above 3 density improves \
      by at most about a quarter while nodes widen. Wider nodes are best treated as a \
      representation beneath unchanged semantics: theorems about meaning untouched, cost \
      theorems shifted by a constant."
    status := .argued
    evidence := []
    inDisp := "Node width in rust-ic-net (RUST_IC_NET_DESIGN.md §2, T₁/T₂ blocks)."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    caveats := "A counting argument, not a uniqueness theorem. docs/scripts/arity.py \
      reproduces the numbers."
    docs := [docA ++ "#why-three-a-family-of-calculi", "docs/source/after-the-report.md",
      "docs/scripts/arity.py"] },

  { id := "recursion.one-judgement"
    area := .recursion
    title := "One typing judgement on disp's evaluator, with both recursion rules and usage intervals"
    statement := "A typing judgement for tree expressions compiled by the affine abstraction and \
      evaluated with the K-discard and disp's count has dependent function types carrying a usage \
      interval [lo, hi], a flag choosing a partial or a total reading, the Löb rule for fix in the \
      partial reading and the induction rule (a decreasing measure) in both. Every rule is sound; a \
      closed derivation gives partial correctness, or termination with correctness; a value of a \
      function type with lo ≥ 1 is never a constant function, so speculating at its application \
      nodes is correct and can be added to the scheduler's certificate."
    status := .checked
    evidence := [``JTyped, ``JTyped.sound, ``JTyped.partial_correct, ``JTyped.total_correct,
      ``JTyped.not_const, ``jCert_ok, ``judged_schedule, ``loop_partial_not_total, ``count_judged, ``JTypedC.sound, ``count_judged_costed, ``SemT.triage,
      ``JTypedS.inputs_bounded]
    inDisp := "The graded Pi (x :_{s,c} A) -> B and the deferred wf_fix / Total rule \
      (research/sequent.typ; lib/prelude.disp: fix 'still needs the totality story')."
    dispFiles := ["research/sequent.typ", "lib/prelude.disp"]
    suggestion := "A single judgement can carry both recursion rules, distinguished by a flag, \
      with the strictness bit read off the lower end of the usage interval."
    caveats := "Costs are carried by the total judgement JTypedC (cost side conditions are semantic \
      premises; the partial reading has none); the upper grade bounds heap reads only on the \
      fragment JTypedS without recursion or triage; contexts are related on the diagonal; \
      relational Löb and improvement induction are not rules. A model, not disp's elaborator."
    docs := ["TreeCalculus/Judgement.lean", "docs/out/synthesis/sec-recursion.tex"]
    newerThanDocA := true },

  { id := "cost.copy-typed"
    area := .cost
    title := "A typing discipline under which reflective programs run in linear time"
    statement := "In an affine λ-calculus over trees with a triage former and copy-free constants \
      (no recursion; variables of function type used at most once), every closed program of type \
      data ⊸ A evaluates, on every input, with at most a static number of copies cost(p); hence its \
      work is at most 2^cost(p) · (2(|P| + |x|) + 1), linear in the input. Typed programs may \
      inspect code: a classifier of the rule a tree fires is typed. A program that applies its \
      input does exponential work and is not typable."
    status := .checked
    evidence := [``CopyTyped.Typed, ``CopyTyped.Typed.sound, ``CopyTyped.closed_copies,
      ``CopyTyped.closed_work, ``CopyTyped.Inert.no_copies, ``CopyTyped.classify_copies,
      ``CopyTyped.blowup_not_linear, ``CopyTyped.blowup_untyped, ``CopyTyped.twice_untypable]
    inDisp := "OPTIMIZER.typ §4 wants cost bounds as grades."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Affinity at function type, with data used freely, bounds copies statically, \
      and then cost is linear however much the program inspects."
    caveats := "Constant numbers of copies only: no iteration construct; the constant 2^cost(p) \
      is very loose; strict evaluation, not disp's count; no type inference. The shape of the \
      result is the known one for affine calculi without recursion."
    docs := ["TreeCalculus/CopyTyped.lean", "docs/out/synthesis/sec-parallel.tex"]
    newerThanDocA := true },

  { id := "foundations.guarded-tripos"
    area := .foundations
    title := "A guarded realizability tripos over trees, with an internal Löb rule"
    statement := "Step-indexed predicates on sets, with entailment realized by one tree uniformly \
      in the index, form a tripos (Heyting prealgebras, quantifiers adjoint to reindexing, \
      Beck–Chevalley, a generic predicate) containing the realizability tripos over trees as the \
      constant predicates. With later defined as the index shift of a suspension, the Löb rule \
      (▷φ ⇒ φ) ⊢ φ is an entailment realized by one fixed tree. With the bare index shift it is \
      not: the bare shift does not preserve every entailment and has no uniform Löb realizer. For the function types of disp's count the \
      bare shift suffices, realized by fix."
    status := .checked
    evidence := [``GPred, ``GEnt, ``GPred.imp_adj, ``GPred.ex_adj, ``GPred.all_adj,
      ``GPred.ex_beck_chevalley, ``GPred.all_beck_chevalley, ``GPred.generic_spec, ``GPred.lob,
      ``GPred.lob_GL, ``GPred.not_later_bot, ``GPred.no_total_force, ``GPred.shift_lob_fails,
      ``GPred.lob_piD, ``GPred.ofR_ent_iff, ``GEntPt, ``GPred.impPt_adj, ``GPred.lob_pt, ``GPred.pt_not_uniform]
    inDisp := "Guarded recursion for disp's streams and fix; the Löbian ceiling of self-verification."
    dispFiles := ["research/sequent.typ"]
    suggestion := "Under eager evaluation the later modality on data must suspend; on functions \
      the step count is already the clock."
    caveats := "The tripos-to-topos construction is standard and not formalized; which topos the \
      tripos presents (presheaves on ω over the effective topos?) is not determined. Constructions \
      of this kind are probably known; the literature was not checked."
    docs := ["TreeCalculus/GuardedTripos.lean", "docs/out/synthesis/sec-guarded.tex"]
    newerThanDocA := true },

  { id := "checker.sealing-functions"
    area := .checker
    title := "Sealing with hypotheses that may be called"
    statement := "Sealed evaluation extended with neutral answers of calls: a run on holes that \
      finishes stands for every filling, at its count plus disp's charge for the calls it made, and \
      the filled run terminates exactly when those calls do. If two fillings relate each hole by a \
      relation whose pairs are related functions, and every application already present in the \
      inputs is a terminating call of a neutral under the first filling (as when the inputs are \
      trees with holes and no answers), the two answers are related by the skeleton relation. A sound walker finds such runs; it refuses triage on a neutral, a neutral at the \
      head of a function, and the K-discard test on a neutral."
    status := .checked
    evidence := [``EvalN, ``EvalN.fill, ``EvalN.fill_iff, ``EvalN.free, ``EvalN.free_fo,
      ``EvalH.toN, ``sealedFn_related, ``runN_sound, ``walker_refuses, ``EvalA.fill, ``EvalA.free, ``walkA_fill, ``kagree_needed, ``plain_kdiscard_inspects]
    inDisp := "The walker and bind_hyp (lib/kernel/kernel.disp, walk_with); archive/TOWER.md keeps \
      'sealing preserves parametricity' outside the trusted core."
    dispFiles := ["lib/kernel/kernel.disp", "archive/TOWER.md"]
    suggestion := "A walker may let hypotheses be called if it never asks whether a neutral, or a \
      value headed by one, is a constant function; disp's walker avoids the test by evaluating S \
      strictly. It should also refuse, or split on, a neutral at the head of an applied fork; \
      a check on the head in walk_with's fork case (hypotheses, stuck eliminators, open chains) \
      closes every observed instance."
    caveats := "EvalN refuses a plainly compiled call h a (the K-discard tests h), so calls there go \
      through S (K I); EvalA instead branches at that test, recording an assumption on the \
      filling, and its free theorem needs related values to agree on what the K-discard sees. \
      Triage on a neutral and a fork headed by a neutral applied as a function are still \
      refused. The free theorems need the hypotheses related on every argument pair of the \
      skeleton relation. Observed on disp at fe88a98: its walker refuses triage on a neutral \
      argument and evaluates S on open values without the K-discard, but does not refuse a \
      neutral at the head of an applied \
      fork, which lets it accept a false equation (docs/out/for-disp/walker-head-gap.md)."
    docs := ["TreeCalculus/SealingFn.lean", "docs/out/synthesis/sec-sealing.tex"]
    newerThanDocA := true },

  { id := "checker.sealing-split"
    area := .checker
    title := "Splitting a hypothesis by its type instead of refusing"
    statement := "Where a sealed run would inspect a hole (apply it, triage on it, have it at the \
      head of an applied fork, or test it at the K-discard), a walker may instead split the hole \
      into the constructor patterns of its type (for Nat: zero, or succ of a fresh Nat hole) and \
      go on in each case. Each leaf of the resulting decision tree is a sealed run on the refined \
      inputs, so it stands for every filling of its holes at exactly its count, and when the \
      walk succeeds on inputs whose holes lie in the context, every typed filling is an instance \
      of exactly one leaf. A function whose leaves all answer natural patterns maps naturals to \
      naturals (checkNat). Within a leaf, fillings of its holes related by any relation give \
      results of the leaf's skeleton; across a depth-one split, naturals related by a relation \
      that keeps them in the same case give results related by its extension to predecessors \
      (succRel), and the condition cannot be dropped. Separately: for every tree used as a \
      hypothesis's encoding, some natural (zero or succ zero) answers at the head of an applied \
      fork while the encoding does not answer the same."
    status := .checked
    evidence := [``sig_cover, ``sig_disjoint, ``runS_sound, ``runS_fill, ``runS_cover,
      ``runS_unique_inst, ``runS_complete_fill, ``checkNat_sound, ``badT_rejected, ``zeroT_zero,
      ``zeroT_treeSig, ``split_free_inst, ``split_free_depth_one, ``split_agree_needed,
      ``head_reads_encoding, ``fork_encoding_unsound, ``runB_stuck_no_run]
    inDisp := "walk_with in lib/kernel/kernel.disp records a call when a neutral is applied, \
      evaluates S on open values without the K-discard, and refuses triage on a bare neutral \
      argument; the patch in docs/out/for-disp/walker-head-gap.md also refuses every symbolic \
      value at the head of an applied fork and as a triage argument. The fallback \
      self x (Acc f) observes a neutral argument through its type's observation rows."
    dispFiles := ["lib/kernel/kernel.disp", "lib/kernel/types.disp"]
    suggestion := "Refusing keeps parametricity for every relation and one cost for every input; \
      splitting by the type's constructors accepts functions that are true by case analysis \
      (λh. △ h △ △ is zero on every natural) at the price of free theorems only for relations \
      that respect the split and a cost per branch. The split must follow the type: split by the \
      raw shapes of trees, the same function does not finish."
    caveats := "Holes only: answers of calls (EvalN, EvalA neutrals) are not split. Two types \
      (nat, tree) with fixed signatures. Coverage assumes the inputs' holes lie in the context. \
      No completeness beyond the fuel; splitting need not end. \
      Cross-branch parametricity is proved for one Nat hole and a depth-one tree only. Whether \
      disp's walker can split this way (an Elim frame with the constructor arms) is not checked."
    docs := ["TreeCalculus/SealingSplit.lean", "docs/out/synthesis/sec-sealing.tex"]
    newerThanDocA := true },

  { id := "checker.split-calls-depth"
    area := .checker
    title := "Splitting the answers of calls, and parametricity across splits of any depth"
    statement := "A sealed run may split the answer of a call h a, with h : D -> Nat, into zero or a \
      successor, recording the assumption; each branch of the resulting decision tree stands for \
      every filling that meets its assumptions and whose calls answer, at the branch's count plus \
      disp's charges for the calls, and a filling whose marked hypotheses answer naturals meets \
      exactly one branch. Across a split tree of any depth over Nat and Tree holes, two typed \
      fillings take the same leaf exactly when they agree on every shape the leaf's refinement \
      examined; related fillings that agree there run at the leaf's count to its result, filled \
      with corresponding subtrees of related trees."
    status := .checked
    evidence := [``EvalR.fill, ``runSR_sound, ``SDec.eq_select_of_sat, ``runSR_complete_fill,
      ``runSR_complete_fill_typed, ``ktestT_split, ``ktestT_zero, ``split_free, ``split_free_rel,
      ``same_branch_iff, ``respectsSplit_agreesWith, ``split_agree_needed_two,
      ``split_agree_needed_three]
    inDisp := "walk_with refuses (patched) or reads (unpatched) the shape of a call's answer; the \
      confirmer's search splits only input symbols."
    dispFiles := ["lib/kernel/kernel.disp", "lib/tests/confirmer.test.disp"]
    suggestion := "A checker may case-split on what a hypothesis returns, not only on the \
      hypothesis, and keep exact coverage; parametricity then holds exactly for relations that \
      agree on the shapes the split examined."
    caveats := "Answers of calls into Nat only; the predecessor of a split answer is represented \
      as a call, so coverage needs answers of those calls (PredOK, given by disp's answers). No \
      parametricity across a split of a call answer; no analogue of fill_iff for EvalR; the \
      necessity of agreement is shown by examples at depths two and three, and in general by \
      same_branch_iff; no completeness beyond fuel and splitting depth."
    docs := ["TreeCalculus/SplitCalls.lean", "TreeCalculus/SplitParam.lean"]
    newerThanDocA := true },

  { id := "checker.split-calls-free"
    area := .checker
    title := "Splitting call answers: the converse, and parametricity across the split"
    statement := "Under a branch's recorded assumptions on call answers, disp's evaluator finishes \
      on the filled inputs exactly when every call the run made finishes, and then with the \
      filled result at the branch's count plus the calls' charges. Two related fillings take the \
      same branch exactly when their call answers look the same to the split (KAgree at the \
      branch's neutrals), and then give results related by the skeleton relation at that count; \
      without the agreement the branch and the count can differ."
    status := .checked
    evidence := [``EvalR.answers_of_run, ``EvalR.fill_iff, ``EvalR.run_iff, ``runSR_run_iff_typed,
      ``EvalR.free, ``EvalR.free_fo, ``SDec.same_branch_iff, ``runSR_free, ``runSR_free_fo,
      ``ktestT_run_iff, ``ansAgree_needed]
    caveats := "Answers into Nat only; predecessors of split answers need S to relate them (derived \
      when S-pairs are functions, assumed in the first-order form). The counterexample is for the \
      first-order form. No form in which S respecting KAgree gives the agreement."
    docs := ["TreeCalculus/SplitCallsFree.lean"]
    newerThanDocA := true },

  { id := "checker.walker-model"
    area := .checker
    title := "A model of disp's walker with stand-ins: what it may read"
    statement := "Model the tree-calculus core of disp's walker on trees with three kinds of \
      stand-in (hypotheses, answers of calls, pending operations), each encoded as a fork, \
      parameterised by which stand-ins it reads by their encoding at the head of an applied fork \
      and as a triage argument. A walker is sound when every stand-in it may read fills to the \
      same tree through its encoding. The walker that reads none (disp's walker with the patch) \
      is sound for every filling of the hypotheses, every meaning of the pending operations, and \
      call answers that are disp's, provided the calls it records terminate; a walker that reads \
      a hypothesis at the head, as disp's did, is unsound for every encoding. Hypotheses, and \
      chains of calls rooted at one, are never faithful; a pending operation whose sealed run on \
      a hole finishes with a fork (a template) is faithful when so represented, and a walker that \
      reads templated stand-ins and refuses hypotheses, call answers and untemplated operations \
      is sound."
    status := .checked
    evidence := [``Walk.sound, ``Walk.guarded_sound, ``guarded_fill, ``Walk.guarded_leaky,
      ``leaky_head_unsound, ``leaky_twoT_unsound, ``leaky_op_unsound, ``hole_not_faithful,
      ``neu_not_faithful, ``Walk.faithful_sound, ``tmpl_faithful, ``redesign_sound,
      ``kPending_redesign]
    inDisp := "walk_with (lib/kernel/kernel.disp): w_fork, w_s, the call branch and the native \
      fast path; the stand-ins make_hyp, wait elim_stuck, wait tree_eq, open chains."
    dispFiles := ["lib/kernel/kernel.disp", "lib/prelude.disp", "archive/OEQ_PLAN.md"]
    suggestion := "Either guard every stand-in at every inspection site, in the value walker and \
      the form walker, or represent every value derived from a hypothesis by its real tree so that, \
      where every deferred operation has a template, only hypotheses and their calls need \
      guarding; row D (the eliminator branch's self) needs its own fix \
      (docs/out/for-disp/kernel-soundness-note.md)."
    caveats := "Only the tree-calculus core of walk_with: no Elim/Acc frames, tree_eq decision, \
      is_neutral callback, typing or forged-neutral checks; no step counts. A call of a pending \
      operation is modelled as a call, where disp extends the chain, so the model's unpatched \
      walker reads less than disp's. The encoding in the examples is schematic, so \
      leaky_op_unsound is a counterexample in the model (disp's instances are observed). Whether \
      disp's tree_eq and eliminators have templates is not checked."
    docs := ["TreeCalculus/WalkModel.lean", "docs/out/for-disp/kernel-soundness-note.md",
      "docs/out/synthesis/sec-readings.tex"]
    newerThanDocA := true },

  { id := "checker.symbolic-machine"
    area := .checker
    title := "A proved symbolic machine for disp's checker"
    statement := "disp's paused machine (lib/machine.disp) computes disp's evaluator at its count: \
      it finishes with r after exactly k counted steps iff EvalDisp f x r k. The same machine \
      over partly-known values (typed symbols outside the tree encoding, half-known stems and \
      forks, neutral call answers), which stops with Need where a rule would read a symbol's \
      shape (the head of an applied fork, a triage argument, the K-discard, kc and C fast-path \
      tests, a data symbol in function position), \
      satisfies the run lemma as a conditional, cost-preserving simulation: a symbolic run to a \
      value is disp's evaluation of every instance, at the symbolic count plus disp's charge for \
      the calls, given answers for those calls (with no calls, one count for every instance). \
      Splitting a needed symbol by its type's table covers each typed instance exactly once, \
      and every step commutes with renaming symbols that keeps arrows arrows, so no rule reads a \
      symbol's encoding. The \
      search's Proved, for a check stable under instantiation (proved for natV, boolV, eqV), \
      holds for every typed member (partially; totally when no call was made), \
      and Refuted names a member on which disp's evaluator gives a rejected answer."
    status := .checked
    evidence := [``evalDisp_iff_reach, ``machine_iff, ``machine_count, ``SymM.smStep_sim,
      ``SymM.smStep_lockstep, ``SymM.smRun_sound, ``SymM.smRun_uniform, ``SymM.smRun_evalDisp,
      ``SymM.smRun_evalDisp_truthful, ``SymM.split_cover, ``SymM.split_unique,
      ``SymM.split_back, ``SymM.smRun_rename, ``SymM.checkClaim_proved, ``SymM.checkClaim_total,
      ``SymM.checkClaim_refuted, ``SymM.twoT_checks, ``SymM.disp_compiled_examples,
      ``SymM.smStep_lockstep_settle, ``SymM.memV_stable, ``SymM.checkClaim_mem,
      ``SymM.dispI_symbolic, ``SymM.dispApply_nat, ``SymM.higher_order_open,
      ``SymM.kfree_eval, ``SymM.split_back_alts, ``SymM.dispTwice_nat, ``SymM.dispCurry_nat]
    inDisp := "lib/machine.disp (the paused machine), lib/tests/confirmer.test.disp (the Val \
      vocabulary and search), STREAM_TYPES_PLAN.md Part 3 (the planned symbolic machine and its \
      run lemma). A disp transliteration, lib/symbolic.disp with 38 tests, agrees exactly with \
      the Lean definitions on 38,965 random comparisons (observed); it is in \
      docs/out/for-disp/symbolic/, not in disp."
    dispFiles := ["lib/machine.disp", "lib/tests/confirmer.test.disp", "STREAM_TYPES_PLAN.md"]
    suggestion := "Use the symbolic machine, with its K-discard split, as the checking walker \
      (disp's plan has it for the confirmer); its unknowns cannot be read, compared or forged as \
      trees, which removes the mechanism behind rows A to C of \
      docs/out/for-disp/kernel-soundness-note.md; it checks row A's kind of claim, while rows B, \
      B' and C need the form walker and Eq types."
    caveats := "With the identity rule, a K-discard call rule and an arrow rule (partial \
      membership of arrow codes), disp's {f} => f t on f : Nat -> Nat is proved; with the K \
      split (a function symbol is split into K w or a non-K function), {f} => f (f t) and a \
      curried hypothesis applied twice, {f} => f t t, are proved too. Codes Nat, Bool, Tree and \
      arrows only here (induction tokens and quotients are in SymInduction/SymQuotient); no \
      recognizers run on symbols, grounding, or the kernel's typing machinery (Elim, \
      Acc, the equation ledger). This simulation is forward only; with calls, Proved is partial \
      correctness. The search's depth counts the final check. The worked examples twoT/badT/zeroT are compiled by this repository; \
      disp's own trees are in disp_compiled_examples."
    docs := ["TreeCalculus/DispMachine.lean", "TreeCalculus/SymMachine.lean",
      "TreeCalculus/SymSearch.lean", "docs/out/for-disp/kernel-soundness-note.md"]
    newerThanDocA := true },

  { id := "checker.symbolic-reverse"
    area := .checker
    title := "The symbolic machine backwards: a conditional two-way correspondence"
    statement := "Given answers for its calls, every step of the symbolic machine is matched by \
      the concrete machine backwards too: a step is free and strictly lighter, or its first \
      concrete step leads to the next instance, or it stops at Need (and a typed instance follows \
      exactly one branch) or Stuck (only ever on a function symbol, a call answer or a \
      quotient symbol). If an \
      instance finishes within N steps, fuel above weight + 5N ends the symbolic run at Done with \
      that instance's answer, Need or Stuck, at exactly the symbolic count plus the calls' \
      charges; a symbolic Done is each instance's only evaluation. If every typed instance \
      finishes within N, no branch of the search runs out of fuel."
    status := .checked
    evidence := [``SymM.smStep_reverse, ``SymM.smRun_reverse, ``SymM.smRun_evalDisp_iff,
      ``SymM.smRun_done_truthful, ``SymM.lag_bisim, ``SymM.everyLeaf_noFuel,
      ``SymM.checkClaim_complete, ``SymM.fuel_count_not_enough]
    inDisp := "STREAM_TYPES_PLAN.md Part 3 states the run lemma as a bisimulation (see \
      checker.bisimulation)."
    dispFiles := ["STREAM_TYPES_PLAN.md"]
    suggestion := "A checker may read a verdict off a symbolic run knowing it is neither ahead of \
      nor behind any instance, given answers for the calls."
    caveats := "A conditional correspondence, not a bisimulation: the clauses assume answers for \
      the calls, and a diverging call has no concrete counterpart (the bisimulation, over the run \
      under a filling, is checker.bisimulation). Fuel equal to the concrete count \
      is not enough (fuel_count_not_enough). The depth bound and the absence of Stuck are \
      hypotheses here; both are derived in checker.progress. checkClaim_complete's leaf hypotheses, once fuel leaves are excluded, are \
      equivalent to Proved; its content is that exclusion."
    docs := ["TreeCalculus/SymReverse.lean"]
    newerThanDocA := true },

  { id := "checker.form-walk"
    area := .checker
    title := "Forming dependent types, forging, and the eliminator slip, in a model"
    statement := "In a model with a small universe of types (False, Tree, Eq a b) and dependent \
      products checked as partial correctness: forming a codomain by running the family on a \
      hypothesis's stand-in, with a native two-valued tree_eq, accepts for every encoding a claim \
      false at zero or one; forming it with the symbolic machine is sound, and refutes those \
      claims with ground witnesses; a three-valued tree_eq on partly-known values is sound. When \
      stand-ins are trees, any check of trees that accepts the identity at A -> A accepts a forged \
      constant function, which for e outside A is not a member; on the symbolic machine no \
      program creates a symbol. Passing the eliminator itself where its fixed point is meant \
      builds a different tree at every argument, with the same behaviour."
    status := .checked
    evidence := [``FormWalk.native_unsound, ``FormWalk.symPi_sound, ``FormWalk.symPi_refuted,
      ``FormWalk.teqV_sound, ``FormWalk.teqN_unsound, ``FormWalk.no_neutrality_reader,
      ``FormWalk.forge_dilemma, ``FormWalk.program_syms, ``FormWalk.rowD]
    inDisp := "Rows B, B', C, D of docs/out/for-disp/kernel-soundness-note.md: walk_open_at with \
      native_teq and honest_is_neutral, make_hyp provenance, the eliminator branch \
      (lib/kernel/kernel.disp)."
    dispFiles := ["lib/kernel/kernel.disp", "archive/OEQ_PLAN.md"]
    suggestion := "Form codomains with the symbolic machine, keep unknowns outside the tree \
      encoding so they cannot be forged, and pass the fixed point in the eliminator branch."
    caveats := "A model: types are a small universe of trees; tree_eq inside programs is a zero \
      test; the family and the body are checked in one run, where disp forms then judges (the \
      two-phase order is checker.form-two-phase); \
      the hypothesis encoding is schematic; row B' uses an abstract neutrality reader; the \
      pending-operation forging assumes the stand-in representation; row D is outside the \
      machine, and that the two eliminator partials agree on every argument is checked on \
      samples only."
    docs := ["TreeCalculus/FormWalk.lean", "docs/out/for-disp/kernel-soundness-note.md"]
    newerThanDocA := true },

  { id := "checker.induction-quotients"
    area := .checker
    title := "Induction tokens and quotient codes in the symbolic machine"
    statement := "With an induction token licensed only on proper pieces of the input, a proved \
      claim about a recursive function holds at every member of the domain wherever the function \
      finishes (well-founded induction on input size); every nat_rec with base in c and step in \
      c -> c maps naturals into c, for c = Nat, Bool, Tree, from one schematic search; a run never \
      stops for lack of fuel when the fuel exceeds one instance's count. Quotient codes judge at \
      their base; equality at a quotient compares computed normal forms; a proved respect claim \
      f n = f (nf n) holds at every member of the base, for any base. Refutations of induction, \
      equality and respect claims are genuine counterexamples (a computed non-member, or \
      computed normal forms that differ)."
    status := .checked
    evidence := [``SymM.fixD_unfolds, ``SymM.inSearch_proved, ``SymM.checkInd_sound,
      ``SymM.checkIndV_refuted, ``SymM.smRun_fuel_steps, ``SymM.smRun_fuel_count,
      ``SymM.natRec_sound, ``SymM.Code.notMemB_sound, ``SymM.sameAt_sound, ``SymM.checkEq_sound,
      ``SymM.checkEq_refuted, ``SymM.checkResp_sound, ``SymM.checkResp_refuted,
      ``SymM.checkRespAt_sound, ``SymM.checkRespAt_refuted, ``SymM.checkEqQ_sound,
      ``SymM.checkEqQ_refuted, ``SymM.checkMemQ_sound, ``SymM.checkMemQ_refuted]
    inDisp := "The confirmer's induction licence (apply_ih_at, AssumedFn tokens), normalizer \
      clause and quotient codes (lib/tests/confirmer.test.disp); holes H1 and H6 of \
      docs/out/for-disp/confirmer/."
    dispFiles := ["lib/tests/confirmer.test.disp"]
    suggestion := "The confirmer's induction licence and quotient checks have a proved \
      counterpart; refute only through a computed non-member or computed differing normal forms."
    caveats := "Partial correctness where calls (tokens, normalizers) were made. The token is a \
      function symbol checked when its answer is judged, not when called. Respect claims compare \
      answers as trees and need a known step (respect at a quotient codomain compares normal \
      forms and needs both to finish); the normalizer is not checked to be idempotent. Equality \
      and membership claims over a quotient domain split along the base. Termination of the \
      search is in checker.search-termination; for nat_rec it is shown for the one schematic \
      search, not for each member. Generic checkClaim Refuted is a ground rejection, a \
      counterexample only where the check is complete."
    docs := ["TreeCalculus/SymInduction.lean", "TreeCalculus/SymQuotient.lean"]
    newerThanDocA := true },

  { id := "checker.bisimulation"
    area := .checker
    title := "The run under a filling is stuttering-bisimilar to the concrete machine"
    statement := "With truthful answers, relating a symbolic configuration under a typed filling \
      to every concrete state at its instance or inside its step in progress, and a configuration \
      pending on a call that never finishes to its instance's run, is a stuttering bisimulation \
      in well-founded form, on runs that are never stuck: related states observe the same \
      answer, each step of either side is matched by finitely many steps of the other, and \
      neither side takes infinitely many unmatched steps. So the concrete machine finishes with R \
      exactly when the run under the filling reaches Done with an instance R, and diverges exactly \
      when that run is infinite; a pending step is a call disp's evaluator does not finish. \
      Each branch of the search a typed filling follows is a prefix of the run under it: with \
      enough fuel and depth the instance finishes with R exactly when that branch ends at an \
      answered Done leaf whose instance is R, and diverges exactly when every branch it follows \
      ends out of fuel, out of depth or at an unanswered call."
    status := .checked
    evidence := [``SymM.branch_run, ``SymM.sStep_need, ``SymM.branch_result, ``SymM.branch_diverge,
      ``SymM.run_lemma, ``SymM.WFBisim.symm, ``SymM.WFBisim.inf_iff, ``SymM.sMeas_split,
      ``SymM.instR_wfBisim, ``SymM.instR_inst, ``SymM.instR_result, ``SymM.instR_diverge,
      ``SymM.instR_pend, ``SymM.sStep_pend, ``SymM.callOmega_pend]
    inDisp := "STREAM_TYPES_PLAN.md Part 3 states the run lemma as a bisimulation."
    dispFiles := ["STREAM_TYPES_PLAN.md"]
    suggestion := "The plan's bisimulation holds for the run under one filling, with calls in \
      progress and diverging calls, provided the run is never stuck; the search's branch a \
      filling follows is a prefix of that run (SymBisimSearch)."
    caveats := "The run under a filling is defined, not computed: whether a step is pending asks \
      whether a call finishes, and a split takes the branch the filling follows. No relation on \
      the search tree's nodes is proved a bisimulation; branch fillings are unique only one \
      alternative at a time. Never stuck is a hypothesis here, derived from the search tree in \
      checker.progress. WFBisim is a sound variant \
      of Namjoshi's well-founded form (rank on pairs, no guard in the third clause); equivalence \
      with the path-based definition is not proved. The search depth is bounded in \
      checker.progress, not by this measure."
    docs := ["TreeCalculus/SymBisim.lean", "TreeCalculus/SymBisimSearch.lean"]
    newerThanDocA := true },

  { id := "checker.progress"
    area := .checker
    title := "Never stuck and a search depth, derived from the search tree and the step count"
    statement := "If every leaf of the search tree is Done (a decided check), the run under any \
      filling never reaches Stuck; with a typed filling the run is then related to its instance, \
      so the bisimulation applies without assuming progress. Along a run whose instance \
      finishes in N concrete steps, the number of splits is at most pot m + 24N, where the start \
      of a claim has potential at most 14: so for a claim whose instances all finish within N \
      steps, depth above 24N + 14 leaves no branch out of depth, and with fuel above 5N + 2 and \
      no Stuck leaf (decided), the search proves every claim its check accepts."
    status := .checked
    evidence := [``SymM.stuckFree_iff, ``SymM.stuck_beyond, ``SymM.neverStuck_of_stuckFree,
      ``SymM.instR_of_stuckFree, ``SymM.smStep_pot, ``SymM.smStep_pot_live,
      ``SymM.srunN_splits_le, ``SymM.everyLeaf_noDepth, ``SymM.checkClaim_noDepth,
      ``SymM.claim_neverStuck, ``SymM.checkClaim_complete_bounded, ``SymM.triage_not_neverStuck]
    inDisp := "The confirmer searches to a fixed depth (lib/tests/confirmer.test.disp)."
    dispFiles := ["lib/tests/confirmer.test.disp"]
    suggestion := "A checker can decide the absence of Stuck on its search tree, and choose its \
      depth from a step bound, instead of assuming either."
    caveats := "Sufficient, not necessary; the converse (a Stuck leaf is reached by a typed \
      filling) is shown on examples only. For an untyped filling 'never stuck' is not progress (a \
      Need may have no matching alternative). The step-count bounds need a uniform bound N, in \
      general unavailable for claims calling arbitrary function hypotheses; the decided check \
      still applies. Only Need splits are counted (not the induction search's rejection splits). \
      Constants are not tight; the size of the search tree is not bounded."
    docs := ["TreeCalculus/SymProgress.lean"]
    newerThanDocA := true },

  { id := "checker.search-termination"
    area := .checker
    title := "The induction search settles, at a depth and fuel computed from the step"
    statement := "For a class of steps defined by runs (the token is not among the step's \
      symbols, one layer of the step costs at most B, and the spine of Nat, or the frontier of \
      any domain, after L splits is a leaf), the induction search's verdict at every depth above \
      L and every fuel from 5B+5 is its verdict at depth L+1 and the same fuel, and is neither \
      out of depth nor out of fuel. A proof and a refutation persist at every larger depth and \
      fuel. The schematic nat_rec search \
      is in the class; a member nat_rec 0 sOm with a never-finishing step, whose claim holds, is \
      out of fuel at every fuel and every depth from 2."
    status := .checked
    evidence := [``SymM.Closes.stable, ``SymM.checkIndV_noFuel, ``SymM.NatStructural.terminates,
      ``SymM.Structural.terminates, ``SymM.checkIndV_refuted_mono, ``SymM.natRecV_structural,
      ``SymM.natRec_member_open, ``SymM.natRec_member_holds]
    inDisp := "The confirmer's induction licence (lib/tests/confirmer.test.disp) searches with a \
      fixed depth and fuel."
    dispFiles := ["lib/tests/confirmer.test.disp"]
    suggestion := "A checker can compute the depth and fuel from the step's one-layer runs, and \
      should transfer nat_rec claims through the one schematic search rather than search each \
      member."
    caveats := "The search is a bounded function; 'terminates' means a verdict stable in depth \
      at each fuel above the bound, not out of depth or fuel, which may be Open; across fuels \
      only proofs and refutations are shown kept (an Open ground rejection may become a \
      refutation). The class is defined by runs and imposes no decrease on \
      the recursive call; the cost bound B is a hypothesis, derived for known steps from a \
      cover's runs. L is not bounded by B; that the search trees of the refuted examples never \
      close is argued, not proved. Bounds are sufficient, not tight."
    docs := ["TreeCalculus/SymTermination.lean"]
    newerThanDocA := true },

  { id := "checker.form-two-phase"
    area := .checker
    title := "Two-phase forming and Elim frames, in a model"
    statement := "A former that, as disp does, forms the codomain first (a symbolic run of the \
      family on the hypothesis, split where it needs it) and then judges the body against it is \
      sound: Proved gives the dependent product, and Refuted a member at which the body's value \
      is outside the formed type. It never contradicts the one-program former. A walker that \
      meets an eliminator on a neutral pushes one Elim frame holding the arms; with the arms \
      judged at the gate's types, model eliminators for Bool and Nat map every member into the \
      motive; the frame's type can be formed symbolically and judged. In the model, judging the \
      Nat step only as partial correctness is unsound under K-discard."
    status := .checked
    evidence := [``FormWalk2.twoPi_sound, ``FormWalk2.twoPi_total, ``FormWalk2.twoPi_refuted,
      ``FormWalk2.twoPi_symPi_compat, ``FormWalk2.walker_push, ``FormWalk2.elim_sound,
      ``FormWalk2.elimFrame_sound, ``FormWalk2.natElim_partial_unsound,
      ``FormWalk3.elimFrame_formed_sound, ``FormWalk3.judgeFrame_sound]
    inDisp := "Forming then judging in walk_open_at, and the walker's eliminator branch on a \
      neutral (lib/kernel/kernel.disp)."
    dispFiles := ["lib/kernel/kernel.disp"]
    suggestion := "Keep forming before judging, with codomains formed symbolically; keep judging \
      an eliminator's step by one run uniform in k (as disp does), not by partial correctness \
      case by case."
    caveats := "A model: phase 1 is the symbolic machine, not disp's form walker; the universe is \
      False, Tree, Eq a b; phase 2 judges the pair (codomain, value), with no type-directed vcheck. \
      Heads, neutrals and frames are records, not disp's trees; arities are fields; only Bool and \
      Nat have eliminators, with the arms built in; the frame's type is formed symbolically in \
      FormWalk3, failing on calls, and compared as a symbolic value. \
      The partial-step counterexample is for the model eliminator and judgement: run against \
      disp, Nat.elim skips the call too, but disp's checker judges the step by one symbolic run \
      uniform in k and rejects it (docs/out/for-disp/elim-partial)."
    docs := ["TreeCalculus/FormWalk2.lean", "TreeCalculus/FormWalk3.lean"]
    newerThanDocA := true },

  { id := "scheduling.net-duplication"
    area := .scheduling
    title := "In a model of the duplicator fragment of an interaction net, duplication costs size"
    statement := "In a polarised model of an interaction net with tree constructors, a duplicator \
      and an eraser, interactions commute (one-step diamond on well-formed nets), so normal forms \
      and interaction counts do not depend on the order. A duplicator on a tree of size s makes two \
      copies in exactly s interactions; one whose output is erased reaches a wire in 2s, and, in a \
      well-formed valid net (names form an antichain; every port names a duplicator present), the shortcut rule reaches the same \
      normal form 2s interactions sooner. The determined duplication cost EvalW is this \
      interaction count, routing copies costing zero after the shortcut."
    status := .checked
    evidence := [``INet.Step, ``INet.diamond, ``INet.Steps.confluent, ``INet.Steps.unique,
      ``INet.copy_tree_unique, ``INet.Valid, ``INet.short_sound, ``INet.valid_needed,
      ``INet.evalI_iff_evalW, ``INet.EvalI.det, ``INet.wf_needed]
    inDisp := "The duplicator choice lowered from the usage grade (RUST_IC_NET_DESIGN.md §7)."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Charge a duplicator the size of what it copies, and nothing when one output \
      is erased and the shortcut applies."
    caveats := "A model of the duplicator fragment, not of disp's reducer. That a routing copy's \
      duplicator has an eraser on the ignoring side is argued; the shortcut is proved sound only \
      when the duplicator's input is already a tree."
    docs := ["TreeCalculus/Nets.lean", "docs/out/synthesis/sec-copies.tex"]
    newerThanDocA := true },

  { id := "foundations.theories"
    area := .foundations
    title := "Theories and varieties; convertibility is not the theory of any tree-reflexive object"
    statement := "With a countably infinite supply of variables, theories closed under substitution \
      correspond to varieties of tree algebras by mutually inverse order-reversing maps \
      (Birkhoff's theorem holds); the term model of such a \
      theory is free among its models. In every tree-reflexive object the divergent element has \
      shape ⊥, so Ω△ = Ω(△△) holds in all of them although the two are not convertible: \
      convertibility is not the theory of a tree-reflexive object. A closed theory is the theory \
      of an honest tree-reflexive object exactly when its term model has a bottom. A second \
      tree-reflexive structure on lazy trees has a consistent theory that is not sensible."
    status := .checked
    evidence := [``Tm.Theory.free, ``Tm.Theory.thy_model_iff, ``Tm.bt_not_invariant, ``Tm.birkhoff,
      ``Tm.theories_varieties, ``Tm.tr_incomplete, ``Tm.termModel_not_tr, ``Tm.closed_honest_iff,
      ``Tm.closed_bijective_iff, ``Tm.bt_closed_lazy, ``Lazy.easyReflexive, ``Tm.easy_not_sensible,
      ``Tm.sii_consistent]
    inDisp := "Which equations an optimizer may assume of untyped programs."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Rewrites justified in one tree-reflexive model need not hold in all; sensible \
      ones hold in the lazy-tree model."
    caveats := "Open: whether every tree-reflexive object has the closed theory of an honest one; \
      theories on open terms beyond Ω a = Ω b; the question about distributive categories."
    docs := ["TreeCalculus/Theories.lean", "TreeCalculus/NonLeast.lean",
      "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "foundations.exactness"
    area := .foundations
    title := "The topos is regular and exact; its projectives are the partitioned assemblies"
    statement := "In Mathlib's vocabulary the topos is Regular, every equivalence relation is \
      universally effective (IsUniversallyEffectiveEquivalenceRelationCategory), every epimorphism \
      is regular, and the projective objects are exactly the objects isomorphic to partitioned \
      assemblies, closed under the terminal object, binary products and equalizers. These are the \
      hypotheses of the Carboni–Vitale characterization, by which the topos is the ex/lex \
      completion of its partitioned assemblies."
    status := .partlyChecked
    evidence := [``RObj.ERel, ``RObj.ERel.proj_coeq, ``RObj.kerTo_proj, ``RObj.balanced,
      ``RObj.isRegularEpiCategory, ``RObj.equivalenceRelation_effective, ``RObj.regular,
      ``RObj.universallyExact, ``RObj.projective_iff, ``RObj.projective_closed]
    inDisp := "Foundations only."
    dispFiles := []
    suggestion := "None for disp; it completes the presentation of the topos."
    caveats := "The Carboni–Vitale theorem and the universal property of the exact completion are \
      standard and not formalized (Mathlib has no exact completion). Closure under finite limits \
      is stated for terminal, binary products and equalizers."
    docs := ["TreeCalculus/Exactness.lean", "mathlib/TreeCalculusMathlib/Exactness.lean",
      "mathlib/TreeCalculusMathlib/ExactInstances.lean", "docs/out/synthesis/sec-realizability.tex"]
    newerThanDocA := true },

  { id := "foundations.lax-completeness"
    area := .foundations
    title := "Strictness is the only obstruction: lax tree-reflexive objects are complete"
    statement := "Dropping the three clauses by which an element of shape ⊥ absorbs application \
      gives lax tree-reflexive objects. Every lax object is a tree algebra, the strict objects are \
      exactly the lax ones satisfying those clauses, and the theories of lax objects are exactly \
      the consistent theories closed under substitution, on any type of variables. In particular \
      convertibility is what holds in all lax objects, while it is the theory of no strict one."
    status := .checked
    evidence := [``LaxTreeReflexive, ``LaxTreeReflexive.strict_iff, ``LaxTreeReflexive.toTreeAlgebra,
      ``LaxTreeReflexive.ofNontrivial_strict_iff, ``Tm.lax_theory_iff, ``Tm.conv_iff_lax,
      ``Tm.conv_sharp, ``Tm.bt_open_not_lax]
    inDisp := "What an equational model of disp's evaluator may assume about divergent terms."
    dispFiles := []
    suggestion := "Use a semantics with an explicit undefined element only if the equations it adds \
      for divergent terms are wanted."
    caveats := "A statement about models of the five rules, not about disp's evaluator."
    docs := ["TreeCalculus/Lax.lean", "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "foundations.easy-terms"
    area := .foundations
    title := "Which values a term without head normal form can consistently equal"
    statement := "A fixed point of a map that moves every shape in every tree algebra (for example \
      the fixed point Ω of swap) can consistently be equated exactly with the terms without head \
      normal form; S I I (S I I) can consistently be equated with every closed term, by a \
      bijective tree-reflexive object for each; and the fixed point of one triage can consistently \
      be a stem and nothing else."
    status := .checked
    evidence := [``TreeAlgebra.not_hasShape_of_moves, ``Tm.not_cons_of_moves, ``Tm.cons_fixed_iff,
      ``Tm.cons_omega_iff, ``Lazy.clauseReflexive, ``Tm.sii_easy_model, ``Tm.sii_easy,
      ``Tm.shapeCons_omega, ``Tm.shapeCons_sii, ``Tm.shapeCons_fixTm_fT, ``Tm.every_shape_set, ``Tm.easy_of_loop, ``Tm.easy_not_bt_invariant]
    inDisp := "How much freedom an implementation has in what a divergent computation 'is'."
    dispFiles := []
    suggestion := "Rewrites that equate a divergent term with a value are consistent for some \
      divergent terms and not for others; the lazy-tree theory (largest sensible) is the safe default."
    caveats := "No general characterization of easy terms or of consistent shape sets (the converse \
      of the moves criterion is proved for terms with a head normal form and for the keep fixed \
      points); decidability is open."
    docs := ["TreeCalculus/Easy.lean", "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "foundations.least-models"
    area := .foundations
    title := "Least tree-reflexive objects have the lazy-tree theory; lazy trees are the final coalgebra"
    statement := "In every tree-reflexive object on an ω-cpo whose structure maps are continuous and \
      whose application is the least fixed point of the evaluator, a closed term without head \
      normal form denotes ⊥ and the closed theory is lazy-tree equality. Lazy trees are the final \
      coalgebra of the shape functor; in a least object unfolding preserves application, and lazy \
      trees are final among least objects (initial for continuous morphisms). Among all \
      tree-reflexive objects there is no weakly final one."
    status := .checked
    evidence := [``TreeReflexive.IsLeast, ``TreeReflexive.Cont.isLeast_iff, ``Tm.least_not_hnf,
      ``Tm.least_closed_iff, ``Lazy.easyReflexive_not_least, ``Coalg.unfold_hom,
      ``Coalg.unfold_unique, ``TreeReflexive.IsLeast.unfold_app, ``TreeReflexive.IsLeast.final,
      ``TreeReflexive.IsLeast.initial, ``Tm.no_weakly_final, ``Lazy.exists_least_not_iso, ``TreeReflexive.IsLeast.iso_iff]
    inDisp := "Which model an optimizer's semantic justification should name."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Justify rewrites in the least model (lazy trees); a non-least model can validate \
      equations, such as a divergent term equal to a value, that no evaluation supports."
    caveats := "Whether a least object whose structure map c is a bijection is isomorphic to the lazy \
      trees is open (a least object that is not is constructed, and the exact criterion is that \
      every element is the supremum of its truncations); open terms are treated only under the ⊥ \
      assignment."
    docs := ["TreeCalculus/LeastFix.lean", "TreeCalculus/Unfold.lean",
      "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "foundations.strict-theory"
    area := .foundations
    title := "The theory of all strict tree-reflexive objects; a dishonest object"
    statement := "Fixed points of maps that move every shape have shape ⊥ in every tree-reflexive \
      object, so absorb application; the closed theories of tree-reflexive objects are exactly \
      those whose term model carries a tree-reflexive structure with its own operations; the \
      theory common to all of them contains convertibility with these absorptions and lies inside \
      lazy-tree equality, and contains a non-convertible equation by case analysis on shapes. Some \
      tree-reflexive object has a closed theory that is not that of any honest one. On open terms \
      every object validates the shape-η law triage △ △ △ z a = z a, which is not convertible."
    status := .checked
    evidence := [``Tm.kind_ne_of_moves, ``Tm.forcedBot_of_moves, ``Tm.closed_tr_iff,
      ``Tm.Str.sound, ``Tm.trTheory_le_bt, ``Tm.caseT_valid, ``Tm.caseT_not_conv,
      ``Tm.exists_tr_not_honest, ``Tm.exists_tr_theory_no_bottom, ``Tm.holds_shape_eta,
      ``Tm.shape_eta_not_conv]
    inDisp := "Foundations only."
    dispFiles := []
    suggestion := "None for disp."
    caveats := "No syntactic axiomatization of the common theory; whether the case-analysis \
      equation lies outside the absorption theory, and whether the moves criterion is necessary \
      for forced ⊥, are open."
    docs := ["TreeCalculus/Forced.lean", "TreeCalculus/Dishonest.lean",
      "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "foundations.turing-category"
    area := .foundations
    title := "Partial maps computed by trees form a Turing category; the tree model is not initial"
    statement := "Partial maps on trees computed by trees under eager evaluation form a cartesian \
      restriction category with a tree object, in which two trees give the same map exactly when \
      they are Kleene equal and the trees are a Turing object. First-order programs are \
      interpreted soundly in every such category, least solutions are unique, and in the tree \
      model the interpretation is exactly evaluation and every map arises. The tree model is not \
      initial among such categories with least solutions: a model with a non-standard tree \
      separates two programs the tree model identifies."
    status := .checked
    evidence := [``Restriction.RCat, ``Restriction.TreeCat.interp_sound,
      ``Restriction.TreeCat.IsLeastSol.unique, ``Restriction.Par.tree_isTuringObject,
      ``Restriction.Par.ofTree_eq_iff, ``Restriction.Par.tree_interp_iff,
      ``Restriction.Par.tree_full, ``Restriction.Par.tree_not_initial, ``Restriction.TreeCat.copy_eq_id,
      ``Restriction.Par.concrete_initial_iff, ``Restriction.Par.treeTD_eq, ``eval_interpreterD]
    inDisp := "disp's evaluator is eager, so partial-map semantics is the one closest to it."
    dispFiles := []
    suggestion := "Kleene equality of evaluation results, not convertibility, is the equality a \
      complete semantics for disp should target."
    caveats := "Under induction axioms, initiality among concrete models admitting run graphs is \
      equivalent to having no junk; for abstract models no recursively enumerable axioms suffice \
      (argued, not formalized). The iteration axiom is stated for programs. disp's evaluator gives \
      the same category (treeTD_eq), but nothing is proved about the cost of passing between the \
      trees that compute a map under the two evaluators."
    docs := ["TreeCalculus/Restriction.lean", "TreeCalculus/RestrictionTrees.lean",
      "TreeCalculus/RestrictionNonstd.lean", "docs/out/synthesis/sec-meaning.tex"]
    newerThanDocA := true },

  { id := "evaluation.step-budget"
    area := .evaluation
    title := "A step-budgeted evaluator runs out exactly when no evaluation fits its budget"
    statement := "Evaluators that thread one step budget through the run, for strict evaluation and \
      for disp's count with its shortcuts, return a result with budget b exactly when the \
      evaluation exists with cost at most b (and report that cost), run out exactly when no \
      evaluation costs at most b, and are monotone in the budget."
    status := .checked
    evidence := [``budgetC_eq_some_iff, ``budgetDisp_eq_some_iff, ``budgetDisp_eq_none_iff,
      ``budgetDisp_threshold, ``budgetDisp_mono, ``ap_succeeds_below_cost, ``specWorkC_eq]
    inDisp := "disp's checker runs with a step budget."
    dispFiles := ["src/core/tree.ts"]
    suggestion := "'Out of budget' then means 'costs more than the budget, or diverges'."
    caveats := "That disp's checker counts and stops in exactly this way is not checked."
    docs := ["TreeCalculus/Budget.lean", "docs/out/synthesis/sec-cost.tex"]
    newerThanDocA := true },

  { id := "scheduling.cancelling-speculation"
    area := .scheduling
    title := "Cancelling an unneeded speculation never costs more, and can save the whole fuel"
    statement := "A fuel-bounded speculation cancelled when the first branch of its S node returns a \
      constant function, timed by disp's count or by the span of the policy's own graph, is \
      determined, finishes exactly when disp does, has work equal to disp's count plus waste \
      (at most k per fork), satisfies Brent's bound, and never wastes, works or spans more than \
      the non-cancelling policy; on an example with k ≥ 3 the waste drops from k to min(k, 4)."
    status := .checked
    evidence := [``EvalCancel, ``EvalCancel.det, ``evalCancel_unique, ``EvalCancel.le_evalB,
      ``cancel_schedule, ``cancel_saves]
    inDisp := "Adaptive back-off of speculation in disp's scheduler design."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Cancel speculations as soon as the K-discard decides they are unneeded."
    caveats := "A round model on tree evaluation; with finitely many cores the cancelling round \
      depends on the schedule and is not modelled."
    docs := ["TreeCalculus/SpecCancel.lean", "docs/out/synthesis/sec-strictness.tex"]
    newerThanDocA := true },

  { id := "cost.volume-iteration"
    area := .cost
    title := "Copied volume bounds work; a typed fragment with iteration runs in linear time"
    statement := "Counting copies with a uniform-routing rule, work plus three times the result's \
      size is at most 3(input size) + 1 + 3(copied volume), with no exponential. A typing \
      discipline whose data types carry potential per node, with iteration of closed steps over \
      numerals, makes every typed closed program of type data k ⊸ B run in work linear in its input; programs may \
      inspect code; multiplication is not typable and a size-doubling step cannot be iterated."
    status := .checked
    evidence := [``EvalU.size_le, ``EvalU.cost_le, ``EvalU.cost_le_volume, ``evalE_lt_evalU,
      ``CopyIter.Typed.sound, ``CopyIter.closed_linear, ``CopyIter.mult_not_typed,
      ``CopyIter.dbl_not_iterable]
    inDisp := "OPTIMIZER.typ §4 wants cost bounds as grades."
    dispFiles := ["research/OPTIMIZER.typ"]
    suggestion := "Charge copies by volume; potentials then give linear-time code that may reflect."
    caveats := "The bound in essential copies (EvalE) is open; linear time only, no polynomial \
      potentials; typing is a relation, not a checker."
    docs := ["TreeCalculus/EssentialBound.lean", "TreeCalculus/CopyIter.lean",
      "docs/out/synthesis/sec-parallel.tex"]
    newerThanDocA := true },

  { id := "cost.exact-essential-copies"
    area := .cost
    title := "A compiled closure's essential copies, exactly"
    statement := "A closure compiled by affine bracket abstraction makes exactly its body's essential \
      copies plus one per node using the variable on both sides whose two compiled sides do not \
      ignore their argument; when both sides of every such node are rigid (the variable in head \
      position, injective constants, constructor contexts) this is the syntactic count."
    status := .checked
    evidence := [``Expr.lamA_ecopies_exact, ``Expr.lamA_count_eq_iff, ``Expr.lamA_ecopies_rigid,
      ``Expr.lamA_ecopies_ge_rigid, ``Expr.selfApp_exact, ``Expr.occ_pos_not_sufficient]
    inDisp := "Which duplicators a compiled closure really needs."
    dispFiles := ["research/interaction-combinator/RUST_IC_NET_DESIGN.md"]
    suggestion := "Rigid positions give exact duplicator counts at compile time."
    caveats := "Ignoring is semantic; rigidity is sufficient, not necessary; not connected to the \
      usage grades."
    docs := ["TreeCalculus/EssentialExact.lean", "docs/out/synthesis/sec-copies.tex"]
    newerThanDocA := true },

  { id := "foundations.exact-kleene"
    area := .foundations
    title := "Trees and Kleene's first algebra are related by exact, mutually inverse morphisms"
    statement := "Enumeration and parametrization hold exactly for the Kleene algebra of trees and for \
      Mathlib's enumeration; between exact Kleene algebras the translation preserves partial \
      functions exactly; coding and decoding are mutually inverse bijections, each an exact \
      applicative morphism between tree application and Kleene's first algebra."
    status := .checked
    evidence := [``knat_universal_exact, ``knat_smn_exact, ``KleeneAlgExact, ``kleene_translate_exact,
      ``trees_iso_kleene, ``Bridge.trees_iso_kleeneFirst]
    inDisp := "Foundations only."
    dispFiles := []
    suggestion := "None for disp."
    caveats := "Longley's category of partial combinatory algebras is not formalized, so the \
      isomorphism there is argued."
    docs := ["TreeCalculus/Effective.lean", "mathlib/TreeCalculusMathlib/Partrec.lean",
      "docs/out/synthesis/sec-realizability.tex"]
    newerThanDocA := true }
]

/-- The definitions most worth a sceptical reading. Lean checks that each
theorem follows from these; it cannot check that they say what the prose says. -/
def trustBase : List TrustItem := [
  ⟨``TreeAlgebra, "A model of tree calculus: five equations."⟩,
  ⟨``Tree.Eval, "Strict eager evaluation: seven rules."⟩,
  ⟨``Tree.EvalD, "disp's eager evaluation with the K-discard: eight rules."⟩,
  ⟨``Tree.EvalC, "Eager evaluation with its cost; the unit of every cost theorem."⟩,
  ⟨``EvalP, "Work, span and copies; the scheduling results rest on it."⟩,
  ⟨``Tree.PER, "A type as a partial equivalence relation on trees."⟩,
  ⟨``Tree.Entails, "Entailment of predicates realized by trees: one line."⟩,
  ⟨``RObj, "An object of the topos: a set with a realized equality."⟩,
  ⟨``RObj.FRel, "A morphism of the topos: a functional relation."⟩,
  ⟨``SType, "A step-indexed type for the guarded judgement."⟩,
  ⟨``GTyped, "The guarded typing judgement."⟩,
  ⟨``JTyped, "One typing judgement on disp's evaluator, with usage intervals and two recursion rules."⟩,
  ⟨``CopyTyped.Typed, "The copy-bounding discipline: affine at function type."⟩,
  ⟨``GEnt, "Entailment in the guarded tripos: one realizer for every index."⟩,
  ⟨``EvalN, "Sealed evaluation in which hypotheses may be called."⟩,
  ⟨``INet.Step, "One interaction in the model of the duplicator fragment."⟩
]

end ProofIndex
