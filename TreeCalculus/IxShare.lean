/-
# Common-program comparisons of need, eager, memo, and addressed heap counts

The theorems below compare separately defined counters on common programs.
Need/eager count actual interactions; EvalMS counts charged cache-miss
dispatches; ReflHeap15 counts actual dispatches, charged unary-word machine
steps, cumulative allocated unary words, and fresh constructor cells.

| Common program | Eager interactions | Need interactions | Memo dispatches | Heap evaluation |
| --- | ---: | ---: | ---: | --- |
| leaf leaf | 1 | 4 | 0 | 70 steps; 26 allocated words; 1 fresh cell |
| S memoEx memoEx leaf | 14 | 19 | 2 | 799 steps; 155 allocated words; 1 fresh cell |
| K leaf (S leaf leaf (tall n)) | 3*n+12 | n+8 | 2 | not computed here |
| S leaf leaf (wide n) | 2^(n+2)+4 | not computed here | 1 | 10*n*n+225*n+925 steps; 42*n+256 words; 2 cells |
| memoTower (k+1) leaf | 34*2^k-14 | not computed here | k+3 | same dispatch count; time not computed |

**`memo_beats_need`** has counts 2 and 19 on repeated identical applications.
**`discard_need_eager`** has an exact growing interaction gap 2*n+4.
**`heap_beats_eager`** has a quadratic heap step count against exponential
eager copying, with gap at least k+1 on wide (k+11).
**`nets_beat_heap_fixed_overhead`** has both strict reverse inequalities on the
fully linear leaf application only: a fixed program, reflecting the heap
machine's constant overhead; no growing nets-over-heap family is proved.
**`memo_le_eager`** rules out a reverse eager/memo-counter inequality in
general; it does not price memo lookups. The table's inequalities describe
these specified units, not wall-clock speed. Heap observations exclude
input conversion and graph delivery, and nets materialize expanded results.

Not proved here. General need soundness/completeness, need counts for
memoTower or wide inputs, Lévy-family optimality, and an end-to-end runtime
comparison including conversion and expanded serialization remain open.
The discard family uses the specialized lazy K compiler in Need's conservative
old plane, rather than an unproved general new-dispatcher simulation. Its
gap is additive and unbounded, not a complexity-class separation. No counts
are added across models; heap constant copying means reusing an address,
not constant charged time or constant unary-word allocation.
-/
import TreeCalculus.IxShareExamples
import TreeCalculus.IxShareMemo
import TreeCalculus.IxShareDagCompare
import TreeCalculus.IxShareHeapSound

namespace TreeCalculus.Ix.Share

/-- The two computed four-model examples use the literal same source
application in both net compilers and both application evaluators. -/
theorem common_programs :
    (TC.Cost.EvalNet .leaf .leaf (.stem .leaf) 1 ∧
      NeedCount (.susp .leaf .leaf) (.stem .leaf) 4 ∧
      (∃ M, Tree.EvalMS .app [] .leaf .leaf (.stem .leaf) 0 M) ∧
      heapObservation 1 .leaf .leaf = some ⟨some (.stem .leaf), 0, 70, 26, 1⟩) ∧
    (TC.Cost.EvalNet Repeated.function .leaf (.stem .leaf) 14 ∧
      NeedCount (.susp (Lazy.Syntax.ofTree Repeated.function) .leaf) (.stem .leaf) 19 ∧
      (∃ M, Tree.EvalMS .app [] Repeated.function .leaf (.stem .leaf) 2 M) ∧
      heapObservation 3 Repeated.function .leaf =
        some ⟨some (.stem .leaf), 2, 799, 155, 1⟩) :=
  ⟨⟨linear_counts.1, linear_counts.2.1, ⟨_, linear_memo⟩, linear_heap⟩, repeated_counts⟩

end TreeCalculus.Ix.Share
