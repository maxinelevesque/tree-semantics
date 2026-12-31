/-
# Finishing eager ledgers in terms of tree sizes

**`compile_agents`** computes the initial agent count as `|f| + |x| + 1`;
**`compile_nodes`** excludes the application agent. **`output_counts`**
computes both final weights as `|v|`, using exact support, not readback alone.
**`finishing_nodes`** proves `|f| + |x| + copies = |v| + erases + burns`
for every labelled finishing run with `Output G v`. **`finishing_agents`**
retains the full per-rule agent-increment sum. **`finishing_steps`** extracts
an actual labelled witness of these laws from an arbitrary unlabelled run.

Not proved here. The D/E counts are not identified with volumes in a chosen
`Tree.Rev.EvalT` derivation. Equality of finishing lengths does not by itself
identify rule multisets or evaluator traces; that labelled bridge remains open.
-/
import TreeCalculus.IxTreeLedger

namespace TreeCalculus.Ix.TC.Ledger

private theorem sum_ones (ns : List Name) :
    (ns.map (fun _ => (1 : Int))).sum = (ns.length : Int) := by
  induction ns with
  | nil => rfl
  | cons a ns ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]; omega

private theorem node_total_region {N : Net treeSig} {q : Port} {t : Tree}
    {ns : List Name} (h : RegionShape N q t ns) :
    Ix.Ledger.total nodeWeight N ns = (ns.length : Int) := by
  unfold Ix.Ledger.total
  have hm : ns.map (fun a => Ix.Ledger.cellWeight nodeWeight (N.agents a)) =
      ns.map (fun _ => (1 : Int)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨k, hk, hp⟩ := h.producers a ha
    simp [hk, Ix.Ledger.cellWeight, nodeWeight, hp]
  rw [hm]
  exact sum_ones ns

/-- Exact output support, rather than a visible root alone, computes both counts. -/
theorem output_counts {G : Net treeSig} {v : Tree} (h : Output G v) :
    Ix.Ledger.agentCount G = (v.size : Int) ∧ nodeCount G = (v.size : Int) := by
  obtain ⟨ns, hr, hs, _⟩ := h
  have hn := hr.shape.length
  rw [treeSize_eq_size] at hn
  refine ⟨?_, ?_⟩
  · simpa only [hn] using Ix.Ledger.agentCount_eq ⟨hr.distinct, hs⟩
  · rw [nodeCount, Ix.Ledger.count_eq _ ⟨hr.distinct, hs⟩, node_total_region hr.shape, hn]

/-- Initial compilation includes exactly one application cell in addition to inputs. -/
theorem compile_agents (f x : Tree) :
    Ix.Ledger.agentCount (compile f x) = (f.size : Int) + (x.size : Int) + 1 := by
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  have hc := Ix.Ledger.agentCount_eq ⟨hn, TC.compile_agents f x⟩
  have hfl := hf.shape.length
  have hxl := hx.shape.length
  rw [treeSize_eq_size] at hfl hxl
  simp only [List.length_cons, List.length_append, Int.natCast_add, Int.natCast_one,
    hfl, hxl] at hc
  omega

/-- The initial constructor count is the sum of the two input tree sizes. -/
theorem compile_nodes (f x : Tree) :
    nodeCount (compile f x) = (f.size : Int) + (x.size : Int) := by
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  rw [nodeCount, Ix.Ledger.count_eq _ ⟨hn, TC.compile_agents f x⟩]
  simp only [Ix.Ledger.total, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  change Ix.Ledger.cellWeight nodeWeight ((compile f x).agents (.base 0)) +
    (Ix.Ledger.total nodeWeight (compile f x) (ofTreeNames f 1) +
    Ix.Ledger.total nodeWeight (compile f x)
      (ofTreeNames x (1 + (ofTree f).kinds.length))) = _
  rw [compile_application, node_total_region hf.shape, node_total_region hx.shape,
    hf.shape.length, hx.shape.length, treeSize_eq_size, treeSize_eq_size]
  simp [Ix.Ledger.cellWeight, nodeWeight, producer]

/-- Finishing node conservation, in the same shape as `Rev.EvalT.ledger`. -/
theorem finishing_nodes {f x v : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat}
    (h : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v) :
    (f.size : Int) + (x.size : Int) + (copies rs : Int) =
      (v.size : Int) + (erases rs : Int) + (burns rs : Int) := by
  have hc := run_nodes (compile_wf f x) h
  rw [compile_nodes, (output_counts ho).2] at hc
  exact hc

/-- Full agent ledger: the fifteen individual rule increments sum to the size gap. -/
theorem finishing_agents {f x v : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat}
    (h : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v) :
    (v.size : Int) = (f.size : Int) + (x.size : Int) + 1 +
      (rs.map (Ix.Ledger.increment (fun _ => 1))).sum := by
  have hc := compile_count_law (fun _ => 1) h
  change Ix.Ledger.agentCount G = Ix.Ledger.agentCount (compile f x) + _ at hc
  rw [(output_counts ho).1, compile_agents] at hc
  exact hc

/-- Any finishing unlabelled schedule admits the actual resource-count witness. -/
theorem finishing_steps {f x v : Tree} {G : Net treeSig} {n : Nat}
    (h : Steps eagerTable (compile f x) n G) (ho : Output G v) :
    ∃ rs l, Ix.Ledger.Run eagerTable (compile f x) rs l G ∧ rs.length = n ∧
      (f.size : Int) + (x.size : Int) + (copies rs : Int) =
        (v.size : Int) + (erases rs : Int) + (burns rs : Int) := by
  obtain ⟨rs, l, hr, hl⟩ := Ix.Ledger.Steps.traced h
  exact ⟨rs, l, hr, hl, finishing_nodes hr ho⟩

end TreeCalculus.Ix.TC.Ledger
