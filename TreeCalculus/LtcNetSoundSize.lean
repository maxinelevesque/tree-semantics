/-
# Producer counts and the size law for completed LTC compilations

**`compile_nodes`** counts literal source nodes in the actual raw compiled
store; **`output_nodes`** counts the exact constructor support of an output.
**`compiled_trace_size_law`** specializes the firing-derived ledger to these
endpoints. **`StrictCharges.pulse_comparison`** compares any finishing net
trace with the counted strict source run: the signed copy/drop discrepancy
is exactly net burn minus three times the source contraction count.
The source size law is LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. Equal finishing lengths do not identify individual rule
multisets. The comparison does not prove zero discrepancy, nor separate
equality of copied and dropped volumes. In particular it does not infer
those equalities from soundness or claim a counterexample to them.
-/
import TreeCalculus.LtcNetSoundStrict
import TreeCalculus.LtcNetSoundAccount

namespace TreeCalculus.Ltc.Interaction

private theorem pattern_nodes_sum (p : Pattern) (out : Ix.Port) (next : Nat) :
    ((buildPattern p out next).1.map (fun c => nodeWeight c.2)).sum = p.nodes := by
  induction p generalizing out next with
  | node => rfl
  | var i => rfl
  | app f x ihf ihx =>
    simp only [buildPattern, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Pattern.nodes]
    rw [ihf, ihx]
    exact Nat.zero_add _

private theorem term_nodes (t : Tm) : (termPattern t).nodes = size t := by
  induction t with
  | L => rfl
  | A f x ihf ihx => simp only [termPattern, Pattern.nodes, size, ihf, ihx]

/-- Raw compiled producer count is literal LTC source size [disp]. -/
theorem compile_nodes (t : Tm) : netNodes (compile t) = (size t : Int) := by
  have h := graph_nodes (compilePattern (termPattern t) 0) (compile_cells_nodup t)
  have he : (compilePattern (termPattern t) 0).nodes = size t :=
    (pattern_nodes_sum (termPattern t) (.free 0) 0).trans (term_nodes t)
  rw [he] at h
  exact h

private theorem name_ones_sum (ns : List Ix.Name) :
    (ns.map (fun _ => (1 : Int))).sum = (ns.length : Int) := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, ih]
    omega

/-- Exact output support computes the final producer-node count [disp]. -/
theorem output_nodes {G : Ix.Net signature} {w : Tree} (h : Output G w) :
    netNodes G = (Ix.Region.volume w : Int) := by
  obtain ⟨ns, hr, hs, _, _⟩ := h
  rw [netNodes, Ix.Ledger.count_eq _ ⟨hr.distinct, hs⟩]
  unfold Ix.Ledger.total
  have hm : ns.map (fun a => Ix.Ledger.cellWeight netNodeWeight (G.agents a)) =
      ns.map (fun _ => (1 : Int)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨k, hk, hp⟩ := hr.shape.kinds a ha
    rw [hk]
    rcases hp with rfl | rfl | rfl <;> rfl
  rw [hm, name_ones_sum, hr.shape.length]

/-- The firing-derived signed size law at actual compiled-run endpoints [disp]. -/
theorem compiled_trace_size_law {t : Tm} {w : Tree} {G : Ix.Net signature}
    {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table (compile t) rs l G) (ho : Output G w) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) =
      ((rs.map burn).sum : Int) + (Ix.Region.volume w : Int) - (size t : Int) := by
  have he := trace_size_law (compile_wf t) h
  rw [compile_nodes, output_nodes ho] at he
  exact he

/-- Compare any finishing schedule with the exact strict source volumes [disp]. -/
theorem StrictCharges.pulse_comparison {t v : Tm} {s c d q : Nat}
    (he : StrictCharges t v s c d q) {G : Ix.Net signature}
    {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table (compile t) rs l G) (hn : Ix.Normal table G) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) -
        ((c : Int) - (d : Int)) = ((rs.map burn).sum : Int) - 3 * (s : Int) := by
  obtain ⟨F, hs, ho, hf, _⟩ := he.sound
  have eq := (finishing_unique (compile_wf _) hs hf h.steps hn).2
  subst G
  have net := compiled_trace_size_law h ho
  have src := he.run.size_law
  have sizeValue := valueTerm_size (treeOf v)
  rw [valueTerm_treeOf he.strict.nf] at sizeValue
  omega

end TreeCalculus.Ltc.Interaction
