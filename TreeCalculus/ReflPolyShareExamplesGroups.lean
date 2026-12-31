/-
# Checked tier composition and a finite output-root graph

The graph uses mathematical Tree values as root identities. Each vertex
stores one constructor and edges to child identities, with inherited normal
and safe subterms external. Strict decrease of Tree.size proves acyclicity;
the node count is bounded by the extracted program polynomial. This is a
representation theorem, not a concrete efficient implementation of IDs.

**`rps14Module_graph`** gives every accepted component a finite output-root
graph whose fresh vertex count is bounded by the extracted normal-size
polynomial. **`rps14TierExample_memo`** supplies actual memo execution and
the every-run bound for a fixed three-entry composed example.

Not proved here. Mathematical Tree identities are not an efficient concrete
encoding of node IDs, and constructing this witness graph is not included
in the dispatch-count runtime. No efficient hashing, equality, allocation
or serialization is inferred, and multiple normal-coordinate descent is
not part of this hierarchy.
-/
import TreeCalculus.ReflPolyShareRamifiedGroupRun
import TreeCalculus.ReflPolyShareTracePotential

namespace TreeCalculus
namespace Tree

inductive rps14RootEdge : Tree → Tree → Prop where
  | stem (u) : rps14RootEdge (.stem u) u
  | left (u v) : rps14RootEdge (.fork u v) u
  | right (u v) : rps14RootEdge (.fork u v) v

theorem rps14RootEdge_size {t u : Tree} (h : rps14RootEdge t u) : u.size<t.size := by
  cases h <;> simp only [Tree.size] <;> omega

theorem rps14Subterms_self (t : Tree) : t ∈ rps14Subterms t := by
  cases t <;> exact List.mem_cons.2 (Or.inl rfl)

theorem rps14Subterms_closed {r t u : Tree} (ht : t ∈ rps14Subterms r)
    (hu : rps14RootEdge t u) : u ∈ rps14Subterms r := by
  induction r with
  | leaf =>
    have he : t=.leaf := List.mem_singleton.1 ht
    subst t
    cases hu
  | stem v ih =>
    rcases List.mem_cons.1 ht with ht | ht
    · subst t
      cases hu
      exact rps14Subterms_stem (rps14Subterms_self _)
    · exact rps14Subterms_stem (ih ht)
  | fork v w ihv ihw =>
    rcases List.mem_cons.1 ht with ht | ht
    · subst t
      cases hu with
      | left => exact rps14Subterms_fork_left (rps14Subterms_self _)
      | right => exact rps14Subterms_fork_right (rps14Subterms_self _)
    · rcases List.mem_append.1 ht with ht | ht
      · exact rps14Subterms_fork_left (ihv ht)
      · exact rps14Subterms_fork_right (ihw ht)

/-- Reachable roots not inherited from either input. Computing this list is
not included in the dispatch-count theorem; it witnesses graph existence. -/
def rps14ReachableFresh (n s r : Tree) : List Tree :=
  distinct ((rps14Subterms r).filter (fun q => decide (q ∉ rps14Subterms n ++ rps14Subterms s)))

theorem rps14ReachableFresh_mem {n s r q : Tree} :
    q ∈ rps14ReachableFresh n s r ↔ q ∈ rps14Subterms r ∧ q ∉ rps14Subterms n ++ rps14Subterms s := by
  simp only [rps14ReachableFresh,mem_distinct,List.mem_filter,decide_eq_true_eq]

/-- A finite rooted constructor graph with external read-only input roots.
Internal edges are acyclic by a size rank, without expanding shared nodes. -/
structure rps14FiniteRootGraph (n s r : Tree) where
  nodes : List Tree
  unique : nodes.Nodup
  root : r ∈ rps14Subterms n ++ rps14Subterms s ∨ r ∈ nodes
  closed : ∀ t ∈ nodes, ∀ u, rps14RootEdge t u →
    u ∈ rps14Subterms n ++ rps14Subterms s ∨ u ∈ nodes
  acyclic : ∀ t ∈ nodes, ∀ u, rps14RootEdge t u → u.size<t.size

/-- Root identities quotient repeated equal subtrees into the same vertex. -/
def rps14OutputGraph (n s r : Tree) : rps14FiniteRootGraph n s r where
  nodes := rps14ReachableFresh n s r
  unique := nodup_distinct _
  root := by
    by_cases h : r ∈ rps14Subterms n ++ rps14Subterms s
    · exact Or.inl h
    · exact Or.inr (rps14ReachableFresh_mem.2 ⟨rps14Subterms_self r,h⟩)
  closed := by
    intro t ht u hu
    by_cases h : u ∈ rps14Subterms n ++ rps14Subterms s
    · exact Or.inl h
    · exact Or.inr (rps14ReachableFresh_mem.2 ⟨rps14Subterms_closed (rps14ReachableFresh_mem.1 ht).1 hu,h⟩)
  acyclic := fun _ _ _ h => rps14RootEdge_size h

/-- A root cover bounds actual distinct graph vertices, not just a list
containing the final result root. -/
theorem rps14OutputGraph_bound {n s r : Tree} {F : List Tree}
    (h : rps14RootCover r (rps14Subterms n ++ rps14Subterms s ++ F)) :
    (rps14OutputGraph n s r).nodes.length ≤ F.length := by
  apply List.Nodup.length_le_of_subset (nodup_distinct _)
  intro q hq
  obtain ⟨hr,he⟩ := rps14ReachableFresh_mem.1 hq
  rcases List.mem_append.1 (h q hr) with hq | hq
  · exact False.elim (he hq)
  · exact hq

/-- A finite output graph for every checked simultaneous/tier component. -/
theorem rps14Module_graph (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (f : Nat) (hf : f<(rps14ModuleProgram A).length) (n s : Tree) :
    ∃ G : rps14FiniteRootGraph n s ((rps14ModuleValues A n s)[f]?.getD .leaf),
      G.nodes.length ≤ (rps14ModuleRootPoly A f).coef*(n.size+1)^(rps14ModuleRootPoly A f).deg := by
  obtain ⟨F,hcover,hF⟩ := rps14Module_MaxPoly A hA f hf n s
  exact ⟨rps14OutputGraph _ _ _,Nat.le_trans (rps14OutputGraph_bound hcover) hF⟩

/-- One fixed accepted hierarchy, with genuinely simultaneous components. -/
def rps14TierExample : rps14Module :=
  .group (.group .empty rps14PairGroup) rps14ComposedGroup

theorem rps14TierExample_checked : rps14ModuleCheck rps14TierExample=true := rfl

theorem rps14TierExample_three : (rps14ModuleProgram rps14TierExample).length=3 := rfl

/-- The higher component combines both child results before a lower-tier
composition. This equation follows from the independent equations alone. -/
theorem rps14TierExample_binary (s : Tree) :
    ((rps14ModuleValues rps14TierExample (.fork .leaf .leaf) s)[2]?.getD .leaf)=
      .fork (.fork s s) (.stem (.fork s s)) := rfl

/-- The fixed composed example has an actual compiled memo execution from
any correct cache, with a syntax-derived polynomial independent of safe size. -/
theorem rps14TierExample_memo (n s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14ModuleCompile rps14TierExample 2) (.fork n s)
      ((rps14ModuleValues rps14TierExample n s)[2]?.getD .leaf) k M') ∧
    ∀ r k M', EvalMS .app M (rps14ModuleCompile rps14TierExample 2) (.fork n s) r k M' →
      r=(rps14ModuleValues rps14TierExample n s)[2]?.getD .leaf ∧
      k ≤ (rps14RuntimePoly rps14TierExample).coef*(n.size+1)^(rps14RuntimePoly rps14TierExample).deg := by
  exact rps14Module_memo_poly _ rps14TierExample_checked 2 (by rw [rps14TierExample_three]; omega) n s hM

end Tree
end TreeCalculus
