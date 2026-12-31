/-
# Finite activation families, independently of recursion-path multiplicity

The generic lemma below is infrastructure: its local residual premise must
be derived for the actual compiled program. The grid application derives
that premise from its literal FO compiler, then unions residuals over the
product of the two original subterm families. Full safe arguments remain in
all keys.

**`rps14MultiGrid_keys`**: all actual compiled body application keys lie in
a derived family of length at most `7000*(x.size*y.size)`.
**`rps14MultiGrid_memo`**: from every correct initial memo, the literal fixed
compiled program has an actual execution with the independent grid result;
every such execution has charge at most `7000*(x.size*y.size)+18`.

Not proved here. This two-coordinate application is not yet an arbitrary-
arity checker theorem. Finite mathematical key families do not establish
implementation time for equality, hashing, allocation or serialization.
-/
import TreeCalculus.ReflPolyShareMultiGrid
import TreeCalculus.ReflPolyShareExamplesGroups

namespace TreeCalculus
namespace Tree

/-- Strict application traces, including their complete keys, are unique. -/
theorem rps14MultiTrace_unique {a b r r' : Tree} {T U : List (Tree × Tree)}
    (h : rps14Trace a b r T) (h' : rps14Trace a b r' U) : r=r' ∧ T=U := by
  induction h generalizing r' U with
  | leaf z => cases h'; exact ⟨rfl,rfl⟩
  | stem x z => cases h'; exact ⟨rfl,rfl⟩
  | k y z => cases h'; exact ⟨rfl,rfl⟩
  | s h1 h2 h3 ih1 ih2 ih3 =>
    cases h' with
    | s g1 g2 g3 =>
      obtain ⟨rfl,rfl⟩ := ih1 g1
      obtain ⟨rfl,rfl⟩ := ih2 g2
      obtain ⟨rfl,rfl⟩ := ih3 g3
      exact ⟨rfl,rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl,rfl⟩
  | tstem h ih =>
    cases h' with
    | tstem g => obtain ⟨rfl,rfl⟩ := ih g; exact ⟨rfl,rfl⟩
  | tfork h1 h2 ih1 ih2 =>
    cases h' with
    | tfork g1 g2 =>
      obtain ⟨rfl,rfl⟩ := ih1 g1
      obtain ⟨rfl,rfl⟩ := ih2 g2
      exact ⟨rfl,rfl⟩

/-- A finite collection of actual child traces supplies one common cover. -/
theorem rps14MultiTrace_collect {α : Type} (ds : List α) (a : Tree) (arg val : α → Tree)
    (h : ∀ q ∈ ds, ∃ T, rps14Trace a (arg q) (val q) T) :
    ∃ C : List (Tree × Tree), ∀ q ∈ ds, rps14Segment a (arg q) (val q) C 0 := by
  induction ds with
  | nil => exact ⟨[],by simp⟩
  | cons q ds ih =>
    obtain ⟨T,hT⟩ := h q (by simp)
    obtain ⟨C,hC⟩ := ih (fun r hr => h r (List.mem_cons.2 (Or.inr hr)))
    refine ⟨T++C,?_⟩
    intro r hr
    rcases List.mem_cons.1 hr with hr | hr
    · subst r
      exact rps14Segment_cover (rps14Segment_child hT) (fun _ hh => List.mem_append_left _ hh)
    · exact rps14Segment_cover (hC r hr) (fun _ hh => List.mem_append_right _ hh)

/-- Actual compiled totality follows by the sum-of-coordinate-sizes descent. -/
theorem rps14MultiGrid_trace (x y s : Tree) :
    ∃ T, rps14Trace (comp rps14MultiGridBody) (.fork (fxCompile rps14MultiGridProgram)
      (encEnv [rps14MultiGridArg x y s])) (rps14MultiGridValue x y s) T := by
  obtain ⟨Cx,hCx⟩ := rps14MultiTrace_collect (rps14MultiChildren x) (comp rps14MultiGridBody)
    (fun u => .fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg u y s]))
    (fun u => rps14MultiGridValue u y s) (fun u hu => by
      have hlt := rps14MultiChild_size hu
      exact rps14MultiGrid_trace u y s)
  obtain ⟨Cy,hCy⟩ := rps14MultiTrace_collect (rps14MultiChildren y) (comp rps14MultiGridBody)
    (fun v => .fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg x v s]))
    (fun v => rps14MultiGridValue x v s) (fun v hv => by
      have hlt := rps14MultiChild_size hv
      exact rps14MultiGrid_trace x v s)
  obtain ⟨T,R,hT,_,_⟩ := rps14MultiGrid_segment x y s (Cx++Cy)
    (fun u hu => rps14Segment_cover (hCx u hu) (fun _ h => List.mem_append_left _ h))
    (fun v hv => rps14Segment_cover (hCy v hv) (fun _ h => List.mem_append_right _ h))
  exact ⟨T,hT⟩
termination_by x.size+y.size
decreasing_by all_goals omega

/-- Concatenation of uniformly bounded residual families. -/
theorem rps14MultiFlatMap_bound {α β : Type} (ds : List α) (R : α → List β) (W : Nat)
    (h : ∀ q ∈ ds, (R q).length ≤ W) : (ds.flatMap R).length ≤ W*ds.length := by
  induction ds with
  | nil => simp
  | cons q ds ih =>
    have hq := h q (by simp)
    have hs := ih (fun r hr => h r (List.mem_cons.2 (Or.inr hr)))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- **Finite activation cover theorem.** The local residual condition is an
intermediate compiler contract, discharged for the grid below. Recursion paths
are not counted: each member of ds contributes a residual family only once. -/
theorem rps14MultiFinite_cover {α : Type} [DecidableEq α] (ds : List α) (μ : α → Nat)
    (a : Tree) (arg val : α → Tree) (T : α → List (Tree × Tree)) (W : Nat)
    (ht : ∀ q ∈ ds, rps14Trace a (arg q) (val q) (T q))
    (hlocal : ∀ q ∈ ds, rps14Segment a (arg q) (val q)
      ((ds.filter (fun r => decide (μ r<μ q))).flatMap T) W) :
    ∃ C : List (Tree × Tree), C.length ≤ W*ds.length ∧ ∀ q ∈ ds, ∀ k ∈ T q, k ∈ C := by
  classical
  have hR : ∀ q ∈ ds, ∃ R : List (Tree × Tree),
      (∀ k ∈ T q, k ∈ ((ds.filter (fun r => decide (μ r<μ q))).flatMap T)++R) ∧ R.length ≤ W := by
    intro q hq
    obtain ⟨L,R,hL,hcov,hw⟩ := hlocal q hq
    have he : L=T q := (rps14MultiTrace_unique hL (ht q hq)).2
    subst L
    exact ⟨R,hcov,hw⟩
  let R : α → List (Tree × Tree) := fun q => if h : q ∈ ds then Classical.choose (hR q h) else []
  have hRs (q : α) (hq : q ∈ ds) :
      (∀ k ∈ T q, k ∈ ((ds.filter (fun r => decide (μ r<μ q))).flatMap T)++R q) ∧ (R q).length ≤ W := by
    simpa only [R,dite_eq_left hq] using Classical.choose_spec (hR q hq)
  let C := ds.flatMap R
  refine ⟨C,rps14MultiFlatMap_bound ds R W (fun q hq => (hRs q hq).2),?_⟩
  have hcover : ∀ m q, μ q=m → q ∈ ds → ∀ k ∈ T q, k ∈ C := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro q he hq k hk
      rcases List.mem_append.1 ((hRs q hq).1 k hk) with hk | hk
      · obtain ⟨r,hr,hkr⟩ := List.mem_flatMap.1 hk
        have hmem : r ∈ ds := (List.mem_filter.1 hr).1
        have hlt : μ r<m := by
          have hh : μ r<μ q := of_decide_eq_true (List.mem_filter.1 hr).2
          omega
        exact ih (μ r) hlt r rfl hmem k hkr
      · exact List.mem_flatMap.2 ⟨q,hq,hk⟩
  exact fun q hq => hcover (μ q) q rfl hq

/-- The full coordinate family consists of pairs of original subterm roots. -/
def rps14MultiGridStates (x y : Tree) : List (Tree × Tree) :=
  (rps14Subterms x).flatMap (fun u => (rps14Subterms y).map (fun v => (u,v)))

theorem rps14MultiGridStates_mem {x y u v : Tree} :
    (u,v) ∈ rps14MultiGridStates x y ↔ u ∈ rps14Subterms x ∧ v ∈ rps14Subterms y := by
  constructor
  · intro h
    obtain ⟨u',hu',hv'⟩ := List.mem_flatMap.1 h
    obtain ⟨v',hv',he⟩ := List.mem_map.1 hv'
    cases he
    exact ⟨hu',hv'⟩
  · intro h
    exact List.mem_flatMap.2 ⟨u,h.1,List.mem_map.2 ⟨v,h.2,rfl⟩⟩

theorem rps14MultiGridStates_length (x y : Tree) :
    (rps14MultiGridStates x y).length=x.size*y.size := by
  have h : ∀ xs : List Tree, (xs.flatMap (fun u => (rps14Subterms y).map (fun v => (u,v)))).length=
      xs.length*(rps14Subterms y).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons u xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega
  simpa only [rps14MultiGridStates,rps14Subterms_length] using h (rps14Subterms x)

theorem rps14MultiChild_edge {t u : Tree} (h : u ∈ rps14MultiChildren t) : rps14RootEdge t u := by
  cases t with
  | leaf => cases h
  | stem v => have he : u=v := List.mem_singleton.1 h; subst u; exact .stem v
  | fork v w =>
    simp only [rps14MultiChildren,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · subst u; exact .left v w
    · subst u; exact .right v w

/-- **Every actual compiled grid application has a product-family cover.**
The cardinality depends on both original normal coordinates, never safe size. -/
theorem rps14MultiGrid_keys (x y s : Tree) :
    ∃ T C : List (Tree × Tree), rps14Trace (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg x y s]))
      (rps14MultiGridValue x y s) T ∧ (∀ k ∈ T, k ∈ C) ∧ C.length ≤ 7000*(x.size*y.size) := by
  classical
  let T : Tree × Tree → List (Tree × Tree) := fun q => Classical.choose (rps14MultiGrid_trace q.1 q.2 s)
  have ht (q : Tree × Tree) : rps14Trace (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg q.1 q.2 s]))
      (rps14MultiGridValue q.1 q.2 s) (T q) := Classical.choose_spec (rps14MultiGrid_trace q.1 q.2 s)
  let ds := rps14MultiGridStates x y
  let μ : Tree × Tree → Nat := fun q => q.1.size+q.2.size
  have hlocal : ∀ q ∈ ds, rps14Segment (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg q.1 q.2 s]))
      (rps14MultiGridValue q.1 q.2 s) ((ds.filter (fun r => decide (μ r<μ q))).flatMap T) 7000 := by
    intro q hq
    have hcoords := rps14MultiGridStates_mem.1 hq
    apply rps14MultiGrid_segment
    · intro u hu
      have hmem : (u,q.2) ∈ ds := rps14MultiGridStates_mem.2
        ⟨rps14Subterms_closed hcoords.1 (rps14MultiChild_edge hu),hcoords.2⟩
      have hlt : μ (u,q.2)<μ q := by have hh := rps14MultiChild_size hu; dsimp [μ]; omega
      exact rps14Segment_cover (rps14Segment_child (ht (u,q.2)))
        (fun k hk => List.mem_flatMap.2 ⟨(u,q.2),List.mem_filter.2 ⟨hmem,by simpa using hlt⟩,hk⟩)
    · intro v hv
      have hmem : (q.1,v) ∈ ds := rps14MultiGridStates_mem.2
        ⟨hcoords.1,rps14Subterms_closed hcoords.2 (rps14MultiChild_edge hv)⟩
      have hlt : μ (q.1,v)<μ q := by have hh := rps14MultiChild_size hv; dsimp [μ]; omega
      exact rps14Segment_cover (rps14Segment_child (ht (q.1,v)))
        (fun k hk => List.mem_flatMap.2 ⟨(q.1,v),List.mem_filter.2 ⟨hmem,by simpa using hlt⟩,hk⟩)
  obtain ⟨C,hC,hcov⟩ := rps14MultiFinite_cover ds μ (comp rps14MultiGridBody)
    (fun q => .fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg q.1 q.2 s]))
    (fun q => rps14MultiGridValue q.1 q.2 s) T 7000 (fun q _ => ht q) hlocal
  refine ⟨T (x,y),C,ht (x,y),hcov (x,y) (rps14MultiGridStates_mem.2 ⟨rps14Subterms_self x,rps14Subterms_self y⟩),?_⟩
  simpa only [ds,rps14MultiGridStates_length] using hC

/-- Actual fixed two-coordinate memo execution, from every correct table. -/
theorem rps14MultiGrid_memo (x y s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M rps14MultiGridCompile (rps14MultiGridArg x y s) (rps14MultiGridValue x y s) k M') ∧
    ∀ r k M', EvalMS .app M rps14MultiGridCompile (rps14MultiGridArg x y s) r k M' →
      r=rps14MultiGridValue x y s ∧ k ≤ 7000*(x.size*y.size)+18 := by
  obtain ⟨T,C,ht,hc,hw⟩ := rps14MultiGrid_keys x y s
  obtain ⟨E,R,he,hec,her⟩ := rps14Segment_entry (rps14Segment_child ht)
  have hcov : ∀ q ∈ E, q ∈ C++R := by
    intro q hq
    rcases List.mem_append.1 (hec q hq) with hq | hq
    · exact List.mem_append_left _ (hc q hq)
    · exact List.mem_append_right _ hq
  obtain ⟨hex,hall⟩ := rps14Memo_cover he hcov hM
  refine ⟨hex,?_⟩
  intro r k M' hk
  obtain ⟨hr,hk'⟩ := hall _ _ _ hk
  exact ⟨hr,by simp only [List.length_append] at hk'; omega⟩

end Tree
end TreeCalculus
