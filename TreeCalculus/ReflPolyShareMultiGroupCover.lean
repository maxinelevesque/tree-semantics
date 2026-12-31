/-
# Derived complete covers for simultaneous multi-coordinate groups

**`rps14MultiGroup_trace`** proves actual compiled totality by sum-of-normal-
sizes descent, with one fixed enclosing function table. **`rps14MultiGroup_cover`**
derives one complete key family for every component and every recursion path,
of length at most `sum(component residuals)*(N+1)^arity`.

Not proved here. The uniform earlier-group bound is still an explicit rank-
induction premise here. MultiTierExecution derives it from the checked prior
module. No source cost or final key-family certificate is a checker field.
-/
import TreeCalculus.ReflPolyShareMultiGroupCompiler

namespace TreeCalculus
namespace Tree

def rps14MultiGroupLowerBound (P : List FO) (base : Nat) (arity : Nat → Nat)
    (L : Nat → List Tree → Tree → Tree) (N B : Nat) : Prop :=
  ∀ f, f<base → ∀ ns, ns.length=arity f → rps14MultiGroupNormalBound ns N → ∀ s, ∃ body,
    P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
      (encEnv [.fork (encEnv ns) s])) (L f ns s) [] B

theorem rps14MultiGroupLower_local {P : List FO} {base N B : Nat} {arity : Nat → Nat}
    {L : Nat → List Tree → Tree → Tree} (hL : rps14MultiGroupLowerBound P base arity L N B)
    (ns : List Tree) (hN : rps14MultiGroupNormalBound ns N) (C : List (Tree × Tree)) :
    ∀ f, f<base → ∀ π : List Nat, π.length=arity f → (∀ i ∈ π, i<ns.length) → ∀ z, ∃ body,
      P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiGroupProject ns π)) z])) (L f (rps14MultiGroupProject ns π) z) C B := by
  intro f hf π hπlen hπ z
  obtain ⟨body,hbody,hseg⟩ := hL f hf (rps14MultiGroupProject ns π)
    (by simpa only [rps14MultiGroupProject,List.length_map] using hπlen) (rps14MultiGroupProject_bound hN hπ) z
  exact ⟨body,hbody,rps14Segment_cover hseg (by simp)⟩

def rps14MultiGroupPairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem rps14MultiGroupPairs_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ rps14MultiGroupPairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  constructor
  · intro h
    obtain ⟨x',hx,hy⟩ := List.mem_flatMap.1 h
    obtain ⟨y',hy,he⟩ := List.mem_map.1 hy
    cases he
    exact ⟨hx,hy⟩
  · intro h
    exact List.mem_flatMap.2 ⟨x,h.1,List.mem_map.2 ⟨y,h.2,rfl⟩⟩

/-- Generalized C1 finite trace collector with a varying component head. -/
theorem rps14MultiGroupTrace_collect {α : Type} (ds : List α) (a arg val : α → Tree)
    (h : ∀ q ∈ ds, ∃ T, rps14Trace (a q) (arg q) (val q) T) :
    ∃ C : List (Tree × Tree), ∀ q ∈ ds, rps14Segment (a q) (arg q) (val q) C 0 := by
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

theorem rps14MultiGroup_trace {P : List FO} (es : List rps14MultiGroupExpr)
    (a base N B : Nat) (arity : Nat → Nat) (L : Nat → List Tree → Tree → Tree)
    (hcheck : ∀ e ∈ es, rps14MultiGroupCheckE a es.length base arity e=true)
    (hP : ∀ j e, es[j]?=some e → P[base+j]?=some (rps14MultiGroupBody base e))
    (hL : rps14MultiGroupLowerBound P base arity L N B)
    (e : rps14MultiGroupExpr) (he : e ∈ es) (ns : List Tree) (hlen : ns.length=a)
    (hN : rps14MultiGroupNormalBound ns N) (s : Tree) :
    ∃ T, rps14Trace (comp (rps14MultiGroupBody base e)) (.fork (fxCompile P)
      (encEnv [.fork (encEnv ns) s])) (rps14MultiGroupResult es L ns s e) T := by
  obtain ⟨C,hC⟩ := rps14MultiGroupTrace_collect (rps14MultiGroupPairs es (rps14MultiChildStates ns))
    (fun q => comp (rps14MultiGroupBody base q.1))
    (fun q => .fork (fxCompile P) (encEnv [.fork (encEnv q.2) s]))
    (fun q => rps14MultiGroupResult es L q.2 s q.1) (fun q hq => by
      have hparts := rps14MultiGroupPairs_mem.1 hq
      have hlt := rps14MultiChildStates_decreases hparts.2
      have hlen' : q.2.length=a := (rps14MultiChildStates_length hparts.2).trans hlen
      have hN' : rps14MultiGroupNormalBound q.2 N := by
        obtain ⟨i,t,u,hi,hu,heq⟩ := rps14MultiChildStates_spec hparts.2
        rw [heq]
        exact rps14MultiGroupReplace_bound hN hi hu
      exact rps14MultiGroup_trace es a base N B arity L hcheck hP hL q.1 hparts.1 q.2 hlen' hN' s)
  have hR : ∀ j, j<es.length → ∀ i t (hi : ns[i]?=some t) u (hu : u ∈ rps14MultiChildren t), ∃ body,
      P[base+j]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s]))
        ((rps14MultiGroupValues es L (rps14MultiReplace ns i u) s)[j]?.getD .leaf) C 0 := by
    intro j hj i t hi u hu
    obtain ⟨e',he'⟩ : ∃ e', es[j]?=some e' := ⟨es[j],List.getElem?_eq_getElem hj⟩
    refine ⟨_,hP j e' he',?_⟩
    rw [rps14MultiGroupValue_get he']
    exact hC (e',rps14MultiReplace ns i u)
      (rps14MultiGroupPairs_mem.2 ⟨List.mem_of_getElem? he',rps14MultiChildStates_mem hi hu⟩)
  obtain ⟨T,R,hT,_,_⟩ := rps14MultiGroupBody_segment es a base B arity L e (hcheck e he)
    ns hlen s C hR (rps14MultiGroupLower_local hL ns hN C)
  exact ⟨T,hT⟩
termination_by rps14MultiMeasure ns
decreasing_by all_goals omega

def rps14MultiGroupBudget (base B : Nat) (es : List rps14MultiGroupExpr) : Nat :=
  (es.map (rps14MultiGroupBodyBudget (base+es.length) B)).sum

/-- The complete component/tuple family, not the number of recursion paths,
controls the compiled key count. Lower-tier applications are charged in full. -/
theorem rps14MultiGroup_cover {P : List FO} (es : List rps14MultiGroupExpr)
    (a base N B : Nat) (arity : Nat → Nat) (L : Nat → List Tree → Tree → Tree)
    (hcheck : ∀ e ∈ es, rps14MultiGroupCheckE a es.length base arity e=true)
    (hP : ∀ j e, es[j]?=some e → P[base+j]?=some (rps14MultiGroupBody base e))
    (hL : rps14MultiGroupLowerBound P base arity L N B)
    (ns : List Tree) (hlen : ns.length=a) (hN : rps14MultiGroupNormalBound ns N) (s : Tree) :
    ∃ C : List (Tree × Tree), C.length ≤ rps14MultiGroupBudget base B es*(N+1)^a ∧
      ∀ e ∈ es, ∃ T, rps14Trace (comp (rps14MultiGroupBody base e)) (.fork (fxCompile P)
        (encEnv [.fork (encEnv ns) s])) (rps14MultiGroupResult es L ns s e) T ∧ ∀ k ∈ T, k ∈ C := by
  classical
  let ds := rps14MultiGroupStates es ns
  let valid : rps14MultiGroupExpr × List Tree → Prop := fun q =>
    q.1 ∈ es ∧ q.2.length=a ∧ rps14MultiGroupNormalBound q.2 N
  let T : rps14MultiGroupExpr × List Tree → List (Tree × Tree) := fun q => if h : valid q then
    Classical.choose (rps14MultiGroup_trace es a base N B arity L hcheck hP hL q.1 h.1 q.2 h.2.1 h.2.2 s) else []
  have hv (q : rps14MultiGroupExpr × List Tree) (hq : q ∈ ds) : valid q := by
    have hparts := rps14MultiGroupStates_mem.1 hq
    have hcoords := rps14MultiTupleFamily_mem.1 hparts.2
    exact ⟨hparts.1,(rps14MultiSubtuple_length hcoords).trans hlen,rps14MultiGroupSubtuple_bound hcoords hN⟩
  have ht (q : rps14MultiGroupExpr × List Tree) (hq : q ∈ ds) :
      rps14Trace (comp (rps14MultiGroupBody base q.1)) (.fork (fxCompile P)
        (encEnv [.fork (encEnv q.2) s])) (rps14MultiGroupResult es L q.2 s q.1) (T q) := by
    simpa only [T,dite_eq_left (hv q hq)] using Classical.choose_spec
      (rps14MultiGroup_trace es a base N B arity L hcheck hP hL q.1 (hv q hq).1 q.2 (hv q hq).2.1 (hv q hq).2.2 s)
  let μ : rps14MultiGroupExpr × List Tree → Nat := fun q => rps14MultiMeasure q.2
  have hlocal : ∀ q ∈ ds, rps14Segment (comp (rps14MultiGroupBody base q.1)) (.fork (fxCompile P)
      (encEnv [.fork (encEnv q.2) s])) (rps14MultiGroupResult es L q.2 s q.1)
      ((ds.filter (fun r => decide (μ r<μ q))).flatMap T) (rps14MultiGroupBodyBudget (base+es.length) B q.1) := by
    intro q hq
    let C := (ds.filter (fun r => decide (μ r<μ q))).flatMap T
    have hcoords := rps14MultiTupleFamily_mem.1 (rps14MultiGroupStates_mem.1 hq).2
    have hR : ∀ j, j<es.length → ∀ i t (hi : q.2[i]?=some t) u (hu : u ∈ rps14MultiChildren t), ∃ body,
        P[base+j]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
          (encEnv [.fork (encEnv (rps14MultiReplace q.2 i u)) s]))
          ((rps14MultiGroupValues es L (rps14MultiReplace q.2 i u) s)[j]?.getD .leaf) C 0 := by
      intro j hj i t hi u hu
      obtain ⟨e',he'⟩ : ∃ e', es[j]?=some e' := ⟨es[j],List.getElem?_eq_getElem hj⟩
      have hmem : (e',rps14MultiReplace q.2 i u) ∈ ds := rps14MultiGroupStates_mem.2
        ⟨List.mem_of_getElem? he',rps14MultiTupleFamily_mem.2 (rps14MultiSubtuple_replace hcoords hi hu)⟩
      have hlt : μ (e',rps14MultiReplace q.2 i u)<μ q := rps14MultiReplace_decreases hi hu
      refine ⟨_,hP j e' he',?_⟩
      rw [rps14MultiGroupValue_get he']
      exact rps14Segment_cover (rps14Segment_child (ht _ hmem))
        (fun k hk => List.mem_flatMap.2 ⟨_,List.mem_filter.2 ⟨hmem,by simpa using hlt⟩,hk⟩)
    exact rps14MultiGroupBody_segment es a base B arity L q.1 (hcheck q.1 (hv q hq).1)
      q.2 (hv q hq).2.1 s C hR (rps14MultiGroupLower_local hL q.2 (hv q hq).2.2 C)
  obtain ⟨C,hC,hcov⟩ := rps14MultiGroupFinite_cover ds μ
    (fun q => comp (rps14MultiGroupBody base q.1))
    (fun q => .fork (fxCompile P) (encEnv [.fork (encEnv q.2) s]))
    (fun q => rps14MultiGroupResult es L q.2 s q.1) T
    (fun q => rps14MultiGroupBodyBudget (base+es.length) B q.1) ht hlocal
  refine ⟨C,?_,?_⟩
  · have hfamily := rps14MultiGroupTuple_bound ns N hN
    rw [hlen] at hfamily
    have hweight := rps14MultiGroupStates_weight es ns (rps14MultiGroupBodyBudget (base+es.length) B)
    rw [hweight] at hC
    exact Nat.le_trans hC (Nat.mul_le_mul_left _ hfamily)
  · intro e he
    have hmem : (e,ns) ∈ ds := rps14MultiGroupStates_mem.2 ⟨he,rps14MultiTupleFamily_mem.2 (rps14MultiSubtuple_self ns)⟩
    exact ⟨T (e,ns),ht _ hmem,hcov _ hmem⟩

end Tree
end TreeCalculus
