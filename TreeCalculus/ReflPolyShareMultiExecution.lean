/-
# Actual memo polynomial for checked arbitrary-arity coordinate folds

**`rps14Multi_keys`**: every application of the literal compiled body lies in
a derived family of at most `BodyBudget(d)*(sum normal sizes+1)^arity(d)` full
keys. **`rps14Multi_memo_poly`**: every correct initial memo admits an actual
execution with the independent result, and every such run is bounded by that
quantity plus 18. The checker supplies no cost or key-family certificate.

Not proved here. This language has one component per multi-coordinate group.
Simultaneous multi-coordinate components and earlier-group composition are
not yet combined with it. Expanded output serialization, concrete hashing,
equality and allocation efficiency are not included in the dispatch count.
-/
import TreeCalculus.ReflPolyShareMultiTrace

namespace TreeCalculus
namespace Tree

/-- All possible immediate certified coordinate updates. -/
def rps14MultiChildStates (ns : List Tree) : List (List Tree) :=
  (List.range ns.length).flatMap (fun i => (rps14MultiChildren (ns[i]?.getD .leaf)).map
    (fun u => rps14MultiReplace ns i u))

theorem rps14MultiChildStates_mem {ns : List Tree} {i : Nat} {t u : Tree}
    (hi : ns[i]?=some t) (hu : u ∈ rps14MultiChildren t) :
    rps14MultiReplace ns i u ∈ rps14MultiChildStates ns := by
  have hil : i<ns.length := (List.getElem?_eq_some_iff.1 hi).1
  exact List.mem_flatMap.2 ⟨i,List.mem_range.2 hil,List.mem_map.2 ⟨u,by simpa only [hi,Option.getD_some] using hu,rfl⟩⟩

theorem rps14MultiChildStates_spec {ns qs : List Tree} (h : qs ∈ rps14MultiChildStates ns) :
    ∃ i t u, ns[i]?=some t ∧ u ∈ rps14MultiChildren t ∧ qs=rps14MultiReplace ns i u := by
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.1 h
  obtain ⟨u,hu,he⟩ := List.mem_map.1 hq
  have hil := List.mem_range.1 hi
  have ht := List.getElem?_eq_getElem hil
  exact ⟨i,ns[i],u,ht,by simpa only [ht,Option.getD_some] using hu,he.symm⟩

theorem rps14MultiChildStates_decreases {ns qs : List Tree} (h : qs ∈ rps14MultiChildStates ns) :
    rps14MultiMeasure qs<rps14MultiMeasure ns := by
  obtain ⟨i,t,u,hi,hu,rfl⟩ := rps14MultiChildStates_spec h
  exact rps14MultiReplace_decreases hi hu

theorem rps14MultiChildStates_length {ns qs : List Tree} (h : qs ∈ rps14MultiChildStates ns) :
    qs.length=ns.length := by
  obtain ⟨i,t,u,hi,hu,rfl⟩ := rps14MultiChildStates_spec h
  exact rps14MultiReplace_length ns i u

/-- Actual totality by strict sum descent; compiled recursion carries no fuel. -/
theorem rps14Multi_trace (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) :
    ∃ T, rps14Trace (comp (rps14MultiBody d)) (.fork (fxCompile (rps14MultiProgram d))
      (encEnv [.fork (encEnv ns) s])) (rps14MultiValue d ns s) T := by
  obtain ⟨C,hC⟩ := rps14MultiTrace_collect (rps14MultiChildStates ns) (comp (rps14MultiBody d))
    (fun qs => .fork (fxCompile (rps14MultiProgram d)) (encEnv [.fork (encEnv qs) s]))
    (fun qs => rps14MultiValue d qs s) (fun qs hqs => by
      have hlt := rps14MultiChildStates_decreases hqs
      have hlen' : qs.length=d.arity := (rps14MultiChildStates_length hqs).trans hlen
      exact rps14Multi_trace d hd qs hlen' s)
  obtain ⟨T,R,hT,_,_⟩ := rps14MultiBody_segment d hd ns hlen s C
    (fun i t hi u hu => hC _ (rps14MultiChildStates_mem hi hu))
  exact ⟨T,hT⟩
termination_by rps14MultiMeasure ns
decreasing_by all_goals omega

/-- **The checker discharges every complete-key-family obligation.** Each
coordinate stays in its own original subtree family. All tuple projection,
update, closure, table and packaging applications are included in the cover. -/
theorem rps14Multi_keys (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) :
    ∃ T C : List (Tree × Tree), rps14Trace (comp (rps14MultiBody d))
      (.fork (fxCompile (rps14MultiProgram d)) (encEnv [.fork (encEnv ns) s]))
      (rps14MultiValue d ns s) T ∧ (∀ k ∈ T, k ∈ C) ∧
      C.length ≤ rps14MultiBodyBudget d*(rps14MultiMeasure ns+1)^d.arity := by
  classical
  let ds := rps14MultiTupleFamily ns
  let T : List Tree → List (Tree × Tree) := fun qs => if h : qs.length=d.arity then
    Classical.choose (rps14Multi_trace d hd qs h s) else []
  have hlenq (qs : List Tree) (hq : qs ∈ ds) : qs.length=d.arity :=
    (rps14MultiSubtuple_length (rps14MultiTupleFamily_mem.1 hq)).trans hlen
  have ht (qs : List Tree) (hq : qs ∈ ds) : rps14Trace (comp (rps14MultiBody d))
      (.fork (fxCompile (rps14MultiProgram d)) (encEnv [.fork (encEnv qs) s]))
      (rps14MultiValue d qs s) (T qs) := by
    simpa only [T,dite_eq_left (hlenq qs hq)] using Classical.choose_spec (rps14Multi_trace d hd qs (hlenq qs hq) s)
  have hlocal : ∀ qs ∈ ds, rps14Segment (comp (rps14MultiBody d))
      (.fork (fxCompile (rps14MultiProgram d)) (encEnv [.fork (encEnv qs) s])) (rps14MultiValue d qs s)
      ((ds.filter (fun rs => decide (rps14MultiMeasure rs<rps14MultiMeasure qs))).flatMap T) (rps14MultiBodyBudget d) := by
    intro qs hqs
    apply rps14MultiBody_segment d hd qs (hlenq qs hqs) s
    intro i t hi u hu
    have hmem : rps14MultiReplace qs i u ∈ ds := rps14MultiTupleFamily_mem.2
      (rps14MultiSubtuple_replace (rps14MultiTupleFamily_mem.1 hqs) hi hu)
    have hlt := rps14MultiReplace_decreases hi hu
    exact rps14Segment_cover (rps14Segment_child (ht _ hmem))
      (fun k hk => List.mem_flatMap.2 ⟨_,List.mem_filter.2 ⟨hmem,by simpa using hlt⟩,hk⟩)
  obtain ⟨C,hC,hcov⟩ := rps14MultiFinite_cover ds rps14MultiMeasure (comp (rps14MultiBody d))
    (fun qs => .fork (fxCompile (rps14MultiProgram d)) (encEnv [.fork (encEnv qs) s]))
    (fun qs => rps14MultiValue d qs s) T (rps14MultiBodyBudget d) ht hlocal
  have hself : ns ∈ ds := rps14MultiTupleFamily_mem.2 (rps14MultiSubtuple_self ns)
  refine ⟨T ns,C,ht ns hself,hcov ns hself,?_⟩
  have hfam := rps14MultiTupleFamily_bound ns
  rw [hlen] at hfam
  exact Nat.le_trans hC (Nat.mul_le_mul_left _ hfam)

/-- **Actual memo polynomial, for every accepted arity and correct cache.**
Only the fixed program determines the coefficient and exponent. No safe tree
size occurs in the charge bound; the complete safe root remains in every key. -/
theorem rps14Multi_memo_poly (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiCompile d) (.fork (encEnv ns) s) (rps14MultiValue d ns s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiCompile d) (.fork (encEnv ns) s) r k M' →
      r=rps14MultiValue d ns s ∧ k ≤ rps14MultiBodyBudget d*(rps14MultiMeasure ns+1)^d.arity+18 := by
  obtain ⟨T,C,ht,hc,hw⟩ := rps14Multi_keys d hd ns hlen s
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

/-- Independent result of the concrete accepted two-coordinate program. -/
theorem rps14MultiBoth_leaf (s : Tree) : rps14MultiValue rps14MultiBoth [.leaf,.leaf] s=.fork s s := by
  rw [rps14MultiValue]
  rfl

/-- An inhabited two-coordinate instance of the arbitrary-arity compiler theorem. -/
theorem rps14MultiBoth_memo (x y s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiCompile rps14MultiBoth) (.fork (encEnv [x,y]) s)
      (rps14MultiValue rps14MultiBoth [x,y] s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiCompile rps14MultiBoth) (.fork (encEnv [x,y]) s) r k M' →
      r=rps14MultiValue rps14MultiBoth [x,y] s ∧
      k ≤ rps14MultiBodyBudget rps14MultiBoth*(x.size+y.size+1)^2+18 := by
  simpa only [rps14MultiMeasure,rps14MultiBoth,Nat.add_zero] using
    rps14Multi_memo_poly rps14MultiBoth rps14MultiBoth_checked [x,y] rfl s hM

/-- A finite normal tuple has its arity in its type. -/
abbrev rps14MultiNormalTuple (a : Nat) := Fin a → Tree

/-- Typed finite-coordinate interface: no input length premise is needed. -/
theorem rps14Multi_fin_memo (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : rps14MultiNormalTuple d.arity) (s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiCompile d) (.fork (encEnv (List.ofFn ns)) s)
      (rps14MultiValue d (List.ofFn ns) s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiCompile d) (.fork (encEnv (List.ofFn ns)) s) r k M' →
      r=rps14MultiValue d (List.ofFn ns) s ∧
      k ≤ rps14MultiBodyBudget d*(rps14MultiMeasure (List.ofFn ns)+1)^d.arity+18 := by
  exact rps14Multi_memo_poly d hd (List.ofFn ns) (by simp only [List.length_ofFn]) s hM

/-- Independent equations realized by the literal compiled entry, both in
strict and ordinary disp result semantics. -/
theorem rps14Multi_compile_correct (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) :
    (∃ k, EvalC (rps14MultiCompile d) (.fork (encEnv ns) s) (rps14MultiValue d ns s) k) ∧
    EvalD (rps14MultiCompile d) (.fork (encEnv ns) s) (rps14MultiValue d ns s) := by
  obtain ⟨T,ht⟩ := rps14Multi_trace d hd ns hlen s
  obtain ⟨k,hk⟩ := rps14Segment_eval (rps14Segment_entry (rps14Segment_child ht))
  exact ⟨⟨k,hk⟩,hk.eval.evalD⟩

/-- Exact first-order Run witness for the independent coordinate equations. -/
theorem rps14Multi_run (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) :
    Run (rps14MultiProgram d) [.fork (encEnv ns) s] (rps14MultiBody d) (rps14MultiValue d ns s) := by
  obtain ⟨⟨k,hk⟩,_⟩ := rps14Multi_compile_correct d hd ns hlen s
  exact ((fxCompile_exact (rps14MultiProgram d) (rps14MultiProgram_wfp d)
    (f := 0) (body := rps14MultiBody d) rfl).2 _ _).2 hk.eval

end Tree
end TreeCalculus
