/-
# Complete application traces for strict compiled executions

**`rps14Trace_evalC`** identifies the trace length with actual `EvalC`
steps, retaining complete function/argument pairs including safe data.
**`rps14Trace_disp`** covers every application charged by the actual disp
execution, including compiler wrappers. **`rps14Memo_cover`** turns a
proved finite cover into an actual `EvalMS` bound from every correct memo;
it charges dispatches [disp], with table operations free.

Not proved here. A finite cover is a premise of this generic bridge. The
ramified program theorem must construct and bound that cover; a source
call count alone does not discharge it. No hashing, allocation, tree
expansion or wall-clock bound is asserted.
-/
import TreeCalculus.ReflPolyShare

namespace TreeCalculus
namespace Tree

/-- Strict traces retain all applications, including free leaf/stem heads. -/
inductive rps14Trace : Tree → Tree → Tree → List (Tree × Tree) → Prop where
  | leaf (z) : rps14Trace .leaf z (.stem z) [(.leaf,z)]
  | stem (u z) : rps14Trace (.stem u) z (.fork u z) [(.stem u,z)]
  | k (y z) : rps14Trace (.fork .leaf y) z y [(.fork .leaf y,z)]
  | s {x y z xz yz r A B C} : rps14Trace x z xz A → rps14Trace y z yz B →
      rps14Trace xz yz r C →
      rps14Trace (.fork (.stem x) y) z r (A++B++C++[(.fork (.stem x) y,z)])
  | tleaf (w x y) : rps14Trace (.fork (.fork w x) y) .leaf w [(.fork (.fork w x) y,.leaf)]
  | tstem {w x y u r A} : rps14Trace x u r A →
      rps14Trace (.fork (.fork w x) y) (.stem u) r (A++[(.fork (.fork w x) y,.stem u)])
  | tfork {w x y u v yu r A B} : rps14Trace y u yu A → rps14Trace yu v r B →
      rps14Trace (.fork (.fork w x) y) (.fork u v) r (A++B++[(.fork (.fork w x) y,.fork u v)])

/-- Every retained pair is an actual application, and length is exact. -/
theorem rps14Trace_evalC {a b r : Tree} {L : List (Tree × Tree)}
    (h : rps14Trace a b r L) : EvalC a b r L.length := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => simpa only [List.length_append,List.length_singleton] using EvalC.s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => simpa only [List.length_append,List.length_singleton] using EvalC.tstem ih
  | tfork _ _ ih1 ih2 => simpa only [List.length_append,List.length_singleton] using EvalC.tfork ih1 ih2

/-- Every terminating strict run has its complete trace. -/
theorem rps14Trace_of_evalC {a b r : Tree} {n : Nat} (h : EvalC a b r n) :
    ∃ L, rps14Trace a b r L ∧ L.length=n := by
  induction h with
  | leaf z => exact ⟨_,.leaf z,rfl⟩
  | stem u z => exact ⟨_,.stem u z,rfl⟩
  | k y z => exact ⟨_,.k y z,rfl⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨A,hA,eA⟩ := ih1
    obtain ⟨B,hB,eB⟩ := ih2
    obtain ⟨C,hC,eC⟩ := ih3
    exact ⟨_,.s hA hB hC,by simp only [List.length_append,List.length_singleton,eA,eB,eC]⟩
  | tleaf w x y => exact ⟨_,.tleaf w x y,rfl⟩
  | tstem _ ih =>
    obtain ⟨A,hA,eA⟩ := ih
    exact ⟨_,.tstem hA,by simp only [List.length_append,List.length_singleton,eA]⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨A,hA,eA⟩ := ih1
    obtain ⟨B,hB,eB⟩ := ih2
    exact ⟨_,.tfork hA hB,by simp only [List.length_append,List.length_singleton,eA,eB]⟩

/-- No charged disp application is erased from the strict trace. -/
theorem rps14Trace_disp {a b r : Tree} {L : List (Tree × Tree)} (h : rps14Trace a b r L) :
    ∃ D, EvalDispT a b r D ∧ ∀ q ∈ D, q ∈ L := by
  induction h with
  | leaf z => exact ⟨[],.leaf z,by simp⟩
  | stem u z => exact ⟨[],.stem u z,by simp⟩
  | k y z => exact ⟨_,.k y z,fun _ h => h⟩
  | @s x y z xz yz r A B C h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨D1,hd1,hs1⟩ := ih1
    obtain ⟨D2,hd2,hs2⟩ := ih2
    obtain ⟨D3,hd3,hs3⟩ := ih3
    by_cases hk : ∃ w, xz=.fork .leaf w
    · obtain ⟨w,rfl⟩ := hk
      have er := Eval.det (rps14Trace_evalC h3).eval (Eval.k w yz)
      subst er
      refine ⟨_,.sk hd1,?_⟩
      intro q hq
      simp only [List.mem_append,List.mem_singleton] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inl (Or.inl (Or.inl (hs1 q (mem_kl hq).1)))
      · exact Or.inr hq
    · have hn : ∀ w, xz ≠ .fork .leaf w := fun w e => hk ⟨w,e⟩
      refine ⟨_,.s hd1 hn hd2 hd3,?_⟩
      intro q hq
      simp only [List.mem_append,List.mem_singleton] at hq ⊢
      rcases hq with ((hq | hq) | hq) | hq
      · exact Or.inl (Or.inl (Or.inl (hs1 q (mem_kl hq).1)))
      · exact Or.inl (Or.inl (Or.inr (hs2 q (mem_kl hq).1)))
      · exact Or.inl (Or.inr (hs3 q hq))
      · exact Or.inr hq
  | tleaf w x y => exact ⟨_,.tleaf w x y,fun _ h => h⟩
  | tstem _ ih =>
    obtain ⟨D,hd,hs⟩ := ih
    refine ⟨_,.tstem hd,?_⟩
    intro q hq
    simp only [List.mem_append] at hq ⊢
    exact hq.elim (fun h => Or.inl (hs q h)) Or.inr
  | tfork _ _ ih1 ih2 =>
    obtain ⟨D1,hd1,hs1⟩ := ih1
    obtain ⟨D2,hd2,hs2⟩ := ih2
    refine ⟨_,.tfork hd1 hd2,?_⟩
    intro q hq
    simp only [List.mem_append] at hq ⊢
    exact hq.elim (fun h => Or.inl (h.elim (fun h => Or.inl (hs1 q h)) (fun h => Or.inr (hs2 q h)))) Or.inr

/-- A complete, derived cover bounds every actual memo run from any correct
initial table. Extra correct entries require no closedness assumption. -/
theorem rps14Memo_cover {a b r : Tree} {L C : List (Tree × Tree)}
    (ht : rps14Trace a b r L) (hc : ∀ q ∈ L, q ∈ C) {M : Memo} (hM : MemoOK M) :
    (∃ n M', EvalMS .app M a b r n M') ∧
    ∀ r' n M', EvalMS .app M a b r' n M' → r'=r ∧ n ≤ C.length := by
  obtain ⟨D,hd,hs⟩ := rps14Trace_disp ht
  refine ⟨hd.evalDisp.memoS hM,?_⟩
  intro r' n M' hm
  have er := (hm.le_disp hM hd.evalDisp).1
  refine ⟨er,Nat.le_trans (hm.le_fresh hM hd) ?_⟩
  apply List.Nodup.length_le_of_subset (nodup_distinct _)
  intro q hq
  exact hc q (hs q (List.mem_filter.1 (mem_distinct.1 hq)).1)

/-- Applicative-expression traces, before bracket abstraction. -/
inductive rps14EvTrace {V : Type} (ρ : V → Tree) : Expr V → Tree → List (Tree × Tree) → Prop where
  | var (x) : rps14EvTrace ρ (.var x) (ρ x) []
  | const (t) : rps14EvTrace ρ (.const t) t []
  | app {p q a b r A B C} : rps14EvTrace ρ p a A → rps14EvTrace ρ q b B →
      rps14Trace a b r C → rps14EvTrace ρ (.app p q) r (A++B++C)

/-- Every application introduced by bracket abstraction has a complete local
key. Its residual list has exactly the static abstraction overhead; all
body applications are retained, so this also covers closure/packaging code. -/
theorem rps14Lam_trace {V : Type} {ρ : V → Tree} {e : Expr (Option V)}
    {v r : Tree} {A : List (Tree × Tree)} (h : rps14EvTrace (Expr.ext ρ v) e r A) :
    ∃ L R, rps14Trace (Expr.lam ρ e) v r L ∧
      (∀ q ∈ L, q ∈ A++R) ∧ R.length=Expr.overhead e := by
  induction e generalizing r A with
  | var x =>
    cases x with
    | none =>
      cases h
      have ht := rps14Trace.s (rps14Trace.stem .leaf v) (rps14Trace.leaf v) (rps14Trace.k v (.stem v))
      let L : List (Tree × Tree) := [(.stem .leaf,v),(.leaf,v),(.fork .leaf v,.stem v),(.fork (.stem (.stem .leaf)) .leaf,v)]
      exact ⟨L,L,ht,by simp [L],by simp [L,Expr.overhead]⟩
    | some x =>
      cases h
      exact ⟨_,[(.fork .leaf (ρ x),v)],rps14Trace.k (ρ x) v,by simp,by simp [Expr.overhead]⟩
  | const t =>
    cases h
    exact ⟨_,[(.fork .leaf t,v)],rps14Trace.k t v,by simp,by simp [Expr.overhead]⟩
  | app p q ih1 ih2 =>
    cases h with
    | @app _ _ a b r A B C h1 h2 h3 =>
      obtain ⟨L1,R1,ht1,hc1,he1⟩ := ih1 h1
      obtain ⟨L2,R2,ht2,hc2,he2⟩ := ih2 h2
      refine ⟨_,R1++R2++[(Expr.lam ρ (.app p q),v)],rps14Trace.s ht1 ht2 h3,?_,?_⟩
      · intro z hz
        simp only [List.mem_append,List.mem_singleton] at hz ⊢
        rcases hz with ((hz | hz) | hz) | hz
        · have hh := hc1 z hz
          simp only [List.mem_append] at hh
          rcases hh with hh | hh <;> simp_all only [or_true,true_or]
        · have hh := hc2 z hz
          simp only [List.mem_append] at hh
          rcases hh with hh | hh <;> simp_all only [or_true,true_or]
        · simp_all only [or_true,true_or]
        · simp_all only [or_true,Expr.lam]
      · simp only [List.length_append,List.length_singleton,he1,he2,Expr.overhead]

end Tree
end TreeCalculus
