/-
# Derived local key bounds for every checked two-tier fold

**`rps14ExprBudget`** is extracted from syntax, with no supplied source cost.
**`rps14ExprFO_segment`** bounds every actual compiled local application
outside the complete traces of its structural child calls. Its recursive
case checks that the entire safe argument is literally unchanged. Case
inspection shifts environment indices and prices every wrapper application;
large safe roots are carried as values, never recursively measured.

**`rps14Keys_bounded`** discharges the child covers by structural induction;
**`rps14Memo_poly`** derives actual memo executions for every correct initial
table, with a syntax-derived coefficient and degree one in normal tree size.

Not proved here. This initial instance has
one component and two tiers; simultaneous groups and tier composition are
not silently included in this schema.
-/
import TreeCalculus.ReflPolyShareRamified
import TreeCalculus.ReflPolyShareTraceCompiler

namespace TreeCalculus
namespace Tree

/-- Uniform local cost at an environment-index bound K, extracted from syntax. -/
def rps14ExprBudget : rps14Expr → Nat → Nat
  | .normal, K => 14*K+17
  | .safe, K => 14*K+17
  | .leaf, _ => 1
  | .stem e, K => rps14ExprBudget e K+9
  | .fork a b, K => rps14ExprBudget a K+rps14ExprBudget b K+17
  | .peek e a b c, K => rps14ExprBudget e K+rps14ExprBudget a K+
      rps14ExprBudget b (K+1)+rps14ExprBudget c (K+2)+425
  | .recur _ _, K => 28*K+214

/-- Every actual local compiled key is covered by child traces plus the
syntax-derived residual. Complete safe arguments remain part of the keys. -/
theorem rps14ExprFO_segment {P : List FO} {body : FO} (hf : P[0]?=some body)
    {phase : rps14Phase} {e : rps14Expr} (h : rps14CheckE phase e=true)
    {n s l r : Tree} {R : Bool → Tree → Tree} {C : List (Tree × Tree)}
    (hc : ∀ side, rps14Allowed phase side=true →
      rps14Segment (comp body) (.fork (fxCompile P) (encEnv [.fork (if side then r else l) s]))
        (R side s) C 0)
    {env : List Tree} {ni si li ri K : Nat}
    (hn : env[ni]?=some n) (hs : env[si]?=some s)
    (hl : env[li]?=some l) (hr : env[ri]?=some r)
    (hni : ni ≤ K) (hsi : si ≤ K) (hli : li ≤ K) (hri : ri ≤ K) :
    rps14Segment (comp (rps14ExprFO 0 ni si li ri e)) (.fork (fxCompile P) (encEnv env))
      (rps14ExprValue n s R e) C (rps14ExprBudget e K) := by
  cases e with
  | normal => exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) (rps14Segment_var P hn C)
  | safe => exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) (rps14Segment_var P hs C)
  | leaf => exact rps14Segment_primitive (EvalC.k .leaf _) C
  | stem e => exact rps14Segment_stem (rps14ExprFO_segment (e := e) hf h hc hn hs hl hr hni hsi hli hri)
  | fork a b =>
    have hh : rps14CheckE phase a=true ∧ rps14CheckE phase b=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    obtain ⟨ha,hb⟩ := hh
    exact rps14Segment_fork (rps14ExprFO_segment hf ha hc hn hs hl hr hni hsi hli hri)
      (rps14ExprFO_segment hf hb hc hn hs hl hr hni hsi hli hri)
  | recur side arg =>
    have hh : rps14Allowed phase side=true ∧ decide (arg=rps14Expr.safe)=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    obtain ⟨ha,harg⟩ := hh
    have he : arg=rps14Expr.safe := of_decide_eq_true harg
    subst arg
    have hchild : env[if side then ri else li]?=some (if side then r else l) := by
      cases side <;> assumption
    have hidx : (if side then ri else li) ≤ K := by cases side <;> assumption
    have hp := rps14Segment_fork (rps14Segment_var P hchild C) (rps14Segment_var P hs C)
    have ht := rps14Segment_call hf hp (hc side ha)
    exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) ht
  | peek e a b c =>
    have he : rps14CheckE phase e=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have ha : rps14CheckE phase a=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hb : rps14CheckE phase b=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hc' : rps14CheckE phase c=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hE := rps14ExprFO_segment hf he hc hn hs hl hr hni hsi hli hri
    cases hv : rps14ExprValue n s R e with
    | leaf =>
      simp only [rps14ExprValue,hv]
      have hA := rps14ExprFO_segment hf ha hc hn hs hl hr hni hsi hli hri
      have ht := rps14Segment_caseLeaf (e1 := rps14ExprFO 0 (ni+1) (si+1) (li+1) (ri+1) b)
        (e2 := rps14ExprFO 0 (ni+2) (si+2) (li+2) (ri+2) c) (by simpa only [hv] using hE) hA
      exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) ht
    | stem u =>
      simp only [rps14ExprValue,hv]
      have hB := rps14ExprFO_segment hf hb hc
        (env := u::env) (ni := ni+1) (si := si+1) (li := li+1) (ri := ri+1) (K := K+1)
        (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
        (by omega) (by omega) (by omega) (by omega)
      have ht := rps14Segment_caseStem (e0 := rps14ExprFO 0 ni si li ri a)
        (e2 := rps14ExprFO 0 (ni+2) (si+2) (li+2) (ri+2) c) (by simpa only [hv] using hE) hB
      exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) ht
    | fork u v =>
      simp only [rps14ExprValue,hv]
      have hC := rps14ExprFO_segment hf hc' hc
        (env := v::u::env) (ni := ni+2) (si := si+2) (li := li+2) (ri := ri+2) (K := K+2)
        (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
        (by omega) (by omega) (by omega) (by omega)
      have ht := rps14Segment_caseFork (e0 := rps14ExprFO 0 ni si li ri a)
        (e1 := rps14ExprFO 0 (ni+1) (si+1) (li+1) (ri+1) b) (by simpa only [hv] using hE) hC
      exact rps14Segment_mono (by simp only [rps14ExprBudget]; omega) ht
termination_by e

/-- One activation's residual bound, extracted solely from its three clauses. -/
def rps14BodyBudget (d : rps14Def) : Nat :=
  898+rps14ExprBudget d.zero 1+rps14ExprBudget d.unary 2+rps14ExprBudget d.binary 3

/-- Base activations touch no recursive computation. -/
theorem rps14Body_zero_segment (d : rps14Def) (hd : rps14Check d=true) (s : Tree)
    (C : List (Tree × Tree)) :
    rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork .leaf s])) (rps14Value d .leaf s) C (rps14BodyBudget d) := by
  have h0 : rps14CheckE .zero d.zero=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  have hc : ∀ side, rps14Allowed .zero side=true →
      rps14Segment (comp (rps14Body 0 d))
        (.fork (fxCompile (rps14Prog d)) (encEnv [.fork (if side then .leaf else .leaf) s])) .leaf C 0 := by
    intro side hs
    cases side <;> cases hs
  have he := rps14ExprFO_segment (P := rps14Prog d) (body := rps14Body 0 d) rfl h0
    (n := .leaf) (s := s) (l := .leaf) (r := .leaf) (R := fun _ _ => .leaf) hc
    (env := [s,.leaf,.fork .leaf s]) (ni := 1) (si := 0) (li := 1) (ri := 1) (K := 1)
    rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
  have hi := rps14Segment_caseLeaf
    (e1 := rps14ExprFO 0 2 1 0 0 d.unary) (e2 := rps14ExprFO 0 3 2 1 0 d.binary)
    (rps14Segment_var (rps14Prog d) (env := [s,.leaf,.fork .leaf s]) (i := 1) (t := .leaf) rfl C) he
  have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var (rps14Prog d) (env := [.fork .leaf s]) (i := 0) (t := .fork .leaf s) rfl C) hi
  exact rps14Segment_mono (by simp only [rps14BodyBudget]; omega) ho

/-- Unary activations preserve the identical complete child key. -/
theorem rps14Body_stem_segment (d : rps14Def) (hd : rps14Check d=true) (u s : Tree)
    {C : List (Tree × Tree)}
    (hu : rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork u s])) (rps14Value d u s) C 0) :
    rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork (.stem u) s]))
      (rps14Value d (.stem u) s) C (rps14BodyBudget d) := by
  have h1 : rps14CheckE .unary d.unary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  have hc : ∀ side, rps14Allowed .unary side=true →
      rps14Segment (comp (rps14Body 0 d))
        (.fork (fxCompile (rps14Prog d)) (encEnv [.fork (if side then u else u) s]))
        ((fun side z => if side then .leaf else rps14Value d u z) side s) C 0 := by
    intro side hs
    cases side with
    | false => exact hu
    | true => cases hs
  have he := rps14ExprFO_segment (P := rps14Prog d) (body := rps14Body 0 d) rfl h1
    (n := .stem u) (s := s) (l := u) (r := u)
    (R := fun side z => if side then .leaf else rps14Value d u z) hc
    (env := [u,s,.stem u,.fork (.stem u) s]) (ni := 2) (si := 1) (li := 0) (ri := 0) (K := 2)
    rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
  have hi := rps14Segment_caseStem
    (e0 := rps14ExprFO 0 1 0 1 1 d.zero) (e2 := rps14ExprFO 0 3 2 1 0 d.binary)
    (rps14Segment_var (rps14Prog d) (env := [s,.stem u,.fork (.stem u) s]) (i := 1) (t := .stem u) rfl C) he
  have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var (rps14Prog d) (env := [.fork (.stem u) s]) (i := 0) (t := .fork (.stem u) s) rfl C) hi
  exact rps14Segment_mono (by simp only [rps14BodyBudget]; omega) ho

/-- Binary activations cover both independent children, including repeated slots. -/
theorem rps14Body_fork_segment (d : rps14Def) (hd : rps14Check d=true) (u v s : Tree)
    {C : List (Tree × Tree)}
    (hu : rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork u s])) (rps14Value d u s) C 0)
    (hv : rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork v s])) (rps14Value d v s) C 0) :
    rps14Segment (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork (.fork u v) s]))
      (rps14Value d (.fork u v) s) C (rps14BodyBudget d) := by
  have h2 : rps14CheckE .binary d.binary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  have hc : ∀ side, rps14Allowed .binary side=true →
      rps14Segment (comp (rps14Body 0 d))
        (.fork (fxCompile (rps14Prog d)) (encEnv [.fork (if side then v else u) s]))
        ((fun side z => if side then rps14Value d v z else rps14Value d u z) side s) C 0 := by
    intro side hs
    cases side with
    | false => exact hu
    | true => exact hv
  have he := rps14ExprFO_segment (P := rps14Prog d) (body := rps14Body 0 d) rfl h2
    (n := .fork u v) (s := s) (l := u) (r := v)
    (R := fun side z => if side then rps14Value d v z else rps14Value d u z) hc
    (env := [v,u,s,.fork u v,.fork (.fork u v) s]) (ni := 3) (si := 2) (li := 1) (ri := 0) (K := 3)
    rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
  have hi := rps14Segment_caseFork
    (e0 := rps14ExprFO 0 1 0 1 1 d.zero) (e1 := rps14ExprFO 0 2 1 0 0 d.unary)
    (rps14Segment_var (rps14Prog d) (env := [s,.fork u v,.fork (.fork u v) s]) (i := 1) (t := .fork u v) rfl C) he
  have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var (rps14Prog d) (env := [.fork (.fork u v) s]) (i := 0) (t := .fork (.fork u v) s) rfl C) hi
  exact rps14Segment_mono (by simp only [rps14BodyBudget]; omega) ho

/-- **Complete compiled keys have a program-derived normal-only bound.**
The finite family includes all compiler applications and full safe environments. -/
theorem rps14Keys_bounded (d : rps14Def) (hd : rps14Check d=true) (n s : Tree) :
    ∃ (L C : List (Tree × Tree)), rps14Trace (comp (rps14Body 0 d))
      (.fork (fxCompile (rps14Prog d)) (encEnv [.fork n s])) (rps14Value d n s) L ∧
      (∀ q ∈ L, q ∈ C) ∧ C.length ≤ rps14BodyBudget d*n.size := by
  induction n with
  | leaf =>
    obtain ⟨L,R,ht,hc,hw⟩ := rps14Body_zero_segment d hd s []
    exact ⟨L,R,ht,by simpa only [List.nil_append] using hc,by simpa only [Tree.size,Nat.mul_one] using hw⟩
  | stem u ih =>
    obtain ⟨L,C,ht,hc,hw⟩ := ih
    obtain ⟨L',R,ht',hc',hw'⟩ := rps14Body_stem_segment d hd u s (rps14Segment_child ht)
    refine ⟨L',C++R,ht',?_,?_⟩
    · intro q hq
      rcases List.mem_append.1 (hc' q hq) with hq | hq
      · exact List.mem_append_left _ (hc q hq)
      · exact List.mem_append_right _ hq
    · simp only [List.length_append,Tree.size,Nat.mul_add,Nat.mul_one]
      omega
  | fork u v ihu ihv =>
    obtain ⟨Lu,Cu,htu,hcu,hwu⟩ := ihu
    obtain ⟨Lv,Cv,htv,hcv,hwv⟩ := ihv
    have hu := rps14Segment_cover (rps14Segment_child htu) (D := Lu++Lv)
      (fun q hq => List.mem_append_left _ hq)
    have hv := rps14Segment_cover (rps14Segment_child htv) (D := Lu++Lv)
      (fun q hq => List.mem_append_right _ hq)
    obtain ⟨L,R,ht,hc,hw⟩ := rps14Body_fork_segment d hd u v s hu hv
    refine ⟨L,Cu++Cv++R,ht,?_,?_⟩
    · intro q hq
      rcases List.mem_append.1 (hc q hq) with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ (hcu q hq))
        · exact List.mem_append_left _ (List.mem_append_right _ (hcv q hq))
      · exact List.mem_append_right _ hq
    · simp only [List.length_append,Tree.size,Nat.mul_add,Nat.mul_one]
      omega

/-- **Every checked two-tier fold has an actual memo-polynomial execution.**
The coefficient is extracted from syntax and the degree is one in expanded
normal-input size. Arbitrary correct cache entries only improve this bound. -/
theorem rps14Memo_poly (d : rps14Def) (hd : rps14Check d=true) (n s : Tree)
    {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14Compile d) (.fork n s) (rps14Value d n s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14Compile d) (.fork n s) r k M' →
      r=rps14Value d n s ∧ k ≤ (rps14BodyBudget d+18)*(n.size+1)^1 := by
  obtain ⟨L,C,ht,hc,hw⟩ := rps14Keys_bounded d hd n s
  obtain ⟨E,R,he,hec,her⟩ := rps14Segment_entry (rps14Segment_child ht)
  have hcov : ∀ q ∈ E, q ∈ C++R := by
    intro q hq
    rcases List.mem_append.1 (hec q hq) with hq | hq
    · exact List.mem_append_left _ (hc q hq)
    · exact List.mem_append_right _ hq
  have hm := rps14Memo_cover he hcov hM
  refine ⟨hm.1,?_⟩
  intro r k M' hr
  obtain ⟨er,hk⟩ := hm.2 r k M' hr
  refine ⟨er,Nat.le_trans hk ?_⟩
  simp only [List.length_append,Nat.pow_one,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end Tree
end TreeCalculus
