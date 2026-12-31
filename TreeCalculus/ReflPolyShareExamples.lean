/-
# A fixed doubled-demand program and its actual compiled memo execution

The program `rps14Double` is fixed and checked. Its unary clause emits the
same complete recursive call twice, with the immutable safe root retained
in the argument. **`rps14Double_cover`** constructs a complete finite family
for every application of the literal compiled body, including all compiler
wrappers. **`rps14Double_memo`** derives an actual memo run from any correct
initial table and bounds every such run by `534 + 1076*j`, independently
of the size of the opaque safe input. The independent expanded output size
is exponential; free dispatch-count memoization does not serialize it.

Not proved here. Ordinary compiled dispatch exponential lower bounds and
the generic checked-language theorem are separate obligations. This file's
finite cover is derived from actual local compiler traces, rather than
supplied as a program annotation or assumed key-family bound.
-/
import TreeCalculus.ReflPolyShareRamified
import TreeCalculus.ReflPolyShareTraceCompiler

namespace TreeCalculus
namespace Tree

/-- The base activation accounts for every compiled wrapper application. -/
theorem rps14Double_base_segment (s : Tree) (C : List (Tree × Tree)) :
    rps14Segment (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork .leaf s])) s C 516 := by
  let P := rps14Prog rps14Double
  have harg := rps14Segment_var P (env := [.fork .leaf s]) (i := 0) (t := .fork .leaf s) rfl C
  have hn := rps14Segment_var P (env := [s,.leaf,.fork .leaf s]) (i := 1) (t := .leaf) rfl C
  have hs := rps14Segment_var P (env := [s,.leaf,.fork .leaf s]) (i := 0) (t := s) rfl C
  have hi := rps14Segment_caseLeaf
    (e1 := rps14ExprFO 0 2 1 0 0 rps14Double.unary)
    (e2 := rps14ExprFO 0 3 2 1 0 rps14Double.binary) hn hs
  exact rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) harg hi

/-- Both recursive demands use the identical function tree, normal child and
complete safe tuple. Only a fixed local residual is added around that child. -/
theorem rps14Double_step_segment (j : Nat) (s : Tree) {L : List (Tree × Tree)}
    (h : rps14Trace (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num j) s]))
      (rps14Doubled s j) L) :
    rps14Segment (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num (j+1)) s]))
      (rps14Doubled s (j+1)) L 1076 := by
  let env := [num j,s,num (j+1),.fork (num (j+1)) s]
  have ha : rps14Segment (comp (.fork (.var 0) (.var 1)))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv env)) (.fork (num j) s) L 65 :=
    rps14Segment_fork (rps14Segment_var _ (i := 0) rfl L)
      (rps14Segment_var _ (i := 1) rfl L)
  have hc : rps14Segment (comp (.call 0 (.fork (.var 0) (.var 1))))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv env))
      (rps14Doubled s j) L 228 :=
    rps14Segment_call rfl ha (rps14Segment_child h)
  have hf := rps14Segment_fork hc hc
  have hn := rps14Segment_var (rps14Prog rps14Double)
    (env := [s,num (j+1),.fork (num (j+1)) s]) (i := 1) (t := num (j+1)) rfl L
  have hi := rps14Segment_caseStem
    (e0 := rps14ExprFO 0 1 0 1 1 rps14Double.zero)
    (e2 := rps14ExprFO 0 3 2 1 0 rps14Double.binary) hn hf
  have harg := rps14Segment_var (rps14Prog rps14Double)
    (env := [.fork (num (j+1)) s]) (i := 0) (t := .fork (num (j+1)) s) rfl L
  exact rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) harg hi

/-- A complete family of actual compiled application keys, derived by induction
on the input. Safe data remains part of every key; it is never erased. -/
theorem rps14Double_cover (j : Nat) (s : Tree) :
    ∃ (L C : List (Tree × Tree)), rps14Trace (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num j) s]))
      (rps14Doubled s j) L ∧ (∀ q ∈ L, q ∈ C) ∧ C.length ≤ 516+1076*j := by
  induction j with
  | zero =>
    obtain ⟨L,R,ht,hc,hw⟩ := rps14Double_base_segment s []
    exact ⟨L,R,ht,by simpa only [List.nil_append] using hc,by simpa using hw⟩
  | succ j ih =>
    obtain ⟨L,C,ht,hc,hw⟩ := ih
    obtain ⟨L',R,ht',hc',hw'⟩ := rps14Double_step_segment j s ht
    refine ⟨L',C++R,ht',?_,?_⟩
    · intro q hq
      rcases List.mem_append.1 (hc' q hq) with hq | hq
      · exact List.mem_append_left _ (hc q hq)
      · exact List.mem_append_right _ hq
    · simp only [List.length_append]
      omega

/-- **An actual fixed compiled program has a normal-only memo bound.** This
holds for arbitrary safe trees and arbitrary correct initial tables, without
assuming a source complexity annotation, cache closedness or a key bound. -/
theorem rps14Double_memo (j : Nat) (s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ n M', EvalMS .app M (rps14Compile rps14Double) (.fork (num j) s)
      (rps14Doubled s j) n M') ∧
    ∀ r n M', EvalMS .app M (rps14Compile rps14Double) (.fork (num j) s) r n M' →
      r=rps14Doubled s j ∧ n ≤ 534+1076*j := by
  obtain ⟨L,C,ht,hc,hw⟩ := rps14Double_cover j s
  obtain ⟨E,R,he,hec,her⟩ := rps14Segment_entry (rps14Segment_child ht)
  have hcov : ∀ q ∈ E, q ∈ C++R := by
    intro q hq
    rcases List.mem_append.1 (hec q hq) with hq | hq
    · exact List.mem_append_left _ (hc q hq)
    · exact List.mem_append_right _ hq
  have hm := rps14Memo_cover he hcov hM
  refine ⟨hm.1,?_⟩
  intro r n M' hr
  obtain ⟨er,hn⟩ := hm.2 r n M' hr
  refine ⟨er,Nat.le_trans hn ?_⟩
  simp only [List.length_append]
  omega

end Tree
end TreeCalculus
