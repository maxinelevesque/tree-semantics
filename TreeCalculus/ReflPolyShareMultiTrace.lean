/-
# Actual local compiler traces for checked coordinate expressions

**`rps14MultiExpr_segment`** bounds every actual compiled local application
by a syntax-derived residual outside common child traces. A recursive call
updates one certified coordinate, retains all other coordinates, and carries
the literal complete safe tuple. **`rps14MultiBody_segment`** includes the
actual argument-case wrapper and realizes the independent equations.

Not proved here. Shared child covers are intermediate premises here. The
whole-program well-founded totality and H^a finite-family argument must
discharge them; these local lemmas alone are not a memo runtime theorem.
-/
import TreeCalculus.ReflPolyShareMultiSyntax

namespace TreeCalculus
namespace Tree

theorem rps14MultiCall_segment {P : List FO} {body : FO} (hf : P[0]?=some body)
    {env ns : List Tree} {i ti si ui : Nat} {u t s r : Tree} {C : List (Tree × Tree)}
    (ht : env[ti]?=some (encEnv ns)) (hs : env[si]?=some s) (hu : env[ui]?=some u) (hi : ns[i]?=some t)
    (hc : rps14Segment (comp body) (.fork (fxCompile P)
      (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s])) r C 0) :
    rps14Segment (comp (rps14MultiCallFO i ti si ui)) (.fork (fxCompile P) (encEnv env)) r C
      (rps14MultiCallBudget i ti si ui) := by
  have hp := rps14Segment_fork (rps14MultiUpdate_segment (P := P) (C := C) ht hu hi) (rps14Segment_var P hs C)
  exact rps14Segment_mono (by simp only [rps14MultiCallBudget]; omega) (rps14Segment_call hf hp hc)

theorem rps14MultiExpr_segment {P : List FO} {body : FO} (hf : P[0]?=some body)
    {a : Nat} {e : rps14MultiExpr} (he : rps14MultiCheckE a e=true)
    {ns env : List Tree} (hlen : ns.length=a) {s : Tree} {R : rps14MultiRec ns}
    {C : List (Tree × Tree)}
    (hR : ∀ i t (hi : ns[i]?=some t) u (hu : u ∈ rps14MultiChildren t),
      rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s])) (R i u ⟨t,hi,hu⟩ s) C 0)
    {ti si : Nat} (ht : env[ti]?=some (encEnv ns)) (hs : env[si]?=some s) :
    rps14Segment (comp (rps14MultiExprFO ti si e)) (.fork (fxCompile P) (encEnv env))
      (rps14MultiExprValue ns s R e) C (rps14MultiExprBudget e ti si) := by
  cases e with
  | normal i =>
    have hi : i<ns.length := by have hh : i<a := of_decide_eq_true he; omega
    have hget := List.getElem?_eq_getElem hi
    simpa only [rps14MultiExprValue,rps14MultiExprFO,rps14MultiExprBudget,hget,Option.getD_some] using
      rps14MultiNth_segment (rps14Segment_var P ht C) hget
  | safe => exact rps14Segment_var P hs C
  | leaf => exact rps14Segment_primitive (EvalC.k .leaf _) C
  | stem e => exact rps14Segment_stem (rps14MultiExpr_segment (e := e) hf he hlen hR ht hs)
  | fork e f =>
    have hh : rps14MultiCheckE a e=true ∧ rps14MultiCheckE a f=true := by
      simpa only [rps14MultiCheckE,Bool.and_eq_true] using he
    exact rps14Segment_fork (rps14MultiExpr_segment hf hh.1 hlen hR ht hs)
      (rps14MultiExpr_segment hf hh.2 hlen hR ht hs)
  | coordinate i arg =>
    have hh : i<a ∧ arg=rps14MultiExpr.safe := by
      simpa only [rps14MultiCheckE,Bool.and_eq_true,decide_eq_true_eq] using he
    obtain ⟨hi,ha⟩ := hh
    subst arg
    have hil : i<ns.length := by omega
    simp only [rps14MultiExprValue,rps14MultiExprFO,rps14MultiExprBudget]
    split
    next hnone =>
      have hsome := List.getElem?_eq_getElem hil
      rw [hnone] at hsome
      cases hsome
    next hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      have hc := rps14Segment_caseLeaf
        (e1 := rps14MultiCallFO i (ti+1) (si+1) 0)
        (e2 := .fork (rps14MultiCallFO i (ti+2) (si+2) 1) (rps14MultiCallFO i (ti+2) (si+2) 0))
        hn (rps14Segment_var P hs C)
      exact rps14Segment_mono (by omega) hc
    next u hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      have hchild := hR i (.stem u) hget u (by simp [rps14MultiChildren])
      have hc := rps14MultiCall_segment hf (env := u::env) (i := i) (ti := ti+1) (si := si+1) (ui := 0)
        (by simpa using ht) (by simpa using hs) rfl hget hchild
      have hcase := rps14Segment_caseStem (e0 := .var si)
        (e2 := .fork (rps14MultiCallFO i (ti+2) (si+2) 1) (rps14MultiCallFO i (ti+2) (si+2) 0)) hn hc
      exact rps14Segment_mono (by omega) hcase
    next u v hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      have hu := hR i (.fork u v) hget u (by simp [rps14MultiChildren])
      have hv := hR i (.fork u v) hget v (by simp [rps14MultiChildren])
      have hcu := rps14MultiCall_segment hf (env := v::u::env) (i := i) (ti := ti+2) (si := si+2) (ui := 1)
        (by simpa using ht) (by simpa using hs) rfl hget hu
      have hcv := rps14MultiCall_segment hf (env := v::u::env) (i := i) (ti := ti+2) (si := si+2) (ui := 0)
        (by simpa using ht) (by simpa using hs) rfl hget hv
      have hcase := rps14Segment_caseFork (e0 := .var si)
        (e1 := rps14MultiCallFO i (ti+1) (si+1) 0) hn (rps14Segment_fork hcu hcv)
      exact rps14Segment_mono (by omega) hcase
  | peek e f g h =>
    have hE : rps14MultiCheckE a e=true := by simp only [rps14MultiCheckE,Bool.and_eq_true] at he; simp_all
    have hF : rps14MultiCheckE a f=true := by simp only [rps14MultiCheckE,Bool.and_eq_true] at he; simp_all
    have hG : rps14MultiCheckE a g=true := by simp only [rps14MultiCheckE,Bool.and_eq_true] at he; simp_all
    have hH : rps14MultiCheckE a h=true := by simp only [rps14MultiCheckE,Bool.and_eq_true] at he; simp_all
    have hscr := rps14MultiExpr_segment hf hE hlen hR ht hs
    cases hv : rps14MultiExprValue ns s R e with
    | leaf =>
      simp only [rps14MultiExprValue,hv]
      have hb := rps14MultiExpr_segment hf hF hlen hR ht hs
      have hc := rps14Segment_caseLeaf
        (e1 := rps14MultiExprFO (ti+1) (si+1) g) (e2 := rps14MultiExprFO (ti+2) (si+2) h)
        (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiExprBudget]; omega) hc
    | stem u =>
      simp only [rps14MultiExprValue,hv]
      have hb := rps14MultiExpr_segment hf hG hlen hR (env := u::env) (ti := ti+1) (si := si+1)
        (by simpa using ht) (by simpa using hs)
      have hc := rps14Segment_caseStem (e0 := rps14MultiExprFO ti si f)
        (e2 := rps14MultiExprFO (ti+2) (si+2) h) (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiExprBudget]; omega) hc
    | fork u v =>
      simp only [rps14MultiExprValue,hv]
      have hb := rps14MultiExpr_segment hf hH hlen hR (env := v::u::env) (ti := ti+2) (si := si+2)
        (by simpa using ht) (by simpa using hs)
      have hc := rps14Segment_caseFork (e0 := rps14MultiExprFO ti si f)
        (e1 := rps14MultiExprFO (ti+1) (si+1) g) (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiExprBudget]; omega) hc
termination_by e

theorem rps14MultiBody_segment (d : rps14MultiDef) (hd : rps14MultiCheck d=true)
    (ns : List Tree) (hlen : ns.length=d.arity) (s : Tree) (C : List (Tree × Tree))
    (hR : ∀ i t (hi : ns[i]?=some t) u (hu : u ∈ rps14MultiChildren t),
      rps14Segment (comp (rps14MultiBody d)) (.fork (fxCompile (rps14MultiProgram d))
        (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s]))
        (rps14MultiValue d (rps14MultiReplace ns i u) s) C 0) :
    rps14Segment (comp (rps14MultiBody d)) (.fork (fxCompile (rps14MultiProgram d))
      (encEnv [.fork (encEnv ns) s])) (rps14MultiValue d ns s) C (rps14MultiBodyBudget d) := by
  rw [rps14MultiValue]
  have he := rps14MultiExpr_segment (P := rps14MultiProgram d) (body := rps14MultiBody d) rfl hd hlen
    (R := fun i u h z => rps14MultiValue d (rps14MultiReplace ns i u) z) hR
    (env := [s,encEnv ns,.fork (encEnv ns) s]) (ti := 1) (si := 0) rfl rfl
  have ht := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var (rps14MultiProgram d) (env := [.fork (encEnv ns) s]) (i := 0)
      (t := .fork (encEnv ns) s) rfl C) he
  exact rps14Segment_mono (by simp only [rps14MultiBodyBudget]; omega) ht

end Tree
end TreeCalculus
