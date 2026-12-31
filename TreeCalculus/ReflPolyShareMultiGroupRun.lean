/-
# Exact Run realization for the combined checked compiler

**`rps14MultiGroupProgram_wfp`** proves bound environment variables and all
component/prior calls in range. **`rps14MultiTier_run`** recovers an actual
first-order Run witness for the independent simultaneous and tier equations,
using the exact fxEntry compiler theorem and the derived strict execution.

Not proved here. Well-scopedness and Run do not price efficient lookup,
allocation or serialization. All complexity claims retain the separate
application-count semantics and expanded normal coordinate-size measure.
-/
import TreeCalculus.ReflPolyShareMultiTierExecution

namespace TreeCalculus
namespace Tree

theorem rps14MultiGroupProject_wfe {F k ti : Nat} (ht : ti<k) (π : List Nat) :
    WFE F (rps14MultiGroupProjectFO ti π) k := by
  induction π with
  | nil => trivial
  | cons i π ih => exact ⟨rps14MultiNth_wfe i (.var ti) ht,ih⟩

theorem rps14MultiGroupExpr_wfe {a m base F : Nat} {arity : Nat → Nat} {e : rps14MultiGroupExpr}
    (he : rps14MultiGroupCheckE a m base arity e=true) (hF : base+m ≤ F)
    {k ti si : Nat} (ht : ti<k) (hs : si<k) : WFE F (rps14MultiGroupExprFO base ti si e) k := by
  cases e with
  | normal i => exact rps14MultiNth_wfe i (.var ti) ht
  | safe => exact hs
  | leaf => trivial
  | stem e => exact rps14MultiGroupExpr_wfe (e := e) he hF ht hs
  | fork e f =>
    have hh : rps14MultiGroupCheckE a m base arity e=true ∧ rps14MultiGroupCheckE a m base arity f=true := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true] using he
    exact ⟨rps14MultiGroupExpr_wfe hh.1 hF ht hs,rps14MultiGroupExpr_wfe hh.2 hF ht hs⟩
  | coordinate i j arg =>
    have hh : i<a ∧ j<m ∧ arg=rps14MultiGroupExpr.safe := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using he
    obtain ⟨hi,hj,ha⟩ := hh
    subst arg
    exact ⟨rps14MultiNth_wfe i (.var ti) ht,hs,
      ⟨by omega,rps14MultiUpdate_wfe i (ti+1) 0 (by omega) (by omega),by change si+1<k+1; omega⟩,
      ⟨by omega,rps14MultiUpdate_wfe i (ti+2) 1 (by omega) (by omega),by change si+2<k+2; omega⟩,
      ⟨by omega,rps14MultiUpdate_wfe i (ti+2) 0 (by omega) (by omega),by change si+2<k+2; omega⟩⟩
  | lower f π arg =>
    have hh : f<base ∧ π.length=arity f ∧ π.all (fun i => decide (i<a))=true ∧
        rps14MultiGroupCheckE a m base arity arg=true := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using he
    exact ⟨by omega,rps14MultiGroupProject_wfe ht π,rps14MultiGroupExpr_wfe hh.2.2.2 hF ht hs⟩
  | peek e f g h =>
    have hE : rps14MultiGroupCheckE a m base arity e=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hF' : rps14MultiGroupCheckE a m base arity f=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hG : rps14MultiGroupCheckE a m base arity g=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hH : rps14MultiGroupCheckE a m base arity h=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    exact ⟨rps14MultiGroupExpr_wfe hE hF ht hs,rps14MultiGroupExpr_wfe hF' hF ht hs,
      rps14MultiGroupExpr_wfe hG hF (by omega) (by omega),rps14MultiGroupExpr_wfe hH hF (by omega) (by omega)⟩
termination_by e

theorem rps14MultiGroupBody_wfe {a m base F : Nat} {arity : Nat → Nat} {e : rps14MultiGroupExpr}
    (he : rps14MultiGroupCheckE a m base arity e=true) (hF : base+m ≤ F) :
    WFE F (rps14MultiGroupBody base e) 1 := by
  exact ⟨by change (0:Nat)<1; omega,trivial,trivial,
    rps14MultiGroupExpr_wfe he hF (by omega) (by omega)⟩

theorem rps14MultiGroupProgram_wfp (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true) :
    WFP (rps14MultiGroupProgram A) := by
  induction A with
  | empty => intro f body h; cases h
  | group prior a es ih =>
    have hh : rps14MultiGroupCheck prior=true ∧
        es.all (rps14MultiGroupCheckE a es.length (rps14MultiGroupCount prior) (rps14MultiGroupArity prior))=true := by
      simpa only [rps14MultiGroupCheck,Bool.and_eq_true] using hA
    intro f body hb
    by_cases hf : f<rps14MultiGroupCount prior
    · have hp : (rps14MultiGroupProgram prior)[f]?=some body := by
        simpa only [rps14MultiGroupProgram,List.getElem?_append_left (by rw [rps14MultiGroupProgram_length]; exact hf)] using hb
      exact rps14WFE_mono (by simp only [rps14MultiGroupProgram,List.length_append]; omega) body 1 (ih hh.1 f body hp)
    · have hbound : (rps14MultiGroupProgram prior).length ≤ f := by
        rw [rps14MultiGroupProgram_length]
        omega
      have ht := hb
      change (rps14MultiGroupProgram prior ++ es.map (rps14MultiGroupBody (rps14MultiGroupCount prior)))[f]?=some body at ht
      rw [List.getElem?_append_right hbound,List.getElem?_map] at ht
      obtain ⟨e,he,hbody⟩ := Option.map_eq_some_iff.1 ht
      subst body
      apply rps14MultiGroupBody_wfe (List.all_eq_true.1 hh.2 e (List.mem_of_getElem? he))
      simp only [rps14MultiGroupProgram_length,rps14MultiGroupCount]
      exact Nat.le_refl _

theorem rps14MultiTier_run (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (f : Nat) (hf : f<rps14MultiGroupCount A) (ns : List Tree)
    (hlen : ns.length=rps14MultiGroupArity A f) (s : Tree) :
    ∃ body, (rps14MultiGroupProgram A)[f]?=some body ∧ Run (rps14MultiGroupProgram A)
      [.fork (encEnv ns) s] body (rps14MultiGroupValue A f ns s) := by
  have hfl : f<(rps14MultiGroupProgram A).length := by rw [rps14MultiGroupProgram_length]; exact hf
  obtain ⟨body,hbody⟩ : ∃ body, (rps14MultiGroupProgram A)[f]?=some body :=
    ⟨(rps14MultiGroupProgram A)[f],List.getElem?_eq_getElem hfl⟩
  obtain ⟨⟨k,hk⟩,_⟩ := rps14MultiTier_compile_correct A hA f hf ns hlen s
  exact ⟨body,hbody,((fxCompile_exact _ (rps14MultiGroupProgram_wfp A hA) hbody).2 _ _).2 hk.eval⟩

end Tree
end TreeCalculus
