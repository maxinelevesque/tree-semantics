/-
# Well-scopedness and the independent first-order Run witness

The checked compiler has bound variables and in-range calls. The exact
fxEntry compiler theorem then recovers Run for the independent simultaneous
and tier equations, in addition to the actual EvalC/EvalD and memo results.

**`rps14Module_wfp`** proves that an accepted module compiles to a well-scoped
first-order program. **`rps14Module_run`** gives an independent Run witness
with the module-equation result for every in-range component and input.

Not proved here. Recovering Run does not establish efficient memo lookup,
allocation or output serialization. This hierarchy still has one original
normal root per activation, with certified root/child normal projections;
arbitrary multiple-normal-coordinate descent is a separate extension.
-/
import TreeCalculus.ReflPolyShareRamifiedTiers

namespace TreeCalculus
namespace Tree

theorem rps14WFE_mono {F G : Nat} (h : F ≤ G) (e : FO) (k : Nat)
    (he : WFE F e k) : WFE G e k := by
  induction e generalizing k with
  | var i => exact he
  | leaf => trivial
  | stem e ih => exact ih k he
  | fork a b iha ihb => exact ⟨iha k he.1,ihb k he.2⟩
  | case e a b c ihe iha ihb ihc => exact ⟨ihe k he.1,iha k he.2.1,ihb (k+1) he.2.2.1,ihc (k+2) he.2.2.2⟩
  | call f e ih => exact ⟨Nat.lt_of_lt_of_le he.1 h,ih k he.2⟩

theorem rps14GroupExpr_wfe {m base F p e} (h : rps14GroupCheckE m base p e=true)
    (hF : base+m ≤ F) {ni si li ri k : Nat}
    (hn : ni<k) (hs : si<k) (hl : li<k) (hr : ri<k) :
    WFE F (rps14GroupExprFO base ni si li ri e) k := by
  cases e with
  | normal => exact hn
  | safe => exact hs
  | leaf => trivial
  | stem e => exact rps14GroupExpr_wfe (e := e) h hF hn hs hl hr
  | fork a b =>
    have hh : rps14GroupCheckE m base p a=true ∧ rps14GroupCheckE m base p b=true := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true] using h
    exact ⟨rps14GroupExpr_wfe hh.1 hF hn hs hl hr,rps14GroupExpr_wfe hh.2 hF hn hs hl hr⟩
  | recur side i arg =>
    have hh : rps14Allowed p side=true ∧ i<m ∧ arg=rps14GroupExpr.safe := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    obtain ⟨ha,hi,he⟩ := hh
    subst arg
    exact ⟨by omega,by cases side <;> exact ⟨by assumption,hs⟩⟩
  | lower f slot arg =>
    have hh : f<base ∧ rps14NormalAllowed p slot=true ∧ rps14GroupCheckE m base p arg=true := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    refine ⟨by omega,?_,rps14GroupExpr_wfe hh.2.2 hF hn hs hl hr⟩
    cases slot <;> assumption
  | peek e a b c =>
    have he : rps14GroupCheckE m base p e=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have ha : rps14GroupCheckE m base p a=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have hb : rps14GroupCheckE m base p b=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have hc : rps14GroupCheckE m base p c=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    exact ⟨rps14GroupExpr_wfe he hF hn hs hl hr,rps14GroupExpr_wfe ha hF hn hs hl hr,
      rps14GroupExpr_wfe hb hF (by omega) (by omega) (by omega) (by omega),
      rps14GroupExpr_wfe hc hF (by omega) (by omega) (by omega) (by omega)⟩
termination_by e

theorem rps14GroupBody_wfe {m base F : Nat} {d : rps14GroupDef}
    (h : rps14GroupCheckD m base d=true) (hF : base+m ≤ F) : WFE F (rps14GroupBody base d) 1 := by
  have h0 : rps14GroupCheckE m base .zero d.zero=true := by simp only [rps14GroupCheckD,Bool.and_eq_true] at h; simp_all
  have h1 : rps14GroupCheckE m base .unary d.unary=true := by simp only [rps14GroupCheckD,Bool.and_eq_true] at h; simp_all
  have h2 : rps14GroupCheckE m base .binary d.binary=true := by simp only [rps14GroupCheckD,Bool.and_eq_true] at h; simp_all
  exact ⟨by change (0:Nat)<1; omega,trivial,trivial,by change (1:Nat)<3; omega,
    rps14GroupExpr_wfe h0 hF (by omega) (by omega) (by omega) (by omega),
    rps14GroupExpr_wfe h1 hF (by omega) (by omega) (by omega) (by omega),
    rps14GroupExpr_wfe h2 hF (by omega) (by omega) (by omega) (by omega)⟩

theorem rps14Module_wfp (A : rps14Module) (hA : rps14ModuleCheck A=true) : WFP (rps14ModuleProgram A) := by
  induction A with
  | empty => intro f body h; cases h
  | group prior ds ih =>
    have hh : rps14ModuleCheck prior=true ∧
        ds.all (rps14GroupCheckD ds.length (rps14ModuleProgram prior).length)=true := by
      simpa only [rps14ModuleCheck,Bool.and_eq_true] using hA
    intro f body hb
    by_cases hf : f<(rps14ModuleProgram prior).length
    · have hp : (rps14ModuleProgram prior)[f]?=some body := by
        simpa only [rps14ModuleProgram,List.getElem?_append_left hf] using hb
      exact rps14WFE_mono (by simp only [rps14ModuleProgram,List.length_append]; omega) body 1 (ih hh.1 f body hp)
    · have ht := hb
      simp only [rps14ModuleProgram,List.getElem?_append_right (by omega : (rps14ModuleProgram prior).length ≤ f),
        List.getElem?_map] at ht
      obtain ⟨d,hd,he⟩ := Option.map_eq_some_iff.1 ht
      subst body
      apply rps14GroupBody_wfe (List.all_eq_true.1 hh.2 d (List.mem_of_getElem? hd))
      simp only [rps14ModuleProgram,List.length_append,List.length_map]
      omega

/-- A first-order Run witness for the independent tier/group equations. -/
theorem rps14Module_run (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (f : Nat) (hf : f<(rps14ModuleProgram A).length) (n s : Tree) :
    ∃ body, (rps14ModuleProgram A)[f]?=some body ∧ Run (rps14ModuleProgram A) [.fork n s]
      body ((rps14ModuleValues A n s)[f]?.getD .leaf) := by
  obtain ⟨body,hbody⟩ : ∃ body, (rps14ModuleProgram A)[f]?=some body :=
    ⟨(rps14ModuleProgram A)[f],List.getElem?_eq_getElem hf⟩
  obtain ⟨⟨k,hk⟩,_⟩ := rps14Module_compile_correct A hA f hf n s
  exact ⟨body,hbody,((fxCompile_exact _ (rps14Module_wfp A hA) hbody).2 _ _).2 hk.eval⟩

end Tree
end TreeCalculus
