/-
# Checked multi-coordinate groups: rank-discharge and actual memo polynomial

**`rps14MultiTier_segment`** discharges earlier-group bounds by module rank
induction inside one fixed enclosing table. **`rps14MultiTier_memo_poly`** gives
an actual memo execution from every correct initial table, the independent
result for every such run, and a polynomial extracted solely from program
syntax. Group degree contributions are their fixed normal arities.

Not proved here. This dispatch/application bound does not implement efficient
root identities, hashing, equality, allocation or output serialization. The
separate graph and ordinary-separation modules supply representation and
ordinary-runtime contracts rather than inferring them from memo runtime.
-/
import TreeCalculus.ReflPolyShareMultiGroupCover

namespace TreeCalculus
namespace Tree

def rps14MultiTierBudget : rps14MultiGroupModule → Nat → Nat
  | .empty,_ => 0
  | .group prior a es,N => rps14MultiTierBudget prior N+
      rps14MultiGroupBudget (rps14MultiGroupCount prior) (rps14MultiTierBudget prior N) es*(N+1)^a

def rps14MultiTierExprPoly (F : Nat) (B : RptPoly) : rps14MultiGroupExpr → Nat → Nat → RptPoly
  | .normal i,ti,si => .c (rps14MultiGroupExprBudget F 0 (.normal i) ti si)
  | .safe,ti,si => .c (rps14MultiGroupExprBudget F 0 .safe ti si)
  | .leaf,ti,si => .c (rps14MultiGroupExprBudget F 0 .leaf ti si)
  | .coordinate i j arg,ti,si => .c (rps14MultiGroupExprBudget F 0 (.coordinate i j arg) ti si)
  | .stem e,ti,si => .add (rps14MultiTierExprPoly F B e ti si) (.c 9)
  | .fork e f,ti,si => .add (.add (rps14MultiTierExprPoly F B e ti si) (rps14MultiTierExprPoly F B f ti si)) (.c 17)
  | .peek e f g h,ti,si => .add (.add (.add (.add (rps14MultiTierExprPoly F B e ti si)
      (rps14MultiTierExprPoly F B f ti si)) (rps14MultiTierExprPoly F B g (ti+1) (si+1)))
      (rps14MultiTierExprPoly F B h (ti+2) (si+2))) (.c 425)
  | .lower f π arg,ti,si => .add (.add (.add (.add (rps14MultiTierExprPoly F B arg ti si)
      (.c (rps14MultiGroupProjectBudget ti π))) B) (.c F)) (.c 180)

def rps14MultiTierBodyPoly (F : Nat) (B : RptPoly) (e : rps14MultiGroupExpr) : RptPoly :=
  .add (rps14MultiTierExprPoly F B e 1 0) (.c 442)

def rps14MultiTierPow (p : RptPoly) : Nat → RptPoly
  | 0 => .c 1
  | a+1 => .mul (rps14MultiTierPow p a) p

def rps14MultiTierPoly : rps14MultiGroupModule → RptPoly
  | .empty => .c 0
  | .group prior a es => .add (rps14MultiTierPoly prior)
      (.mul (rps14SumPoly (es.map (rps14MultiTierBodyPoly
        (rps14MultiGroupCount prior+es.length) (rps14MultiTierPoly prior))))
        (rps14MultiTierPow (.add .x (.c 1)) a))

theorem rps14MultiTierExprPoly_ev (F : Nat) (B : RptPoly) (e : rps14MultiGroupExpr) (ti si N : Nat) :
    (rps14MultiTierExprPoly F B e ti si).ev N=rps14MultiGroupExprBudget F (B.ev N) e ti si := by
  induction e generalizing ti si <;> simp_all [rps14MultiTierExprPoly,rps14MultiGroupExprBudget,RptPoly.ev]

theorem rps14MultiTierBodyPoly_ev (F : Nat) (B : RptPoly) (e : rps14MultiGroupExpr) (N : Nat) :
    (rps14MultiTierBodyPoly F B e).ev N=rps14MultiGroupBodyBudget F (B.ev N) e := by
  simp only [rps14MultiTierBodyPoly,rps14MultiGroupBodyBudget,RptPoly.ev,rps14MultiTierExprPoly_ev]

theorem rps14MultiTierPow_ev (p : RptPoly) (a N : Nat) : (rps14MultiTierPow p a).ev N=(p.ev N)^a := by
  induction a <;> simp_all [rps14MultiTierPow,RptPoly.ev,Nat.pow_succ]

theorem rps14MultiTierPoly_ev (A : rps14MultiGroupModule) (N : Nat) :
    (rps14MultiTierPoly A).ev N=rps14MultiTierBudget A N := by
  induction A with
  | empty => rfl
  | group prior a es ih =>
    have hp : ((fun p : RptPoly => p.ev N) ∘ rps14MultiTierBodyPoly
        (rps14MultiGroupCount prior+es.length) (rps14MultiTierPoly prior))=
        rps14MultiGroupBodyBudget (rps14MultiGroupCount prior+es.length) (rps14MultiTierBudget prior N) := by
      funext e
      simp only [Function.comp_apply,rps14MultiTierBodyPoly_ev,ih]
    simp only [rps14MultiTierPoly,rps14MultiTierBudget,RptPoly.ev,rps14SumPoly_ev,List.map_map,
      hp,ih,rps14MultiGroupBudget,rps14MultiTierPow_ev]

def rps14MultiTierIn (A : rps14MultiGroupModule) (P : List FO) : Prop :=
  ∀ f, f<rps14MultiGroupCount A → P[f]?=(rps14MultiGroupProgram A)[f]?

/-- **Rank induction derives all earlier-tier costs in the same full P.**
No cost, cover, or correctness hypothesis is accepted from the checked program. -/
theorem rps14MultiTier_segment (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (P : List FO) (hP : rps14MultiTierIn A P) (N f : Nat) (hf : f<rps14MultiGroupCount A)
    (ns : List Tree) (hlen : ns.length=rps14MultiGroupArity A f)
    (hN : rps14MultiGroupNormalBound ns N) (s : Tree) :
    ∃ body, P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
      (encEnv [.fork (encEnv ns) s])) (rps14MultiGroupValue A f ns s) [] (rps14MultiTierBudget A N) := by
  induction A generalizing P N f ns s with
  | empty => simp only [rps14MultiGroupCount] at hf; omega
  | group prior a es ih =>
    have hh : rps14MultiGroupCheck prior=true ∧
        es.all (rps14MultiGroupCheckE a es.length (rps14MultiGroupCount prior) (rps14MultiGroupArity prior))=true := by
      simpa only [rps14MultiGroupCheck,Bool.and_eq_true] using hA
    obtain ⟨hprior,hes⟩ := hh
    let base := rps14MultiGroupCount prior
    have hPriorP : rps14MultiTierIn prior P := by
      intro i hi
      have h := hP i (by simp only [rps14MultiGroupCount]; omega)
      simpa only [rps14MultiGroupProgram,List.getElem?_append_left (by rw [rps14MultiGroupProgram_length]; exact hi)] using h
    by_cases hold : f<rps14MultiGroupCount prior
    · have hlen' : ns.length=rps14MultiGroupArity prior f := by
        simpa only [rps14MultiGroupArity,ite_eq_left hold] using hlen
      obtain ⟨body,hbody,hseg⟩ := ih hprior P hPriorP N f hold ns hlen' hN s
      refine ⟨body,hbody,?_⟩
      simp only [rps14MultiGroupValue,ite_eq_left hold]
      exact rps14Segment_mono
        (show rps14MultiTierBudget prior N ≤ rps14MultiTierBudget (.group prior a es) N from
          Nat.le_add_right _ _) hseg
    · have hlen' : ns.length=a := by simpa only [rps14MultiGroupArity,ite_eq_right hold] using hlen
      let L := rps14MultiGroupValue prior
      have hLower : rps14MultiGroupLowerBound P base (rps14MultiGroupArity prior) L N (rps14MultiTierBudget prior N) := by
        intro i hi rs hrs hrN z
        exact ih hprior P hPriorP N i hi rs hrs hrN z
      have hCurrentP : ∀ j e, es[j]?=some e → P[base+j]?=some (rps14MultiGroupBody base e) := by
        intro j e hje
        have hj : j<es.length := (List.getElem?_eq_some_iff.1 hje).1
        have h := hP (base+j) (by simp only [rps14MultiGroupCount]; omega)
        have hright : (rps14MultiGroupProgram prior).length ≤ base+j := by
          rw [rps14MultiGroupProgram_length]
          change base ≤ base+j
          omega
        have hsub : base+j-(rps14MultiGroupProgram prior).length=j := by
          rw [rps14MultiGroupProgram_length]
          change base+j-base=j
          omega
        simpa only [rps14MultiGroupProgram,List.getElem?_append_right hright,
          hsub,List.getElem?_map,hje,Option.map_some] using h
      obtain ⟨C,hC,hCs⟩ := rps14MultiGroup_cover es a base N (rps14MultiTierBudget prior N)
        (rps14MultiGroupArity prior) L (List.all_eq_true.1 hes) hCurrentP hLower ns hlen' hN s
      let j := f-base
      have hj : j<es.length := by simp only [rps14MultiGroupCount] at hf; dsimp [j,base]; omega
      obtain ⟨e,hje⟩ : ∃ e, es[j]?=some e := ⟨es[j],List.getElem?_eq_getElem hj⟩
      obtain ⟨T,hT,hcov⟩ := hCs e (List.mem_of_getElem? hje)
      have hfj : base+j=f := by dsimp [j]; omega
      refine ⟨rps14MultiGroupBody base e,by simpa only [hfj] using hCurrentP j e hje,?_⟩
      have hval : rps14MultiGroupValue (.group prior a es) f ns s=rps14MultiGroupResult es L ns s e := by
        simp only [rps14MultiGroupValue,ite_eq_right hold]
        change (rps14MultiGroupValues es L ns s)[j]?.getD .leaf=rps14MultiGroupResult es L ns s e
        exact rps14MultiGroupValue_get hje
      rw [hval]
      exact ⟨T,C,hT,by simpa only [List.nil_append] using hcov,
        Nat.le_trans hC (Nat.le_add_left _ _)⟩

def rps14MultiTierRuntimePoly (A : rps14MultiGroupModule) : RptPoly := .add (rps14MultiTierPoly A) (.c 18)

/-- **Actual memo polynomial for the combined checked language.** The normal
measure is the sum of expanded coordinate sizes. The full safe tuple remains
in every key; the extracted coefficient and degree depend only on the program. -/
theorem rps14MultiTier_memo_poly (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (f : Nat) (hf : f<rps14MultiGroupCount A) (ns : List Tree)
    (hlen : ns.length=rps14MultiGroupArity A f) (s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiGroupCompile A f) (.fork (encEnv ns) s)
      (rps14MultiGroupValue A f ns s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiGroupCompile A f) (.fork (encEnv ns) s) r k M' →
      r=rps14MultiGroupValue A f ns s ∧
      k ≤ (rps14MultiTierRuntimePoly A).coef*(rps14MultiMeasure ns+1)^(rps14MultiTierRuntimePoly A).deg := by
  obtain ⟨body,hbody,hseg⟩ := rps14MultiTier_segment A hA (rps14MultiGroupProgram A) (fun _ _ => rfl)
    (rps14MultiMeasure ns) f hf ns hlen (fun t ht => rps14MultiMember_size ht) s
  obtain ⟨T,C,hT,hcov,hw⟩ := rps14Segment_entry hseg
  have hT' : rps14Trace (rps14MultiGroupCompile A f) (.fork (encEnv ns) s)
      (rps14MultiGroupValue A f ns s) T := by
    simpa only [rps14MultiGroupCompile,fxEntry_eq hbody] using hT
  have hb : C.length ≤ (rps14MultiTierRuntimePoly A).coef*(rps14MultiMeasure ns+1)^(rps14MultiTierRuntimePoly A).deg := by
    have he := RptPoly.ev_le (rps14MultiTierRuntimePoly A) (rps14MultiMeasure ns)
    have hev : (rps14MultiTierRuntimePoly A).ev (rps14MultiMeasure ns)=rps14MultiTierBudget A (rps14MultiMeasure ns)+18 := by
      simp only [rps14MultiTierRuntimePoly,RptPoly.ev,rps14MultiTierPoly_ev]
    rw [hev] at he
    exact Nat.le_trans hw he
  have hc : ∀ q ∈ T, q ∈ C := by simpa only [List.nil_append] using hcov
  obtain ⟨hex,hall⟩ := rps14Memo_cover hT' hc hM
  exact ⟨hex,fun r k M' hk => ⟨(hall _ _ _ hk).1,Nat.le_trans (hall _ _ _ hk).2 hb⟩⟩

theorem rps14MultiTier_compile_correct (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (f : Nat) (hf : f<rps14MultiGroupCount A) (ns : List Tree)
    (hlen : ns.length=rps14MultiGroupArity A f) (s : Tree) :
    (∃ k, EvalC (rps14MultiGroupCompile A f) (.fork (encEnv ns) s) (rps14MultiGroupValue A f ns s) k) ∧
    EvalD (rps14MultiGroupCompile A f) (.fork (encEnv ns) s) (rps14MultiGroupValue A f ns s) := by
  obtain ⟨body,hbody,hseg⟩ := rps14MultiTier_segment A hA (rps14MultiGroupProgram A) (fun _ _ => rfl)
    (rps14MultiMeasure ns) f hf ns hlen (fun t ht => rps14MultiMember_size ht) s
  obtain ⟨k,hk⟩ := rps14Segment_eval (rps14Segment_entry hseg)
  have h : EvalC (rps14MultiGroupCompile A f) (.fork (encEnv ns) s) (rps14MultiGroupValue A f ns s) k := by
    simpa only [rps14MultiGroupCompile,fxEntry_eq hbody] using hk
  exact ⟨⟨k,h⟩,h.eval.evalD⟩

end Tree
end TreeCalculus
