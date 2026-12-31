/-
# Tier-indexed complete covers and actual memo-polynomial execution

An earlier-tier call may receive a newly computed safe value. Its complete
safe environment stays in its key, and its uniform bound is derived at the
earlier tier. A simultaneous group multiplies its local activation bound
by expanded normal-tree size. This produces a polynomial from syntax, with
no user-supplied cost or key-family bound. The enclosing table is a parameter:
prior-tier bodies execute against the same complete compiled function tree.

**`rps14Module_memo_poly`** supplies existence and bounds every actual EvalMS
run from any MemoOK table by RuntimePoly.coef*(normal.size+1)^RuntimePoly.deg,
with the independent module-equation result. **`rps14Module_compile_correct`**
proves actual EvalC termination and EvalD correctness.
**`rps14ModulePoly_ev`** identifies the extracted polynomial with the derived
module budget; **`rps14Module_segment`** discharges all earlier-tier premises.

Not proved here. Each activation has one original normal root; arbitrary
multiple-normal-coordinate descent and promotion of computed safe results
to normal inputs are outside this checked language. First-order Run witnesses
and output graph representations are proved in separate modules. No heap,
hashing, equality, allocation, or serialization efficiency is asserted.
-/
import TreeCalculus.ReflPolyShareRamifiedGroupCover

namespace TreeCalculus
namespace Tree

/-- Exact bound expression obtained by the tier induction. -/
def rps14ModuleBudget : rps14Module → Nat → Nat
  | .empty, _ => 0
  | .group prior ds, N => rps14ModuleBudget prior N+
      rps14GroupBudget (rps14ModuleProgram prior).length (rps14ModuleBudget prior N) ds*N

def rps14GroupExprPoly (F : Nat) (B : RptPoly) : rps14GroupExpr → Nat → RptPoly
  | .normal, K => .c (14*K+17)
  | .safe, K => .c (14*K+17)
  | .leaf, _ => .c 1
  | .stem e, K => .add (rps14GroupExprPoly F B e K) (.c 9)
  | .fork a b, K => .add (.add (rps14GroupExprPoly F B a K) (rps14GroupExprPoly F B b K)) (.c 17)
  | .peek e a b c, K => .add (.add (.add (.add (rps14GroupExprPoly F B e K)
      (rps14GroupExprPoly F B a K)) (rps14GroupExprPoly F B b (K+1)))
      (rps14GroupExprPoly F B c (K+2))) (.c 425)
  | .recur _ _ _, K => .c (28*K+214+F)
  | .lower _ _ a, K => .add (.add (.add (.add (rps14GroupExprPoly F B a K) B) (.c (14*K))) (.c 197)) (.c F)

def rps14GroupBodyPoly (F : Nat) (B : RptPoly) (d : rps14GroupDef) : RptPoly :=
  .add (.add (.add (.c 898) (rps14GroupExprPoly F B d.zero 1))
    (rps14GroupExprPoly F B d.unary 2)) (rps14GroupExprPoly F B d.binary 3)

def rps14SumPoly : List RptPoly → RptPoly
  | [] => .c 0
  | p::ps => .add p (rps14SumPoly ps)

def rps14ModulePoly : rps14Module → RptPoly
  | .empty => .c 0
  | .group prior ds => .add (rps14ModulePoly prior)
      (.mul (rps14SumPoly (ds.map (rps14GroupBodyPoly
        ((rps14ModuleProgram prior).length+ds.length) (rps14ModulePoly prior)))) .x)

theorem rps14GroupExprPoly_ev (F : Nat) (B : RptPoly) (e : rps14GroupExpr) (K N : Nat) :
    (rps14GroupExprPoly F B e K).ev N = rps14GroupExprBudget F (B.ev N) e K := by
  induction e generalizing K <;> simp_all [rps14GroupExprPoly,rps14GroupExprBudget,RptPoly.ev]

theorem rps14GroupBodyPoly_ev (F : Nat) (B : RptPoly) (d : rps14GroupDef) (N : Nat) :
    (rps14GroupBodyPoly F B d).ev N = rps14GroupBodyBudget F (B.ev N) d := by
  simp only [rps14GroupBodyPoly,rps14GroupBodyBudget,RptPoly.ev,rps14GroupExprPoly_ev]

theorem rps14SumPoly_ev (ps : List RptPoly) (N : Nat) :
    (rps14SumPoly ps).ev N=(ps.map (fun p => p.ev N)).sum := by
  induction ps <;> simp_all [rps14SumPoly,RptPoly.ev]

theorem rps14ModulePoly_ev (P : rps14Module) (N : Nat) :
    (rps14ModulePoly P).ev N=rps14ModuleBudget P N := by
  induction P with
  | empty => rfl
  | group prior ds ih =>
    have hp : ((fun p : RptPoly => p.ev N) ∘ rps14GroupBodyPoly
        ((rps14ModuleProgram prior).length+ds.length) (rps14ModulePoly prior))=
        rps14GroupBodyBudget ((rps14ModuleProgram prior).length+ds.length) (rps14ModuleBudget prior N) := by
      funext d
      simp only [Function.comp_apply,rps14GroupBodyPoly_ev,ih]
    simp only [rps14ModulePoly,rps14ModuleBudget,RptPoly.ev,rps14SumPoly_ev,
      List.map_map,hp,ih,rps14GroupBudget]

theorem rps14ModuleValues_length (P : rps14Module) (n s : Tree) :
    (rps14ModuleValues P n s).length=(rps14ModuleProgram P).length := by
  induction P with
  | empty => rfl
  | group prior ds ih => simp only [rps14ModuleValues,rps14ModuleProgram,List.length_append,
      rps14GroupValues_map,List.length_map,ih]

/-- Prefix embedding keeps the actual full table fixed during tier induction. -/
def rps14ModuleIn (A : rps14Module) (P : List FO) : Prop :=
  ∀ f, f<(rps14ModuleProgram A).length → P[f]?=(rps14ModuleProgram A)[f]?

/-- **The lower-tier premise is discharged here.** Every checked component
has a complete actual compiled cover, uniformly in the full safe root. -/
theorem rps14Module_segment (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (P : List FO) (hP : rps14ModuleIn A P) (N f : Nat)
    (hf : f<(rps14ModuleProgram A).length) (n s : Tree) (hn : n.size ≤ N) :
    ∃ body, P[f]?=some body ∧ rps14Segment (comp body)
      (.fork (fxCompile P) (encEnv [.fork n s]))
      ((rps14ModuleValues A n s)[f]?.getD .leaf) [] (rps14ModuleBudget A N) := by
  induction A generalizing P N f n s with
  | empty => simp only [rps14ModuleProgram,List.length_nil] at hf; omega
  | group prior ds ih =>
    have hh : rps14ModuleCheck prior=true ∧
        ds.all (rps14GroupCheckD ds.length (rps14ModuleProgram prior).length)=true := by
      simpa only [rps14ModuleCheck,Bool.and_eq_true] using hA
    obtain ⟨hprior,hds⟩ := hh
    let base := (rps14ModuleProgram prior).length
    have hPriorP : rps14ModuleIn prior P := by
      intro i hi
      have ht := hP i (by simp only [rps14ModuleProgram,List.length_append,List.length_map]; omega)
      simpa only [rps14ModuleProgram,List.getElem?_append_left hi] using ht
    by_cases hold : f<base
    · obtain ⟨body,hbody,hseg⟩ := ih hprior P hPriorP N f hold n s hn
      refine ⟨body,hbody,?_⟩
      have hflen : f<(rps14ModuleValues prior n s).length := by rw [rps14ModuleValues_length]; exact hold
      have hval : ((rps14ModuleValues (.group prior ds) n s)[f]?.getD .leaf)=
          ((rps14ModuleValues prior n s)[f]?.getD .leaf) := by
        simp only [rps14ModuleValues,List.getElem?_append_left hflen]
      rw [hval]
      exact rps14Segment_mono (by simp only [rps14ModuleBudget]; omega) hseg
    · let L : Nat → Tree → Tree → Tree := fun i u z => (rps14ModuleValues prior u z)[i]?.getD .leaf
      have hLower : ∀ i, i<base → ∀ u, u.size ≤ N → ∀ z, ∃ body,
          P[i]?=some body ∧ rps14Segment (comp body)
            (.fork (fxCompile P) (encEnv [.fork u z])) (L i u z) [] (rps14ModuleBudget prior N) := by
        intro i hi u hu z
        exact ih hprior P hPriorP N i hi u z hu
      have hCurrentP : ∀ i d, ds[i]?=some d → P[base+i]?=some (rps14GroupBody base d) := by
        intro i d hdi
        have hi : i<ds.length := (List.getElem?_eq_some_iff.1 hdi).1
        have ht := hP (base+i) (by simp only [rps14ModuleProgram,List.length_append,List.length_map]; omega)
        simpa only [rps14ModuleProgram,List.getElem?_append_right (by omega : (rps14ModuleProgram prior).length ≤ base+i),
          show base+i-(rps14ModuleProgram prior).length=i by dsimp [base]; omega,
          List.getElem?_map,hdi,Option.map_some] using ht
      obtain ⟨C,hC,hCs⟩ := rps14Group_cover ds base (rps14ModuleBudget prior N) N L
        (List.all_eq_true.1 hds) hCurrentP hLower n s hn
      let i := f-base
      have hi : i<ds.length := by simp only [rps14ModuleProgram,List.length_append,List.length_map] at hf; dsimp [i,base]; omega
      obtain ⟨d,hdi⟩ : ∃ d, ds[i]?=some d := ⟨ds[i],List.getElem?_eq_getElem hi⟩
      obtain ⟨T,ht,hcov⟩ := hCs d (List.mem_of_getElem? hdi)
      have hfi : base+i=f := by dsimp [i]; omega
      refine ⟨rps14GroupBody base d,by simpa only [hfi] using hCurrentP i d hdi,?_⟩
      have hflen : (rps14ModuleValues prior n s).length ≤ f := by rw [rps14ModuleValues_length]; dsimp [base] at hold; omega
      have hval : ((rps14ModuleValues (.group prior ds) n s)[f]?.getD .leaf)=rps14GroupResult ds L n s d := by
        simp only [rps14ModuleValues,List.getElem?_append_right hflen,rps14ModuleValues_length]
        change (rps14GroupValues ds L n s)[i]?.getD .leaf=rps14GroupResult ds L n s d
        exact rps14GroupValue_get hdi
      rw [hval]
      refine ⟨T,C,ht,by simpa only [List.nil_append] using hcov,?_⟩
      have hcN := Nat.mul_le_mul_left (rps14GroupBudget base (rps14ModuleBudget prior N) ds) hn
      apply Nat.le_trans hC
      calc rps14GroupBudget base (rps14ModuleBudget prior N) ds*n.size
          ≤ rps14GroupBudget base (rps14ModuleBudget prior N) ds*N := hcN
        _ ≤ rps14ModuleBudget prior N+rps14GroupBudget base (rps14ModuleBudget prior N) ds*N := Nat.le_add_left _ _

/-- The extracted polynomial includes the real entry closure applications. -/
def rps14RuntimePoly (A : rps14Module) : RptPoly := .add (rps14ModulePoly A) (.c 18)

/-- **Actual memo-polynomial execution for all checked tiers and components.**
Normal size means expanded normal Tree.size. The full safe argument remains
in every key; the coefficient and degree depend only on checked program syntax. -/
theorem rps14Module_memo_poly (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (f : Nat) (hf : f<(rps14ModuleProgram A).length) (n s : Tree)
    {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14ModuleCompile A f) (.fork n s)
      ((rps14ModuleValues A n s)[f]?.getD .leaf) k M') ∧
    ∀ r k M', EvalMS .app M (rps14ModuleCompile A f) (.fork n s) r k M' →
      r=(rps14ModuleValues A n s)[f]?.getD .leaf ∧
      k ≤ (rps14RuntimePoly A).coef*(n.size+1)^(rps14RuntimePoly A).deg := by
  obtain ⟨body,hbody,hseg⟩ := rps14Module_segment A hA (rps14ModuleProgram A) (fun _ _ => rfl)
    n.size f hf n s (Nat.le_refl _)
  obtain ⟨T,C,ht,hcov,hw⟩ := rps14Segment_entry hseg
  have ht' : rps14Trace (rps14ModuleCompile A f) (.fork n s)
      ((rps14ModuleValues A n s)[f]?.getD .leaf) T := by
    simpa only [rps14ModuleCompile,fxEntry_eq hbody] using ht
  have hb : C.length ≤ (rps14RuntimePoly A).coef*(n.size+1)^(rps14RuntimePoly A).deg := by
    have he := RptPoly.ev_le (rps14RuntimePoly A) n.size
    simp only [rps14RuntimePoly,RptPoly.ev,rps14ModulePoly_ev] at he
    exact Nat.le_trans hw he
  have hfull : ∀ q ∈ T, q ∈ C := by simpa only [List.nil_append] using hcov
  obtain ⟨hex,hall⟩ := rps14Memo_cover ht' hfull hM
  exact ⟨hex,fun r k M' hk => ⟨(hall _ _ _ hk).1,Nat.le_trans (hall _ _ _ hk).2 hb⟩⟩

/-- Termination and exact independent result for the literal compiled entry. -/
theorem rps14Module_compile_correct (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (f : Nat) (hf : f<(rps14ModuleProgram A).length) (n s : Tree) :
    (∃ k, EvalC (rps14ModuleCompile A f) (.fork n s)
      ((rps14ModuleValues A n s)[f]?.getD .leaf) k) ∧
    EvalD (rps14ModuleCompile A f) (.fork n s) ((rps14ModuleValues A n s)[f]?.getD .leaf) := by
  obtain ⟨body,hbody,hseg⟩ := rps14Module_segment A hA (rps14ModuleProgram A) (fun _ _ => rfl)
    n.size f hf n s (Nat.le_refl _)
  obtain ⟨k,hk⟩ := rps14Segment_eval (rps14Segment_entry hseg)
  have ht : EvalC (rps14ModuleCompile A f) (.fork n s)
      ((rps14ModuleValues A n s)[f]?.getD .leaf) k := by
    simpa only [rps14ModuleCompile,fxEntry_eq hbody] using hk
  exact ⟨⟨k,ht⟩,ht.eval.evalD⟩

end Tree
end TreeCalculus
