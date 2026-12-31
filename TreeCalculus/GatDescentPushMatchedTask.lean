/-
Same incoming state, target, query and allowance. Only the requested
morphism changes. Both production and installation succeed on each arm.
-/
import TreeCalculus.GatDescentPushSymmNonidentity

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def n3pBothLaws := [n3pSCLy, n3pSYLx, n3pTCL', n3pSwapLaw]
def n3pBothQ := n3pBPres 0 1 2 n3pBothLaws

private theorem straight_ok :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] n3pBothLaws := by
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

private theorem flipped_ok :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSwapImage [n3pSYLx, n3pTCL'] n3pBothLaws := by
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

def n3pBothD (F : GmMorph) (ds : List Deriv) :=
  gmD n3pSYQ n3pBothQ F ds (gmJ n3pTCF n3pTCJ0) (n3pSCd1 n3pSCds1)

def n3pBothArm (F : GmMorph) (answer : Bool) : Prop :=
  ∃ ds t, n3pTILoopS n3pBothQ F n3pSYQ F = some ds ∧
    Tree.EvalC n3pTIFlow
      (.fork (.fork (n3pSCS1 n3pSCds1) (n3pPReq n3pBothQ F)) (gtJ n3pSwapTask))
      (.fork (gtBool true) (.fork (gtBool true)
        (.fork (n3pIState n3pSYUseT n3pBothQ (Tree.num 0)
          (gmJ F (gmJ n3pTCF n3pTCJ0)) (n3pBothD F ds)) (gtBool answer)))) t

theorem n3pMatched_task :
    (∃ t, Tree.EvalC n3pTIFlow
      (.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ (.tele [] [])))
      (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 n3pSCds1) (gtBool false)))) t) ∧
    n3pBothArm n3pSCF2 false ∧ n3pBothArm n3pSwapF true := by
  obtain ⟨ds₁, prod₁, checked₁, n₁, run₁, -⟩ := n3pSYFlow_family
    (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
    n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 1)
    n3pTCJ0_checked trivial (.tele [] [])
  have h₁ : ds₁ = n3pSCds1 := Option.some.inj (prod₁.symm.trans n3pSCprod1)
  subst ds₁
  refine ⟨⟨_, run₁⟩, ?_, ?_⟩
  · obtain ⟨ds, prod, _, t, run, _⟩ := n3pSYFlow_family
      (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
      n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] n3pBothLaws straight_ok (Tree.num 0)
      checked₁ trivial n3pSwapTask
    have neg : check n3pBothQ n3pSwapTask (.symm (n3pBothD n3pSCF2 ds)) = false := by
      let result := n3pTILoopS n3pBothQ n3pSCF2 n3pSYQ n3pSCF2
      have e : result.getD [] = ds := by change result = some ds at prod; rw [prod]; rfl
      rw [← e]
      decide +kernel
    refine ⟨ds, t, prod, ?_⟩
    rw [← neg]
    exact run
  · obtain ⟨ds, prod, t, run, _⟩ := n3pSYFlow_family_swap
      (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
      n3pTI0 n3pSwapImage [n3pSYLx, n3pTCL'] n3pBothLaws flipped_ok (Tree.num 0)
      (gmCtx n3pTCF (n3pBCtx 2)) (gmTm n3pTCF (n3pBEnc n3pTCL.1)) (gmTm n3pTCF (n3pBEnc n3pTCL.2))
      (gmSrt n3pTCF r15DescSort) (d := n3pSCd1 n3pSCds1) checked₁
    exact ⟨ds, t, prod, run⟩

end TreeCalculus.Gat
