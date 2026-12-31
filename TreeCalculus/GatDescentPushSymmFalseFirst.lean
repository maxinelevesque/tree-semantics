/-
# A negative task answer between two successful migrations

The first payload asks for the empty telescope. Its own certificate succeeds,
but the installed symmetry code applies a term-equality rule and answers false.
Production and installation still succeed. The second migration reads the
once-translated evidence with one unit left and answers the reversed equation
from the twice-translated evidence with zero left.

This witnesses the continuation branch of the existing tree. The counters
are serialized inputs. The two component costs are existential EvalC counts.
-/
import TreeCalculus.GatDescentPushSymmChain

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- A negative checker answer here concerns the supplied derivation only. -/
theorem n3pSC_empty_task (Q : Pres) (d : Deriv) :
    check Q (.tele [] []) .teleNil = true ∧
    check Q (.tele [] []) (.symm d) = false := ⟨rfl, rfl⟩

/-- Production and installation succeed twice. The task answers are false
then true. Both component runs, their exact state handoff, the composition
overhead and the unique final answer and count are witnessed together. -/
theorem n3pSCChain_false_first :
    let i₁ := Tree.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ (.tele [] []))
    let pr₂ := n3pPReq n3pSCQ2 n3pSCF2
    let pay₂ := gtJ n3pSYJ3
    let input := Tree.fork i₁ (.fork pr₂ pay₂)
    ∃ ds₁ ds₂ n₁ n₂,
      let o₁ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 ds₁) (gtBool false)))
      let o₂ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS2 ds₁ ds₂) (gtBool true)))
      n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds₁ ∧
      n3pTILoopS n3pSCQ2 n3pSCF2 n3pSYQ n3pSCF2 = some ds₂ ∧
      Tree.EvalC n3pTIFlow i₁ o₁ n₁ ∧
      Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS1 ds₁) pr₂) pay₂) o₂ n₂ ∧
      Tree.EvalC n3pSCChain input (.fork o₁ o₂) (n₁ + n₂ + 129) ∧
      ∀ r k, Tree.EvalC n3pSCChain input r k →
        r = .fork o₁ o₂ ∧ k = n₁ + n₂ + 129 := by
  obtain ⟨ds₁, prod₁, checked₁, n₁, run₁, -⟩ := n3pSYFlow_family
    (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
    n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 1)
    n3pTCJ0_checked trivial (.tele [] [])
  have first : Tree.EvalC n3pTIFlow
      (.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ (.tele [] [])))
      (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 ds₁) (gtBool false)))) n₁ :=
    run₁
  obtain ⟨ds₂, prod₂, n₂, run₂, -⟩ := n3pSYFlow_family_swap
    (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
    n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pTCL'] n3pSCok2 (Tree.num 0)
    (gmCtx n3pTCF (n3pBCtx 2)) (gmTm n3pTCF (n3pBEnc n3pTCL.1)) (gmTm n3pTCF (n3pBEnc n3pTCL.2))
    (gmSrt n3pTCF r15DescSort) (d := n3pSCd1 ds₁) checked₁
  have chain := n3pSCChain_ok first run₂
  exact ⟨ds₁, ds₂, n₁, n₂, prod₁, prod₂, first, run₂, chain, fun _ _ h => h.det chain⟩

end TreeCalculus.Gat
