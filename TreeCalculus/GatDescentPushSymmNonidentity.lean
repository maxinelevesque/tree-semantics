/-
# A second migration that changes the carried equation

Keep the negative first task and its returned state. The next morphism swaps
the inputs of every binary operation. Both the carried judgement and the
requested converse change. The matched stale control replaces just the proof.
-/
import TreeCalculus.GatDescentPushSymmFalseFirst

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def n3pSwapImage : Fin 1 → Tm := fun _ => .op 1 [.var 1, .var 0]

/-- The image of b(y, b(x,y)) = x under argument reversal. -/
def n3pSwapLaw : r15DescBinaryTerm (Fin 0) (Fin 1) 2 × r15DescBinaryTerm (Fin 0) (Fin 1) 2 :=
  (.binary 0 (.binary 0 (.var 1) (.var 0)) (.var 1), .var 0)

def n3pSwapQ : Pres := n3pBPres 0 1 2 [n3pSCLy, n3pSYLx, n3pSwapLaw]

def n3pSwapF : GmMorph := n3pTIMorph n3pTI0 n3pSwapImage [n3pSYLx, n3pTCL']

theorem n3pSwap_nonidentity : n3pSwapImage 0 ≠ n3pSCimg2 0 := by
  intro h
  cases h

theorem n3pSwap_ok :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSwapImage [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

def n3pSwapTask : Judgement :=
  .tmEq (n3pBCtx 2) (n3pBEnc n3pSwapLaw.2) (n3pBEnc n3pSwapLaw.1) r15DescSort

theorem n3pSwap_task_changed : n3pSwapTask ≠ n3pSYJ3 :=
  fun h => absurd (congrArg gtJ h) (by decide +kernel)

theorem n3pSwap_carried_changed : gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0) ≠ gmJ n3pTCF n3pTCJ0 :=
  fun h => absurd (congrArg gtJ h) (by decide +kernel)

def n3pSwapD (ds₁ ds₂ : List Deriv) : Deriv :=
  gmD n3pSYQ n3pSwapQ n3pSwapF ds₂ (gmJ n3pTCF n3pTCJ0) (n3pSCd1 ds₁)

def n3pSwapS2 (ds₁ ds₂ : List Deriv) : Tree :=
  n3pIState n3pSYUseT n3pSwapQ (Tree.num 0) (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)) (n3pSwapD ds₁ ds₂)

/-- Production and installation succeed twice. The task answers are false
then true. Both component runs, their exact state handoff, the composition
overhead and the unique final answer and count are witnessed together. -/
theorem n3pSCChain_nonidentity :
    let i₁ := Tree.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ (.tele [] []))
    let pr₂ := n3pPReq n3pSwapQ n3pSwapF
    let pay₂ := gtJ n3pSwapTask
    let input := Tree.fork i₁ (.fork pr₂ pay₂)
    ∃ ds₁ ds₂ n₁ n₂,
      let o₁ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 ds₁) (gtBool false)))
      let o₂ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSwapS2 ds₁ ds₂) (gtBool true)))
      n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds₁ ∧
      n3pTILoopS n3pSwapQ n3pSwapF n3pSYQ n3pSwapF = some ds₂ ∧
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
    n3pTI0 n3pSwapImage [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_ok (Tree.num 0)
    (gmCtx n3pTCF (n3pBCtx 2)) (gmTm n3pTCF (n3pBEnc n3pTCL.1)) (gmTm n3pTCF (n3pBEnc n3pTCL.2))
    (gmSrt n3pTCF r15DescSort) (d := n3pSCd1 ds₁) checked₁
  have chain := n3pSCChain_ok first run₂
  exact ⟨ds₁, ds₂, n₁, n₂, prod₁, prod₂, first, run₂, chain, fun _ _ h => h.det chain⟩

theorem n3pSwap_stale_fails : check n3pSwapQ n3pSwapTask (.symm (n3pSCd1 n3pSCds1)) = false := by
  decide +kernel

/-- **Once-translated (stale) under the second target: `ff`.** This is the
state matched to `S2` (same code, presentation, allowance, carried
judgement and payload), with only the carried derivation replaced by `S1`'s.
It is a hand-built counterfactual. -/
theorem n3pSwap_stale (ds1 : List Deriv) (h1 : n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds1) :
    ∃ m, Tree.EvalC n3pSYUseT
        (.fork (n3pIState n3pSYUseT n3pSwapQ (Tree.num 0) (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0))
          (n3pSCd1 ds1)) (gtJ n3pSwapTask)) (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT
          (.fork (n3pIState n3pSYUseT n3pSwapQ (Tree.num 0) (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0))
            (n3pSCd1 ds1)) (gtJ n3pSwapTask)) r m' →
        r = gtBool false ∧ m' = m := by
  have e : ds1 = n3pSCds1 := Option.some.inj (h1.symm.trans n3pSCprod1)
  subst e
  obtain ⟨m, hm, hu⟩ := n3pSYUse_exact n3pSYUseT (Tree.num 0) n3pSwapQ
    (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)) (n3pSCd1 n3pSCds1) n3pSwapTask
  rw [n3pSwap_stale_fails] at hm hu
  exact ⟨m, hm, hu⟩

/-- Exact serialized node counts at the second flow boundary. Include the
stored program in both states. No sharing or execution cost is inferred. -/
theorem n3pSwap_wire_sizes (ds₁ ds₂ : List Deriv) :
    let input := Tree.fork (.fork (n3pSCS1 ds₁) (n3pPReq n3pSwapQ n3pSwapF)) (gtJ n3pSwapTask)
    let output := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSwapS2 ds₁ ds₂) (gtBool true)))
    input.size = n3pSYUseT.size + (gtPres n3pSYQ).size + (gtJ (gmJ n3pTCF n3pTCJ0)).size +
      (gtDeriv (n3pSCd1 ds₁)).size + (gtPres n3pSwapQ).size + (guMorph n3pSwapF).size +
      (gtJ n3pSwapTask).size + 9 ∧
    output.size = n3pSYUseT.size + (gtPres n3pSwapQ).size + (gtJ (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0))).size +
      (gtDeriv (n3pSwapD ds₁ ds₂)).size + 14 := by
  simp only [n3pSCS1, n3pSwapS2, n3pIState, n3pPReq, gtBool, Tree.num, Tree.size]
  omega

end TreeCalculus.Gat
