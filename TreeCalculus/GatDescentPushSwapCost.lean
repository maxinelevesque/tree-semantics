/-
# Translation work inside the argument-reversing second installation

Measure the two translation calls in the installer's own first-order program.
Their weights contribute to the same EvalC run that returns the second state.
The interpreter depth limit is separate from steps and compiler weights.
-/
import TreeCalculus.GatDescentPushSymmNonidentity

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def n3pSwapDs : List Deriv :=
  (n3pTILoopS n3pSwapQ n3pSwapF n3pSYQ n3pSwapF).getD []

theorem n3pSwap_prod : n3pTILoopS n3pSwapQ n3pSwapF n3pSYQ n3pSwapF = some n3pSwapDs := by
  obtain ⟨_,ds,_,_,_,h, _⟩ := n3pSCChain_nonidentity
  unfold n3pSwapDs
  rw [h]
  rfl

def n3pSwapJIn := guEncJ n3pSwapF (gmJ n3pTCF n3pTCJ0)
def n3pSwapDIn := guArgD n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs
  (gmJ n3pTCF n3pTCJ0) (gtDeriv (n3pSCd1 n3pSCds1))

def n3pSwapJRun := Tree.gcFOW n3pIProg n3pCFuel [n3pSwapJIn] guJF
def n3pSwapDRun := Tree.gcFOW n3pIProg n3pCFuel [n3pSwapDIn] guDF

theorem n3pSwap_jcount :
    n3pSwapJRun = some (gtJ (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)), 593, 68166) := by
  decide +kernel

theorem n3pSwap_dcount :
    n3pSwapDRun = some (gtDeriv (n3pSwapD n3pSCds1 n3pSwapDs), 7106, 775323) := by
  decide +kernel

/-- These sizes concern the two concrete arguments passed to the translator.
The second includes the encoded presentations, morphism and obligations. -/
theorem n3pSwap_call_sizes : n3pSwapJIn.size = 77 ∧ n3pSwapDIn.size = 1827 := by
  decide +kernel

/-- The other four weights are linked to the exact successful checks.
Only the two translation weights are evaluated to numerals. -/
theorem n3pSwap_install_cost :
    let P := n3pSYQ
    let Q := n3pSwapQ
    let F := n3pSwapF
    let J := gmJ n3pTCF n3pTCJ0
    let d := n3pSCd1 n3pSCds1
    let ds := n3pSwapDs
    ∃ ks km kr kt ws wm wr wt,
      Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool true) ks ws ∧
      Tree.gcRunC n3pIProg [guEncM P Q F ds] guCheckF (gtBool true) km wm ∧
      Tree.gcRunC n3pIProg [guEncR P ds] guRegF (gtBool true) kr wr ∧
      Tree.gcRunC n3pIProg [gtEnc Q (gmJ F J) (gmD P Q F ds J d)] gtChkF (gtBool true) kt wt ∧
      Tree.EvalC n3pInstT (.fork (n3pSCS1 n3pSCds1) (n3pIReq Q F ds))
        (.fork (gtBool true) (n3pSwapS2 n3pSCds1 ds)) (ws + wm + wr + wt + 852184) := by
  intro P Q F J d ds
  have hc : check P J d = true := by unfold P J d; decide +kernel
  have hacc : gmCheck P Q F ds = true ∧ gmRegular P ds = true :=
    n3pTIFamily_accepted (mu := 0) (mb := 1) n3pTI0 n3pSwapImage
      [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_prod
  have hP : P.scoped = true := Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSYLx, n3pTCL'])
  have hQ : Q.scoped = true := Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSCLy, n3pSYLx, n3pSwapLaw])
  have hT := gmD_ok hP hQ hacc.1 hacc.2 d hc (by trivial)
  have hs := n3pILift (guChk_run P J d)
  have hm := n3pILift (guCheck_run P Q F ds)
  have hr := n3pILift (guReg_run P ds)
  have ht := n3pILift (guChk_run Q (gmJ F J) (gmD P Q F ds J d))
  rw [hc] at hs
  rw [hacc.1] at hm
  rw [hacc.2] at hr
  rw [hT] at ht
  obtain ⟨ks,ws,hs⟩ := Tree.gcRunC_of_run hs
  obtain ⟨km,wm,hm⟩ := Tree.gcRunC_of_run hm
  obtain ⟨kr,wr,hr⟩ := Tree.gcRunC_of_run hr
  obtain ⟨kt,wt,ht⟩ := Tree.gcRunC_of_run ht
  have hi := n3pInst_exact n3pSYUseT (Tree.num 0) P Q F ds J d hs hm hr
    (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pSwap_jcount)
    (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pSwap_dcount) ht
  exact ⟨ks,km,kr,kt,ws,wm,wr,wt,hs,hm,hr,ht,hi.cast (by unfold n3pIInstW; omega)⟩

/-- An identity request at the new presentation, after the swap. -/
def n3pSwapLast : GmMorph :=
  n3pTIMorph n3pTI0 n3pSCimg2 [n3pSCLy, n3pSYLx, n3pSwapLaw]

theorem n3pSwap_last_ok :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSCimg2
      [n3pSCLy, n3pSYLx, n3pSwapLaw] [n3pSCLy, n3pSYLx, n3pSwapLaw] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide +kernel

/-- Reuse the gated pair, then take the state out of its second result.
This continuation is specified only on two successful installations. -/
def n3pSwapThree : Tree :=
  let pre := n3pIPair (gfbComp n3pSCChain Tree.fstT) Tree.sndT
  let select := n3pIPair (gfbComp Tree.sndT Tree.fstT) Tree.sndT
  gfbComp (n3pIPair Tree.fstT (gfbComp n3pTIFlow (gfbComp n3pZBuild2 select))) pre

theorem n3pSwapThree_exec {i o s a pr pay out : Tree} {m n : Nat}
    (h : Tree.EvalC n3pSCChain i
      (.fork o (.fork (gtBool true) (.fork (gtBool true) (.fork s a)))) m)
    (h₃ : Tree.EvalC n3pTIFlow (.fork (.fork s pr) pay) out n) :
    Tree.EvalC n3pSwapThree (.fork i (.fork pr pay))
      (.fork (.fork o (.fork (gtBool true) (.fork (gtBool true) (.fork s a)))) out)
      (m+n+111) := by
  let second := Tree.fork (gtBool true) (.fork (gtBool true) (.fork s a))
  have pre := n3pIPair_exec (r15NetCompose_cost (Tree.gcFst i (.fork pr pay)) h) (Tree.gcSnd _ _)
  have keep := Tree.gcFst (.fork o second) (.fork pr pay)
  have sel := n3pIPair_exec (r15NetCompose_cost keep (Tree.gcSnd o second)) (Tree.gcSnd _ _)
  have next := r15NetCompose_cost sel (n3pZBuild2_exec (gtBool true) (gtBool true) s a pr pay)
  exact (r15NetCompose_cost pre (n3pIPair_exec keep (r15NetCompose_cost next h₃))).cast (by omega)

def n3pSwapInput₁ := Tree.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ (.tele [] []))
def n3pSwapInput₁₂ := Tree.fork n3pSwapInput₁ (.fork (n3pPReq n3pSwapQ n3pSwapF) (gtJ n3pSwapTask))
def n3pSwapOut₁ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 n3pSCds1) (gtBool false)))
def n3pSwapState := n3pSwapS2 n3pSCds1 n3pSwapDs
def n3pSwapOut₂ := Tree.fork (gtBool true) (.fork (gtBool true) (.fork n3pSwapState (gtBool true)))

/-- The first two tasks return false and true. Production still succeeds on
the third request but the empty allowance forces refusal and preserves the
twice-translated state. The payload is arbitrary. -/
theorem n3pSwapThree_refusal (pay : Tree) :
    let req := n3pPReq n3pSwapQ n3pSwapLast
    let input := Tree.fork n3pSwapInput₁₂ (.fork req pay)
    let refused := Tree.fork (gtBool true) (.fork (gtBool false) n3pSwapState)
    let out := Tree.fork (.fork n3pSwapOut₁ n3pSwapOut₂) refused
    ∃ ds₃ n₁ n₂ n₃,
      n3pTILoopS n3pSwapQ n3pSwapLast n3pSwapQ n3pSwapLast = some ds₃ ∧
      Tree.EvalC n3pTIFlow n3pSwapInput₁ n3pSwapOut₁ n₁ ∧
      Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS1 n3pSCds1) (n3pPReq n3pSwapQ n3pSwapF))
        (gtJ n3pSwapTask)) n3pSwapOut₂ n₂ ∧
      Tree.EvalC n3pTIFlow (.fork (.fork n3pSwapState req) pay) refused n₃ ∧
      Tree.EvalC n3pSwapThree input out (n₁+n₂+n₃+240) ∧
      ∀ r k, Tree.EvalC n3pSwapThree input r k → r = out ∧ k = n₁+n₂+n₃+240 := by
  intro req input refused out
  obtain ⟨ds₁,ds₂,n₁,n₂,h₁,h₂,r₁,r₂,chain,_⟩ := n3pSCChain_nonidentity
  have e₁ : ds₁ = n3pSCds1 := Option.some.inj (h₁.symm.trans n3pSCprod1)
  have e₂ : ds₂ = n3pSwapDs := Option.some.inj (h₂.symm.trans n3pSwap_prod)
  subst ds₁ ds₂
  obtain ⟨ds₃,prod,_,hp,_⟩ := n3pTIProd_family_exec (mu := 0) (mb := 1) n3pTI0 n3pSCimg2
    [n3pSCLy, n3pSYLx, n3pSwapLaw] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_last_ok
    n3pSYUseT (Tree.num 0) (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)) (n3pSwapD n3pSCds1 n3pSwapDs)
  have hz := n3pInst_zero n3pSYUseT (gtPres n3pSwapQ) (gtJ (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)))
    (gtDeriv (n3pSwapD n3pSCds1 n3pSwapDs)) (gtPres n3pSwapQ) (guMorph n3pSwapLast) (gtDerivs ds₃)
  obtain ⟨n₃,r₃,_⟩ := n3pTCFlow_instRefused (pay := pay) hp hz
  have full : Tree.EvalC n3pSwapThree input out (n₁+n₂+n₃+240) :=
    (n3pSwapThree_exec chain r₃).cast (by omega)
  exact ⟨ds₃,n₁,n₂,n₃,prod,r₁,r₂,r₃,full,fun _ _ h => h.det full⟩

/-- Pin the computed translation charges to the second flow's count in
any such chain. Producer, installation and use run on the same request. -/
theorem n3pSwap_flow_cost {n : Nat}
    (run : Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS1 n3pSCds1) (n3pPReq n3pSwapQ n3pSwapF))
      (gtJ n3pSwapTask)) n3pSwapOut₂ n) :
    let req := n3pIReq n3pSwapQ n3pSwapF n3pSwapDs
    ∃ p i u,
      Tree.EvalC n3pTIProdT (.fork (n3pSCS1 n3pSCds1) (n3pPReq n3pSwapQ n3pSwapF)) (.stem req) p ∧
      Tree.EvalC n3pInstT (.fork (n3pSCS1 n3pSCds1) req) (.fork (gtBool true) n3pSwapState) i ∧
      Tree.EvalC n3pSYUseT (.fork n3pSwapState (gtJ n3pSwapTask)) (gtBool true) u ∧
      n = p+i+u+172 ∧ 852184 ≤ i := by
  intro req
  have h := n3pTIProd_run n3pSYUseT n3pSYQ (Tree.num 1)
    (gmJ n3pTCF n3pTCJ0) (n3pSCd1 n3pSCds1) n3pSwapQ n3pSwapF
  rw [n3pSwap_prod] at h
  obtain ⟨_,_,_,hp,_⟩ := n3pTIProdT_exec h
  obtain ⟨_,_,_,_,ws,wm,wr,wt,_,_,_,_,hi⟩ := n3pSwap_install_cost
  obtain ⟨u,hu,_⟩ := n3pSYUse_exact n3pSYUseT (Tree.num 0) n3pSwapQ
    (gmJ n3pSwapF (gmJ n3pTCF n3pTCJ0)) (n3pSwapD n3pSCds1 n3pSwapDs) n3pSwapTask
  have ok : check n3pSwapQ n3pSwapTask (.symm (n3pSwapD n3pSCds1 n3pSwapDs)) = true := by
    decide +kernel
  rw [ok] at hu
  have total := n3pTIFlow_produced hp (n3pVFlow_ok hi hu)
  have hn := (run.det total).2
  exact ⟨_,_,u,hp,hi,hu,by omega,by omega⟩

end TreeCalculus.Gat
