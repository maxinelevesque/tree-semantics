/-
# Matching lower and upper bounds on the serialized swap family

The lower bound comes from actual derivation translation, even for the
installer which receives the static request without rebuilding its literals.
-/
import TreeCalculus.GatDescentPushSwapRecurrence

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem n3pSwapWeight_lower (l r k : Nat) :
    (gtDeriv (n3pSwapTower k)).size ≤ n3pSwapWeight l r k := by
  induction k with
  | zero => rw [n3pSwapWeight]; decide +kernel
  | succ k ih =>
    have hc : (gtTm (n3pSwapEquations.term 0)).size + (gtTm (n3pSwapEquations.term 1)).size +
        2 * (Tree.num 8).size + (Tree.num 7).size + 7 ≤ 32995 := by decide +kernel
    rw [n3pSwapWeight, n3pSwapTower]
    simp only [gtDeriv, Tree.size]
    omega

theorem n3pSwap_tight :
    let P := n3pSYQ
    let Q := n3pSwapQ
    let F := n3pSwapF
    let ds := n3pSwapDs
    let J := gmJ n3pTCF n3pTCJ0
    ∃ a b, ∀ k, let d := n3pSwapTower k
                let s := (gtDeriv d).size
                ∃ m n, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
                    (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) m ∧
                  (∀ code fuel, Tree.EvalC n3pInstT
                    (.fork (n3pIState code P (.stem fuel) J d) (n3pIReq Q F ds))
                    (.fork (gtBool true) (n3pIState code Q fuel (gmJ F J) (gmD P Q F ds J d))) n) ∧
                  s ≤ m ∧ m ≤ a * s + b ∧ s ≤ n ∧ n ≤ a * s + b := by
  intro P Q F ds J
  obtain ⟨a, b, upper⟩ := n3pSwapTower_linear
  obtain ⟨l, r, _, _, hD⟩ := n3pSwap_recursion
  have hacc : gmCheck P Q F ds = true ∧ gmRegular P ds = true :=
    n3pTIFamily_accepted (mu := 0) (mb := 1) n3pTI0 n3pSwapImage
      [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_prod
  have hp : P.scoped = true := Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSYLx, n3pTCL'])
  have hq : Q.scoped = true :=
    Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSCLy, n3pSYLx, n3pSwapLaw])
  obtain ⟨_, cap⟩ := n3pSeed_cap hp hq hacc.1 hacc.2 n3pSwapEquations
  obtain ⟨_, _, hm⟩ := Tree.gcRunC_of_run (guCheck_run P Q F ds)
  obtain ⟨_, _, hr⟩ := Tree.gcRunC_of_run (guReg_run P ds)
  rw [hacc.1] at hm
  rw [hacc.2] at hr
  obtain ⟨_, _, hj⟩ := Tree.gcRunC_of_run (guJ_run F J)
  refine ⟨a, b, ?_⟩
  intro k d s
  obtain ⟨m, n, hx, hi, mx, nx⟩ := upper k
  obtain ⟨_, _, _, _, _, _, hs, _, ht, _⟩ := n3pWork_linear cap (n3pSwapTower_generated k)
  obtain ⟨_, hd⟩ := hD k
  have eqM := (hx.det (n3pTF_exact P Q F ds J d hs hm hr hj hd)).2
  have eqN := ((hi .leaf .leaf).det (n3pInst_exact .leaf .leaf P Q F ds J d
    (n3pIGcLift hs) (n3pIGcLift hm) (n3pIGcLift hr) (n3pIGcLift hj)
    (n3pIGcLift hd) (n3pIGcLift ht))).2
  have low : s ≤ n3pSwapWeight l r k := n3pSwapWeight_lower l r k
  unfold n3pIInstW at eqN
  exact ⟨m, n, hx, hi, by omega, mx, by omega, nx⟩

end TreeCalculus.Gat
