import TreeCalculus.GatDescentPushSymmChain
import TreeCalculus.GatFormationPushInstalled
import TreeCalculus.GatFormationPushCertGate

namespace TreeCalculus.Gat
set_option maxRecDepth 20000

def n3pReadCredit := gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.sndT
  (gfbComp Tree.fstT Tree.fstT)))

def n3pPreflight (worker : Tree) := gfpcIf (gfbComp gfpkPos n3pReadCredit) worker

def n3pEnvelope (code P al evidence req pay : Tree) :=
  Tree.fork (.fork (.fork code (.fork P (.fork al evidence))) req) pay

theorem n3pReadCredit_run (code P al evidence req pay : Tree) :
    Tree.EvalC n3pReadCredit (n3pEnvelope code P al evidence req pay) al 29 := by
  let s := Tree.fork code (.fork P (.fork al evidence))
  exact r15NetCompose_cost (r15NetCompose_cost (r15NetCompose_cost
    (r15NetCompose_cost (Tree.gcFst (.fork s req) pay) (Tree.gcFst s req))
    (Tree.gcSnd code _)) (Tree.gcSnd P _)) (Tree.gcFst al evidence)

/-- No well-formedness, termination or time premise on the producer,
request or evidence. Refusal returns the entire unconsumed envelope. -/
theorem n3pPreflight_empty (worker code P evidence req pay : Tree) :
    let i := n3pEnvelope code P (Tree.num 0) evidence req pay
    Tree.EvalC (n3pPreflight worker) i (.stem i) 41 ∧
      ∀ r k, Tree.EvalC (n3pPreflight worker) i r k → r = .stem i ∧ k = 41 := by
  intro i
  have h : Tree.EvalC (n3pPreflight worker) i (.stem i) 41 :=
    gfpc_if_refuse (r15NetCompose_cost
      (n3pReadCredit_run code P _ evidence req pay) gfpk_pos_zero)
  exact ⟨h, fun _ _ g => g.det h⟩

theorem n3pPreflight_funded {worker code P evidence req pay out : Tree} {n k : Nat}
    (h : Tree.EvalC worker (n3pEnvelope code P (Tree.num (n+1)) evidence req pay) out k) :
    Tree.EvalC (n3pPreflight worker)
      (n3pEnvelope code P (Tree.num (n+1)) evidence req pay) out (k+42) :=
  (gfpc_if_pass (r15NetCompose_cost (n3pReadCredit_run code P _ evidence req pay)
    (gfpk_pos_succ n)) h).cast (by omega)

theorem n3pPreflight_third (ds1 ds2 : List Deriv) (req pay : Tree) :
    let i := Tree.fork (.fork (n3pSCS2 ds1 ds2) req) pay
    Tree.EvalC (n3pPreflight n3pTIFlow) i (.stem i) 41 :=
  (n3pPreflight_empty n3pTIFlow n3pSYUseT (gtPres n3pSCQ2)
    (.fork (gtJ (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0))) (gtDeriv (n3pSCd2 ds1 ds2))) req pay).1

end TreeCalculus.Gat
