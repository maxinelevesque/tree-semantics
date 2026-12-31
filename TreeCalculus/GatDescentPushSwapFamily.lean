/-
# An unbounded family for the argument-reversing request

Use the first returned derivation as a leaf. At each level compose a proof
with its reverse and another copy. The serialized tree contains all three.
-/
import TreeCalculus.GatDescentPushTranslationBound

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def n3pSwapEquations : n3pEquations 2 where
  ctx := gmCtx n3pTCF (n3pBCtx 2)
  sort := gmSrt n3pTCF r15DescSort
  term i := gmTm n3pTCF (n3pBEnc (if i.val = 0 then n3pTCL.1 else n3pTCL.2))
  seed _ _ := n3pSCd1 n3pSCds1

def n3pSwapTower : Nat → Deriv
  | 0 => n3pSCd1 n3pSCds1
  | k + 1 =>
    let d := n3pSwapTower k
    .trans (n3pSwapEquations.term 1) d (.trans (n3pSwapEquations.term 0) (.symm d) d)

theorem n3pSwapTower_generated (k : Nat) :
    n3pGenerated n3pSYQ n3pSwapEquations 0 1 (n3pSwapTower k) := by
  induction k with
  | zero =>
    apply n3pGenerated.base
    change check n3pSYQ (gmJ n3pTCF n3pTCJ0) (n3pSCd1 n3pSCds1) = true
    decide +kernel
  | succ k ih => exact .trans ih (.trans (.symm ih) ih)

theorem n3pSwapTower_size (k : Nat) : 3 ^ k ≤ (gtDeriv (n3pSwapTower k)).size := by
  induction k with
  | zero =>
    cases gtDeriv (n3pSwapTower 0) <;> simp [Tree.size]
  | succ k ih =>
    rw [Nat.pow_succ, n3pSwapTower]
    simp only [gtDeriv, Tree.size]
    omega

theorem n3pSwapTower_linear :
    ∃ a b, ∀ k, n3pLinearRuns n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs
      (gmJ n3pTCF n3pTCJ0) (n3pSwapTower k) a b := by
  have hacc : gmCheck n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs = true ∧
      gmRegular n3pSYQ n3pSwapDs = true :=
    n3pTIFamily_accepted (mu := 0) (mb := 1) n3pTI0 n3pSwapImage
      [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_prod
  have hp : n3pSYQ.scoped = true := Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSYLx, n3pTCL'])
  have hq : n3pSwapQ.scoped = true :=
    Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSCLy, n3pSYLx, n3pSwapLaw])
  obtain ⟨a, b, h⟩ := n3pTranslation_linear hp hq hacc.1 hacc.2 n3pSwapEquations
  exact ⟨a, b, fun k => h 0 1 _ (n3pSwapTower_generated k)⟩

end TreeCalculus.Gat
