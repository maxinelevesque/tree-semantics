/-
# Checked own modal laws, explicit diagonals and a sized modal interface

**`gbe14OwnDiagFwd`** and **`gbe14OwnDiagBwd`** are object proofs of both
diagonal directions, using the checked finite-run congruence constructor.
**`gbe14OwnSys`** packages actual own certificates for necessitation,
monotonicity, distribution, inner necessitation and diagonalization as a
`GpwSys`, with explicit numeral-size and fixed-code constants.

The syntactic interface is parameterized by literal search code `S`.
Soundness applies to the explicitly knotted `gbe14OwnSearchT`, not to an
arbitrary parameter or to the frozen old `gpwBx` interpretation.

Not proved here. The own PrudentBot table and cheap bot defection clauses
are separate clients. Reflection cost is absent from this interface's
Löb hypotheses; each modal law has its own checked constructor.
-/
import TreeCalculus.GatBoundConExecOwnBots
import TreeCalculus.GatBoundConExecDiagCode

namespace TreeCalculus
namespace Gat

/-- Checked finite-run congruence, introducing the computed wrapper. -/
theorem gbe14OwnBc_fwd (S kN : Tree) {f x φ : Tree} {n : Nat}
    (h : Tree.EvalC f x φ n) :
    gbe14OwnPrv S (n+kN.size+f.size+x.size+14)
      (gpwImp (gbe14OwnQ S kN φ) (gbe14OwnComputedQ S kN f x)) := by
  let pl := Tree.fork .leaf (.fork kN (.fork (Tree.num n) (.fork f x)))
  have ha : Tree.ap (gpwFuel (Tree.num n)) f x = some φ := by
    rw [gpwFuel_num]
    exact h.ap
  have hc : gbe14OwnBcC S (gbe14OwnBcP pl) pl = some
      (gpwImp (gbe14OwnQ S kN φ) (gbe14OwnComputedQ S kN f x),(gbe14OwnBcP pl).size) := by
    simp [pl,gbe14OwnBcC,gbe14OwnQ,ha]
  refine ⟨_,_,.bc hc,?_⟩
  simp only [pl,gbe14OwnBcP,Tree.size,gpwNum_size]
  omega

/-- Checked finite-run congruence, eliminating the computed wrapper. -/
theorem gbe14OwnBc_bwd (S kN : Tree) {f x φ : Tree} {n : Nat}
    (h : Tree.EvalC f x φ n) :
    gbe14OwnPrv S (n+kN.size+f.size+x.size+15)
      (gpwImp (gbe14OwnComputedQ S kN f x) (gbe14OwnQ S kN φ)) := by
  let pl := Tree.fork (.stem .leaf) (.fork kN (.fork (Tree.num n) (.fork f x)))
  have ha : Tree.ap (gpwFuel (Tree.num n)) f x = some φ := by
    rw [gpwFuel_num]
    exact h.ap
  have hc : gbe14OwnBcC S (gbe14OwnBcP pl) pl = some
      (gpwImp (gbe14OwnComputedQ S kN f x) (gbe14OwnQ S kN φ),(gbe14OwnBcP pl).size) := by
    simp [pl,gbe14OwnBcC,gbe14OwnQ,ha]
  refine ⟨_,_,.bc hc,?_⟩
  simp only [pl,gbe14OwnBcP,Tree.size,gpwNum_size]
  omega

def gbe14OwnDiagCost (S : Tree) : Nat :=
  100000 + 1000 * (S.size + gbe14OwnApplyT.size + 1)

/-- **The own diagonal, forwards, with an actual checked certificate.** -/
theorem gbe14OwnDiagFwd (S : Tree) (a : Nat) (ψ : Tree) :
    gbe14OwnPrv S (300 * ψ.size + 300 * gpwB a + gbe14OwnDiagCost S)
      (gpwImp (gbe14OwnFix S a ψ)
        (gpwImp (gbe14OwnBox S a (gbe14OwnFix S a ψ)) ψ)) := by
  have hb := gbe14OwnBc_fwd S (gpwN a) (gbe14OwnDiag_run S a ψ)
  have hp := gpwSuf (gbe14OwnProp S) ψ hb
  have hA := gbe14OwnDiagA_size S a ψ
  have hF := gbe14OwnFix_size S a ψ
  have hC := gbe14OwnComputed_size S (gpwN a)
  have hN := gpwN_size a
  refine gbe14OwnPrv_mono ?_ hp
  simp only [gbe14OwnProp,gbe14OwnQ,gbe14OwnComputedQ,gpwEv,Tree.size,Tree.tt,
    gbe14OwnDiagCost]
  omega

/-- **The own diagonal, backwards, with an actual checked certificate.** -/
theorem gbe14OwnDiagBwd (S : Tree) (a : Nat) (ψ : Tree) :
    gbe14OwnPrv S (300 * ψ.size + 300 * gpwB a + gbe14OwnDiagCost S)
      (gpwImp (gpwImp (gbe14OwnBox S a (gbe14OwnFix S a ψ)) ψ)
        (gbe14OwnFix S a ψ)) := by
  have hb := gbe14OwnBc_bwd S (gpwN a) (gbe14OwnDiag_run S a ψ)
  have hp := gpwSuf (gbe14OwnProp S) ψ hb
  have hA := gbe14OwnDiagA_size S a ψ
  have hF := gbe14OwnFix_size S a ψ
  have hC := gbe14OwnComputed_size S (gpwN a)
  have hN := gpwN_size a
  refine gbe14OwnPrv_mono ?_ hp
  simp only [gbe14OwnProp,gbe14OwnQ,gbe14OwnComputedQ,gpwEv,Tree.size,Tree.tt,
    gbe14OwnDiagCost]
  omega

/-- **Actual own modal certificates**, suitable for bounded Löb. -/
def gbe14OwnSys (S : Tree) : GpwSys where
  toGpwProp := gbe14OwnProp S
  box := gbe14OwnBox S
  B := gpwB
  B_mono := fun h => gpwB_mono h
  κB := S.size + 8
  szBox := fun k φ => by
    have := gpwN_size k
    simp only [gbe14OwnProp,gbe14OwnBox,gbe14OwnQ,gpwEv,Tree.size,Tree.tt]
    omega
  κN := 6
  nec := by
    intro n k φ h hk
    have := gpwN_size k
    exact gbe14OwnPrv_mono (by (try simp only [gbe14OwnProp]); omega) (gbe14OwnNec_prv h hk)
  κM := 11
  boxMono := by
    intro a b φ h
    have := gpwN_size a
    have := gpwN_size b
    exact gbe14OwnPrv_mono (by (try simp only [gbe14OwnProp]); omega) (gbe14OwnMono_prv S φ h)
  gD := 5
  κDi := 14
  dist := fun a b φ ψ => by
    have := gpwN_size a
    have := gpwN_size b
    have := gpwN_size (a+b+5)
    exact gbe14OwnPrv_mono (by (try simp only [gbe14OwnProp]); omega) (gbe14OwnDist_prv S a b φ ψ)
  gE := fun k => (gpwN k).size + 6
  κE := 6
  gE_le := fun k => by have := gpwN_size k; omega
  κIn := 13
  intNec := fun k φ => by
    have := gpwN_size k
    have := gpwN_size (k+(gpwN k).size+6)
    exact gbe14OwnPrv_mono (by (try simp only [gbe14OwnProp,Nat.add_assoc] at *); omega) (gbe14OwnInner_prv S k φ)
  diag := gbe14OwnFix S
  κL := 1000 + 10 * (S.size + gbe14OwnApplyT.size)
  szDiag := fun a ψ => by
    have hA := gbe14OwnDiagA_size S a ψ
    have hF := gbe14OwnFix_size S a ψ
    have hC := gbe14OwnComputed_size S (gpwN a)
    have hN := gpwN_size a
    simp only [gbe14OwnProp]
    omega
  κDg := gbe14OwnDiagCost S
  diagFwd := gbe14OwnDiagFwd S
  diagBwd := gbe14OwnDiagBwd S

end Gat
end TreeCalculus
