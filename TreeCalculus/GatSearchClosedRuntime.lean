/-
# Target-independent charging for the original acceptance test

The checker constructs its conclusion before equality examines the search
query. Equality is charged to that produced conclusion, and the separate
grade comparison is charged to both numeral representations. Thus these
bounds are independent of the size of the target sentence.

* **`gsc14Check_output_cost`** obtains a checker output-size envelope from
  a supplied numerical first-order cost ceiling.
* **`gsc14Acceptance`** bounds the actual original acceptance test with no
  occurrence of target size in its ceiling.

Not proved here. The numerical checker ceiling is an explicit hypothesis in
this module; an unconditional size-only search bound must supply it.
-/
import TreeCalculus.GatSearchClosedArith

namespace TreeCalculus
namespace Gat

/-- Fixed code size, independent of every search input. -/
def gsc14CheckerCode : Nat := (Tree.fxEntry gpwProg 10).size

theorem gsc14Check_output_cost (Ax ctx t : Tree) :
    (gpwChkT Ax ctx t).size ≤
      (gsc14CheckerCode+Ax.size+ctx.size+t.size+2)*
        2^(437*gsuChkCost Ax ctx t+18) := by
  obtain ⟨k, w, hc, hk⟩ := (gsuChk_cost Ax ctx t).toRunC
  have hv : Tree.gcVarsLe 30 gpwChkF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 10) (body := gpwChkF) rfl hc
  have hs := gsuEval_size he
  have hmul := Nat.mul_le_mul_left 437 hk
  have hcost : w+18 ≤ 437*gsuChkCost Ax ctx t+18 := by omega
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hcost
  have hm := Nat.mul_le_mul_left
    ((Tree.fxEntry gpwProg 10).size+(.fork Ax (.fork ctx t) : Tree).size) hpow
  have heq : (Tree.fxEntry gpwProg 10).size+(.fork Ax (.fork ctx t) : Tree).size =
      gsc14CheckerCode+Ax.size+ctx.size+t.size+2 := by
    simp only [gsc14CheckerCode,Tree.size]
    omega
  rw [heq] at hs hm
  exact Nat.le_trans hs hm

def gsc14AcceptanceCost (Z R C : Nat) : Nat := C+40*R+2000*(R+Z+1)+10000

theorem gsc14Acceptance (Ax kN t s : Tree) (Z R C : Nat)
    (hz : kN.size ≤ Z) (hr : (gpwChkT Ax .leaf t).size ≤ R)
    (hc : gsuChkCost Ax .leaf t ≤ C) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) (gsc14AcceptanceCost Z R C) := by
  have ic := Tree.gcRunLe.weaken (gsuChk_cost Ax .leaf t) hc
  rcases gpwChkT_shape Ax .leaf t with h | ⟨s1, c, h⟩
  · rw [h] at ic
    simp only [gpwAccB, h, gsc14AcceptanceCost]
    gc_run
  · rw [h] at ic
    rw [h] at hr
    have ie := gsc14Eq_first s1 s
    have il := (gsuLL_cost c kN).1
    have hl := gsc14LL_cost_size c kN
    simp only [gsc14Sz] at ie
    have he : 40*s1.size ≤ 40*R := by simp only [Tree.size] at hr; omega
    have hll : gsuLLCost c kN ≤ 2000*(R+Z+1) := by
      simp only [Tree.size] at hr
      omega
    have ie' := Tree.gcRunLe.weaken ie he
    have il' := Tree.gcRunLe.weaken il hll
    by_cases hs : s1 = s
    · rw [decide_eq_true hs] at ie'
      simp only [gpwAccB, h, decide_eq_true hs, Bool.true_and, gsc14AcceptanceCost]
      gc_run
    · rw [decide_eq_false hs] at ie'
      simp only [gpwAccB, h, decide_eq_false hs, Bool.false_and, gsc14AcceptanceCost]
      gc_run

end Gat
end TreeCalculus
