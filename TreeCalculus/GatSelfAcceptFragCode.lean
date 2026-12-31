/-
# The restricted numeric grammar contains the concrete original certificates

The proof-fuel bound is the equation-grammar depth. The separate global
syntax budget bounds every original statement term appearing in the datum.
Neither bound mentions decoded values or flattened-word equality.

* **`gsa14FragValidG_code`**: every computational monoid-fragment datum's
  original `gskCodeD` certificate and original judgement code satisfy the
  exact restricted numeric grammar at sufficient syntactic bounds.
* **`gsa14FragCodeAccept`**: the literal internal numeric grammar recognizer
  accepts that same original encoded problem by actual object computation.

Not proved here. Inversion of arbitrary recognized numeric codes or the
uniform internal soundness theorem for accepted numeric certificates.
-/
import TreeCalculus.GatSelfAcceptFragCompute
import TreeCalculus.GatSelfAcceptFragCases

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14MonDDepth {a b : gsa14MonT} : gsa14MonD a b → Nat
  | .refl _ => 1
  | .symm h => gsa14MonDDepth h + 1
  | .trans _ h1 h2 => max (gsa14MonDDepth h1) (gsa14MonDDepth h2) + 1
  | .mul h1 h2 => max (gsa14MonDDepth h1) (gsa14MonDDepth h2) + 1
  | .unitL _ => 1
  | .unitR _ => 1
  | .assoc _ _ _ => 1

def gsa14MonDWidth {a b : gsa14MonT} : gsa14MonD a b → Nat
  | .refl a => gsa14MonTHt a
  | .symm h => gsa14MonDWidth h
  | .trans _ h1 h2 => max (gsa14MonDWidth h1) (gsa14MonDWidth h2)
  | .mul h1 h2 => max (gsa14MonDWidth h1) (gsa14MonDWidth h2) + 1
  | .unitL a => gsa14MonTHt a + 1
  | .unitR a => gsa14MonTHt a + 1
  | .assoc a b c => max (gsa14MonTHt a) (max (gsa14MonTHt b) (gsa14MonTHt c)) + 2

theorem gsa14MonDWidth_bounds {a b : gsa14MonT} (h : gsa14MonD a b) :
    gsa14MonTHt a ≤ gsa14MonDWidth h ∧ gsa14MonTHt b ≤ gsa14MonDWidth h := by
  induction h <;> simp_all [gsa14MonDWidth, gsa14MonTHt] <;> omega

/-- Literal original certificate codes satisfy the syntax-only grammar. -/
theorem gsa14FragValidG_code {a b : gsa14MonT} (h : gsa14MonD a b) (n m : Nat)
    (hn : gsa14MonDDepth h < n) (hm : gsa14MonDWidth h < m) :
    gsa14FragValidG m n (gskProb
      (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) (gsa14MonDeriv h)) = true := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hWA, hWB⟩ := gsa14MonDWidth_bounds h
    have hTA := gsa14MonTOKG_code a m (Nat.lt_of_le_of_lt hWA hm)
    have hTB := gsa14MonTOKG_code b m (Nat.lt_of_le_of_lt hWB hm)
    change gsa14FragStepA (gskAlgOf gskNice) (gsa14MonTOKG m) (gsa14FragValidG m n)
      (gskProb (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M)
        (gsa14MonDeriv h)) = true
    rw [gsa14FragProblem_code]
    cases h with
    | refl a =>
      simp only [gsa14MonDeriv, gskCodeD]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleRefl]
      simp only [decide_true]
      change (true : Bool) = true
      rfl
    | symm h =>
      have hN : gsa14MonDDepth h < n := by simp only [gsa14MonDDepth] at hn; omega
      have ih := gsa14FragValidG_code h n m hN hm
      simp only [gsa14MonDeriv, gskCodeD]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleSymm]
      rw [gsa14FragProblem_code] at ih
      simpa only [gskAlgOf] using ih
    | trans b h1 h2 =>
      have hN1 : gsa14MonDDepth h1 < n := by simp only [gsa14MonDDepth] at hn; omega
      have hN2 : gsa14MonDDepth h2 < n := by simp only [gsa14MonDDepth] at hn; omega
      have hW1 : gsa14MonDWidth h1 < m := by simp only [gsa14MonDWidth] at hm; omega
      have hW2 : gsa14MonDWidth h2 < m := by simp only [gsa14MonDWidth] at hm; omega
      have ih1 := gsa14FragValidG_code h1 n m hN1 hW1
      have ih2 := gsa14FragValidG_code h2 n m hN2 hW2
      rw [gsa14FragProblem_code] at ih1 ih2
      simp only [gsa14MonDeriv, gskCodeD]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleTrans]
      simp only [gsa14FragAnds, ih1, ih2]
      simp only [gskAnd, gskAlgOf, gskNice_eq, decide_true, Bool.cond_true]
    | mul h1 h2 =>
      have hN1 : gsa14MonDDepth h1 < n := by simp only [gsa14MonDDepth] at hn; omega
      have hN2 : gsa14MonDDepth h2 < n := by simp only [gsa14MonDDepth] at hn; omega
      have hW1 : gsa14MonDWidth h1 < m := by simp only [gsa14MonDWidth] at hm; omega
      have hW2 : gsa14MonDWidth h2 < m := by simp only [gsa14MonDWidth] at hm; omega
      have ih1 := gsa14FragValidG_code h1 n m hN1 hW1
      have ih2 := gsa14FragValidG_code h2 n m hN2 hW2
      rw [gsa14FragProblem_code] at ih1 ih2
      simp only [gsa14MonTerm] at hTA hTB
      simp only [gsa14MonDeriv, gskCodeD, gsa14MonTerm]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleMul, gsa14FragMul_code]
      simp only [gsa14FragAnds, ih1, ih2]
      simp only [gskAnd, gskAlgOf, gskNice_eq, decide_true, Bool.cond_true]
    | unitL a =>
      simp only [gsa14MonTerm] at hTA hTB
      simp only [gsa14MonDeriv, gskCodeD, gsa14MonTerm]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleAx, gsa14FragAx_unitL]
    | unitR a =>
      simp only [gsa14MonTerm] at hTA hTB
      simp only [gsa14MonDeriv, gskCodeD, gsa14MonTerm]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleAx, gsa14FragAx_unitR]
    | assoc a b c =>
      have hAB : gsa14MonTHt (.mul a b) < m := by simp only [gsa14MonTHt, gsa14MonDWidth] at *; omega
      have hBC : gsa14MonTHt (.mul b c) < m := by simp only [gsa14MonTHt, gsa14MonDWidth] at *; omega
      have eAB := gsa14MonTOKG_code (.mul a b) m hAB
      have eBC := gsa14MonTOKG_code (.mul b c) m hBC
      simp only [gsa14MonTerm] at eAB eBC
      simp only [gsa14MonTerm] at hTA hTB
      simp only [gsa14MonDeriv, gskCodeD, gsa14MonTerm]
      rw [gsa14FragStepProblem _ _ _ _ _ _ hTA hTB, gsa14FragRuleAx,
        gsa14FragAx_assoc _ _ _ _ _ eAB eBC]

termination_by n

/-- The literal numeric grammar accepts this very original coded problem. -/
theorem gsa14FragCodeAccept {a b : gsa14MonT} (h : gsa14MonD a b) (n m : Nat)
    (hn : gsa14MonDDepth h < n) (hm : gsa14MonDWidth h < m) :
    GinE (gsa14FragValidI Examples.TT.emp (giNum Examples.TT.emp n) (giNum Examples.TT.emp m)
      (giNum Examples.TT.emp (gskProb
        (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) (gsa14MonDeriv h))))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hg := ginT_emp
  have hN := ginT_num hg n
  have hM := ginT_num hg m
  have hX := ginT_num hg (gskProb
    (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) (gsa14MonDeriv h))
  have e := gsa14FragCompute hg hg (gsa14IdSub_typed hg) hN hM hX
    (gsa14TmId hg (ginT_nat hg) hN) (gsa14TmId hg (ginT_nat hg) hM) (gsa14TmId hg (ginT_nat hg) hX)
  rw [gsa14FragValidG_code h n m hn hm] at e
  exact (gsa14TmId hg (ginT_bool hg) (gsa14FragValid_typed hg hN hM hX)).symm.trans e

end Gat
end TreeCalculus
