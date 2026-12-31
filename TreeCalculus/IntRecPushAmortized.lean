/-
# Exact repeated-use benefit, including actual reception and preparation

UNCOMPILED draft. This benchmark compares a preinstalled original source
package against receiving, validating, transforming and installing that same
source. Both queries observe the live open binder path and live arithmetic
path. An actual repeated-query tree program includes its loop/output costs.
Preparation P is the cost of an actual receiver execution. Break-even uses
exact executions, not subtraction of independent upper bounds. These are
tree-rule counts, not physical transport/allocation or a universal bound.
-/
import TreeCalculus.IntRecPushProduct

namespace TreeCalculus
open Tree Expr

theorem irpIdC (γ : Tree) : EvalC idT γ γ 4 :=
  .s (.stem _ _) (.leaf _) (.k _ _)

theorem irpThunkC (c γ : Tree) : EvalC (irpThunk c) γ (.fork c γ) 7 :=
  .s (.k _ _) (irpIdC _) (.stem _ _)

theorem irpLamC (c γ : Tree) : EvalC (irpLam c) γ (ircClo c γ) 4 :=
  .s (.k _ _) (.leaf _) (.stem _ _)

theorem irpForceC {c γ r : Tree} {E : Nat} (h : EvalC c γ r E) :
    EvalC irs14Force (.fork c γ) r (E+10) :=
  (EvalC.s (gcFst _ _) (gcSnd _ _) h).cast (by omega)

theorem irpBetaC {a c γ r : Tree} {E : Nat}
    (h : EvalC c (.fork γ (.fork a γ)) r E) :
    EvalC (irpApply (irpLam c) a) γ r (E+15) :=
  (EvalC.s (irpLamC _ _) (irpThunkC _ _)
    (EvalC.s (.k _ _) (.stem _ _) h)).cast (by omega)

theorem irpNatThunkC {op a v r : Tree} {F O : Nat}
    (hf : EvalC irs14Force a v F) (ho : EvalC op v r O) :
    EvalC (irs14NatThunk op) a r (F+O+8) := by
  have hb : EvC (ext ρ0 a)
      (.app (.const op) (.app (.const irs14Force) (.var none))) r (0+(0+0+F)+O) :=
    .app (.const _) (.app (.const _) (.var none) hf) ho
  exact (lam_cost hb).cast (by simp only [overhead]; omega)

theorem irpSuccC {c γ : Tree} {q E : Nat} (h : EvalC c γ (num q) E) :
    EvalC (irpApply (irpK (irs14NatThunk .leaf)) c) γ (num (q+1)) (E+28) :=
  (EvalC.s (.k _ _) (irpThunkC _ _)
    (irpNatThunkC (irpForceC h) (.leaf _))).cast (by omega)

theorem irpPredSuccC {c γ : Tree} {q E : Nat} (h : EvalC c γ (num (q+1)) E) :
    EvalC (irpApply (irpK (irs14NatThunk irs14NatPred)) c) γ (num q) (E+32) :=
  (EvalC.s (.k _ _) (irpThunkC _ _)
    (irpNatThunkC (irpForceC h) (EvalC.tstem (irpIdC _)))).cast (by omega)

theorem irpVarZeroC {a γ r : Tree} {E : Nat} (h : EvalC a γ r E) :
    EvalC (irpVar 0) (.fork γ (.fork a γ)) r (E+18) :=
  (EvalC.s (.k _ _) (gcSnd _ _) (irpForceC h)).cast (by omega)

theorem irpActiveFold_originalC (n : Nat) (γ : Tree) :
    EvalC (irpNatCompile (irpActiveFold n)) γ (num (n+2)) 122 := by
  have ha : EvalC (irpNatCompile (.succ (.pred (.lit (n+1))))) γ (num (n+1)) 61 :=
    (irpSuccC (irpPredSuccC (EvalC.k (num (n+1)) γ))).cast (by omega)
  exact (irpBetaC (irpSuccC (irpVarZeroC ha))).cast (by omega)

theorem irpActiveFold_optimizedC (n : Nat) (γ : Tree) :
    EvalC (irpNatCompile (irpNatFold (irpActiveFold n))) γ (num (n+2)) 62 := by
  have hf : irpNatFold (irpActiveFold n) = .letE (.lit (n+1)) (.succ (.var 0)) := by
    simp [irpActiveFold, irpNatFold, irpNatSucc, irpNatPred]
  rw [hf]
  exact (irpBetaC (irpSuccC (irpVarZeroC (EvalC.k (num (n+1)) γ)))).cast (by omega)

theorem irpCloseOneC {c r : Tree} {E : Nat} (h : ∀ γ, EvalC c γ r E) (v : Nat) (γ : Tree) :
    EvalC (irpCloseCode [v] c) γ r (E+15) := irpBetaC (h _)

theorem irpForkEC {V : Type} {ρ : V → Tree} {a b : Expr V} {x y : Tree} {A B : Nat}
    (ha : EvC ρ a x A) (hb : EvC ρ b y B) :
    EvC ρ (r15CodeForkE a b) (.fork x y) (A+B+2) :=
  gcEvC_cast (.app (.app (.const _) ha (.leaf _)) hb (.stem _ _)) (by omega)

theorem irpThenC {f g x y z : Tree} {G F : Nat}
    (hg : EvalC g x y G) (hf : EvalC f y z F) :
    EvalC (r15CodeThen f g) x z (G+F+8) := by
  have hb : EvC (ext ρ0 x) (.app (.const f) (.app (.const g) (.var none))) z (0+(0+0+G)+F) :=
    .app (.const _) (.app (.const _) (.var none) hg) hf
  exact (lam_cost hb).cast (by simp only [overhead]; omega)

theorem irpProductCodeC (a b γ : Tree) :
    EvalC (irpProductCode a b) γ (.fork (.fork a γ) (.fork b γ)) 19 :=
  .s (.s (.k _ _) (irpThunkC _ _) (.leaf _)) (irpThunkC _ _) (.stem _ _)

theorem irpForcePairC {a b x y : Tree} {A B : Nat}
    (ha : EvalC a .leaf x A) (hb : EvalC b .leaf y B) :
    EvalC irpForcePair (.fork (.fork a .leaf) (.fork b .leaf)) (.fork x y) (A+B+50) := by
  have hl : EvC (ext ρ0 (.fork (.fork a .leaf) (.fork b .leaf)))
      (.app (.const irs14Force) (.app (.const fstT) (.var none))) x (0+(0+0+3)+(A+10)) :=
    .app (.const _) (.app (.const _) (.var none) (gcFst _ _)) (irpForceC ha)
  have hr : EvC (ext ρ0 (.fork (.fork a .leaf) (.fork b .leaf)))
      (.app (.const irs14Force) (.app (.const sndT) (.var none))) y (0+(0+0+6)+(B+10)) :=
    .app (.const _) (.app (.const _) (.var none) (gcSnd _ _)) (irpForceC hb)
  exact (lam_cost (irpForkEC hl hr)).cast
    (by simp only [r15CodeForkE, overhead]; omega)

theorem irpProductQueryC {guard ast a b x y : Tree} {A B : Nat}
    (ha : EvalC a .leaf x A) (hb : EvalC b .leaf y B) :
    EvalC irpProductQuery (.fork guard (.fork ast (irpProductCode a b))) (.fork x y) (A+B+99) :=
  (irpThenC (irpQuery_counted (irpProductCodeC _ _ _)) (irpForcePairC ha hb)).cast (by omega)

def irpRepeatResult : Nat → Tree → Tree
  | 0, _ => .leaf
  | k+1, r => .fork r (irpRepeatResult k r)

def irpRepeatQuery : Nat → Tree → Tree
  | 0, _ => irpK .leaf
  | k+1, q => lam ρ0 (r15CodeForkE (.app (.const q) (.var none))
      (.app (.const (irpRepeatQuery k q)) (.var none)))

/-- Each iteration invokes the actual query and builds one actual result
node. The driver and its output construction add17 per invocation. -/
theorem irpRepeatQueryC {q state r : Tree} {E : Nat} (h : EvalC q state r E) (k : Nat) :
    EvalC (irpRepeatQuery k q) state (irpRepeatResult k r) (1+k*(E+17)) := by
  induction k with
  | zero =>
      simpa only [irpRepeatQuery, irpRepeatResult, irpK, Nat.zero_mul, Nat.add_zero] using
        (EvalC.k .leaf state)
  | succ k ih =>
      have ha : EvC (ext ρ0 state) (.app (.const q) (.var none)) r (0+0+E) :=
        .app (.const _) (.var none) h
      have hb : EvC (ext ρ0 state) (.app (.const (irpRepeatQuery k q)) (.var none))
          (irpRepeatResult k r) (0+0+(1+k*(E+17))) := .app (.const _) (.var none) ih
      exact (lam_cost (irpForkEC ha hb)).cast
        (by simp only [r15CodeForkE, overhead, Nat.add_mul, Nat.one_mul]; omega)

def irpBenefitRaw (n : Nat) : Tree :=
  irs14TmCode (.pair (irpNatSource irpUsedFamily) (irpNatSource (irpActiveFold n)))

def irpBenefitOld (guard : Tree) (n : Nat) : Tree :=
  .fork guard (.fork
    (irs14TmCode (.pair (irpCloseSource [2] (irpNatSource irpUsedFamily))
      (irpCloseSource [2] (irpNatSource (irpActiveFold n)))))
    (irpProductCode (irpCloseCode [2] (irpNatCompile irpUsedFamily))
      (irpCloseCode [2] (irpNatCompile (irpActiveFold n)))))

def irpBenefitNew (guard : Tree) (n : Nat) : Tree :=
  .fork guard (irpProductPacket [2] irpUsedFamily (irpActiveFold n))

/-- P is the actual full receiver cost. Each exact old/new query observes
the same pair (5,n+2), saving60 rules while retaining the live free path. -/
theorem irpOpenBenefit_counts (guard old : Tree) (n : Nat) :
    ∃ P X,
      EvalC irpProductReceiver (.fork (.fork guard old) (.fork (irpEnvBytes [2]) (irpBenefitRaw n)))
        (irpBenefitNew guard n) P ∧
      EvalC irpProductQuery (irpBenefitOld guard n) (.fork (num 5) (num (n+2))) (X+236) ∧
      EvalC irpProductQuery (irpBenefitNew guard n) (.fork (num 5) (num (n+2))) (X+176) := by
  have ha : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have hb : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  obtain ⟨P, hP⟩ := (irpProductReceive_valid guard old [2] irpUsedFamily (irpActiveFold n) ha hb).cost
  have hx : Eval (irpCloseCode [2] (irpNatCompile irpUsedFamily)) .leaf (num 5) :=
    irpCaptured_run [2] irpUsedFamily ha
  obtain ⟨X, hX⟩ := hx.cost
  refine ⟨P, X, hP, ?_, ?_⟩
  · exact (irpProductQueryC hX (irpCloseOneC (irpActiveFold_originalC n) 2 .leaf)).cast (by omega)
  · exact (irpProductQueryC hX (irpCloseOneC (irpActiveFold_optimizedC n) 2 .leaf)).cast (by omega)

/-- Actual repeated-query executions on the original/prepared states. The
strict whole-budget comparison includes reception P and every driver step. -/
theorem irpOpenBenefit_amortized (guard old : Tree) (n : Nat) :
    ∃ P X,
      EvalC irpProductReceiver (.fork (.fork guard old) (.fork (irpEnvBytes [2]) (irpBenefitRaw n)))
        (irpBenefitNew guard n) P ∧
      ∀ k, P < 60*k →
        EvalC (irpRepeatQuery k irpProductQuery) (irpBenefitOld guard n)
          (irpRepeatResult k (.fork (num 5) (num (n+2)))) (1+k*(X+253)) ∧
        EvalC (irpRepeatQuery k irpProductQuery) (irpBenefitNew guard n)
          (irpRepeatResult k (.fork (num 5) (num (n+2)))) (1+k*(X+193)) ∧
        P+(1+k*(X+193)) < 1+k*(X+253) := by
  obtain ⟨P, X, hP, hOld, hNew⟩ := irpOpenBenefit_counts guard old n
  refine ⟨P, X, hP, ?_⟩
  intro k hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using irpRepeatQueryC hOld k
  · simpa only [Nat.add_assoc] using irpRepeatQueryC hNew k
  · have hm : k*(X+253) = k*(X+193)+k*60 := by
      rw [show X+253 = (X+193)+60 by omega, Nat.mul_add]
    omega

end TreeCalculus
