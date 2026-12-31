/-
What the prepared Löb pipeline can and cannot save in certificate size.
The elimination result concerns a head assumption of one template. It does
not decide reflection for arbitrary proof shapes or the original S1 question.
-/
import TreeCalculus.GatRefusalPushPreparedFamily

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem grpOutput_strict (m k : Nat) (psi h : Tree) :
    h.size < (grpLobOutput m k psi h).size := by
  change grc14DagSize (.old h) < grc14DagSize (grpLobDag m k psi (.old h))
  unfold grpLobDag
  simp only [grc14DagSize_tail, grpSylDag_size]
  omega

theorem grpFamily_no_saving {Ax p psi : Tree} {c : Nat}
    (hp : GpwChkR Ax .leaf p psi c) (m k : Nat) :
    grc14DagTreeCheck Ax p = some psi ∧
    p.size < (grpLobOutput m k psi (grpFamilyH m k psi p)).size := by
  refine ⟨grc14DagTreeCheck_complete (.old hp), Nat.lt_trans ?_ (grpOutput_strict ..)⟩
  rw [grpFamilyH_size]
  omega

/-- Erase an unaffordable assumption and reindex the tail. Templates have
their own context. Both zero encodings of the index must be ruled out. -/
theorem grpDropHead {Ax : Tree} : ∀ {ctx p s : Tree} {c : Nat},
    GpwChkR Ax ctx p s c → ∀ {kN psi hs : Tree},
    ctx = .fork (.fork kN psi) hs → c < gpwVal kN →
    ∃ p', GpwChkR Ax hs p' s c ∧ p'.size ≤ p.size := by
  intro ctx p s c h
  induction h with
  | k => intro _ _ _ _ _; exact ⟨_, .k _ _ _, Nat.le_refl _⟩
  | s => intro _ _ _ _ _; exact ⟨_, .s _ _ _ _, Nat.le_refl _⟩
  | run hr => intro _ _ _ _ _; exact ⟨_, .run hr, Nat.le_refl _⟩
  | bc h₁ h₂ => intro _ _ _ _ _; exact ⟨_, .bc h₁ h₂, Nat.le_refl _⟩
  | ax ha => intro _ _ _ _ _; exact ⟨_, .ax ha, Nat.le_refl _⟩
  | tmpl ht le _ => intro _ _ _ _ _; exact ⟨_, .tmpl ht le, Nat.le_refl _⟩
  | mp _ _ ih₁ ih₂ =>
    intro kN psi hs he lt
    obtain ⟨_, hp, sp⟩ := ih₁ he (by omega)
    obtain ⟨_, hq, sq⟩ := ih₂ he (by omega)
    refine ⟨_, .mp hp hq, ?_⟩
    simp only [gpwPMP, Tree.size]
    omega
  | nec _ le ih =>
    intro kN psi hs he lt
    obtain ⟨_, hp, sp⟩ := ih he (by omega)
    refine ⟨_, .nec hp le, ?_⟩
    simp only [gpwPNec, Tree.size]
    omega
  | @hyp ctx i e hi =>
    intro kN psi hs he lt
    subst ctx
    cases i with
    | leaf =>
      change some (Tree.fork kN psi) = some e at hi
      cases hi
      exact (Nat.lt_irrefl (gpwVal kN) lt).elim
    | fork a b =>
      change some (Tree.fork kN psi) = some e at hi
      cases hi
      exact (Nat.lt_irrefl (gpwVal kN) lt).elim
    | stem i =>
      change gpwNth hs (gpwFuel i) = some e at hi
      refine ⟨_, .hyp hi, ?_⟩
      simp only [gpwPHyp, Tree.size]
      omega

theorem grpTemplate_no_saving {Ax hs jN s p : Tree} {c k : Nat}
    (h : GpwChkR Ax (.fork (.fork (gpwN k) (gpwChain hs (gpwQ jN s))) hs) p s c)
    (hc : c ≤ gpwVal jN) (lt : gpwVal jN < k) (m : Nat) :
    let psi := gpwChain hs (gpwQ jN s)
    let hyp := gpwPSeal (.fork (.fork (gpwN k) psi) hs) jN p
    grc14DagTreeCheck Ax hyp = some (gpwImp (gpwBx k psi) psi) ∧
    ∃ t, gpwChk Ax .leaf t = some (psi, t.size) ∧
      grc14DagTreeCheck Ax t = some psi ∧ t.size < hyp.size ∧
      t.size < (grpLobOutput m k psi hyp).size := by
  intro psi hyp
  have hl : c < gpwVal (gpwN k) := by rw [gpwVal_N]; omega
  obtain ⟨p', hp, sp⟩ := grpDropHead h rfl hl
  have hd : GpwChkR Ax .leaf (gpwPSeal hs jN p') psi _ := .tmpl hp hc
  have he := gpwChk_of_R hd
  rw [gpwR_size hd rfl] at he
  have smaller : (gpwPSeal hs jN p').size < hyp.size := by
    simp only [hyp, gpwPSeal, Tree.size]
    omega
  exact ⟨grc14DagTreeCheck_complete (.old (.tmpl h hc)), _, he,
    grc14DagTreeCheck_complete (.old hd), smaller,
    Nat.lt_trans smaller (grpOutput_strict ..)⟩

/-- A distribution instance generated from two local hypotheses alone. -/
def grpDistCtx (A B a b : Tree) :=
  Tree.fork (.fork a (gpwImp A B)) (.fork (.fork b A) .leaf)
def grpDistGrade (a b : Tree) := gpwVal a + gpwVal b + 5
def grpDistGoal (A B a b : Tree) :=
  gpwChain (grpDistCtx A B a b) (gpwBx (grpDistGrade a b) B)
def grpDistBody := gpwPMP (gpwPHyp (.stem .leaf)) (gpwPHyp (.stem (.stem .leaf)))
def grpDistHyp (A B a b : Tree) (k : Nat) :=
  gpwPSeal (.fork (.fork (gpwN k) (grpDistGoal A B a b)) (grpDistCtx A B a b))
    (gpwN (grpDistGrade a b)) grpDistBody

def grpDistWindow (A B a b : Tree) (m k : Nat) : Prop :=
  grpDistGrade a b < k ∧ (grpDistHyp A B a b k).size ≤ m ∧
    m + 1400*(grpDistGoal A B a b).size + 1600*gpwB k + 40000 ≤ k

theorem grpDistWindow_example :
    grpDistWindow .leaf (.stem .leaf) .leaf .leaf 1000 524288 := by
  unfold grpDistWindow
  decide +kernel

/-- No direct proof is supplied. The same seed runs to acceptance and the
ordinary checker already admits a smaller certificate for its goal. -/
theorem grpDist_prepared (Ax A B a b : Tree) (m k : Nat)
    (hw : grpDistWindow A B a b m k) :
    let psi := grpDistGoal A B a b
    let h := grpDistHyp A B a b k
    let t := grpLobOutput m k psi h
    let seed := grpPreparationSeed (gpwN m) (gpwN k) psi h
    grc14DagTreeCheck Ax t = some psi ∧ t.size ≤ grpLobGrade m k psi ∧
    (∃ d, gpwChk Ax .leaf d = some (psi, d.size) ∧ grc14DagTreeCheck Ax d = some psi ∧
      d.size < h.size ∧ d.size < t.size) ∧
    ∃ np na nv, Tree.EvalC grpPreparer seed (grpLobInput m k psi h) np ∧
      Tree.EvalC grpProducer (grpLobInput m k psi h) t na ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) nv ∧
      Tree.EvalC (grpPreparedPipeline Ax) seed (.stem psi) (np+na+nv+7) := by
  intro psi h t seed
  obtain ⟨lt, hs, win⟩ := hw
  let ctx := Tree.fork (.fork (gpwN k) psi) (grpDistCtx A B a b)
  have hp : GpwChkR Ax ctx (gpwPHyp (.stem .leaf)) (gpwImp A B) (gpwVal a) :=
    .hyp (e := .fork a (gpwImp A B)) rfl
  have hq : GpwChkR Ax ctx (gpwPHyp (.stem (.stem .leaf))) A (gpwVal b) :=
    .hyp (e := .fork b A) rfl
  have hb : GpwChkR Ax ctx grpDistBody B (grpDistGrade a b) := .mp hp hq
  obtain ⟨hh, small⟩ := grpTemplate_no_saving (k := k) (hs := grpDistCtx A B a b)
    (jN := gpwN (grpDistGrade a b)) hb (by rw [gpwVal_N]; exact Nat.le_refl _) (by rw [gpwVal_N]; exact lt) m
  have hr := grpPrepared_sameCertificate (Ax := Ax) (psi := psi) (h := h)
    (mN := gpwN m) (kN := gpwN k) (by rw [gpwVal_N]; exact hh)
    (by rw [gpwVal_N]; exact hs) (by simp only [gpwVal_N]; exact win)
  simp only [gpwVal_N] at hr
  obtain ⟨ht, sz, np, na, nv, prep, _, prod, _, check, _, _, run, _⟩ := hr
  exact ⟨ht, sz, small, np, na, nv, prep, prod, check, run⟩

end TreeCalculus.Gat
