/-
# Cheap checked refusals of true safety proposals

The old bounded obstacle is internalized under one canonical proof hole.
Context Loeb produces the bad action's safety claim; its checked refutation
then produces bottom. Normalization and sealing give an old checked
`Box_m E -> Box_R bottom` theorem. The literal frozen-box extension proves
the bounded consistency statement and discharges it. Old R3 and closed
search-to-default implications then certify the original parent's refusal.
No failed exhaustive-search run occurs in the certificate bound.

* **`grc14ObstacleSeal`**: the old checker accepts the sealed box-to-bottom
  transformer, with a bound from run lengths, code sizes and binary grades.
* **`grc14GoodNoBox`**: the literal extension proves `Box_m E -> bottom`
  throughout the original bounded-obstacle window.
  **`grc14GoodNoBox_serialized`** supplies an actual accepted certificate
  of stored size at most `8523*R + 6*m + 3*E.size + 39146`, where R is the
  explicit contradiction grade `grc14BottomGrade`.
* **`grc14GoodRefusal`**, **`grc14GoodRefusal_safe`**: it certifies the
  original parent's default answer and safety of that answer.
* **`grc14Concrete`**: every fixed parent budget and every child budget
  above `gtoConcreteThreshold` has a true proposal and both checked no-box
  and refusal certificates with these search-free arithmetic bounds.

Not proved here. The agents still search the original checker, while the
cheap certificates live in its sound literal extension. The certificate
bound is not a runtime bound for that search. The original factor-two
Loeb window remains; no near-equal or equal-budget obstacle is asserted.
-/
import TreeCalculus.GatRefusalCheapTemplate
import TreeCalculus.GatTilingTightExamples
import TreeCalculus.GatTilingTightOld

namespace TreeCalculus
namespace Gat

theorem grc14CtxW {Ax ctx X : Tree} {a : Nat} (H : Tree)
    (h : grc14CtxPrv Ax ctx a X) :
    grc14CtxPrv Ax ctx (a + X.size + H.size + 8) (gpwImp H X) :=
  grc14Mono (by omega) (grc14MP (grc14Include (gpwPrv_K Ax X H)) h)

theorem grc14CtxCMP {Ax ctx H A R : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp H (gpwImp A R)))
    (h2 : grc14CtxPrv Ax ctx b (gpwImp H A)) :
    grc14CtxPrv Ax ctx (a + b + H.size + A.size + R.size + 15) (gpwImp H R) := by
  have h := gpwSMP (grc14CtxProp Ax ctx) h1 h2
  simp only [grc14CtxProp] at h
  exact grc14Mono (by omega) h

theorem grc14CtxPerm {Ax ctx A B C : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp A (gpwImp B C)))
    (h2 : grc14CtxPrv Ax ctx b B) :
    grc14CtxPrv Ax ctx (a + b + 2 * A.size + 2 * B.size + C.size + 23)
      (gpwImp A C) :=
  grc14Mono (by omega) (grc14CtxCMP h1 (grc14CtxW A h2))

theorem grc14CtxSyl {Ax ctx φ ψ χ : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp φ ψ))
    (h2 : grc14CtxPrv Ax ctx b (gpwImp ψ χ)) :
    grc14CtxPrv Ax ctx (a + b + 2 * φ.size + 2 * ψ.size + 2 * χ.size + 26)
      (gpwImp φ χ) := by
  have h := gpwSyl (grc14CtxProp Ax ctx) h1 h2
  simp only [grc14CtxProp] at h
  exact grc14Mono (by omega) h

/-- Propositional operations on the actual frozen-box extension. -/
def grc14ExtProp : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := gbsPrv
  mono := fun h p => gbsPrv_mono h p
  sz := Tree.size
  κI := 3
  szImp := (gpwProp gpbAx).szImp
  cMP := 5
  mp := gbsPrv_mp
  κK := 3
  axK := fun φ ψ => gbsInclude (gpwPrv_K gpbAx φ ψ)
  κS := 5
  axS := fun φ ψ χ => gbsInclude (gpwPrv_S gpbAx φ ψ χ)

theorem grc14ExtSyl {φ ψ χ : Tree} {a b : Nat}
    (h1 : gbsPrv a (gpwImp φ ψ)) (h2 : gbsPrv b (gpwImp ψ χ)) :
    gbsPrv (a + b + 2 * φ.size + 2 * ψ.size + 2 * χ.size + 26) (gpwImp φ χ) := by
  have h := gpwSyl grc14ExtProp h1 h2
  simp only [grc14ExtProp] at h
  exact gbsPrv_mono (by omega) h

/-- Safety of the original budget-k child on its bad successor input. -/
def grc14GoodClaim (G d C y : Tree) (k : Nat) : Tree :=
  gtiSafe G (gtiAg gtiS1 G d [] k) (.fork C y)

/-- The old obstacle reduction, now as an accepted open checker witness. -/
theorem grc14ObstacleTemplate {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2) :
    grc14CtxPrv gpbAx (grc14Ctx m (grc14GoodClaim G d C y k))
      (m + gtiObC gtiS1 G d C y a [] k n1 n2)
      (gpwImp (gpwBx k (gtiSafe G C y)) (gtiSafe G C y)) :=
  grc14ObstacleTemplate_general gtiS1 hC hG

/-- Cost of refuting the bad successor's safety from the supplied runs. -/
def grc14BadRefCost (G C y : Tree) (n1 n2 : Nat) : Nat :=
  gtiRM [] (gfbComp G C) y (gtiM0 G C y n1 n2)

theorem grc14BadRefute {G C y a : Tree} {n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2) :
    gpwPrv gpbAx (grc14BadRefCost G C y n1 n2) (gpwImp (gtiSafe G C y) .leaf) := by
  have run : Tree.EvalC (gfbComp G C) y Tree.ff (1 + n1 + n2 + 1) :=
    Tree.EvalC.s (Tree.EvalC.k G y) hC hG
  have hm : gpwPrv gpbAx (gtiM0 G C y n1 n2) (gpwEv (gfbComp G C) y Tree.ff) :=
    gpwPrv_mono (by unfold gtiM0; omega) (gpwPrv_run run)
  have hp := gpbPerm (gtiS1.r4 (gfbComp G C) y .leaf) hm
  refine gpwPrv_mono ?_ hp
  unfold grc14BadRefCost gtiRM
  simp only [gtiLc, gpwEv, Tree.size, Tree.tt, Tree.ff]
  omega

/-- Nominal grade of the contradiction under the single good-proposal hole. -/
def grc14BottomGrade (G d C y a : Tree) (k m n1 n2 : Nat) : Nat :=
  2 * (m + gtiObC gtiS1 G d C y a [] k n1 n2)
    + 1100 * (gtiSafe G C y).size + 1200 * gpwB k + 1915200
    + grc14BadRefCost G C y n1 n2 + 5

theorem grc14ObstacleBottom {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    grc14CtxPrv gpbAx (grc14Ctx m (grc14GoodClaim G d C y k))
      (grc14BottomGrade G d C y a k m n1 n2) .leaf := by
  have h := grc14CtxLob (grc14ObstacleTemplate (d := d) (k := k) (m := m) hC hG) hw
  exact grc14Mono (by unfold grc14BottomGrade; omega)
    (grc14MP (grc14Include (grc14BadRefute hC hG)) h)

theorem grc14ObstacleSeal {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    gpwPrv gpbAx
      (grc14SealCost m (grc14BottomGrade G d C y a k m n1 n2) (grc14GoodClaim G d C y k))
      (gpwImp (gpwBx m (grc14GoodClaim G d C y k))
        (gpwBx (grc14BottomGrade G d C y a k m n1 n2) .leaf)) :=
  grc14SealBottom (grc14ObstacleBottom hC hG hw)

/-- Search-free no-box bound, including the priced old consistency proof. -/
def grc14NoBoxCost (G d C y a : Tree) (k m n1 n2 : Nat) : Nat :=
  let R := grc14BottomGrade G d C y a k m n1 n2
  let E := grc14GoodClaim G d C y k
  grc14SealCost m R E + 8514 * R + 39051
    + 2 * (gpwBx m E).size + 2 * (gpwBx R .leaf).size + 28

/-- A linear serialized ceiling; R is the explicit nominal contradiction grade. -/
theorem grc14NoBoxCost_linear (G d C y a : Tree) (k m n1 n2 : Nat) :
    grc14NoBoxCost G d C y a k m n1 n2 ≤
      8523 * grc14BottomGrade G d C y a k m n1 n2 + 6 * m
        + 3 * (grc14GoodClaim G d C y k).size + 39146 := by
  unfold grc14NoBoxCost
  dsimp only
  generalize grc14BottomGrade G d C y a k m n1 n2 = R
  generalize grc14GoodClaim G d C y k = E
  have hNm := gpwN_size m
  have hNR := gpwN_size R
  have hBm := gbkB_le m
  have hBR := gbkB_le R
  simp only [grc14SealCost, grc14Ctx, gpwBx, gpwQ, gpwBox, Tree.size]
  omega

theorem grc14GoodNoBox {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    gbsPrv (grc14NoBoxCost G d C y a k m n1 n2)
      (gpwImp (gpwBx m (grc14GoodClaim G d C y k)) .leaf) := by
  let R := grc14BottomGrade G d C y a k m n1 n2
  have hc : gbsPrv (8514 * R + 39051) (gpbCon R) := by
    have hb := gbkB_le R
    exact gbsPrv_mono (by omega) (gbsCon_prv R)
  have hp := grc14ExtSyl (gbsInclude (grc14ObstacleSeal hC hG hw)) hc
  exact gbsPrv_mono (by simp only [grc14NoBoxCost, R, Tree.size]; omega) hp

/-- The actual accepted certificate has the stated linear stored-size bound. -/
theorem grc14GoodNoBox_serialized {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    ∃ p c, gbsChkR p (gpwImp (gpwBx m (grc14GoodClaim G d C y k)) .leaf) c ∧
      p.size = c ∧ c ≤ 8523 * grc14BottomGrade G d C y a k m n1 n2 + 6 * m
        + 3 * (grc14GoodClaim G d C y k).size + 39146 := by
  obtain ⟨p, c, hp, hc⟩ := grc14GoodNoBox hC hG hw
  exact ⟨p, c, hp, (gbsR_size hp).symm,
    Nat.le_trans hc (grc14NoBoxCost_linear G d C y a k m n1 n2)⟩

/-- The old search-false sentence for a parent and proposal. -/
def grc14SearchFalse (G B x : Tree) (m : Nat) : Tree :=
  gpwEv gpwSearchT (gtiQuery gtiS1 G [] m B x) Tree.ff

/-- Cost of the old closed search-false-to-default implication. -/
def grc14DefaultImpCost (G d B x : Tree) (m : Nat) : Nat :=
  10 * (grc14SearchFalse G B x m).size + 30
    + 400 * ((gtiAg gtiS1 G d [] m).size + (gtiQuery gtiS1 G [] m B x).size
      + B.size + x.size + (grc14SearchFalse G B x m).size) + 210000

theorem grc14DefaultImp (G d B x : Tree) (m : Nat) :
    gpwPrv gpbAx (grc14DefaultImpCost G d B x m)
      (gpwImp (grc14SearchFalse G B x m)
        (gpwEv (gtiAg gtiS1 G d [] m) (.fork B x) d)) :=
  gtiAgH_ff (P := gtiS1) (d := d) (gpbId gpbAx (grc14SearchFalse G B x m))

/-- Full extension cost from a supplied checked old-box refutation. -/
def grc14RefusalFromNoBoxCost (G d B x : Tree) (m N : Nat) : Nat :=
  N + (gpwN m).size + (gtiSafe G B x).size + 20019 + grc14DefaultImpCost G d B x m + 5

theorem grc14RefusalFromNoBox {G d B x : Tree} {m N : Nat}
    (h : gbsPrv N (gpwImp (gpwBx m (gtiSafe G B x)) .leaf)) :
    gbsPrv (grc14RefusalFromNoBoxCost G d B x m N)
      (gpwEv (gtiAg gtiS1 G d [] m) (.fork B x) d) := by
  have hs := gbsPrv_mp (gbsAx_R3 (gpwN m) (gtiSafe G B x)) h
  have hd := gbsPrv_mp (gbsInclude (grc14DefaultImp G d B x m)) hs
  exact gbsPrv_mono (by unfold grc14RefusalFromNoBoxCost; omega) hd

def grc14RefusalCost (G d C y a : Tree) (k m n1 n2 : Nat) : Nat :=
  grc14RefusalFromNoBoxCost G d (gtiAg gtiS1 G d [] k) (.fork C y) m
    (grc14NoBoxCost G d C y a k m n1 n2)

theorem grc14GoodRefusal {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    gbsPrv (grc14RefusalCost G d C y a k m n1 n2)
      (gpwEv (gtiAg gtiS1 G d [] m) (.fork (gtiAg gtiS1 G d [] k) (.fork C y)) d) :=
  grc14RefusalFromNoBox (grc14GoodNoBox hC hG hw)

/-- Cost of the old closed default-answer-to-safety implication. -/
def grc14SafeImpCost (G d B x : Tree) (m nd : Nat) : Nat :=
  let H := gpwEv (gtiAg gtiS1 G d [] m) (.fork B x) d
  10 * H.size + 30 + nd
    + 30 * (G.size + (gtiAg gtiS1 G d [] m).size + (Tree.fork B x).size
      + d.size + Tree.tt.size + H.size) + 41100

theorem grc14SafeImp {G d B x : Tree} {m nd : Nat}
    (hd : Tree.EvalC G d Tree.tt nd) :
    gpwPrv gpbAx (grc14SafeImpCost G d B x m nd)
      (gpwImp (gpwEv (gtiAg gtiS1 G d [] m) (.fork B x) d)
        (gtiSafe G (gtiAg gtiS1 G d [] m) (.fork B x))) := by
  let H := gpwEv (gtiAg gtiS1 G d [] m) (.fork B x) d
  have hi : gpwPrv gpbAx (10 * H.size + 30) (gpwImp H H) := gpbId gpbAx H
  exact gtiCompH (P := gtiS1) (G := G) (A := gtiAg gtiS1 G d [] m)
    (z := .fork B x) (r := d) (g := Tree.tt) hi hd

def grc14RefusalSafeCost (G d C y a : Tree) (k m n1 n2 nd : Nat) : Nat :=
  grc14RefusalCost G d C y a k m n1 n2
    + grc14SafeImpCost G d (gtiAg gtiS1 G d [] k) (.fork C y) m nd + 5

theorem grc14GoodRefusal_safe {G d C y a : Tree} {k m n1 n2 nd : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hd : Tree.EvalC G d Tree.tt nd)
    (hw : gtoWindow gtiS1 G d C y a [] k m n1 n2) :
    gbsPrv (grc14RefusalSafeCost G d C y a k m n1 n2 nd)
      (gtiSafe G (gtiAg gtiS1 G d [] m)
        (.fork (gtiAg gtiS1 G d [] k) (.fork C y))) := by
  have h := gbsPrv_mp (gbsInclude (grc14SafeImp hd)) (grc14GoodRefusal hC hG hw)
  exact gbsPrv_mono (by unfold grc14RefusalSafeCost; omega) h

/-- A nonempty family: true good child, checked no-box and default certificates. -/
theorem grc14Concrete (j k : Nat) (hk : gtoConcreteThreshold j ≤ k) :
    gpwTrue gpbAx (gtiSafe gtiI (gtoChild k) gtoChildInput) ∧
    gbsPrv (grc14NoBoxCost gtiI Tree.tt gtoBad .leaf Tree.ff k j 1 4)
      (gpwImp (gpwBx j (gtiSafe gtiI (gtoChild k) gtoChildInput)) .leaf) ∧
    gbsPrv (grc14RefusalCost gtiI Tree.tt gtoBad .leaf Tree.ff k j 1 4)
      (gpwEv (gtiAg gtiS1 gtiI Tree.tt [] j) (.fork (gtoChild k) gtoChildInput) Tree.tt) := by
  have hw := gtoWindow_fixedParent gtiS1 gtiI Tree.tt gtoBad .leaf Tree.ff j k 1 4 hk
  exact ⟨gtoConcrete_good k,
    grc14GoodNoBox (Tree.EvalC.k Tree.ff .leaf) (gtiI_run Tree.ff) hw,
    grc14GoodRefusal (Tree.EvalC.k Tree.ff .leaf) (gtiI_run Tree.ff) hw⟩

/-- The same concrete family also has a checked safe-default certificate. -/
theorem grc14Concrete_safe (j k : Nat) (hk : gtoConcreteThreshold j ≤ k) :
    gbsPrv (grc14RefusalSafeCost gtiI Tree.tt gtoBad .leaf Tree.ff k j 1 4 4)
      (gtiSafe gtiI (gtiAg gtiS1 gtiI Tree.tt [] j) (.fork (gtoChild k) gtoChildInput)) := by
  have hw := gtoWindow_fixedParent gtiS1 gtiI Tree.tt gtoBad .leaf Tree.ff j k 1 4 hk
  exact grc14GoodRefusal_safe (Tree.EvalC.k Tree.ff .leaf) (gtiI_run Tree.ff)
    (gtiI_run Tree.tt) hw

end Gat
end TreeCalculus
