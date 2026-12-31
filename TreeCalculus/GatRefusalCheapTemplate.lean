/-
# A scheme-parametric checked obstacle template

The old obstacle reduction is constructed under one accepted proof hole,
before any concrete scheme is substituted. Keeping the scheme parameter
opaque also keeps the large closed search/axiom trees out of size-reduction
tactics.

* **`grc14ObstacleTemplate_general`**: supplied bad-action runs give an
  actual `GpwChkR` witness of `Box_k phi -> phi` under the sole hypothesis
  that the budget-k child's safety has a proof of grade m. Its nominal
  budget is exactly the old `m+gtiObC` ceiling at empty levels.

Not proved here. No level with unproved semantic hypotheses is used. The
single hole is not assumed to have a closed proof. Sealing, consistency
discharge and the concrete true-refusal theorem remain in their own module.
-/
import TreeCalculus.GatRefusalCheapCtx
import TreeCalculus.GatTilingObst

namespace TreeCalculus
namespace Gat

theorem grc14TemplateW {Ax ctx X : Tree} {a : Nat} (H : Tree)
    (h : grc14CtxPrv Ax ctx a X) :
    grc14CtxPrv Ax ctx (a + X.size + H.size + 8) (gpwImp H X) :=
  grc14Mono (by omega) (grc14MP (grc14Include (gpwPrv_K Ax X H)) h)

theorem grc14TemplateCMP {Ax ctx H A R : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp H (gpwImp A R)))
    (h2 : grc14CtxPrv Ax ctx b (gpwImp H A)) :
    grc14CtxPrv Ax ctx (a + b + H.size + A.size + R.size + 15) (gpwImp H R) := by
  have h := gpwSMP (grc14CtxProp Ax ctx) h1 h2
  simp only [grc14CtxProp] at h
  exact grc14Mono (by omega) h

theorem grc14TemplatePerm {Ax ctx A B C : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp A (gpwImp B C)))
    (h2 : grc14CtxPrv Ax ctx b B) :
    grc14CtxPrv Ax ctx (a + b + 2 * A.size + 2 * B.size + C.size + 23)
      (gpwImp A C) :=
  grc14Mono (by omega) (grc14TemplateCMP h1 (grc14TemplateW A h2))

theorem grc14TemplateSyl {Ax ctx φ ψ χ : Tree} {a b : Nat}
    (h1 : grc14CtxPrv Ax ctx a (gpwImp φ ψ))
    (h2 : grc14CtxPrv Ax ctx b (gpwImp ψ χ)) :
    grc14CtxPrv Ax ctx (a + b + 2 * φ.size + 2 * ψ.size + 2 * χ.size + 26)
      (gpwImp φ χ) := by
  have h := gpwSyl (grc14CtxProp Ax ctx) h1 h2
  simp only [grc14CtxProp] at h
  exact grc14Mono (by omega) h

theorem grc14ObstacleTemplate_general (P : GtiSch) {G d C y a : Tree} {k m n1 n2 : Nat}
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2) :
    grc14CtxPrv P.Ax (grc14Ctx m (gtiSafe G (gtiAg P G d [] k) (.fork C y)))
      (m + gtiObC P G d C y a [] k n1 n2)
      (gpwImp (gpwBx k (gtiSafe G C y)) (gtiSafe G C y)) := by
  have T0 : gpwPrv P.Ax _ (gpwImp (gpwBx k (gtiSafe G C y))
      (gpwEv gpwSearchT (gtiQuery P G [] k C y) Tree.tt)) :=
    P.r1 (gpwN k) (gtiSafe G C y)
  have T1 := gtiAgH_tt (P := P) (d := d) T0
    (gtiRunH (P := P) (gpwBx k (gtiSafe G C y)) hC)
  have T2 := gtiCompH (P := P) T1 hG
  have R4 := P.r4 (gfbComp G (gtiAg P G d [] k)) (.fork C y) (gtiSafe G C y)
  have T3 := gtiExch (P := P) R4
  have T5 := grc14TemplatePerm (grc14Include T3)
    (grc14Hole P.Ax m (gtiSafe G (gtiAg P G d [] k) (.fork C y)))
  have T6 := grc14TemplateSyl (grc14Include T2) T5
  have hA := gtiAg_size P G d [] k
  have hQs := gtiQ_size_ge P G [] k
  have hq := gtiQuery_size P G [] k C y
  refine grc14Mono ?_ T6
  unfold gtiObC
  simp only [gtiLc, gtiWrap, gtiSafe, gfbComp, gpwBx, gpwQ, gpwBox,
    gpwEv, Tree.size, Tree.tt, Tree.ff] at hq ⊢
  omega

end Gat
end TreeCalculus
