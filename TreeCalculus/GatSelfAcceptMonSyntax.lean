/-
# A numeric recognizer for exactly the two-generator monoid term grammar

The recognizer reads the original `ginCodeTm` layout: variables zero/one,
nullary operation one (unit), or binary operation two (multiplication).
Operation arities are checked syntactically, and both children recurse with
smaller fuel. Other numeric inputs are rejected.

* **`gsa14MonTStep_rel`**: the literal syntax-recognizer step preserves the
  same primitive derivable relations as the whole checker.
* **`gsa14MonTOK_typed`**: the actual bounded numeric grammar recognizer is a
  typed Boolean term of `giPres`.

Not proved here. Completeness of this recognizer on original monoid term
codes, the internal flattening decoder, or internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenWhole

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The exact syntax guard, expressed with the original checker algebra. -/
def gsa14MonTStepA (G : GskAlg) (r : G.N → G.B) (t : G.N) : G.B :=
  let op := G.l (G.half t)
  let args := G.r (G.half t)
  G.ite (G.odd t)
    (G.ite (G.eq op (G.num 1)) (G.isZ args)
      (G.ite (G.eq op (G.num 2))
        (gskNand G (G.isZ args)
          (gskNand G (G.isZ (G.tl args))
            (gskAnd G (G.isZ (G.tl (G.tl args)))
              (gskAnd G (r (G.hd args)) (r (G.hd (G.tl args))))))) G.ff))
    (G.ite (G.eq t (G.num 0)) (G.eq (G.num 0) (G.num 0)) (G.eq t (G.num 2)))

/-- Primitive relation preservation for this precise original-code grammar. -/
theorem gsa14MonTStep_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {r : G.N → G.B} {fr : X → C.N → C.B} {t : G.N} {ft : X → C.N}
    (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun x => fr x (fa x))) (ht : R.RN t ft) :
    R.RB (gsa14MonTStepA G r t) (fun x => gsa14MonTStepA C (fr x) (ft x)) := by
  simp only [gsa14MonTStepA, gskAnd, gskNand]
  repeat' (first
    | assumption
    | apply R.ite | apply R.eq | apply R.isZ | apply R.l | apply R.r
    | apply R.half | apply R.tl | apply R.hd | apply R.odd | apply R.num
    | exact R.ff | apply hr)

/-- Fuel-bounded recognition on the exact original natural-number codes. -/
noncomputable def gsa14MonTOKG : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, t => gsa14MonTStepA (gskAlgOf gskNice) (gsa14MonTOKG n) t

/-- The literal internal body, step and complete recognizer. -/
def gsa14MonTBody (g : Tm) : Tm :=
  gsa14MonTStepA (gskAlgT (ginEK g)) (gskApB (ginEK g) (gskChkR g)) (ginEB g)
def gsa14MonTStep (g : Tm) : Tm :=
  Examples.TT.lamTm (ginEH g) (giNatTy (ginEH g)) (ginBo (ginEK g)) (gsa14MonTBody g)
def gsa14MonTOKI (g n t : Tm) : Tm :=
  gskApB g (giRec g (ginNB (giNE g)) (gskChkBase g) (gsa14MonTStep g) n) t

theorem gsa14MonTBody_typed {g : Tm} (hg : GinT g Con) :
    GinT (gsa14MonTBody g) (TmS (ginEK g) (ginBo (ginEK g))) := by
  have hK := ginT_NE (gslT_EH hg)
  exact gsa14MonTStep_rel (gskRelT (ginEK g) hK)
    (fr := fun _ _ => false) (ft := fun _ => (gskAlgOf gskNice).num 0)
    (fun ha => gskT_apB hK (gskT_chkR hg) ha) (gslT_EB hg)

theorem gsa14MonTOK_typed {g n t : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gsa14MonTOKI g n t) (TmS g (ginBo g)) := by
  have hN := ginT_NE hg
  have hH := gslT_EH hg
  have hK := ginT_NE hH
  have hb := ginT_lam hg (ginT_nat hg) (ginT_bool hN) (ginT_false hN)
  have hs := ginT_lam hH (ginT_nat hH) (ginT_bool hK) (gsa14MonTBody_typed hg)
  exact gskT_apB hg (ginT_recC ginNB ginT_NB ginNBSub hg hb hs hn) ht

end Gat
end TreeCalculus
