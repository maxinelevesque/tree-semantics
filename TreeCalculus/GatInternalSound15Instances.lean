/-
# Literal checker sentences and internal rejection instances

For every finite ground presentation, actual candidate derivation and
adequate numeric fuel, the schema produces a giPres proof term of
`valid(model, presentation) and checker(fuel, presentation, problem) ->
 Id Nat (interpret left) (interpret right)`. Rejected candidates use the
actual whole-checker computation, not a supplied conclusion. Accepted
candidates use rule induction and the explicit finite axiom-validity guard.

Not proved here. One term quantifying internally over all presentation,
model and candidate codes. The Lean induction of GatInternalSound15 is
not claimed to be that internal recursor. No local/remote compilation is
asserted by these source definitions.
-/
import TreeCalculus.GatInternalSound15
import TreeCalculus.GatSelfAcceptWordImpCalc
import TreeCalculus.GatSelfAcceptWordView

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The actual numeric whole checker, at the same P/J/d as gxCheckT. -/
def r15SoundChecker (g : Tm) (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) : Tm :=
  gskApB g (gskChkI g (giNum g n) (giNum g (gskCodePres P))) (giNum g (gskProb J d))

theorem r15SoundChecker_typed {g : Tm} (hg : GinT g Con)
    (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) :
    GinT (r15SoundChecker g P J d n) (TmS g (ginBo g)) :=
  gskT_apB hg (gskT_chk hg (ginT_num hg n) (ginT_num hg (gskCodePres P)))
    (ginT_num hg (gskProb J d))

theorem r15SoundChecker_compute {g : Tm} (hg : GinT g Con)
    (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    GinE (r15SoundChecker g P J d n) (ginBLit g (check P J d)) (TmS g (ginBo g)) := by
  have hc := r15SoundChecker_typed hg P J d n
  have hS := gsa14IdSub_typed hg
  have e := (gsa14TmId hg (ginT_bool hg) hc).symm.trans
    (gsa14ChkCompute hg hg hS (ginT_num hg n) (ginT_num hg (gskCodePres P))
      (ginT_num hg (gskProb J d))
      (gsa14TmId hg (ginT_nat hg) (ginT_num hg n))
      (gsa14TmId hg (ginT_nat hg) (ginT_num hg (gskCodePres P)))
      (gsa14TmId hg (ginT_nat hg) (ginT_num hg (gskProb J d))))
  rw [gskChk_code P d J n hn] at e
  exact e

def r15SoundGuard (g : Tm) (M env : Nat → Tm) (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) : Tm :=
  gskAnd (gskAlgT g) (r15SoundValid g M env P) (r15SoundChecker g P J d n)

/-- No check-acceptance premise is assumed. Every actual candidate yields
an internal conditional soundness sentence, including rejected candidates. -/
def r15SoundInternalInstance {P : Pres} (hP : r15SoundGround P = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    gsa14NatImp g (r15SoundGuard g M env P (.tmEq Γ t u A) d n)
      (r15SoundEval g M env t) (r15SoundEval g M env u) := by
  have hV := r15SoundValid_typed hg M env hM he P
  have hC := r15SoundChecker_typed hg P (.tmEq Γ t u A) d n
  have hG := gskT_ifB hg hV hC (ginT_false hg)
  cases hc : check P (.tmEq Γ t u A) d with
  | true =>
    let w := r15SoundChecked hP hg M env hM he d hc
    let pre : gsa14MonoWitness g (r15SoundGuard g M env P (.tmEq Γ t u A) d n)
        (r15SoundValid g M env P) :=
      ⟨hG, hV, gsa14AndLeft g (r15SoundValid g M env P) (r15SoundChecker g P (.tmEq Γ t u A) d n),
        gsa14AndLeft_typed hg hV hC⟩
    exact gsa14NatImpPre hg pre w
  | false =>
    have eC := r15SoundChecker_compute hg P (.tmEq Γ t u A) d n hn
    rw [hc] at eC
    let w := gsa14NatImpConvert hg
      (gsa14NatImpFalse hg (r15SoundEval_typed hg M env hM he t) (r15SoundEval_typed hg M env hM he u))
      hC (r15SoundEval_typed hg M env hM he t) (r15SoundEval_typed hg M env hM he u)
      eC.symm (.refl (r15SoundEval_typed hg M env hM he t)) (.refl (r15SoundEval_typed hg M env hM he u))
    let pre : gsa14MonoWitness g (r15SoundGuard g M env P (.tmEq Γ t u A) d n)
        (r15SoundChecker g P (.tmEq Γ t u A) d n) :=
      ⟨hG, hC, gsa14AndRight g (r15SoundValid g M env P) (r15SoundChecker g P (.tmEq Γ t u A) d n),
        gsa14AndRight_typed hg hV hC⟩
    exact gsa14NatImpPre hg pre w

/-- Distinct interpreted numerals turn the actual internal identity
implication into an actual implication to Id Bool false true. -/
def r15SoundReject {g p l r : Tm} (hg : GinT g Con) (w : gsa14NatImp g p l r)
    (a b : Nat) (hne : a ≠ b)
    (el : GinE l (giNum g a) (TmS g (giNatTy g)))
    (er : GinE r (giNum g b) (TmS g (giNatTy g))) : gsa14MonoWitness g p (ginFf g) := by
  let wN := gsa14NatImpConvert hg w w.guard (ginT_num hg a) (ginT_num hg b) (.refl w.guard) el er
  have hP := gsa14Truth_typed hg w.guard
  have hE := ginT_ext hg hP
  have hs := ginT_p hg hP
  have hInput := ginConv hE (ginT_q hg hP) (gsa14Truth_sub hE hg hs w.guard)
  let eRaw := gsa14NatImpApply hE (gsa14NatImpSub hE hg hs wN) hInput
  let eNum := gsa14NatEqConvert hE eRaw (ginT_num hE a) (ginT_num hE b)
    (ginNumSub hE hg hs a) (ginNumSub hE hg hs b)
  let eTest := gsa14NatEqTest hE eNum a
  have eT : GinE (ginEqI (ext g (gsa14Truth g p)) (giNum (ext g (gsa14Truth g p)) a)
      (giNum (ext g (gsa14Truth g p)) a)) (ginTt (ext g (gsa14Truth g p)))
      (TmS (ext g (gsa14Truth g p)) (ginBo (ext g (gsa14Truth g p)))) := by
    simpa [ginBLit] using gsa14EqNum hE a a
  have hba : b ≠ a := fun h => hne h.symm
  have eF : GinE (ginEqI (ext g (gsa14Truth g p)) (giNum (ext g (gsa14Truth g p)) b)
      (giNum (ext g (gsa14Truth g p)) a)) (ginFf (ext g (gsa14Truth g p)))
      (TmS (ext g (gsa14Truth g p)) (ginBo (ext g (gsa14Truth g p)))) := by
    simpa [hba, ginBLit] using gsa14EqNum hE b a
  let eTF := gsa14BoolEqConvert hE eTest (ginT_true hE) (ginT_false hE) eT eF
  let eFalse := gsa14BoolEqSymm hE eTF
  have eTarget := (gsa14Truth_sub hE hg hs (ginT_false hg)).trans
    (gsa14Truth_cong hE (gslS_falseSub hE hg hs))
  exact ⟨w.guard, ginT_false hg,
    gseLamA g (gsa14Truth g p) (gsa14Truth g (ginFf g)) eFalse.term,
    gseT_lamA hg hP (gsa14Truth_typed hg (ginT_false hg)) (ginConv hE eFalse.typed eTarget.symm)⟩

end Gat
end TreeCalculus
