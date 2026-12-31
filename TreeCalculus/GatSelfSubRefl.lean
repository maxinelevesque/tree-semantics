/-
# Reflexivity of the internal code equality, proved inside the theory

The code equality `eq` of `GatSelfCheckSyn` is a double recursion: `eq a`
is `natrec (Π ℕ Bool) base step a` with `base = λ b. isZero b` and
`step = λ b. if isZero b then false else r[p] · pred b`, where `r` is the
previous function, and `eq a b = (eq a) · b`. Here its reflexivity is a
theorem **inside** `giPres`, as one derivable typing judgement:

  **`◇ ⊢ λ n. natrec M (refl true) h n : Π (n : ℕ). Id Bool (eq n n) true`**
  (`gslRefl_typed`)

with the motive `M = Id Bool (eq q q) true` over `◇.ℕ` and the step the
hypothesis `h : M[p]` itself, converted: no `J` is needed, because
`eq (succ m) (succ m)` and `eq m m` are *judgementally* equal. Three facts
make the induction go through, each derived for every context and every
argument, in Lean, from the typing rules of `GatSelfCheckLib`, the steps of
`GatSelfSubStep` and the derived law of application of `GatSelfSub`:

* **substitution commutes with `eq`** (`gslEqSub`):
  `(eq a b)[σ] = eq (a[σ]) (b[σ])`. This is where round 8 stopped: under
  `σ` the recursion of `eq` is stuck at `r[p] · pred b` (`r` a variable). With
  `(t · u)[σ] = t[σ] · u[σ]` (`gslAplSub`) the substitution is pushed through
  the base and the step (`gslBaseSub`, `gslStepSub`) and through `natrec`
  (axiom 82), so `(eq a)[σ] = eq (a[σ])` as functions (`gslFSub`);
* `eq 0 0 = true` (`gslEqZero`), by `natrec` on `0`, β and `isZero 0 = true`;
* `eq (succ m) (succ m) = eq m m` (`gslEqSucc`): `natrec` on `succ m`
  substitutes `⟨⟨m⟩, eq m⟩` into the step, application to `succ m` goes
  through the step's body (`gslStepApp`, again with `gslAplSub`), and
  `isZero (succ m) = false`, `if false … = …`, `r[⟨⟨m⟩, eq m⟩] = eq m`,
  `pred (succ m) = m`.

The types of the induction are then `M[⟨0⟩] = Id Bool true true`,
`M[p] = Id Bool (eq m m) true = M[⇑]` and `M[⟨n⟩] = Id Bool (eq n n) true`
(`gslQ1` … `gslQ4`).

**Internal or not.** The theorem itself is internal: a closed term of a
Π-type of identity types, derivable in `giPres`, so accepted by `check` on
some derivation and by the checker tree (`gslRefl_check`, `gslRefl_gx`). The
reasoning that *finds* its derivation (the lemmas above, quantified over all
contexts and terms) is metatheoretic, in Lean; each lemma's conclusion is a
derivable judgement of `giPres`. Nothing here is about the model.

* `gslT_EH`, `gslT_ER`, `gslT_EB`, `gslT_RP`, `gslT_rec`, `gslT_body`, `gslT_subN`, `gslT_subB`
                                  typing of the parts of `eq`'s step
* `gslBaseSub`, `gslStepSub`, **`gslFSub`**, **`gslEqSub`**   substitution commutes with `eq`
* **`gslStepApp`**                application of the substituted step to `u`
* **`gslEqZero`**, **`gslEqSucc`**   the two computation laws of `eq` on the diagonal
* `gslRT`, `gslRM`, `gslRE`, `gslRH`, `gslRRec`, `gslReflPf`, `gslReflTy`   the motive, the
                                  step context, the induction, the proof term and its type
* `gslRTSub`, `gslRTCong`, `gslQ1` … `gslQ4`   the conversions of the induction
* **`gslRRec_typed`**             `Γ ⊢ natrec M (refl true) h n : Id Bool (eq n n) true`
                                  for every `Γ` and `n : Tm Γ ℕ`
* **`gslRefl_typed`**, `gslRefl_derivable`, `gslRefl_check`, `gslRefl_gx`   the closed
                                  theorem, its derivability, a derivation `check` accepts,
                                  and acceptance by the tree `gxCheckT`

Not proved here. Only reflexivity (`GatSelfEq*` proves the rest): not symmetry, transitivity, or that `eq`
decides the identity type (`Id ℕ a b` from `eq a b = true`, which needs
induction into a Π of identity types and `J` on ℕ). The statement is about
`eq a b` as the macro `ginEqI` applied to terms; that the closed function
`ginEqF2` applied to `n` and `n` is `eq n n` (two β-steps and a substitution)
is not derived. The general equations `eq 0 b = isZero b`,
`eq (succ a) (succ b) = eq a b` and a second internal theorem
(`eq n (succ n) = false`) are in `GatSelfSubNeq`. No internal statement about
unpairing, `nth` or the variable rule.
-/
import TreeCalculus.GatSelfSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n m a b u t X Y G : Tm}

/-! ## Typing of the parts of the step of `eq` -/

theorem gslT_EH (hg : GinT g Con) : GinT (ginEH g) Con := ginT_ext (ginT_NE hg) (ginT_NB (ginT_NE hg))

theorem gslT_ER (hg : GinT g Con) : GinT (ginER g) (TmS (ginEH g) (ginNB (ginEH g))) :=
  ginConv (gslT_EH hg) (ginT_q (ginT_NE hg) (ginT_NB (ginT_NE hg)))
    (ginNBSub (gslT_EH hg) (ginT_NE hg) (ginT_p (ginT_NE hg) (ginT_NB (ginT_NE hg))))

theorem gslT_EB (hg : GinT g Con) : GinT (ginEB g) (TmS (ginEK g) (giNatTy (ginEK g))) :=
  ginT_qN (gslT_EH hg)

theorem gslT_RP (hg : GinT g Con) : GinT (gslRP g) (TmS (ginEK g) (ginNB (ginEK g))) := by
  have hh := gslT_EH hg
  have hk : GinT (ginEK g) Con := ginT_NE hh
  exact ginConv hk (ginT_tmSub hk hh (ginT_NB hh) (gslT_ER hg) (ginT_p hh (ginT_nat hh)))
    (ginNBSub hk hh (ginT_p hh (ginT_nat hh)))

theorem gslT_rec (hg : GinT g Con) : GinT (ginEqRec g) (TmS (ginEK g) (ginBo (ginEK g))) := by
  have hk : GinT (ginEK g) Con := ginT_NE (gslT_EH hg)
  exact ginT_aplC Examples.TT.boolTy ginBoolSub hk (ginT_bool (ginT_NE hk)) (gslT_RP hg)
    (ginT_pred hk (gslT_EB hg))

theorem gslT_body (hg : GinT g Con) : GinT (gslBody g) (TmS (ginEK g) (ginBo (ginEK g))) := by
  have hk : GinT (ginEK g) Con := ginT_NE (gslT_EH hg)
  exact ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hk (ginT_false hk) (gslT_rec hg)
    (ginT_isZero hk (gslT_EB hg))

theorem gslT_subN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (giNatTy d))) : GinT (tmSub g d (giNatTy d) t s) (TmS g (giNatTy g)) :=
  ginConv hg (ginT_tmSub hg hd (ginT_nat hd) ht hs) (ginNatSub hg hd hs)

theorem gslT_subB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (ginBo d))) : GinT (tmSub g d (ginBo d) t s) (TmS g (ginBo g)) :=
  ginConv hg (ginT_tmSub hg hd (ginT_bool hd) ht hs) (ginBoolSub hg hd hs)

/-! ## Substitution commutes with `eq` -/

/-- `(λ b. isZero b)[σ] = λ b. isZero b`. -/
theorem gslBaseSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (ginNB d) (ginEqBase d) s) (ginEqBase g) (TmS g (ginNB g)) := by
  have hgN := ginT_NE hg
  have hdN := ginT_NE hd
  have hl := gslT_LN hg hd hs
  have e1 := gslS_lamSub hg hd hs (ginT_isZero hdN (ginT_qN hd))
  have e2 := gslS_isZeroSub hgN hdN hl (ginT_qN hd)
  have e3 := gslCongIsZero hgN (gslT_subN hgN hdN hl (ginT_qN hd)) (gslS_qLift hg hd hs)
  exact e1.trans (gslCongLam hg (e2.trans e3))

/-- The step of `eq` under the substitution `σ↑↑` of `natrec`'s substitution
law: `step[σ↑↑] = step`. Here the law of application is used, on `r[p] · pred b`. -/
theorem gslStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (ginEH g) (ginEH d) (ginNB (ginEH d)) (ginEqStep d) (gslLL g d s)) (ginEqStep g)
      (TmS (ginEH g) (ginNB (ginEH g))) := by
  have hEHg := gslT_EH hg
  have hEHd := gslT_EH hd
  have hEKg : GinT (ginEK g) Con := ginT_NE hEHg
  have hEKd : GinT (ginEK d) Con := ginT_NE hEHd
  have hρ := gslT_LL hg hd hs
  have hρ' : GinT (gslLN (ginEH g) (ginEH d) (gslLL g d s)) (Sub (ginEK g) (ginEK d)) :=
    gslT_LN hEHg hEHd hρ
  have hEB := gslT_EB hd
  have e1 := gslS_lamSub hEHg hEHd hρ (gslT_body hd)
  have e2 := gslS_ifSub hEKg hEKd hρ' (ginT_false hEKd) (gslT_rec hd) (ginT_isZero hEKd hEB)
  have hbk := gslT_subN hEKg hEKd hρ' hEB
  have r4 := gslS_qLift hEHg hEHd hρ
  have r := (gslAplSubNB hEKg hEKd hρ' (gslT_RP hd) (ginT_pred hEKd hEB)).trans
    (gslCongApl hEKg (gslS_rpSub hg hd hs)
      ((gslS_predSub hEKg hEKd hρ' hEB).trans (gslCongPred hEKg hbk r4))
      (gslT_subN hEKg hEKd hρ' (ginT_pred hEKd hEB)))
  have z := (gslS_isZeroSub hEKg hEKd hρ' hEB).trans (gslCongIsZero hEKg hbk r4)
  have e3 := gslCongIf hEKg (gslS_falseSub hEKg hEKd hρ') r z
    (gslT_subB hEKg hEKd hρ' (ginT_isZero hEKd hEB))
  exact e1.trans (gslCongLam hEHg (e2.trans e3))

/-- **`(eq a)[σ] = eq (a[σ]) : Π ℕ Bool`.** -/
theorem gslFSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginNB d) (ginEqFI d a) s) (ginEqFI g (tmSub g d (giNatTy d) a s)) (TmS g (ginNB g)) := by
  have has := gslT_subN hg hd hs ha
  exact (gslS_recSub hg hd hs (ginT_eqBase hd) (ginT_eqStep hd) ha).trans
    (gslCongRec ginNB ginT_NB ginNBSub hg (gslBaseSub hg hd hs) (gslStepSub hg hd hs) (.refl has) has)

/-- **`(eq a b)[σ] = eq (a[σ]) (b[σ]) : Bool`.** -/
theorem gslEqSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginBo d) (ginEqI d a b) s)
      (ginEqI g (tmSub g d (giNatTy d) a s) (tmSub g d (giNatTy d) b s)) (TmS g (ginBo g)) := by
  have hbs := gslT_subN hg hd hs hb
  exact (gslAplSubNB hg hd hs (ginT_eqF hd ha) hb).trans
    (gslCongApl hg (gslFSub hg hd hs ha) (.refl hbs) hbs)

/-! ## The two computation laws on the diagonal -/

/-- **The substituted step applied to `u`**: for `τ : Sub X (Y.ℕ.NB)`,
`step[τ] · u = if isZero u then false else r[τ] · pred u`. -/
theorem gslStepApp (hX : GinT X Con) (hY : GinT Y Con) (hτ : GinT t (Sub X (ginEH Y)))
    (hu : GinT u (TmS X (giNatTy X))) :
    GinE (Examples.TT.aplTm X (giNatTy X) (ginBo (giNE X)) (tmSub X (ginEH Y) (ginNB (ginEH Y)) (ginEqStep Y) t) u)
      (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X)
        (Examples.TT.aplTm X (giNatTy X) (ginBo (giNE X)) (tmSub X (ginEH Y) (ginNB (ginEH Y)) (ginER Y) t)
          (giPredI X u))
        (giIsZeroI X u)) (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hEH := gslT_EH hY
  have hEK : GinT (ginEK Y) Con := ginT_NE hEH
  have hρ : GinT (gslLN X (ginEH Y) t) (Sub (giNE X) (ginEK Y)) := gslT_LN hX hEH hτ
  have hbody := gslT_body hY
  have hT := gslT_subB hXN hEK hρ hbody
  have e1 := gslS_lamSub hX hEH hτ hbody
  have e2 := gslCongApl hX e1 (.refl hu) hu
  have e3 := ginConvEq hX (ginS_beta hX (ginT_nat hX) (ginT_bool hXN) hT hu)
    (ginBoolSub hX hXN (ginT_sgN hX hu))
  have hκ : GinT (gslKap X Y t u) (Sub X (ginEK Y)) := ginT_comp hX hXN hEK (ginT_sgN hX hu) hρ
  have e4 := gslS_compB hX hEK hρ hbody hu
  have hEB := gslT_EB hY
  have e5 := gslS_ifSub hX hEK hκ (ginT_false hEK) (gslT_rec hY) (ginT_isZero hEK hEB)
  have hbk := gslT_subN hX hEK hκ hEB
  have r4 := gslS_bAt hX hY hτ hu
  have r := (gslAplSubNB hX hEK hκ (gslT_RP hY) (ginT_pred hEK hEB)).trans
    (gslCongApl hX (gslS_rpAt hX hY hτ hu)
      ((gslS_predSub hX hEK hκ hEB).trans (gslCongPred hX hbk r4))
      (gslT_subN hX hEK hκ (ginT_pred hEK hEB)))
  have z := (gslS_isZeroSub hX hEK hκ hEB).trans (gslCongIsZero hX hbk r4)
  have e6 := gslCongIf hX (gslS_falseSub hX hEK hκ) r z (gslT_subB hX hEK hκ (ginT_isZero hEK hEB))
  exact e2.trans (e3.trans (e4.trans (e5.trans e6)))

/-- **`eq 0 0 = true`.** -/
theorem gslEqZero (hg : GinT g Con) : GinE (ginEqI g (giZero g) (giZero g)) (ginTt g) (TmS g (ginBo g)) := by
  have hgN := ginT_NE hg
  have h0 := ginT_zero hg
  have hs0 := ginT_sgN hg h0
  have e1 := gslCongApl hg (gslS_recZero hg (ginT_eqBase hg) (ginT_eqStep hg)) (.refl h0) h0
  have e2 := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hgN) (ginT_isZero hgN (ginT_qN hg)) h0)
    (ginBoolSub hg hgN hs0)
  have e3 := gslS_isZeroSub hg hgN hs0 (ginT_qN hg)
  have e4 := gslCongIsZero hg (gslT_subN hg hgN hs0 (ginT_qN hg)) (ginS_qN hg h0)
  exact e1.trans (e2.trans (e3.trans (e4.trans (gslS_isZeroZero hg))))

/-- **`eq (succ m) (succ m) = eq m m`**, judgementally, for every `m`. -/
theorem gslEqSucc (hX : GinT X Con) (hm : GinT m (TmS X (giNatTy X))) :
    GinE (ginEqI X (giSucc X m) (giSucc X m)) (ginEqI X m m) (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hF := ginT_eqF hX hm
  have hsm := ginT_succ hX hm
  have hτ : GinT (pair X (giNE X) (ginNB (giNE X)) (giSgN X m) (ginEqFI X m)) (Sub X (ginEH X)) :=
    ginT_pair hX hXN (ginT_NB hXN) (ginT_sgN hX hm)
      (ginConv hX hF (.symm (ginNBSub hX hXN (ginT_sgN hX hm))))
  have e1 := gslCongApl hX (gslS_recSucc hX (ginT_eqBase hX) (ginT_eqStep hX) hm) (.refl hsm) hsm
  have e2 := gslStepApp hX hX hτ hsm
  have e3 := gslCongIf hX (.refl (ginT_false hX))
    (gslCongApl hX (gslS_rPair hX hm hF) (gslS_predSucc hX hm) (ginT_pred hX hsm))
    (gslS_isZeroSucc hX hm) (ginT_isZero hX hsm)
  exact e1.trans (e2.trans (e3.trans (gslS_ifFalse hX (ginT_false hX) (ginT_eq hX hm hm))))

end

/-! ## The induction -/

/-- `Id Bool (eq n n) true` over `g`. -/
def gslRT (g n : Tm) : Tm := giIdTy g (ginBo g) (ginEqI g n n) (ginTt g)
/-- The motive `M = Id Bool (eq q q) true` over `Γ.ℕ`. -/
def gslRM (G : Tm) : Tm := gslRT (giNE G) (qS G (giNatTy G))
/-- The step context `Γ.ℕ.M` and its hypothesis `h = q : M[p]`. -/
def gslRE (G : Tm) : Tm := ext (giNE G) (gslRM G)
def gslRH (G : Tm) : Tm := qS (giNE G) (gslRM G)
/-- The induction `natrec M (refl true) h n` over `Γ`. -/
def gslRRec (G n : Tm) : Tm := giRec G (gslRM G) (giRefl G (ginBo G) (ginTt G)) (gslRH G) n
/-- **The proof term** `λ n. natrec M (refl true) h n`, and its type
`Π (n : ℕ). Id Bool (eq n n) true`, over `Γ`. -/
def gslReflPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gslRM G) (gslRRec (giNE G) (qS G (giNatTy G)))
def gslReflTy (G : Tm) : Tm := Examples.TT.piTy G (giNatTy G) (gslRM G)

section
variable {g d s n n' G : Tm}

theorem gslT_RT (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) : GinT (gslRT g n) (Ty g) :=
  ginT_id hg (ginT_bool hg) (ginT_eq hg hn hn) (ginT_true hg)

/-- `(Id Bool (eq n n) true)[σ] = Id Bool (eq n[σ] n[σ]) true`. -/
theorem gslRTSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tySub g d (gslRT d n) s) (gslRT g (tmSub g d (giNatTy d) n s)) (Ty g) :=
  (gslS_idSubBT hg hd hs (ginT_eq hd hn hn)).trans
    (ginCongId hg (ginT_bool hg) (gslEqSub hg hd hs hn hn) (.refl (ginT_true hg)))

theorem gslRTCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n n' (TmS g (giNatTy g))) :
    GinE (gslRT g n) (gslRT g n') (Ty g) :=
  ginCongId hg (ginT_bool hg) (gslCongEq hg hn hn e e) (.refl (ginT_true hg))

/-- `M[⟨n⟩] = Id Bool (eq n n) true`. -/
theorem gslQ2 (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinE (giRecTyN G (gslRM G) n) (gslRT G n) (Ty G) :=
  (gslRTSub hG (ginT_NE hG) (ginT_sgN hG hn) (ginT_qN hG)).trans
    (gslRTCong hG (gslT_subN hG (ginT_NE hG) (ginT_sgN hG hn) (ginT_qN hG)) (ginS_qN hG hn))

/-- `M[⟨0⟩] = Id Bool true true`. -/
theorem gslQ1 (hG : GinT G Con) :
    GinE (giRecTyZ G (gslRM G)) (giIdTy G (ginBo G) (ginTt G) (ginTt G)) (Ty G) :=
  (gslQ2 hG (ginT_zero hG)).trans (ginCongId hG (ginT_bool hG) (gslEqZero hG) (.refl (ginT_true hG)))

theorem gslT_RM (hG : GinT G Con) : GinT (gslRM G) (Ty (giNE G)) := gslT_RT (ginT_NE hG) (ginT_qN hG)

/-- `M[p] = Id Bool (eq m m) true`, the type of the hypothesis, for the predecessor `m = q[p]`. -/
theorem gslQ4 (hG : GinT G Con) :
    GinE (tySub (gslRE G) (giNE G) (gslRM G) (pS (giNE G) (gslRM G)))
      (gslRT (gslRE G) (giPredV G (gslRM G))) (Ty (gslRE G)) :=
  gslRTSub (ginT_ext (ginT_NE hG) (gslT_RM hG)) (ginT_NE hG) (ginT_p (ginT_NE hG) (gslT_RM hG)) (ginT_qN hG)

/-- `M[⇑] = Id Bool (eq (succ m) (succ m)) true = Id Bool (eq m m) true`. -/
theorem gslQ3 (hG : GinT G Con) :
    GinE (giRecTyS G (gslRM G)) (gslRT (gslRE G) (giPredV G (gslRM G))) (Ty (gslRE G)) := by
  have hGN := ginT_NE hG
  have hM := gslT_RM hG
  have hE : GinT (gslRE G) Con := ginT_ext hGN hM
  have hst := ginT_stepS hG hM
  exact (gslRTSub hE hGN hst (ginT_qN hG)).trans
    ((gslRTCong hE (gslT_subN hE hGN hst (ginT_qN hG)) (ginS_qStep hG hM)).trans
      (ginCongId hE (ginT_bool hE) (gslEqSucc hE (ginT_predV hG hM)) (.refl (ginT_true hE))))

/-- **The induction, over any context**: `Γ ⊢ natrec M (refl true) h n : Id Bool (eq n n) true`. -/
theorem gslRRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gslRRec G n) (TmS G (gslRT G n)) := by
  have hGN := ginT_NE hG
  have hM := gslT_RM hG
  have hE : GinT (gslRE G) Con := ginT_ext hGN hM
  have hz : GinT (giRefl G (ginBo G) (ginTt G)) (TmS G (giRecTyZ G (gslRM G))) :=
    ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_true hG)) (.symm (gslQ1 hG))
  have hs : GinT (gslRH G) (TmS (gslRE G) (giRecTyS G (gslRM G))) :=
    ginConv hE (ginConv hE (ginT_q hGN hM) (gslQ4 hG)) (.symm (gslQ3 hG))
  exact ginConv hG (ginT_rec hG hM hz hs hn) (gslQ2 hG hn)

theorem gslReflPf_typedG (hG : GinT G Con) : GinT (gslReflPf G) (TmS G (gslReflTy G)) :=
  ginT_lam hG (ginT_nat hG) (gslT_RM hG) (gslRRec_typed (ginT_NE hG) (ginT_qN hG))

end

/-- **Reflexivity of the code equality, inside the theory**:
`◇ ⊢ λ n. natrec M (refl true) h n : Π (n : ℕ). Id Bool (eq n n) true`. -/
theorem gslRefl_typed :
    GinT (gslReflPf Examples.TT.emp) (TmS Examples.TT.emp (gslReflTy Examples.TT.emp)) :=
  gslReflPf_typedG ginT_emp

def gslReflJ : Judgement := .tm [] (gslReflPf Examples.TT.emp) (TmS Examples.TT.emp (gslReflTy Examples.TT.emp))

theorem gslRefl_derivable : Derivable giPres gslReflJ := gslRefl_typed

/-- So `check` accepts some derivation of it … -/
theorem gslRefl_check : ∃ d, check giPres gslReflJ d = true := check_complete gslRefl_derivable

/-- … and so does the runnable checker tree. -/
theorem gslRefl_gx : ∃ d, Tree.Eval gxCheckT (gtEnc giPres gslReflJ d) Tree.tt := by
  obtain ⟨d, hd⟩ := gslRefl_check
  exact ⟨d, gxCheckT_tt.2 hd⟩

end Gat
end TreeCalculus
