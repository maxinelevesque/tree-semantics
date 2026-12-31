/-
# The checker as a term, stage 3: it is well typed in `giPres`

Typing derivations, in the type theory `giPres` itself, of the terms of
`GatSelfKernelSyn`. The pieces are typed over an arbitrary context `g` from the
typing rules of `GatSelfCheckLib` and `GatSelfCheckTyped`; the step of the
checker, an expression of 21 cases over the algebra of terms, is typed once,
by the generic argument `gskStepA_rel` of `GatSelfKernelCode` applied to the
relation "is a term of `ℕ` (of `Bool`) over `h`" (`gskRelT`). One new
substitution law is needed, `(Π ℕ ℕ)[σ] = Π ℕ ℕ`, found by the rewriting
elaborator over variables and checked by `check` in the kernel (`gskNNSubJ_check`),
as `GatSelfCheckLib` does for `Π ℕ Bool`.

* `gskNNSubJ_check`, `gskNNSub`   `(Π ℕ ℕ)[σ] = Π ℕ ℕ`
* `gskT_wk`, `gskT_ifN`, `gskT_ifB`, `gskT_apN`, `gskT_apB`, `gskT_L`, `gskT_R`, `gskT_tri`,
  `gskT_pair`, `gskT_half`        the small pieces
* **`gskT_subLc`**, `gskT_subT`, `gskT_subS`, **`gskT_app`**   substitution and appending on
                                  codes, `natrec`s into `Π ℕ ℕ`, are terms of `ℕ`
* **`gskRelT`**                   typing as a relation preserved by every operation
* **`gskT_chk`**                  `Γ ⊢ chk n p : Π ℕ Bool` for every context and all `n p : ℕ`
* **`gskChkF_typed`**             **`◇ ⊢ λ n p x. chk n p · x : Π ℕ (Π ℕ (Π ℕ Bool))`**:
                                  the checker of every GAT is a closed term of the theory

Not proved here. Equations: typing only. The meaning of the term is in
`GatSelfKernelModel`.
-/
import TreeCalculus.GatSelfCheckTyped
import TreeCalculus.GatSelfKernelSyn

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `(Π ℕ ℕ)[σ] = Π ℕ ℕ`, over variables. -/
def gskNNSubJ : Judgement :=
  .tmEq ginSubCtx (tySub (v 0) (v 1) (gskNN (v 1)) (v 2)) (gskNN (v 0)) (Ty (v 0))
theorem gskNNSubJ_check :
    check giPres gskNNSubJ
      (ttEq giCfg ginSubCtx (tySub (v 0) (v 1) (gskNN (v 1)) (v 2)) (gskNN (v 0)) (Ty (v 0))) =
      true := by
  decide +kernel

section
variable {g d s a b c h k l n t u x y f p : Tm}

theorem gskNNSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (gskNN d) s) (gskNN g) (Ty g) :=
  ginInst (check_sound _ gskNNSubJ_check) trivial [g, d, s]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gskT_NN (hg : GinT g Con) : GinT (gskNN g) (Ty g) :=
  ginT_pi hg (ginT_nat hg) (ginT_nat (ginT_NE hg))

theorem gskT_wk (hg : GinT g Con) (ha : GinT a (Ty g)) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gskWk g a t) (TmS (ext g a) (giNatTy (ext g a))) :=
  ginConv (ginT_ext hg ha) (ginT_tmSub (ginT_ext hg ha) hg (ginT_nat hg) ht (ginT_p hg ha))
    (ginNatSub (ginT_ext hg ha) hg (ginT_p hg ha))

theorem gskT_ifN (hg : GinT g Con) (hb : GinT b (TmS g (Examples.TT.boolTy g)))
    (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinT (gskIfN g b x y) (TmS g (giNatTy g)) :=
  ginT_ifC giNatTy ginT_nat ginNatSub hg hx hy hb

theorem gskT_ifB (hg : GinT g Con) (hb : GinT b (TmS g (Examples.TT.boolTy g)))
    (hx : GinT x (TmS g (Examples.TT.boolTy g))) (hy : GinT y (TmS g (Examples.TT.boolTy g))) :
    GinT (gskIfB g b x y) (TmS g (Examples.TT.boolTy g)) :=
  ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hg hx hy hb

theorem gskT_apN (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hu : GinT u (TmS g (giNatTy g))) : GinT (gskApN g f u) (TmS g (giNatTy g)) :=
  ginT_aplC giNatTy ginNatSub hg (ginT_nat (ginT_NE hg)) hf hu

theorem gskT_apB (hg : GinT g Con) (hf : GinT f (TmS g (ginNB g)))
    (hu : GinT u (TmS g (giNatTy g))) : GinT (gskApB g f u) (TmS g (Examples.TT.boolTy g)) :=
  ginT_aplC Examples.TT.boolTy ginBoolSub hg (ginT_bool (ginT_NE hg)) hf hu

theorem gskT_L (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) :
    GinT (gskLI g a) (TmS g (giNatTy g)) := ginT_fstN hg (ginT_unpair hg ha)
theorem gskT_R (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) :
    GinT (gskRI g a) (TmS g (giNatTy g)) := ginT_sndN hg (ginT_unpair hg ha)

theorem gskT_tri (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gskTriI g n) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg (ginT_zero hg)
    (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_add (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg))
      (ginT_predV hg (ginT_nat (ginT_NE hg))))) hn

theorem gskT_pair (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) : GinT (gskPairI g a b) (TmS g (giNatTy g)) :=
  ginT_add hg (gskT_tri hg (ginT_add hg ha hb)) hb

theorem gskT_half (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gskHalfI g n) (TmS g (giNatTy g)) := by
  have hE : GinT (giStepE g (giMotN g)) Con := ginT_NE (ginT_NE hg)
  have hm := ginT_predV hg (ginT_nat (ginT_NE hg))
  have hr : GinT (giRV g (giMotN g)) (TmS (giStepE g (giMotN g)) (giNatTy (giStepE g (giMotN g)))) :=
    ginT_qN (ginT_NE hg)
  exact ginT_recC giNatTy ginT_nat ginNatSub hg (ginT_zero hg)
    (gskT_ifN hE (ginT_odd hE hm) (ginT_succ hE hr) hr) hn

/-! ## Recursions into `Π ℕ ℕ` -/

theorem gskT_H (hg : GinT g Con) : GinT (gskH g) Con := ginT_ext (ginT_NE hg) (gskT_NN (ginT_NE hg))
theorem gskT_K (hg : GinT g Con) : GinT (gskK g) Con := ginT_NE (gskT_H hg)

theorem gskT_Lv (hg : GinT g Con) : GinT (gskLv g) (TmS (gskK g) (giNatTy (gskK g))) :=
  ginT_qN (gskT_H hg)

theorem gskT_Rv (hg : GinT g Con) : GinT (gskRv g) (TmS (gskK g) (gskNN (gskK g))) := by
  have hgN := ginT_NE hg
  have hH := gskT_H hg
  have hr : GinT (qS (giNE g) (gskNN (giNE g))) (TmS (gskH g) (gskNN (gskH g))) :=
    ginConv hH (ginT_q hgN (gskT_NN hgN)) (gskNNSub hH hgN (ginT_p hgN (gskT_NN hgN)))
  exact ginConv (gskT_K hg) (ginT_tmSub (gskT_K hg) hH (gskT_NN hH) hr (ginT_p hH (ginT_nat hH)))
    (gskNNSub (gskT_K hg) hH (ginT_p hH (ginT_nat hH)))

theorem gskT_Up (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gskUp g t) (TmS (gskK g) (giNatTy (gskK g))) :=
  gskT_wk (gskT_H hg) (ginT_nat (gskT_H hg))
    (gskT_wk (ginT_NE hg) (gskT_NN (ginT_NE hg)) (gskT_wk hg (ginT_nat hg) ht))

theorem gskT_baseN (hg : GinT g Con) : GinT (gskBaseN g) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (ginT_zero (ginT_NE hg))

theorem gskT_subHd (hk : GinT k Con) (hs : GinT s (TmS k (giNatTy k)))
    (hr : GinT f (TmS k (gskNN k))) (ht : GinT t (TmS k (giNatTy k))) :
    GinT (gskSubHdI k s f t) (TmS k (giNatTy k)) :=
  gskT_ifN hk (ginT_odd hk ht)
    (ginT_succ hk (ginT_dbl hk (gskT_pair hk (gskT_L hk (gskT_half hk ht))
      (gskT_apN hk hr (gskT_R hk (gskT_half hk ht))))))
    (gskT_ifN hk (ginT_isZero hk (ginT_drop hk hs (gskT_half hk ht))) (ginT_dbl hk (gskT_half hk ht))
      (ginT_nth hk hs (gskT_half hk ht)))

theorem gskT_subBody (hk : GinT k Con) (hs : GinT s (TmS k (giNatTy k)))
    (hr : GinT f (TmS k (gskNN k))) (hl : GinT l (TmS k (giNatTy k))) :
    GinT (gskSubBody k s f l) (TmS k (giNatTy k)) :=
  gskT_ifN hk (ginT_isZero hk hl) (ginT_zero hk)
    (ginT_succ hk (gskT_pair hk (gskT_subHd hk hs hr (ginT_hd hk hl)) (gskT_apN hk hr (ginT_tl hk hl))))

/-- **Substitution in a coded list is a term of `ℕ`.** -/
theorem gskT_subLc (hg : GinT g Con) (hs : GinT s (TmS g (giNatTy g)))
    (hl : GinT l (TmS g (giNatTy g))) : GinT (gskSubLcI g s l) (TmS g (giNatTy g)) := by
  have hH := gskT_H hg
  have hst : GinT (gskSubStep g s) (TmS (gskH g) (gskNN (gskH g))) :=
    ginT_lam hH (ginT_nat hH) (ginT_nat (gskT_K hg))
      (gskT_subBody (gskT_K hg) (gskT_Up hg hs) (gskT_Rv hg) (gskT_Lv hg))
  exact gskT_apN hg
    (ginT_recC gskNN gskT_NN gskNNSub hg (gskT_baseN hg) hst (ginT_succ hg hl)) hl

theorem gskT_subT (hg : GinT g Con) (hs : GinT s (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) : GinT (gskSubTI g s t) (TmS g (giNatTy g)) :=
  ginT_hd hg (gskT_subLc hg hs (ginT_succ hg (gskT_pair hg ht (ginT_zero hg))))

theorem gskT_subS (hg : GinT g Con) (hs : GinT s (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) : GinT (gskSubSI g s a) (TmS g (giNatTy g)) :=
  gskT_pair hg (gskT_L hg ha) (gskT_subLc hg hs (gskT_R hg ha))

/-- **Appending is a term of `ℕ`.** -/
theorem gskT_app (hg : GinT g Con) (hl : GinT l (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) : GinT (gskAppI g l a) (TmS g (giNatTy g)) := by
  have hH := gskT_H hg
  have hk := gskT_K hg
  have hr := gskT_Rv hg
  have hlv := gskT_Lv hg
  have hst : GinT (gskAppStep g a) (TmS (gskH g) (gskNN (gskH g))) :=
    ginT_lam hH (ginT_nat hH) (ginT_nat hk)
      (gskT_ifN hk (ginT_isZero hk hlv)
        (ginT_succ hk (gskT_pair hk (gskT_Up hg ha) (ginT_zero hk)))
        (ginT_succ hk (gskT_pair hk (ginT_hd hk hlv) (gskT_apN hk hr (ginT_tl hk hlv)))))
  exact gskT_apN hg
    (ginT_recC gskNN gskT_NN gskNNSub hg (gskT_baseN hg) hst (ginT_succ hg hl)) hl

end

/-! ## The step, typed once for all its cases -/

/-- **Typing as a relation**: terms of `ℕ` and of `Bool` over `h` are closed under
every operation of the algebra `gskAlgT h`. -/
def gskRelT (h : Tm) (hh : GinT h Con) : GskRel (gskAlgT h) (gskAlgOf gskNice) Unit where
  RN t _ := GinT t (TmS h (giNatTy h))
  RB t _ := GinT t (TmS h (Examples.TT.boolTy h))
  eq ha hb := ginT_eq hh ha hb
  isZ ha := ginT_isZero hh ha
  l ha := gskT_L hh ha
  r ha := gskT_R hh ha
  pair ha hb := gskT_pair hh ha hb
  hd ha := ginT_hd hh ha
  tl ha := ginT_tl hh ha
  drop ha hb := ginT_drop hh ha hb
  nth ha hb := ginT_nth hh ha hb
  odd ha := ginT_odd hh ha
  half ha := gskT_half hh ha
  num k := ginT_num hh k
  subS ha hb := gskT_subS hh ha hb
  subT ha hb := gskT_subT hh ha hb
  app ha hb := gskT_app hh ha hb
  ite ha hb hc := gskT_ifB hh ha hb hc
  ff := ginT_false hh

section
variable {g n p : Tm}

theorem gskT_chkR (hg : GinT g Con) : GinT (gskChkR g) (TmS (ginEK g) (ginNB (ginEK g))) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hr : GinT (ginER g) (TmS (ginEH g) (ginNB (ginEH g))) :=
    ginConv hh (ginT_q hgN (ginT_NB hgN)) (ginNBSub hh hgN (ginT_p hgN (ginT_NB hgN)))
  exact ginConv hk (ginT_tmSub hk hh (ginT_NB hh) hr (ginT_p hh (ginT_nat hh)))
    (ginNBSub hk hh (ginT_p hh (ginT_nat hh)))

theorem gskT_chkP (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g))) :
    GinT (gskChkP g p) (TmS (ginEK g) (giNatTy (ginEK g))) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  exact gskT_wk hh (ginT_nat hh) (gskT_wk hgN (ginT_NB hgN) (gskT_wk hg (ginT_nat hg) hp))

/-- **The body of the step is a term of `Bool`**: the 21 cases at once. -/
theorem gskT_chkBody (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g))) :
    GinT (gskChkBody g p) (TmS (ginEK g) (Examples.TT.boolTy (ginEK g))) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hx : GinT (ginEB g) (TmS (ginEK g) (giNatTy (ginEK g))) := ginT_qN hh
  exact gskStepA_rel (gskRelT (ginEK g) hk) (fp := fun _ => (gskAlgOf gskNice).num 0)
    (fx := fun _ => (gskAlgOf gskNice).num 0) (fr := fun _ _ => (gskAlgOf gskNice).ff) (gskT_chkP hg hp) (fun ha => gskT_apB hk (gskT_chkR hg) ha) hx

/-- **The checker with fuel is a function `Π ℕ Bool`**, over every context. -/
theorem gskT_chk (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hp : GinT p (TmS g (giNatTy g))) : GinT (gskChkI g n p) (TmS g (ginNB g)) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hb : GinT (gskChkBase g) (TmS g (ginNB g)) :=
    ginT_lam hg (ginT_nat hg) (ginT_bool hgN) (ginT_false hgN)
  have hs : GinT (gskChkStep g p) (TmS (ginEH g) (ginNB (ginEH g))) :=
    ginT_lam hh (ginT_nat hh) (ginT_bool hk) (gskT_chkBody hg hp)
  exact ginT_recC ginNB ginT_NB ginNBSub hg hb hs hn

end

/-- **The checker is a closed term of the theory**:
`◇ ⊢ λ n p x. chk n p · x : Π ℕ (Π ℕ (Π ℕ Bool))`. -/
theorem gskChkF_typed : GinT gskChkF (TmS Examples.TT.emp ginVarTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) ginT_NNB2
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) ginT_NNB3
      (ginT_lam ginT_G2 (ginT_nat ginT_G2) (ginT_bool ginT_G3)
        (gskT_apB ginT_G3 (gskT_chk ginT_G3 ginT_V3a ginT_V3b) ginT_V3c)))

end Gat
end TreeCalculus
