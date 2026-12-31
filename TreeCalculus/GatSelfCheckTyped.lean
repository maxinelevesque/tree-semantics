/-
# The self-describing loop, stage 2: the internal functions are well typed

Typing derivations, in `giPres`, of the functions of stage 1 (`giIsOpF`,
`giEqF`) and of stage 2 (`GatSelfCheckSyn`: unpairing, lookup, equality by
double recursion, the variable rule), assembled from the typing rules of
`GatSelfCheckLib` rather than found by the elaborator in the kernel. Each
macro of the syntax (`giIsZeroI`, `giPredI`, `giAddI`, `giSubI`, `ginOddI`,
`ginDblI`, `ginUnpairI`, `ginDropI`, `ginNthI`, `ginEqI`, `ginVarOKI`) is typed
over an arbitrary context `g`, for arguments of type `ℕ`, once; the closed
functions are λ-abstractions of instances.

* `ginT_isZero`, `ginT_pred`, `ginT_add`, `ginT_sub`, `ginT_not`, `ginT_odd`, `ginT_dbl`
                                  stage 1 arithmetic, parity, doubling
* `ginT_ST`, `ginT_NB`, `ginT_prN`, `ginT_fstN`, `ginT_sndN`, `ginT_stepI`, `ginT_unpair`,
  `ginT_tl`, `ginT_hd`, `ginT_drop`, `ginT_nth`   pairs and lists
* `ginT_eqBase`, `ginT_eqStep`, `ginT_eqF`, `ginT_eq`, `ginT_varOK`   equality and the
                                  variable rule
* **`ginUnpairF_typed`**, **`ginNthF_typed`**, **`ginEqF2_typed`**, **`ginVarF_typed`**
                                  `◇ ⊢ λ n. unpair n : Π ℕ (Σ ℕ ℕ)`, `◇ ⊢ λ l i. nth l i : Π ℕ (Π ℕ ℕ)`,
                                  `◇ ⊢ λ a b. eq a b : Π ℕ (Π ℕ Bool)`,
                                  `◇ ⊢ λ c i a. varOK c i a : Π ℕ (Π ℕ (Π ℕ Bool))`
* **`ginIsOpF_typed`**, **`ginEqF_typed`**   the same for stage 1's `isOp` and `eq`
  (`GatSelfDemo` used to check these by running the elaborator in the kernel)

Not proved here. Equations: typing only.
-/
import TreeCalculus.GatSelfCheckLib

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n x y s b c i a l : Tm}

theorem ginT_isZero (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinT (giIsZeroI g x) (TmS g (Examples.TT.boolTy g)) :=
  ginT_recC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_true hg)
    (ginT_false (ginT_ext (ginT_NE hg) (ginT_bool (ginT_NE hg)))) hx

theorem ginT_pred (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinT (giPredI g x) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg (ginT_zero hg)
    (ginT_predV hg (ginT_nat (ginT_NE hg))) hx

theorem ginT_add (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (hy : GinT y (TmS g (giNatTy g))) : GinT (giAddI g x y) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg hx
    (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg))) hy

theorem ginT_sub (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (hy : GinT y (TmS g (giNatTy g))) : GinT (giSubI g x y) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg hx
    (ginT_pred (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg))) hy

theorem ginT_not (hg : GinT g Con) (hb : GinT b (TmS g (Examples.TT.boolTy g))) :
    GinT (giNotI g b) (TmS g (Examples.TT.boolTy g)) :=
  ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_false hg) (ginT_true hg) hb

theorem ginT_odd (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (ginOddI g n) (TmS g (Examples.TT.boolTy g)) :=
  ginT_recC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_false hg)
    (ginT_not (ginT_ext (ginT_NE hg) (ginT_bool (ginT_NE hg))) (ginT_qB (ginT_NE hg))) hn

theorem ginT_dbl (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (ginDblI g n) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg (ginT_zero hg)
    (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg)))) hn

/-! ## Pairs and lists -/

theorem ginT_ST (hg : GinT g Con) : GinT (ginST g) (Ty g) :=
  ginT_sgTy hg (ginT_nat hg) (ginT_nat (ginT_NE hg))

theorem ginT_NB (hg : GinT g Con) : GinT (ginNB g) (Ty g) :=
  ginT_pi hg (ginT_nat hg) (ginT_bool (ginT_NE hg))

theorem ginT_prN (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (hy : GinT y (TmS g (giNatTy g))) : GinT (ginPr g x y) (TmS g (ginST g)) :=
  ginT_pr hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) hx
    (ginConv hg hy (.symm (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hx))))

theorem ginT_fstN (hg : GinT g Con) (hs : GinT s (TmS g (ginST g))) :
    GinT (ginFst g s) (TmS g (giNatTy g)) :=
  ginT_fst hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) hs

theorem ginT_sndN (hg : GinT g Con) (hs : GinT s (TmS g (ginST g))) :
    GinT (ginSnd g s) (TmS g (giNatTy g)) :=
  ginConv hg (ginT_snd hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) hs)
    (ginNatSub hg (ginT_NE hg) (ginT_sgN hg (ginT_fstN hg hs)))

theorem ginT_stepI (hg : GinT g Con) (hs : GinT s (TmS g (ginST g))) :
    GinT (ginStepI g s) (TmS g (ginST g)) :=
  ginT_ifC ginST ginT_ST ginSTSub hg
    (ginT_prN hg (ginT_succ hg (ginT_sndN hg hs)) (ginT_zero hg))
    (ginT_prN hg (ginT_pred hg (ginT_fstN hg hs)) (ginT_succ hg (ginT_sndN hg hs)))
    (ginT_isZero hg (ginT_fstN hg hs))

theorem ginT_unpair (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (ginUnpairI g n) (TmS g (ginST g)) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginUH g) Con := ginT_ext hgN (ginT_ST hgN)
  have hr : GinT (ginUR g) (TmS (ginUH g) (ginST (ginUH g))) :=
    ginConv hh (ginT_q hgN (ginT_ST hgN)) (ginSTSub hh hgN (ginT_p hgN (ginT_ST hgN)))
  exact ginT_recC ginST ginT_ST ginSTSub hg (ginT_prN hg (ginT_zero hg) (ginT_zero hg))
    (ginT_stepI hh hr) hn

theorem ginT_tl (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (ginTlI g n) (TmS g (giNatTy g)) :=
  ginT_sndN hg (ginT_unpair hg (ginT_pred hg hn))

theorem ginT_hd (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (ginHdI g n) (TmS g (giNatTy g)) :=
  ginT_fstN hg (ginT_unpair hg (ginT_pred hg hn))

theorem ginT_drop (hg : GinT g Con) (hl : GinT l (TmS g (giNatTy g)))
    (hi : GinT i (TmS g (giNatTy g))) : GinT (ginDropI g l i) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg hl (ginT_tl (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg))) hi

theorem ginT_nth (hg : GinT g Con) (hl : GinT l (TmS g (giNatTy g)))
    (hi : GinT i (TmS g (giNatTy g))) : GinT (ginNthI g l i) (TmS g (giNatTy g)) :=
  ginT_hd hg (ginT_drop hg hl hi)

/-! ## Equality and the variable rule -/

theorem ginT_eqBase (hg : GinT g Con) : GinT (ginEqBase g) (TmS g (ginNB g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_isZero (ginT_NE hg) (ginT_qN hg))

theorem ginT_eqStep (hg : GinT g Con) : GinT (ginEqStep g) (TmS (ginEH g) (ginNB (ginEH g))) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hr : GinT (ginER g) (TmS (ginEH g) (ginNB (ginEH g))) :=
    ginConv hh (ginT_q hgN (ginT_NB hgN)) (ginNBSub hh hgN (ginT_p hgN (ginT_NB hgN)))
  have hrp : GinT (tmSub (ginEK g) (ginEH g) (ginNB (ginEH g)) (ginER g)
      (pS (ginEH g) (giNatTy (ginEH g)))) (TmS (ginEK g) (ginNB (ginEK g))) :=
    ginConv hk (ginT_tmSub hk hh (ginT_NB hh) hr (ginT_p hh (ginT_nat hh)))
      (ginNBSub hk hh (ginT_p hh (ginT_nat hh)))
  have hb : GinT (ginEB g) (TmS (ginEK g) (giNatTy (ginEK g))) := ginT_qN hh
  have hrec : GinT (ginEqRec g) (TmS (ginEK g) (Examples.TT.boolTy (ginEK g))) :=
    ginT_aplC Examples.TT.boolTy ginBoolSub hk (ginT_bool (ginT_NE hk)) hrp (ginT_pred hk hb)
  exact ginT_lam hh (ginT_nat hh) (ginT_bool hk)
    (ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hk (ginT_false hk) hrec (ginT_isZero hk hb))

theorem ginT_eqF (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) :
    GinT (ginEqFI g a) (TmS g (ginNB g)) :=
  ginT_recC ginNB ginT_NB ginNBSub hg (ginT_eqBase hg) (ginT_eqStep hg) ha

theorem ginT_eq (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) : GinT (ginEqI g a b) (TmS g (Examples.TT.boolTy g)) :=
  ginT_aplC Examples.TT.boolTy ginBoolSub hg (ginT_bool (ginT_NE hg)) (ginT_eqF hg ha) hb

theorem ginT_varOK (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (hi : GinT i (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g))) :
    GinT (ginVarOKI g c i a) (TmS g (Examples.TT.boolTy g)) :=
  ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_false hg)
    (ginT_eq hg (ginT_nth hg hc hi) ha) (ginT_isZero hg (ginT_drop hg hc hi))

end

/-! ## The closed functions -/

theorem ginT_G1 : GinT giG1 Con := ginT_NE ginT_emp
theorem ginT_G2 : GinT giG2 Con := ginT_NE ginT_G1
theorem ginT_G3 : GinT ginG3 Con := ginT_NE ginT_G2
theorem ginT_V1 : GinT giV1 (TmS giG1 giN1) := ginT_qN ginT_emp
theorem ginT_Va : GinT giVa (TmS giG2 ginN2) :=
  ginConv ginT_G2
    (ginT_tmSub ginT_G2 ginT_G1 (ginT_nat ginT_G1) ginT_V1 (ginT_p ginT_G1 (ginT_nat ginT_G1)))
    (ginNatSub ginT_G2 ginT_G1 (ginT_p ginT_G1 (ginT_nat ginT_G1)))
theorem ginT_Vb : GinT giVb (TmS giG2 ginN2) := ginT_qN ginT_G1
theorem ginT_V3a : GinT ginV3a (TmS ginG3 (giNatTy ginG3)) :=
  ginConv ginT_G3
    (ginT_tmSub ginT_G3 ginT_G2 (ginT_nat ginT_G2) ginT_Va (ginT_p ginT_G2 (ginT_nat ginT_G2)))
    (ginNatSub ginT_G3 ginT_G2 (ginT_p ginT_G2 (ginT_nat ginT_G2)))
theorem ginT_V3b : GinT ginV3b (TmS ginG3 (giNatTy ginG3)) :=
  ginConv ginT_G3
    (ginT_tmSub ginT_G3 ginT_G2 (ginT_nat ginT_G2) ginT_Vb (ginT_p ginT_G2 (ginT_nat ginT_G2)))
    (ginNatSub ginT_G3 ginT_G2 (ginT_p ginT_G2 (ginT_nat ginT_G2)))
theorem ginT_V3c : GinT ginV3c (TmS ginG3 (giNatTy ginG3)) := ginT_qN ginT_G2

/-- **`◇ ⊢ λ n. unpair n : Π ℕ (Σ ℕ ℕ)`.** -/
theorem ginUnpairF_typed : GinT ginUnpairF (TmS Examples.TT.emp ginUnpairTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_ST ginT_G1) (ginT_unpair ginT_G1 ginT_V1)

/-- **`◇ ⊢ λ l i. nth l i : Π ℕ (Π ℕ ℕ)`.** -/
theorem ginNthF_typed : GinT ginNthF (TmS Examples.TT.emp ginNthTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_pi ginT_G1 (ginT_nat ginT_G1) (ginT_nat ginT_G2))
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) (ginT_nat ginT_G2) (ginT_nth ginT_G2 ginT_Va ginT_Vb))

/-- **`◇ ⊢ λ a b. eq a b : Π ℕ (Π ℕ Bool)`.** -/
theorem ginEqF2_typed : GinT ginEqF2 (TmS Examples.TT.emp giNNBTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_pi ginT_G1 (ginT_nat ginT_G1) (ginT_bool ginT_G2))
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) (ginT_bool ginT_G2) (ginT_eq ginT_G2 ginT_Va ginT_Vb))

theorem ginT_NNB3 : GinT ginNNB3 (Ty giG2) :=
  ginT_pi ginT_G2 (ginT_nat ginT_G2) (ginT_bool ginT_G3)

theorem ginT_NNB2 : GinT ginNNB2 (Ty giG1) :=
  ginT_pi ginT_G1 (ginT_nat ginT_G1) ginT_NNB3

/-- **`◇ ⊢ λ c i a. varOK c i a : Π ℕ (Π ℕ (Π ℕ Bool))`.** -/
theorem ginVarF_typed : GinT ginVarF (TmS Examples.TT.emp ginVarTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) ginT_NNB2
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) ginT_NNB3
      (ginT_lam ginT_G2 (ginT_nat ginT_G2) (ginT_bool ginT_G3)
        (ginT_varOK ginT_G3 ginT_V3a ginT_V3b ginT_V3c)))

/-- **Stage 1's `isOp` is well typed**: `◇ ⊢ λ n. natrec Bool false (λ m b. ¬ b) n : Π ℕ Bool`. -/
theorem ginIsOpF_typed : GinT giIsOpF (TmS Examples.TT.emp giNBTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_bool ginT_G1) (ginT_odd ginT_G1 ginT_V1)

/-- **Stage 1's `eq` is well typed**: `◇ ⊢ λ a b. isZero ((a ∸ b) + (b ∸ a)) : Π ℕ (Π ℕ Bool)`. -/
theorem ginEqF_typed : GinT giEqF (TmS Examples.TT.emp giNNBTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_pi ginT_G1 (ginT_nat ginT_G1) (ginT_bool ginT_G2))
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) (ginT_bool ginT_G2)
      (ginT_isZero ginT_G2 (ginT_add ginT_G2 (ginT_sub ginT_G2 ginT_Va ginT_Vb)
        (ginT_sub ginT_G2 ginT_Vb ginT_Va))))

end Gat
end TreeCalculus
