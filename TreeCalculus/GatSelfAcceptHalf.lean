/-
# Literal halving commutes with substitution and computes on numerals

The checker uses halving to decode even variable codes and odd operation
codes. Its actual `natrec` definition is handled by object equations here.

* **`gsa14HalfSub`**: `(half n)[σ] = half (n[σ])` is derivable in `giPres`.
* **`gsa14HalfSucc`**: `half (succ n) = if odd n then succ (half n) else half n`.
* **`gsa14HalfNum`**: for every numeral `n`, `half n = numeral (n / 2)`.

Not proved here. Computation of substitution on coded terms or appending,
the full numeric `GskRel`, or uniform internal checker monotonicity.
-/
import TreeCalculus.GatSelfAcceptNum

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The literal natural-valued step of halving. -/
def gsa14HalfStep (g : Tm) : Tm :=
  gskIfN (gseEN g) (ginOddI (gseEN g) (giPredV g (giMotN g)))
    (giSucc (gseEN g) (giRV g (giMotN g))) (giRV g (giMotN g))

section
variable {g d s n : Tm}

theorem gsa14HalfStepT (hg : GinT g Con) :
    GinT (gsa14HalfStep g) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  gskT_ifN (gseT_EN hg) (ginT_odd (gseT_EN hg) (gseT_mv hg))
    (ginT_succ (gseT_EN hg) (gseT_rv hg)) (gseT_rv hg)

/-- Congruence in halving's argument. -/
theorem gsa14HalfCong {n' : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) :
    GinE (gskHalfI g n) (gskHalfI g n') (TmS g (giNatTy g)) :=
  ginCongRecC giNatTy ginT_nat ginNatSub hg (ginT_zero hg) (gsa14HalfStepT hg) hn en

/-- Halving's step is natural under the actual doubly lifted substitution. -/
theorem gsa14HalfStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14SN (gseEN g) (gseEN d) (gseLLN g d s) (gsa14HalfStep d))
      (gsa14HalfStep g) (TmS (gseEN g) (giNatTy (gseEN g))) := by
  have hE := gseT_EN hg
  have hD := gseT_EN hd
  have hL := gseT_LLN hg hd hs
  have hm := gseT_mv hd
  have hr := gseT_rv hd
  have econd := (ginS_oddSub hE hD hL hm).trans
    (ginCongOdd hE (gslT_subN hE hD hL hm) (gseS_mLiftN hg hd hs))
  have esucc := (ginSuccSub hE hD hr hL).trans (ginCongSucc hE (gseS_rLiftN hg hd hs))
  exact (gseS_ifSubN hE hD hL (ginT_succ hD hr) hr (ginT_odd hD hm)).trans
    (gseCongIfC giNatTy ginT_nat ginNatSub hE esucc (gseS_rLiftN hg hd hs) econd
      (gslT_subB hE hD hL (ginT_odd hD hm)))

/-- The assembled substitution law for the actual halving macro. -/
theorem gsa14HalfSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (gsa14SN g d s (gskHalfI d n)) (gskHalfI g (gsa14SN g d s n)) (TmS g (giNatTy g)) :=
  (gseS_recSubN hg hd hs (ginT_zero hd) (gsa14HalfStepT hd) hn).trans
    (gslCongRec giNatTy ginT_nat ginNatSub hg (ginZeroSub hg hd hs) (gsa14HalfStepSub hg hd hs)
      (.refl (gslT_subN hg hd hs hn)) (gslT_subN hg hd hs hn))

theorem gsa14HalfZero (hg : GinT g Con) :
    GinE (gskHalfI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
  gseS_recZeroN hg (ginT_zero hg) (gsa14HalfStepT hg)

/-- Successor computation, preserving the actual parity conditional. -/
theorem gsa14HalfSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (gskHalfI g (giSucc g n))
      (gskIfN g (ginOddI g n) (giSucc g (gskHalfI g n)) (gskHalfI g n)) (TmS g (giNatTy g)) := by
  have hE := gseT_EN hg
  have hw := gskT_half hg hn
  have hτ := gseT_RPN hg hn hw
  have hr := gseT_rv hg
  have hm := gseT_mv hg
  have econd := (ginS_oddSub hg hE hτ hm).trans
    (ginCongOdd hg (gslT_subN hg hE hτ hm) (gseS_mPairN hg hn hw))
  have esucc := (ginSuccSub hg hE hr hτ).trans (ginCongSucc hg (gseS_rPairN hg hn hw))
  exact (gseS_recSuccN hg (ginT_zero hg) (gsa14HalfStepT hg) hn).trans
    ((gseS_ifSubN hg hE hτ (ginT_succ hE hr) hr (ginT_odd hE hm)).trans
      (gseCongIfC giNatTy ginT_nat ginNatSub hg esucc (gseS_rPairN hg hn hw) econd
        (gslT_subB hg hE hτ (ginT_odd hE hm))))

end

/-- The existing recursive parity agrees with the checker's modulo test. -/
theorem gsa14OddMod : ∀ n : Nat, giOdd n = decide (n % 2 = 1)
  | 0 => rfl
  | n + 1 => by
    rw [giOdd, gsa14OddMod n]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]
      rfl

/-- Parity on numerals in precisely the algebra used by the checker. -/
theorem gsa14OddNum {g : Tm} (hg : GinT g Con) (n : Nat) :
    GinE (ginOddI g (giNum g n)) (ginBLit g (decide (n % 2 = 1))) (TmS g (ginBo g)) := by
  rw [← gsa14OddMod]
  exact ginOddNum hg n

/-- The actual halving recursion computes division by two on every numeral. -/
theorem gsa14HalfNum {g : Tm} (hg : GinT g Con) : ∀ n : Nat,
    GinE (gskHalfI g (giNum g n)) (giNum g (n / 2)) (TmS g (giNatTy g))
  | 0 => gsa14HalfZero hg
  | n + 1 => by
    have hn := ginT_num hg n
    have hh := gskT_half hg hn
    have eif := (gsa14HalfSucc hg hn).trans
      (gseCongIfC giNatTy ginT_nat ginNatSub hg (ginCongSucc hg (gsa14HalfNum hg n))
        (gsa14HalfNum hg n) (gsa14OddNum hg n) (ginT_odd hg hn))
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h] at eif
      have he : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [he]
      exact eif.trans (gseS_ifTrueN hg (ginT_num hg (n / 2 + 1)) (ginT_num hg (n / 2)))
    · rw [decide_eq_false h] at eif
      have he : (n + 1) / 2 = n / 2 := by omega
      rw [he]
      exact eif.trans (gseS_ifFalseN hg (ginT_num hg (n / 2 + 1)) (ginT_num hg (n / 2)))

end Gat
end TreeCalculus
