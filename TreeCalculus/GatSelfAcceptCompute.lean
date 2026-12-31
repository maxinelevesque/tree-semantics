/-
# Primitive numeral computation under arbitrary internal substitutions

These composition rules combine the actual primitive substitution laws with
object equations on numerals. Their inputs and conclusions are derivations
in `giPres`; no denotational equation is used.

* **`gsa14CPair`**, **`gsa14CEq`**, **`gsa14CHalf`**: substituted pairing,
  equality, and halving compute from derivable numeral values of their inputs.
* **`gsa14CIfN`**: a substituted natural-valued conditional computes from
  derivable Boolean/numeral input values.

Not proved here. Computation for substitution on codes or append, the full
`GskRel` instance, or checker acceptance beyond the empty problem.
-/
import TreeCalculus.GatSelfAcceptHalf

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a b c : Tm} {i j : Nat}

/-- Successor computation after an arbitrary typed substitution. -/
theorem gsa14CSucc (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (giSucc d a)) (giNum g (i + 1)) (TmS g (giNatTy g)) :=
  (ginSuccSub hg hd ha hs).trans (ginCongSucc hg ea)

theorem gsa14CPair (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) (giNum g j) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskPairI d a b)) (giNum g (ginPair i j)) (TmS g (giNatTy g)) :=
  (gsePairSub hg hd hs ha hb).trans
    ((gseCongPair hg (gslT_subN hg hd hs ha) (gslT_subN hg hd hs hb) ea eb).trans (gsa14PairNum hg i j))

theorem gsa14CL (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskLI d a)) (giNum g (ginUnpair i).1) (TmS g (giNatTy g)) :=
  (gsa14LSub hg hd hs ha).trans
    ((gseCongFst hg (gseCongUnpair hg (gslT_subN hg hd hs ha) ea)).trans (gsa14LNum hg i))

theorem gsa14CR (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskRI d a)) (giNum g (ginUnpair i).2) (TmS g (giNatTy g)) :=
  (gsa14RSub hg hd hs ha).trans
    ((gseCongSnd hg (ginT_unpair hg (gslT_subN hg hd hs ha))
      (gseCongUnpair hg (gslT_subN hg hd hs ha) ea)).trans (gsa14RNum hg i))

theorem gsa14CHd (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginHdI d a)) (giNum g (ginHd i)) (TmS g (giNatTy g)) :=
  (gsiHdSub hg hd hs ha).trans
    ((gsiCongHd hg (gslT_subN hg hd hs ha) ea).trans (gsa14HdNum hg i))

theorem gsa14CTl (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginTlI d a)) (giNum g (ginTl i)) (TmS g (giNatTy g)) :=
  (gsiTlSub hg hd hs ha).trans
    ((gsiCongTl hg (gslT_subN hg hd hs ha) ea).trans (gsa14TlNum hg i))

theorem gsa14CIsZ (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (giIsZeroI d a)) (ginBLit g (decide (i = 0))) (TmS g (ginBo g)) :=
  (gslS_isZeroSub hg hd hs ha).trans
    ((gslCongIsZero hg (gslT_subN hg hd hs ha) ea).trans (gsa14IsZNum hg i))

theorem gsa14COdd (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (ginOddI d a)) (ginBLit g (decide (i % 2 = 1))) (TmS g (ginBo g)) :=
  (ginS_oddSub hg hd hs ha).trans
    ((ginCongOdd hg (gslT_subN hg hd hs ha) ea).trans (gsa14OddNum hg i))

theorem gsa14CHalf (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskHalfI d a)) (giNum g (i / 2)) (TmS g (giNatTy g)) :=
  (gsa14HalfSub hg hd hs ha).trans
    ((gsa14HalfCong hg (gslT_subN hg hd hs ha) ea).trans (gsa14HalfNum hg i))

theorem gsa14CEq (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) (giNum g j) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (ginEqI d a b)) (ginBLit g (decide (i = j))) (TmS g (ginBo g)) :=
  (gslEqSub hg hd hs ha hb).trans
    ((gslCongEq hg (gslT_subN hg hd hs ha) (gslT_subN hg hd hs hb) ea eb).trans (gsa14EqNum hg i j))

/-- Literal doubling on numerals, with its actual unary recursion. -/
theorem gsa14DblNum (hg : GinT g Con) : ∀ n : Nat,
    GinE (ginDblI g (giNum g n)) (giNum g (2 * n)) (TmS g (giNatTy g))
  | 0 => ginS_dblZero hg
  | n + 1 => by
      have e := (ginS_dblSucc hg (ginT_num hg n)).trans
        (ginCongSucc hg (ginCongSucc hg (gsa14DblNum hg n)))
      have he : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [he]
      exact e

theorem gsa14CDbl (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginDblI d a)) (giNum g (2 * i)) (TmS g (giNatTy g)) :=
  (ginS_dblSub hg hd hs ha).trans
    ((ginCongDbl hg (gslT_subN hg hd hs ha) ea).trans (gsa14DblNum hg i))

theorem gsa14CDrop (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) (giNum g j) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginDropI d a b)) (giNum g (ginDrop i j)) (TmS g (giNatTy g)) :=
  (gsiDropSub hg hd hs ha hb).trans
    ((gsiCongDrop hg (gslT_subN hg hd hs hb) ea eb).trans (gsa14DropNum hg j i))

theorem gsa14CNth (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) (giNum g j) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginNthI d a b)) (giNum g (ginNth i j)) (TmS g (giNatTy g)) :=
  gsa14CHd hg hd hs (ginT_drop hd ha hb) (gsa14CDrop hg hd hs ha hb ea eb)

/-- Conditionals compute at their actual Boolean numeral, including both branches. -/
theorem gsa14CIfN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (hc : GinT c (TmS d (ginBo d))) (q : Bool)
    (ea : GinE (gsa14SN g d s a) (giNum g i) (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) (giNum g j) (TmS g (giNatTy g)))
    (ec : GinE (gsa14SB g d s c) (ginBLit g q) (TmS g (ginBo g))) :
    GinE (gsa14SN g d s (gskIfN d c a b)) (giNum g (cond q i j)) (TmS g (giNatTy g)) := by
  have e := (gseS_ifSubN hg hd hs ha hb hc).trans
    (gseCongIfC giNatTy ginT_nat ginNatSub hg ea eb ec (gslT_subB hg hd hs hc))
  cases q
  · exact e.trans (gseS_ifFalseN hg (ginT_num hg i) (ginT_num hg j))
  · exact e.trans (gseS_ifTrueN hg (ginT_num hg i) (ginT_num hg j))

end
end Gat
end TreeCalculus
