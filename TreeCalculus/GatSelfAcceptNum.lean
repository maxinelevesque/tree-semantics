/-
# Derivable arithmetic and decoder computation on numerals

These schemas construct equations in `giPres`, rather than equalities in its
set model. Every context is allowed, and the numeral arguments are arbitrary.

* **`gsa14AddNum`**, **`gsa14PairNum`**: literal addition and Cantor pairing
  compute their actual numeric results.
* **`gsa14UnpairNum`**, **`gsa14LNum`**, **`gsa14RNum`**: the literal diagonal
  decoder and both projections compute on every numeral.
* **`gsa14EqNum`**: the literal recursively defined equality computes its
  Boolean result on every pair of numerals.

Not proved here. The substitution-on-code, append, and half computations
needed to assemble `GskRel` for all checker branches, or an all-code checker
computation schema. These are metatheoretic schemas of object equations,
not one uniform internal proof term.
-/
import TreeCalculus.GatSelfAcceptClosed
import TreeCalculus.GatSelfDecList

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g a : Tm}

/-- Addition on two arbitrary numerals. -/
theorem gsa14AddNum (hg : GinT g Con) (a : Nat) : ∀ b : Nat,
    GinE (giAddI g (giNum g a) (giNum g b)) (giNum g (a + b)) (TmS g (giNatTy g))
  | 0 => gseAddZ hg (ginT_num hg a)
  | b + 1 => (gseAddS hg (ginT_num hg a) (ginT_num hg b)).trans (ginCongSucc hg (gsa14AddNum hg a b))

/-- Triangular numbers on numerals. -/
theorem gsa14TriNum (hg : GinT g Con) : ∀ n : Nat,
    GinE (gskTriI g (giNum g n)) (giNum g (ginTri n)) (TmS g (giNatTy g))
  | 0 => gseTriZ hg
  | n + 1 => (gseTriS hg (ginT_num hg n)).trans
      (ginCongSucc hg ((gseCongAdd hg (ginT_num hg n) (gsa14TriNum hg n) (.refl (ginT_num hg n))).trans
        (gsa14AddNum hg (ginTri n) n)))

/-- The actual pairing macro computes Cantor's pairing. -/
theorem gsa14PairNum (hg : GinT g Con) (a b : Nat) :
    GinE (gskPairI g (giNum g a) (giNum g b)) (giNum g (ginPair a b)) (TmS g (giNatTy g)) :=
  (gseCongAdd hg (ginT_num hg b)
    ((gseCongTri hg (ginT_add hg (ginT_num hg a) (ginT_num hg b)) (gsa14AddNum hg a b)).trans
      (gsa14TriNum hg (a + b))) (.refl (ginT_num hg b))).trans (gsa14AddNum hg (ginTri (a + b)) b)

/-- The actual diagonal decoder computes the recursively defined numeric decoder. -/
theorem gsa14UnpairNum (hg : GinT g Con) : ∀ n : Nat,
    GinE (ginUnpairI g (giNum g n))
      (ginPr g (giNum g (ginUnpair n).1) (giNum g (ginUnpair n).2)) (TmS g (ginST g)) := by
  intro n
  induction n with
  | zero => exact gseUnpairZ hg
  | succ n ih =>
    have es := (gseUnpairS hg (ginT_num hg n)).trans
      (gseCongStep hg (ginT_unpair hg (ginT_num hg n)) ih)
    change GinE _ (ginPr g (giNum g (ginStep (ginUnpair n)).1) (giNum g (ginStep (ginUnpair n)).2)) _
    generalize he : ginUnpair n = ab at es ⊢
    obtain ⟨a, b⟩ := ab
    cases a with
    | zero => exact es.trans (gseStepZ hg (ginT_num hg b))
    | succ a => exact es.trans (gseStepS hg (ginT_num hg a) (ginT_num hg b))

/-- Both actual decoder projections on arbitrary numerals. -/
theorem gsa14LNum (hg : GinT g Con) (n : Nat) :
    GinE (gskLI g (giNum g n)) (giNum g (ginUnpair n).1) (TmS g (giNatTy g)) :=
  (gseCongFst hg (gsa14UnpairNum hg n)).trans
    (gseS_fstPrST hg (ginT_num hg (ginUnpair n).1) (ginT_num hg (ginUnpair n).2))

theorem gsa14RNum (hg : GinT g Con) (n : Nat) :
    GinE (gskRI g (giNum g n)) (giNum g (ginUnpair n).2) (TmS g (giNatTy g)) :=
  (gseCongSnd hg (ginT_unpair hg (ginT_num hg n)) (gsa14UnpairNum hg n)).trans
    (gseS_sndPrST hg (ginT_num hg (ginUnpair n).1) (ginT_num hg (ginUnpair n).2))

/-- Predecessor and the zero test compute on every numeral. -/
theorem gsa14PredNum (hg : GinT g Con) : ∀ n : Nat,
    GinE (giPredI g (giNum g n)) (giNum g (n - 1)) (TmS g (giNatTy g))
  | 0 => gseS_recZeroN hg (ginT_zero hg) (gseT_mv hg)
  | n + 1 => gslS_predSucc hg (ginT_num hg n)

theorem gsa14IsZNum (hg : GinT g Con) : ∀ n : Nat,
    GinE (giIsZeroI g (giNum g n)) (ginBLit g (decide (n = 0))) (TmS g (ginBo g))
  | 0 => gslS_isZeroZero hg
  | n + 1 => gslS_isZeroSucc hg (ginT_num hg n)

/-- Head and tail of any numeric list code, including malformed codes. -/
theorem gsa14HdNum (hg : GinT g Con) (n : Nat) :
    GinE (ginHdI g (giNum g n)) (giNum g (ginHd n)) (TmS g (giNatTy g)) :=
  (gseCongFst hg (gseCongUnpair hg (ginT_pred hg (ginT_num hg n)) (gsa14PredNum hg n))).trans
    (gsa14LNum hg (n - 1))

theorem gsa14TlNum (hg : GinT g Con) (n : Nat) :
    GinE (ginTlI g (giNum g n)) (giNum g (ginTl n)) (TmS g (giNatTy g)) :=
  (gseCongSnd hg (ginT_unpair hg (ginT_pred hg (ginT_num hg n)))
    (gseCongUnpair hg (ginT_pred hg (ginT_num hg n)) (gsa14PredNum hg n))).trans (gsa14RNum hg (n - 1))

/-- Dropping and lookup on arbitrary numeric list codes. -/
theorem gsa14DropNum (hg : GinT g Con) : ∀ (i l : Nat),
    GinE (ginDropI g (giNum g l) (giNum g i)) (giNum g (ginDrop l i)) (TmS g (giNatTy g))
  | 0, l => gsiDropZ hg (ginT_num hg l)
  | i + 1, l => (gsiDropS hg (ginT_num hg l) (ginT_num hg i)).trans
      ((gsiCongTl hg (ginT_drop hg (ginT_num hg l) (ginT_num hg i)) (gsa14DropNum hg i l)).trans
        (gsa14TlNum hg (ginDrop l i)))

theorem gsa14NthNum (hg : GinT g Con) (l i : Nat) :
    GinE (ginNthI g (giNum g l) (giNum g i)) (giNum g (ginNth l i)) (TmS g (giNatTy g)) :=
  (gsiCongHd hg (ginT_drop hg (ginT_num hg l) (ginT_num hg i)) (gsa14DropNum hg i l)).trans
    (gsa14HdNum hg (ginDrop l i))

/-- The recursive equality's successor/zero case uses its reached true branch. -/
theorem gsa14EqSuccZero (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) :
    GinE (ginEqI g (giSucc g a) (giZero g)) (ginFf g) (TmS g (ginBo g)) := by
  have h0 := ginT_zero hg
  have hF := ginT_eqF hg ha
  have hτ : GinT (pair g (giNE g) (ginNB (giNE g)) (giSgN g a) (ginEqFI g a)) (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg ha)
      (ginConv hg hF (ginNBSub hg (ginT_NE hg) (ginT_sgN hg ha)).symm)
  have hsub := gsa14SubNBT hg (gslT_EH hg) hτ (gslT_ER hg)
  have hcf := gskT_apB hg hsub (ginT_pred hg h0)
  exact (gslCongApl hg (gslS_recSucc hg (ginT_eqBase hg) (ginT_eqStep hg) ha) (.refl h0) h0).trans
    ((gslStepApp hg hg hτ h0).trans
      ((gslCongIf hg (.refl (ginT_false hg)) (.refl hcf) (gslS_isZeroZero hg) (ginT_isZero hg h0)).trans
        (gseS_ifTrueB hg (ginT_false hg) hcf)))

/-- The literal equality computes on every pair of numerals. -/
theorem gsa14EqNum (hg : GinT g Con) : ∀ a b : Nat,
    GinE (ginEqI g (giNum g a) (giNum g b)) (ginBLit g (decide (a = b))) (TmS g (ginBo g))
  | 0, 0 => gslEqZero hg
  | 0, b + 1 => (gslEqZL hg (ginT_num hg (b + 1))).trans (gslS_isZeroSucc hg (ginT_num hg b))
  | a + 1, 0 => gsa14EqSuccZero hg (ginT_num hg a)
  | a + 1, b + 1 => by
      simpa only [giNum, Nat.add_right_cancel_iff] using
        (gslEqSS hg (ginT_num hg a) (ginT_num hg b)).trans (gsa14EqNum hg a b)

end
end Gat
end TreeCalculus
