/-
# disp's lenses under disp's evaluator: where the strict model stops

`GatDispLens`, `GatDispLensHolds` and `GatDispLensDial` work in this
repository's strict evaluation `Tree.Eval`, which evaluates both branches of
every S step. disp's evaluator does not: in the S rule, when `c x` is a
K-closure `K w`, the answer is `w` and `b x` "is dead and never evaluated"
(`disp/src/core/tree.ts:582`, commit `fe53c8a`). That evaluator
is `Tree.EvalD` (`TreeCalculus/Eager.lean`); every `Eval` run is an `EvalD`
run with the same result (`Eval.evalD`), and `EvalD` answers more often.
This module states, under `EvalD`, how far the strict results carry.

**Total lenses: the correspondence carries over.** Call a disp lens total
when its forward tree answers on every witness and its backward tree on every
witness and challenge, strictly (`GldLens.Total`). For total lenses
`lens_then` agrees under `EvalD` with round 10's composite of the uncurried
lenses (`gldThen_agreesD`), and for a source and a target claim given by
trees that answer everywhere, the law at every point under `EvalD`, read as
our tree `gldHoldsT` answering `true`, is round 10's validity
(`gldLawD_iff_valid`). Both follow from one fact: where a strict run exists,
`EvalD` gives the same answer and no other (`gldEvalD_iff`, `gldApp2D_iff`).

**Partial lenses: they differ, exactly here.**

* `gldHoldsT_falseD`: under `EvalD`, our `lens_holds` tree with the constant
  `false` claim as source answers `true` at every point, for every target and
  every lens, without running the backward map (the source applied to `w` is
  a K-closure, so the pulled-back challenge is discarded). With the lens
  `⟨I, K gldDiv⟩`, whose backward map answers nowhere, the source answers
  everywhere and the forward tree is total, so the hypotheses of the strict
  `gldLaw_iff_valid` hold; the strict law fails at every point, the `EvalD`
  law holds at every point, and validity fails both strictly and under `EvalD`
  (`gldLawD_not_valid`).
* `gldThen_agreesD_fails`: for `L = ⟨I, K (K △)⟩` and `M = ⟨I, K gldDiv⟩`,
  disp's curried composite answers `△` at every point under `EvalD` (its
  closure is `B (K △) gldDiv`, and `K △` discards `gldDiv e`), while round
  10's paired composite of the uncurried lenses answers nowhere under `EvalD`
  (building its pair runs `M`'s backward map), and the curried composite
  answers nowhere strictly. So `gldThen_agrees` has no `EvalD` counterpart for
  partial lenses.
* `gldThen_law_failsD`: the composite of `GatDispLensHolds.gldThen_law_fails`
  has a backward map that answers nowhere under `EvalD` too, but its law, read
  as our `gldHoldsT` tree with the constant `false` source, holds at every
  point under `EvalD` (by `gldHoldsT_falseD`). The strict failure of
  composition therefore does not transfer to `EvalD` for this tree.

* `GldApp2D`, **`gldEvalD_iff`**, **`gldApp2D_iff`**, `gldNotK`, `gldNotK_T`, `gldSD_cases`, `gldSD_inv`, `gldBD_inv`,
  `gldPairD_inv`, `gldOmega_divD`, `gldDiv_divD`
* `GldLens.Total`, **`gldThen_agreesD`**, **`gldLawD_iff_valid`**
* **`gldHoldsT_falseD`**, **`gldLawD_not_valid`**, **`gldThen_agreesD_fails`**, **`gldThen_law_failsD`**

Not proved here. Our trees for `lens_then` and `lens_holds` are not the trees
disp's compiler emits (`src/elab/cir.ts` bracket-abstracts with
K-composition and η rewrites); under `EvalD` what a K-closure discards depends
on the exact tree, so the `EvalD` results about partial lenses are about our
trees, and the behaviour of disp's compiled `lens_then` and `lens_holds` on
partial lenses is not determined here. The C fast-path of `tree.ts` changes
costs, not answers, and costs under `EvalD` are not studied.
-/
import TreeCalculus.GatDispLensHolds
import TreeCalculus.Eager

namespace TreeCalculus
namespace Gat

/-! ## `EvalD` against `Eval` -/

/-- Two-argument application under disp's evaluator. -/
def GldApp2D (f a b r : Tree) : Prop := ∃ g, Tree.EvalD f a g ∧ Tree.EvalD g b r

/-- **Where a strict run exists, `EvalD` answers the same and nothing else.** -/
theorem gldEvalD_iff {a b r0 r : Tree} (h0 : Tree.Eval a b r0) :
    Tree.EvalD a b r ↔ Tree.Eval a b r := by
  constructor
  · intro h
    rw [← Tree.EvalD.det h0.evalD h]
    exact h0
  · exact Tree.Eval.evalD

theorem gldApp2D_iff {f a b r0 r : Tree} (h0 : GldApp2 f a b r0) :
    GldApp2D f a b r ↔ GldApp2 f a b r := by
  obtain ⟨g0, e1, e2⟩ := h0
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [← Tree.EvalD.det e1.evalD h1] at h2
    exact ⟨g0, e1, (gldEvalD_iff e2).1 h2⟩
  · rintro ⟨g, h1, h2⟩
    exact ⟨g, h1.evalD, h2.evalD⟩

/-! ## Inversion under `EvalD` -/

theorem gldNotK (x y w : Tree) : Tree.fork (.stem x) y ≠ .fork .leaf w := by
  intro e
  cases e

theorem gldNotK_T (a b c w : Tree) : Tree.fork (.fork a b) c ≠ .fork .leaf w := by
  intro e
  cases e

theorem gldSD_cases {x y z r : Tree} (h : Tree.EvalD (gnsS x y) z r) :
    (∃ w, Tree.EvalD x z (.fork .leaf w) ∧ r = w) ∨
      (∃ xz yz, Tree.EvalD x z xz ∧ (∀ w, xz ≠ .fork .leaf w) ∧ Tree.EvalD y z yz ∧
        Tree.EvalD xz yz r) := by
  have h' : Tree.EvalD (.fork (.stem x) y) z r := h
  cases h' with
  | sk h1 => exact Or.inl ⟨_, h1, rfl⟩
  | s h1 hne h2 h3 => exact Or.inr ⟨_, _, h1, hne, h2, h3⟩

/-- If the first branch of an S step does not give a K-closure, the second
branch is run. -/
theorem gldSD_inv {x y z xz r : Tree} (hx : Tree.EvalD x z xz) (hne : ∀ w, xz ≠ .fork .leaf w)
    (h : Tree.EvalD (gnsS x y) z r) : ∃ yz, Tree.EvalD y z yz ∧ Tree.EvalD xz yz r := by
  rcases gldSD_cases h with ⟨w, h1, -⟩ | ⟨xz', yz, h1, -, h2, h3⟩
  · exact absurd (Tree.EvalD.det hx h1) (hne w)
  · rw [← Tree.EvalD.det hx h1] at h3
    exact ⟨yz, h2, h3⟩

theorem gldBD_inv {g f x r : Tree} (hg : ∀ w, g ≠ .fork .leaf w)
    (h : Tree.EvalD (gnsB g f) x r) : ∃ y, Tree.EvalD f x y ∧ Tree.EvalD g y r :=
  gldSD_inv (Tree.EvalD.k g x) hg h

theorem gldPairD_inv {a b x r : Tree} (h : Tree.EvalD (gnsPairT a b) x r) :
    ∃ ra rb, Tree.EvalD a x ra ∧ Tree.EvalD b x rb ∧ r = .fork ra rb := by
  have hleaf : ∀ w, Tree.leaf ≠ .fork .leaf w := fun w e => by cases e
  rcases gldSD_cases h with ⟨w, h1, -⟩ | ⟨xz, yz, h1, -, h2, h3⟩
  · obtain ⟨ra, -, hl⟩ := gldBD_inv hleaf h1
    cases hl
  · obtain ⟨ra, ha, hl⟩ := gldBD_inv hleaf h1
    cases hl
    cases h3
    exact ⟨ra, yz, ha, h2, rfl⟩

/-! ## Divergence under `EvalD` -/

theorem gldOmega_divD (r : Tree) : ¬ Tree.EvalD gldOmega gldOmega r := by
  have hI : Tree.EvalD gnsI (.fork (.stem gnsI) gnsI) (.fork (.stem gnsI) gnsI) :=
    (gnsI_run _).eval.evalD
  suffices H : ∀ a b r, Tree.EvalD a b r → a = .fork (.stem gnsI) gnsI →
      b = .fork (.stem gnsI) gnsI → False from
    fun h => H _ _ _ h rfl rfl
  intro a b r h
  induction h with
  | leaf z => intro ha; cases ha
  | stem u z => intro ha; cases ha
  | k y z => intro ha; cases ha
  | sk h1 _ =>
    intro ha hb
    cases ha
    cases hb
    exact absurd (Tree.EvalD.det hI h1) (gldNotK _ _ _)
  | s h1 _ h2 _ _ _ ih3 =>
    intro ha hb
    cases ha
    cases hb
    exact ih3 (Tree.EvalD.det hI h1).symm (Tree.EvalD.det hI h2).symm
  | tleaf w x y => intro ha; cases ha
  | tstem _ _ => intro ha; cases ha
  | tfork _ _ _ _ => intro ha; cases ha

theorem gldDiv_divD (x r : Tree) : ¬ Tree.EvalD gldDiv x r := by
  intro h
  obtain ⟨yz, h2, h3⟩ := gldSD_inv (Tree.EvalD.k gldOmega x) (gldNotK _ _) h
  have e : yz = gldOmega := Tree.EvalD.det h2 (Tree.EvalD.k gldOmega x)
  rw [e] at h3
  exact gldOmega_divD r h3

/-- The uncurried `K gldDiv` answers nowhere under `EvalD`. -/
theorem gldUncurryKDiv_divD (q r : Tree) : ¬ Tree.EvalD (gldUncurry (gnsK gldDiv)) q r := by
  intro h
  have hx : Tree.EvalD (gnsB (gnsK gldDiv) gnsFstT) q gldDiv :=
    Tree.EvalD.sk (Tree.EvalD.k (gnsK gldDiv) q)
  obtain ⟨yz, -, h3⟩ := gldSD_inv hx (gldNotK _ _) h
  exact gldDiv_divD _ _ h3

/-! ## Total lenses -/

/-- **A total disp lens**: both trees answer everywhere, strictly. -/
def GldLens.Total (D : GldLens) : Prop :=
  (∀ w, ∃ v, Tree.Eval D.fw w v) ∧ (∀ w e, ∃ x, GldApp2 D.bk w e x)

/-- **For total lenses, `lens_then` agrees with round 10's composite under
disp's evaluator.** -/
theorem gldThen_agreesD {L M : GldLens} (hL : L.Total) (hM : M.Total) :
    (∀ u v, Tree.EvalD (gldThen L M).fw u v ↔
      Tree.EvalD (gnsLensComp (gldToGns M) (gldToGns L)).fw u v) ∧
    (∀ w e x, GldApp2D (gldThen L M).bk w e x ↔
      Tree.EvalD (gnsLensComp (gldToGns M) (gldToGns L)).bw (.fork w e) x) := by
  refine ⟨fun _ _ => Iff.rfl, fun w e x => ?_⟩
  obtain ⟨v, hv⟩ := hL.1 w
  obtain ⟨x2, hx2⟩ := hM.2 v e
  obtain ⟨x0, hx0⟩ := hL.2 w x2
  have h0 : GldApp2 (gldThen L M).bk w e x0 := gldThen_bk_iff.2 ⟨v, x2, hv, hx2, hx0⟩
  have hag := (gldThen_agrees L M).2 w e
  have h0' : Tree.Eval (gnsLensComp (gldToGns M) (gldToGns L)).bw (.fork w e) x0 :=
    (hag x0).1 (gldUncurry_iff.2 h0)
  rw [gldApp2D_iff h0, gldEvalD_iff h0']
  exact gldUncurry_iff.symm.trans (hag x)

/-- **For total lenses and claims that answer everywhere, disp's law under
disp's evaluator is round 10's validity** (the law read as our tree
`gldHoldsT` answering `true` at every point). -/
theorem gldLawD_iff_valid {A B : Tree} {D : GldLens} (hA : (GldClaim.ofTree A).Answers)
    (hB : (GldClaim.ofTree B).Answers) (hD : D.Total) :
    (∀ w d, GldApp2D (gldHoldsT A B D) w d .leaf) ↔
      (gldToGns D).Valid (GldClaim.ofTree A).toGns (GldClaim.ofTree B).toGns := by
  have hex : ∀ w d, ∃ r0, GldApp2 (gldHoldsT A B D) w d r0 := by
    intro w d
    obtain ⟨x, hx⟩ := hD.2 w d
    obtain ⟨a, ha⟩ := hA w x
    by_cases hal : a = .leaf
    · obtain ⟨v, hv⟩ := hD.1 w
      obtain ⟨r, hr⟩ := hB v d
      exact ⟨r, gldHoldsT_iff.2 ⟨x, a, hx, ha, Or.inl ⟨hal, v, hv, hr⟩⟩⟩
    · exact ⟨.leaf, gldHoldsT_iff.2 ⟨x, a, hx, ha, Or.inr ⟨hal, rfl⟩⟩⟩
  have key : (∀ w d, GldApp2D (gldHoldsT A B D) w d .leaf) ↔
      D.Law (GldClaim.ofTree A) (GldClaim.ofTree B) := by
    constructor
    · intro h w d
      obtain ⟨r0, h0⟩ := hex w d
      exact gldHoldsT_iff.1 ((gldApp2D_iff h0).1 (h w d))
    · intro h w d
      obtain ⟨r0, h0⟩ := hex w d
      exact (gldApp2D_iff h0).2 (gldHoldsT_iff.2 (h w d))
  exact key.trans (gldLaw_iff_valid hA hD.1)

/-! ## Partial lenses -/

/-- **Under `EvalD`, our `lens_holds` tree with the constant `false` source
answers `true` everywhere**, for every target and every lens: the backward
map is never run. -/
theorem gldHoldsT_falseD (B : Tree) (D : GldLens) (w d : Tree) :
    GldApp2D (gldHoldsT gldFalseC B D) w d .leaf := by
  have hA : Tree.EvalD (gnsB gldFalseC gnsFstT) (.fork w d) (gnsK gldFalse) :=
    Tree.EvalD.sk (Tree.EvalD.k gldFalseC _)
  have hc : Tree.EvalD (gldHoldsCond gldFalseC D) (.fork w d) gldFalse := Tree.EvalD.sk hA
  have htri : Tree.EvalD (gldHoldsTri B D) gldFalse gldTrueK :=
    Tree.EvalD.tstem (Tree.EvalD.k gldTrueK .leaf)
  have hX : Tree.EvalD (gnsB (gldHoldsTri B D) (gldHoldsCond gldFalseC D)) (.fork w d)
      gldTrueK :=
    Tree.EvalD.s (Tree.EvalD.k _ _) (gldNotK_T _ _ _) hc htri
  have hP : Tree.EvalD (gldHoldsP gldFalseC B D) (.fork w d) .leaf := Tree.EvalD.sk hX
  exact ⟨_, (gldCurry_run1 _ w).eval.evalD,
    Tree.EvalD.s (Tree.EvalD.k _ _) (gldNotK _ _) (Tree.EvalD.stem w d) hP⟩

/-- **The strict characterisation fails under `EvalD` for a partial lens.**
The lens `⟨I, K gldDiv⟩` between `false` claims: the source answers
everywhere and the forward tree is total; the strict law fails at every
point, the `EvalD` law holds at every point, and validity fails, with the
uncurried backward tree answering nowhere even under `EvalD`. -/
theorem gldLawD_not_valid :
    (GldClaim.ofTree gldFalseC).Answers ∧
      (∀ w, ∃ v, Tree.Eval (GldLens.mk gnsI (gnsK gldDiv)).fw w v) ∧
      (∀ w d, ¬ (GldLens.mk gnsI (gnsK gldDiv)).LawAt (GldClaim.ofTree gldFalseC)
        (GldClaim.ofTree gldFalseC) w d) ∧
      (∀ w d, GldApp2D (gldHoldsT gldFalseC gldFalseC (GldLens.mk gnsI (gnsK gldDiv))) w d .leaf) ∧
      ¬ (gldToGns (GldLens.mk gnsI (gnsK gldDiv))).Valid (GldClaim.ofTree gldFalseC).toGns
        (GldClaim.ofTree gldFalseC).toGns ∧
      (∀ u y x, ¬ Tree.EvalD (gldToGns (GldLens.mk gnsI (gnsK gldDiv))).bw (.fork u y) x) := by
  refine ⟨gldFalseC_answers, fun w => ⟨w, (gnsI_run w).eval⟩, fun w d h => ?_,
    fun w d => gldHoldsT_falseD _ _ w d, fun hV => ?_, fun u y x => gldUncurryKDiv_divD _ _⟩
  · obtain ⟨x, a, ⟨g, hg, hx⟩, -⟩ := gldLawAt_iff.1 h
    rw [Tree.Eval.det hg (Tree.Eval.k gldDiv w)] at hx
    exact gldDiv_div _ _ hx
  · obtain ⟨v, x, -, hx, -⟩ := hV .leaf .leaf
    exact gldUncurryKDiv_divD _ _ hx.evalD

/-- **`gldThen_agrees` fails under `EvalD` for partial lenses.** With
`L = ⟨I, K (K △)⟩` and `M = ⟨I, K gldDiv⟩`: disp's curried composite answers
`△` everywhere under `EvalD`; round 10's paired composite answers nowhere
under `EvalD`; the curried composite answers nowhere strictly. -/
theorem gldThen_agreesD_fails :
    (∀ w e, GldApp2D (gldThen (GldLens.mk gnsI (gnsK (gnsK .leaf)))
      (GldLens.mk gnsI (gnsK gldDiv))).bk w e .leaf) ∧
    (∀ w e x, ¬ Tree.EvalD (gnsLensComp (gldToGns (GldLens.mk gnsI (gnsK gldDiv)))
      (gldToGns (GldLens.mk gnsI (gnsK (gnsK .leaf))))).bw (.fork w e) x) ∧
    (∀ w e x, ¬ GldApp2 (gldThen (GldLens.mk gnsI (gnsK (gnsK .leaf)))
      (GldLens.mk gnsI (gnsK gldDiv))).bk w e x) := by
  refine ⟨fun w e => ?_, fun w e x h => ?_, fun w e x h => ?_⟩
  · have h1 : Tree.EvalC (gnsK (gnsK .leaf)) w (gnsK .leaf) 1 := Tree.EvalC.k _ _
    have h2 : Tree.EvalC gnsI w w (gnsIdC w) := gnsI_run w
    have h3 : Tree.EvalC (gnsK gldDiv) w gldDiv 1 := Tree.EvalC.k _ _
    refine ⟨_, (gldThenBk_run1 (L := GldLens.mk gnsI (gnsK (gnsK .leaf)))
      (M := GldLens.mk gnsI (gnsK gldDiv)) h1 h2 h3).eval.evalD, ?_⟩
    exact Tree.EvalD.sk (Tree.EvalD.k (gnsK .leaf) e)
  · have hU : ∀ w', gldUncurry (gnsK (gnsK .leaf)) ≠ .fork .leaf w' := gldNotK _ _
    obtain ⟨y, hy, -⟩ := gldBD_inv hU h
    obtain ⟨ra, rb, -, hQ, -⟩ := gldPairD_inv hy
    obtain ⟨q, -, hq⟩ := gldBD_inv (g := gldUncurry (gnsK gldDiv)) (gldNotK _ _) hQ
    exact gldUncurryKDiv_divD _ _ hq
  · obtain ⟨v, x2, -, ⟨g, hg, hx2⟩, -⟩ := gldThen_bk_iff.1 h
    rw [Tree.Eval.det hg (Tree.Eval.k gldDiv v)] at hx2
    exact gldDiv_div _ _ hx2

/-- **The strict failure of composition does not transfer to `EvalD` for our
trees.** For the composite of `gldThen_law_fails`, the backward map answers
nowhere under `EvalD`, yet our `lens_holds` tree with the `false` source
answers `true` everywhere under `EvalD`. -/
theorem gldThen_law_failsD :
    (∀ w e x, ¬ GldApp2D (gldThen (GldLens.mk gldDiv (gnsK gnsI))
      (GldLens.mk gnsI gldStrictKI)).bk w e x) ∧
    (∀ w e, GldApp2D (gldHoldsT gldFalseC gldFalseC
      (gldThen (GldLens.mk gldDiv (gnsK gnsI)) (GldLens.mk gnsI gldStrictKI))) w e .leaf) := by
  refine ⟨fun w e x h => ?_, fun w e => gldHoldsT_falseD _ _ w e⟩
  obtain ⟨g, hg, -⟩ := h
  obtain ⟨ra, rb, -, hQ, -⟩ := gldPairD_inv hg
  have hS : ∀ w', gldStrictKI ≠ .fork .leaf w' := gldNotK_T _ _ _
  obtain ⟨y, hy, -⟩ := gldBD_inv hS hQ
  exact gldDiv_divD _ _ hy

end Gat
end TreeCalculus
