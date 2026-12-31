/-
# Stage-indexed boxes: Löb's equation with content, grades seen through equations, the boundary

Consequences of the model `gblModel` (`GatBoxFixModel`) of `gblPres`
(`GatBoxFix`). Throughout, *derivable* means derivable in `gblPres` (checked
by `check`), and *not derivable* is proved by soundness of `gblModel`: a
metatheorem about the theory, which the theory itself does not state.

**The box equality is not trivial.** `◇ ⊢ now true = now false : □₀ Bool` is
derivable (all elements of `□₀ A` are equal, axiom 87), and
`◇ ⊢ now true = now false : □₁ Bool` is not (`gblNow01`): in the model the two
stage programs answer `stem tt` and `stem ff` at stage `0`.

**Löb's fixed-point equation has content.** The equation
`löb · s = ap s (down (löb · s))` (axiom 100) holds in the model
(`gblUnfold_rel`), where it determines `löb · s` up to the box's equality
(`gblFix_unique`). Derivable instances: `◇ ⊢ löb · lk (now true) = now true :
□₁ Bool` (`gblUnfoldK_check`) and the one-step unfolding of `löb · lmap (λx.
x)` (`gblUnfoldL_check`). In the model the latter is the stage program that
answers `△` at every stage (`gblLoop_never`), so `◇ ⊢ löb · lmap (λx. x) = now
true : □₁ Bool` is not derivable (`gblLoop_ne`): the guarded loop and a value
are different boxes, which the trivial equality of `GatBox` could not say.

**Grades are seen through equations.**
* `done?` reads a box at its last stage: `◇ ⊢ done? (later (now true)) = true :
  Bool` is derivable at grade `1` and **not derivable at grade `0`**, where
  `◇ ⊢ done? (later (now true)) = false : Bool` is derivable instead
  (`gblDone_grade`): a Bool equation that holds one grade up and fails one
  grade down;
* in the other direction, between boxes: `◇ ⊢ later (now true) = later (now
  false) : □₁ Bool` is derivable and the same equation one grade up, at
  `□₂ Bool`, is not (`gblLater_grade`): a higher grade observes more stages,
  so it identifies fewer elements.

**Grade arithmetic.** `◇ ⊢ 1 + 1 = 2 : Gr` is derivable and `◇ ⊢ 1 + 1 = 1 :
Gr` is not (`gblPlus_judg`); `delay` by a sum, and the law `map f (delay m c)
= delay m (map f c)`, hold in the model for all grades (`gblMapDelay_rel`).

**The boundary.** In `gblPresT` (total steps, `tid`, total Löb) the judgement
`◇ ⊢ löbT · tid : ■₀ Bool` is derivable, so no model interpreting the 110
symbols of `gblPres` as `gblModel` does is a model of `gblPresT`
(`gblLobT_no_model`); and at every grade the reading of `löbT` by the
fixed-point combinator fails, while the same program is a term of Löb's type
(`gblLobT_fix_fails`).

* `gblNow01`, `gblTriv0_derivable`          grade `0` identifies, grade `1` separates
* `gblUnfoldK_derivable`, `gblUnfoldL_derivable`, **`gblLoop_never`**, **`gblLoop_ne`**   the
                                  fixed-point equation and what it says in the model
* **`gblDone_grade`**, **`gblLater_grade`**   grades seen through equations
* `gblPlus_judg`, `gblDelay1_derivable`, `gblMapDelay_derivable`   grade arithmetic
* `gblFixId_diverges`, **`gblLobT_no_model`**, **`gblLobT_fix_fails`**   the total-Löb boundary

Not proved here. The non-derivability results are relative to `gblPres`:
they say these judgements have no derivation there, not that no extension
could derive them. Uniqueness of guarded fixed points (`gblFix_unique`) is a
fact about the model, not a derivable rule (the theory has no equality
hypotheses, and an internal proof would need induction on grades). The
stages count applications of `later`, not `EvalC` steps: unlike `GatBox`,
this model says nothing about running time, and `löb · lmap (λx. x)` is not a
diverging thunk here but a stage program that terminates at every stage with
"not finished". `gblLobT_no_model` uses grade `0`; at grades `n ≥ 1` only the
fixed-point reading of `löbT` is refuted, as in `GatBoxFacts`.
-/
import TreeCalculus.GatBoxFixModel

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Separating stage programs -/

theorem gblKBool (R : PER) : gblTyRel R (.fork .leaf .leaf) (.fork .leaf .leaf) := gblKTy .bool R

/-- Two stage programs whose observations at a stage below `n` disagree are
not equal in `□ₙ`. -/
theorem gblAg_sep {S : PER} {n k : Nat} {c c' o o' : Tree} (hk : k < n)
    (h1 : Eval c (gdNat k) o) (h2 : Eval c' (gdNat k) o') (hno : ¬ gblObs S o o') :
    ¬ gblAg S n c c' := by
  intro h
  obtain ⟨p, p', f1, f2, hp⟩ := h k hk
  obtain rfl := h1.det f1
  obtain rfl := h2.det f2
  exact hno hp

theorem gblObs_tt_ff : ¬ gblObs boolPER (.stem tt) (.stem ff) := by
  rintro (⟨h, -⟩ | ⟨r, r', h1, h2, hr⟩)
  · cases h
  · injection h1 with e1
    injection h2 with e2
    subst e1 e2
    rcases hr with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem gblObs_leaf_stem (r : Tree) : ¬ gblObs boolPER .leaf (.stem r) := by
  rintro (⟨-, h⟩ | ⟨r1, r2, h1, -, -⟩)
  · cases h
  · cases h1

/-- A closed equation at `□ₙ Bool` that holds in the model relates the
programs' elements at the one environment of `◇`. -/
theorem gblBoxBool_el {n c c' : Tree}
    (H : gblTmRel grUnit (gblModP gblTag0 n (.fork .leaf .leaf)) c c') :
    ∃ y y', Eval c .leaf y ∧ Eval c' .leaf y' ∧ gblAg boolPER (gdGrade n) y y' := by
  obtain ⟨S, y, y', a1, -, e1, e2, hy⟩ :=
    (gblTm_box (gblKBool _)).1 H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := gblAt_det a1 (gblK_at .bool)
  exact ⟨y, y', e1, e2, hy⟩

/-! ## The box equality is not trivial -/

/-- `◇ ⊢ now true = now false : □₀ Bool` is derivable. -/
theorem gblTriv0_derivable : Derivable gblPres gblTriv0J := check_sound _ gblTriv0_check

/-- **Grade `0` identifies `now true` and `now false`, grade `1` does not.** -/
theorem gblNow01 :
    Derivable gblPres gblTriv0J ∧
      ¬ Derivable gblPres (.tmEq [] (gblNowT 1) (gblNowF 1) (gblBS 1)) := by
  refine ⟨gblTriv0_derivable, fun h => ?_⟩
  have H : gblTmRel grUnit (gblModP gblTag0 (.stem .leaf) (.fork .leaf .leaf))
      (gblNowP (.fork .leaf tt)) (gblNowP (.fork .leaf ff)) := gblModel_sound h [] trivial
  obtain ⟨y, y', e1, e2, hy⟩ := gblBoxBool_el H
  obtain rfl := e1.det (gblNowP_eval (Eval.k _ _))
  obtain rfl := e2.det (gblNowP_eval (Eval.k _ _))
  exact gblAg_sep (k := 0) (by decide) (gblNowEl_obs _ _) (gblNowEl_obs _ _) gblObs_tt_ff hy

/-! ## Löb's fixed-point equation -/

theorem gblUnfoldK_derivable : Derivable gblPres gblUnfoldKJ := check_sound _ gblUnfoldK_check
theorem gblUnfoldL_derivable : Derivable gblPres gblUnfoldLJ := check_sound _ gblUnfoldL_check

/-- The fixed point of an `lmap` step answers `△` at every stage. -/
theorem gblLmapFix_never {f x h : Tree} (hf : Eval f x h) :
    ∀ k, Eval (fixOf (gblLmapAt f x)) (gdNat k) .leaf
  | 0 => fixT_fold (gblLmapAt_eval hf _) (gblLaterEl_zero _)
  | k + 1 =>
    fixT_fold (gblLmapAt_eval hf _) (gblLaterEl_succ (gblMapV_leaf (gblLmapFix_never hf k)))

/-- **`löb · lmap (λx. x)` is the box that never finishes**: its program gives,
at the one environment, the fixed point of the step `c ↦ later (map id c)`,
which answers `△` at every stage. -/
theorem gblLoop_never :
    Eval (gblModel.ev [] gblLoop) .leaf (fixOf (gblLmapAt (curryT sndT) .leaf)) ∧
      ∀ k, Eval (fixOf (gblLmapAt (curryT sndT) .leaf)) (gdNat k) .leaf := by
  refine ⟨?_, gblLmapFix_never (curry_eval _ _)⟩
  show Eval (gblLobApp (gblLmapP (curryT sndT))) .leaf _
  exact gblLobApp_eval (gblLmapP_eval _ _)

/-- **`◇ ⊢ löb · lmap (λx. x) = now true : □₁ Bool` is not derivable**: the
guarded loop has not finished at stage `0`, `now true` has. -/
theorem gblLoop_ne : ¬ Derivable gblPres (.tmEq [] gblLoop (gblNowT 1) (gblBS 1)) := by
  intro h
  have H : gblTmRel grUnit (gblModP gblTag0 (.stem .leaf) (.fork .leaf .leaf))
      (gblModel.ev [] gblLoop) (gblNowP (.fork .leaf tt)) := gblModel_sound h [] trivial
  obtain ⟨y, y', e1, e2, hy⟩ := gblBoxBool_el H
  obtain rfl := e1.det gblLoop_never.1
  obtain rfl := e2.det (gblNowP_eval (Eval.k _ _))
  exact gblAg_sep (k := 0) (by decide) (gblLoop_never.2 0) (gblNowEl_obs _ _)
    (gblObs_leaf_stem _) hy

/-! ## Grades seen through equations -/

theorem gblDone1_derivable : Derivable gblPres gblDone1J := check_sound _ gblDone1_check
theorem gblDone0_derivable : Derivable gblPres gblDone0J := check_sound _ gblDone0_check

/-- **A Bool equation that holds one grade up and fails one grade down**:
`◇ ⊢ done? (later (now true)) = true : Bool` is derivable at grade `1`, not at
grade `0`, where `= false` is derivable. -/
theorem gblDone_grade :
    Derivable gblPres (.tmEq [] (gblDoneLN 1) gblTrue (Examples.CwF.TmS Examples.TT.emp gblB)) ∧
      ¬ Derivable gblPres (.tmEq [] (gblDoneLN 0) gblTrue
        (Examples.CwF.TmS Examples.TT.emp gblB)) ∧
      Derivable gblPres (.tmEq [] (gblDoneLN 0) gblFalse
        (Examples.CwF.TmS Examples.TT.emp gblB)) := by
  refine ⟨gblDone1_derivable, fun h => ?_, gblDone0_derivable⟩
  have H : gblTmRel grUnit (.fork .leaf .leaf)
      (gblDoneP .leaf (gblLaterP (gblNowP (.fork .leaf tt)))) (.fork .leaf tt) :=
    gblModel_sound h [] trivial
  obtain ⟨S, y, y', a1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := gblAt_det a1 (gblK_at .bool)
  obtain rfl := e1.det (gblDoneP_eval (gblLaterP_eval (gblNowP_eval (Eval.k _ _)))
    (gblLaterEl_zero _) gblPost2_leaf)
  obtain rfl := e2.det (Eval.k _ _)
  rcases hy with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

theorem gblLaterTriv_derivable : Derivable gblPres gblLaterTrivJ :=
  check_sound _ gblLaterTriv_check

/-- **A box equation that holds at grade `1` and fails at grade `2`**:
`◇ ⊢ later (now true) = later (now false)` is derivable at `□₁ Bool` and not
at `□₂ Bool`. -/
theorem gblLater_grade :
    Derivable gblPres gblLaterTrivJ ∧
      ¬ Derivable gblPres (.tmEq [] (gblLaterTm Examples.TT.emp gblB (gblNum 1) (gblNowT 1))
        (gblLaterTm Examples.TT.emp gblB (gblNum 1) (gblNowF 1)) (gblBS 2)) := by
  refine ⟨gblLaterTriv_derivable, fun h => ?_⟩
  have H : gblTmRel grUnit (gblModP gblTag0 (.stem (.stem .leaf)) (.fork .leaf .leaf))
      (gblLaterP (gblNowP (.fork .leaf tt))) (gblLaterP (gblNowP (.fork .leaf ff))) :=
    gblModel_sound h [] trivial
  obtain ⟨y, y', e1, e2, hy⟩ := gblBoxBool_el H
  obtain rfl := e1.det (gblLaterP_eval (gblNowP_eval (Eval.k _ _)))
  obtain rfl := e2.det (gblLaterP_eval (gblNowP_eval (Eval.k _ _)))
  exact gblAg_sep (k := 1) (by decide) (gblLaterEl_succ (gblNowEl_obs _ _))
    (gblLaterEl_succ (gblNowEl_obs _ _)) gblObs_tt_ff hy

/-! ## Grade arithmetic -/

theorem gblPlus_derivable : Derivable gblPres gblPlusJ := check_sound _ gblPlus_check
theorem gblDelay1_derivable : Derivable gblPres gblDelay1J := check_sound _ gblDelay1_check
theorem gblMapDelay_derivable : Derivable gblPres gblMapDelayJ := check_sound _ gblMapDelay_check

/-- **`◇ ⊢ 1 + 1 = 2 : Gr` is derivable, `◇ ⊢ 1 + 1 = 1 : Gr` is not.** -/
theorem gblPlus_judg :
    Derivable gblPres gblPlusJ ∧
      ¬ Derivable gblPres (.tmEq [] (gblPlusTm (gblNum 1) (gblNum 1)) (gblNum 1) gblGrS) := by
  refine ⟨gblPlus_derivable, fun h => ?_⟩
  have H : gblModel.rel 73 [] (gblPlus (.stem .leaf) (.stem .leaf)) (.stem .leaf) :=
    gblModel_sound h [] trivial
  obtain ⟨e, -⟩ := H
  exact absurd e (by decide)

/-! ## The boundary: total Löb -/

/-- **Total Löb has no model of this kind**: a model of `gblPresT` that
interprets the 110 symbols of `gblPres` as `gblModel` does would make the
derivable `◇ ⊢ löbT · tid : ■₀ Bool` hold, and `■₀ Bool` is empty. -/
theorem gblLobT_no_model (M : Model Tree)
    (hag : ∀ j, j < 110 → M.rel j = gblModel.rel j ∧ M.op j = gblModel.op j) :
    ¬ M.IsModel gblPresT := by
  intro hM
  have H := Model.sound_of_WF gblPresT_wf hM gblLobT_derivable [] [] trivial
  have hA : ggSymSrt 110 (Examples.CwF.TmS Examples.TT.emp (gblTBoxTy Examples.TT.emp gblB gblZ)) =
      true := rfl
  have e := ggRen_srel gblModel M id 110 hag _ hA []
  rw [ggRen_id_srt (rn := id) (fun _ _ => rfl) _ hA] at e
  rw [e] at H
  have H' : gblTmRel grUnit (gblModP gblTag2 .leaf (.fork .leaf .leaf)) (M.ev [] gblLobTT)
      (M.ev [] gblLobTT) := H
  obtain ⟨S, c, c', -, -, -, -, hc⟩ := (gblTm_tbox (gblKBool _)).1 H' .leaf .leaf ⟨rfl, rfl⟩
  exact gblTBox_zero _ _ _ hc

/-- The fixed point of the identity never answers, at any input. -/
theorem gblFixId_diverges (v r : Tree) : ¬ Eval (fixOf idT) v r := by
  intro h
  obtain ⟨m, hm⟩ := h.cost
  suffices H : ∀ N m, m < N → ∀ r, ¬ EvalC (fixOf idT) v r m from H (m + 1) m (by omega) r hm
  intro N
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro m hm r h
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det (idT_eval _)
    exact ih m' (by omega) r h'

/-- The program of `Π (TGd A n) (■ₙ A)[p]`, the type of `löbT`. -/
def gblTLobTyP (n a : Tree) : Tree :=
  gpPiP (gblModP gblTag3 n a) (compT (gblModP gblTag2 n a) fstT)

/-- **Total Löb fails at every grade for the fixed-point reading**, and Löb
holds there. Over `◇` and `Bool`, at grade `n`: the program of `tid` (`K idT`)
is a term of `TGd Bool n`; the program of `löb` (`K fixT`) is a term of
`Π (Gd Bool n) (□ₙ₊₁ Bool)[p]`; and the same program is not a term of
`Π (TGd Bool n) (■ₙ Bool)[p]`, since it sends the identity total step to its
fixed point, which never answers. -/
theorem gblLobT_fix_fails (n : Nat) :
    gblTmRel grUnit (gblModP gblTag3 (gdNat n) (.fork .leaf .leaf)) (.fork .leaf idT)
        (.fork .leaf idT) ∧
      gblTmRel grUnit (gblLobTyP (gdNat n) (.fork .leaf .leaf)) (.fork .leaf fixT)
        (.fork .leaf fixT) ∧
      ¬ gblTmRel grUnit (gblTLobTyP (gdNat n) (.fork .leaf .leaf)) (.fork .leaf fixT)
        (.fork .leaf fixT) := by
  refine ⟨(gblTm_tgd (gblKBool _)).2 (gblTid_rel (gblKBool _)), gblLob_tm (gblKBool _), ?_⟩
  intro H
  obtain ⟨Sa, Sb, g, g', a1, -, b1, -, e1, -, hg⟩ :=
    (gblArr_tm (gblModP_rel (n := gdNat n) gblTag3_lt (gblKBool _))
      (gblModP_rel (n := gdNat n) gblTag2_lt (gblKBool _))).1 H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := gblAt_det a1 (gblModP_at gblTag3_lt (gblK_at .bool))
  obtain rfl := gblAt_det b1 (gblModP_at gblTag2_lt (gblK_at .bool))
  obtain rfl := e1.det (Eval.k _ _)
  obtain ⟨-, hm⟩ := hg
  have hid : (gblTStepP (gdGrade (gdNat n)) boolPER).rel idT idT :=
    fun c c' h => ⟨c, c', idT_eval c, idT_eval c', h⟩
  obtain ⟨y, y', ey, -, hy⟩ := hm idT idT hid
  obtain rfl := ey.det (fixT_eval idT)
  have hy' : gblTAg boolPER (gdGrade (gdNat n)) (fixOf idT) y' := hy
  obtain ⟨-, k, -, r, f⟩ := hy'
  exact gblFixId_diverges _ _ f

end Gat
end TreeCalculus
