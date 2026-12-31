/-
# Graded Löb in the type theory: the sound rule holds, the total rule is refused

`gdPres` (`GatGrade`) has Löb's rule `löb : Step Γ A n → □ₙ A` for the partial
box, and `GatGradeModel` interprets it, in a model made of programs with
exact costs, by the fixed point `fixOf` of `Guarded`: if a step turns thunks
correct up to `j` steps into thunks correct up to `j + 1`, for all `j < n`,
its fixed point is correct up to `n` steps (`gdLob`). This module shows the
other side, inside the type theory and in that model, mirroring
`GradedLob.tbox_lob_fails` (the total box obeys Löb at no grade) and
`GradedLob.glob` (the partial box obeys it at every grade).

**The total box.** `■ₙ A` holds thunks that do finish within `n` steps.
* In `gdPres` no term of `■₀ Bool` over `◇` is derivable (`gdTBox0_empty`):
  nothing finishes in zero steps, and the model is sound.
* `gdPresT` adds total Löb `löbT : TStep Γ A n → ■ₙ A`; it is well formed
  (`gdPresT_wf`) and derives `◇ ⊢ löbT tid : ■₀ Bool` (`gdLobT_derivable`).
  Hence **no model that interprets the symbols of `gdPres` as `gdModel`
  does is a model of `gdPresT`**, whatever it does with `löbT`
  (`gdLobT_no_model`).
* At every grade `n`, over `◇` and `Bool`, the identity is a total step
  (`TStep` holds of it) and its fixed point, which is what `löbT` would give
  if it were interpreted as the model interprets `löb`, is in no `■ₙ Bool`:
  it never finishes (`gdFixId_diverges`, `gdLobT_fix_fails`).

**The partial box.** The same fixed point of the identity is in every
`□ₙ Bool` (`gdLob_id`): each unfolding costs a step, so for the partial box
Löb holds even for steps that only preserve `□ⱼ` (`gdLob_now`), the identity
among them; the difference between the two boxes is what is promised, not the
shift. The identity is not a guarded step in the sense of `gdPres` (`gdId_not_step`):
over `Bool`, it sends a thunk returning a non-boolean in one step, which is
in `□₀`, to itself, which is not in `□₁`. Löb's rule gives partial
correctness, not termination: the derivable `◇ ⊢ löb (lmap q) : □₂ Bool`
(`gdLoop_check`, the step that runs the recursive call and returns its
result) is interpreted by a thunk that never finishes (`gdLoop_diverges`),
which is in every `□ₙ Bool`, vacuously. A box can also finish: the thunk of
`tnext true` returns `tt` in exactly one step (`gdTNextTrue_run`), and
`run (tnext true) = true` is derivable (`gdRunNext_check`).

* **`gdTBox0_empty`**             `¬ Derivable gdPres (◇ ⊢ t : ■₀ Bool)` for every `t`
* **`gdLobT_no_model`**           a model of `gdPresT` agreeing with `gdModel` below 91 does not
                                  exist
* `gdFixId_diverges`, **`gdLobT_fix_fails`**   at every grade: `tid` is a total step, the
                                  fixed point of the identity is not in the total box
* `gdLob_now`, `gdLob_id`         Löb holds for the partial box even without the shift, so the
                                  fixed point of the identity is in every `□ₙ`
* `gdId_not_step`                 the identity is not a guarded step at grade 1
* `gdLoop_ev`, `gdLoop_thunk`, **`gdLoop_diverges`**   `löb (lmap q)` is a box that never
                                  finishes
* `gdTNextTrue_ev`, `gdTNextTrue_run`   `tnext true` finishes in one step

Not proved here. `gdLobT_no_model` uses grade `0`, where the total box is
empty and every program is a total step; at grades `n ≥ 1` the failure is
shown for the fixed-point interpretation only (`gdLobT_fix_fails`), not for
every interpretation of `löbT`: a model could interpret `löbT` by some other
thunk of `■ₙ A` when one exists, and the theory has no equation (such as an
unfolding law `löbT F = F (löbT F)`) that would rule this out. The refusal is
semantic: no false *equation* between terms of `TT.pres` is derived from total
Löb here (`gdPresT` derives a term of a sort that is empty in the model, not
`true = false`). As in `GatGradeModel`, the costs are those of `EvalC` on the
model's programs.
-/
import TreeCalculus.GatGradeModel

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The total box at grade `0` -/

/-- **Nothing derivable is in `■₀ Bool`**: soundness of `gdModel`, where no
thunk finishes in zero steps. -/
theorem gdTBox0_empty (t : Tm) :
    ¬ Derivable gdPres (.tm [] t (gdTBxS Examples.TT.emp Examples.TT.bool0 gdZ)) := by
  intro h
  have H := gdModel_sound h [] [] trivial
  gd_simp
  obtain ⟨S, c, c', -, -, -, -, r, r', m, m', e, hm, -⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  have := e.pos
  omega

/-- **Total Löb has no model of this kind**: any model of `gdPresT` that
interprets the 91 symbols of `gdPres` as `gdModel` does would make the
derivable `◇ ⊢ löbT tid : ■₀ Bool` hold, and `■₀ Bool` is empty. -/
theorem gdLobT_no_model (M : Model Tree)
    (hag : ∀ j, j < 91 → M.rel j = gdModel.rel j ∧ M.op j = gdModel.op j) :
    ¬ M.IsModel gdPresT := by
  intro hM
  have H := Model.sound_of_WF gdPresT_wf hM gdLobT_derivable [] [] trivial
  have hA : ggSymSrt 91 (gdTBxS Examples.TT.emp Examples.TT.bool0 gdZ) = true := rfl
  have e := ggRen_srel gdModel M id 91 hag _ hA []
  rw [ggRen_id_srt (rn := id) (fun _ _ => rfl) _ hA] at e
  rw [e] at H
  gd_simp
  obtain ⟨S, c, c', -, -, -, -, r, r', m, m', f, hm, -⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  have := f.pos
  omega

/-! ## The fixed point of the identity, at every grade -/

/-- The fixed point of the identity never finishes: each run would contain a
strictly cheaper run of itself (`fixT_unfold`). -/
theorem gdFixId_diverges (r : Tree) (m : Nat) : ¬ EvalC (fixOf idT) .leaf r m := by
  suffices H : ∀ N m, m < N → ∀ r, ¬ EvalC (fixOf idT) .leaf r m from H (m + 1) m (by omega) r
  intro N
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro m hm r h
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det (idT_eval _)
    exact ih m' (by omega) r h'

/-- **Total Löb fails at every grade for the fixed point** (as
`GradedLob.tbox_lob_fails`): over `◇` and `Bool`, at grade `n`, the program of
`tid` is a total step, and the program `löb` would give it, the fixed point
of the identity at the one environment, is not in `■ₙ Bool`. -/
theorem gdLobT_fix_fails (n : Nat) :
    gdModel.rel 89 [.leaf, .fork .leaf .leaf, gdNat n] (.fork .leaf idT) (.fork .leaf idT) ∧
      ¬ gdModel.rel 84 [.leaf, .fork .leaf .leaf, gdNat n] (compT fixT (.fork .leaf idT))
        (compT fixT (.fork .leaf idT)) := by
  constructor
  · exact (gdModel_rel89 _ _ _).2 (gdLidT_rel (gpKTy .bool _))
  · intro H
    obtain ⟨S, c, c', -, -, e1, -, r, r', m, m', f, -⟩ :=
      (gdModel_rel84 _ _ _).1 H .leaf .leaf ⟨rfl, rfl⟩
    obtain rfl := e1.det (compT_eval (Eval.k _ _) (fixT_eval idT))
    exact gdFixId_diverges r m f

/-- **Löb without the shift.** Each unfolding of `fixOf` costs at least one
step (`fixT_unfold`), so in this cost model the fixed point of a step that
only *preserves* `□ⱼ`, for every `j < n`, is already in `□ₙ`; the rule of
`gdPres` asks for the stronger, shifted hypothesis (`gdStep`). -/
theorem gdLob_now {S : PER} {n : Nat} {s : Tree}
    (hs : ∀ j, j < n → ∀ c, gdPB S j c → ∃ sc, Eval s c sc ∧ gdPB S j sc) :
    gdPB S n (fixOf s) := by
  suffices H : ∀ j, j ≤ n → gdPB S j (fixOf s) from H n (Nat.le_refl n)
  intro j
  induction j with
  | zero => intro _; exact gdPB_zero S _
  | succ j ih =>
    intro hj
    obtain ⟨sc, hsc, hP⟩ := hs j (by omega) _ (ih (by omega))
    intro r m h hm
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det hsc
    exact hP r m' h' (by omega)

/-- **The same fixed point, read partially** (as `GradedLob.glob`): the
identity preserves every partial box, and the fixed point of the identity is
in `□ₙ` at every grade, vacuously, since it never finishes. Read totally it
is in no `■ₙ` (`gdLobT_fix_fails`). -/
theorem gdLob_id (S : PER) (n : Nat) : gdPB S n (fixOf idT) :=
  gdLob_now fun _ _ c hc => ⟨c, idT_eval c, hc⟩

/-- **The identity is not a guarded step**: over `Bool`, the thunk `K (△ △)`
is in `□₀` (nothing is observed in zero steps) and returns a non-boolean in
one step, so the identity does not send it into `□₁`. Partial Löb therefore
does not apply to the identity. -/
theorem gdId_not_step : ¬ gdStep boolPER 1 idT := by
  intro h
  obtain ⟨sc, e, hP⟩ := h 0 (by omega) (.fork .leaf (.fork .leaf .leaf)) (gdPB_zero _ _)
  obtain rfl := e.det (idT_eval _)
  have := hP _ 1 (EvalC.k _ _) (Nat.le_refl 1)
  rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-! ## Löb gives partial correctness, not termination -/

/-- The model's program for `löb (lmap q)` over `◇`. -/
theorem gdLoop_ev : gdModel.ev [] gdLoop = compT fixT (gdLmapP sndT) := rfl

/-- At the one environment of `◇`, it gives the fixed point of the step of
`lmap q`. -/
theorem gdLoop_thunk : Eval (gdModel.ev [] gdLoop) .leaf (fixOf (gdLmapAt sndT .leaf)) := by
  rw [gdLoop_ev]
  exact compT_eval (gdLmapP_eval _ _) (fixT_eval _)

/-- **The thunk of `löb (lmap q)` never finishes**: a run unfolds to the
thunk of `lmap q`, which runs the fixed point again, strictly more cheaply. -/
theorem gdLoop_diverges (r : Tree) (m : Nat) :
    ¬ EvalC (fixOf (gdLmapAt sndT .leaf)) .leaf r m := by
  suffices H : ∀ N m, m < N → ∀ r, ¬ EvalC (fixOf (gdLmapAt sndT .leaf)) .leaf r m from
    H (m + 1) m (by omega) r
  intro N
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro m hm r h
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det (gdLmapAt_eval _ _ _)
    obtain ⟨r1, m1, hrun, hm1, -⟩ := gdLmapThunk_run h'
    exact ih m1 (by omega) r1 hrun

/-- The model's program for `tnext true : ■₁ Bool` over `◇`. -/
theorem gdTNextTrue_ev :
    gdModel.ev [] (gdTNextTm Examples.TT.emp Examples.TT.bool0 gdZ
      (Examples.TT.trueTm Examples.TT.emp)) = compT (.stem .leaf) (.fork .leaf tt) := rfl

/-- **`tnext true` finishes in exactly one step**: its thunk at the one
environment is `K tt`, and `K tt △` returns `tt` in one step of `EvalC`. -/
theorem gdTNextTrue_run :
    Eval (compT (.stem .leaf) (.fork .leaf tt)) .leaf (.fork .leaf tt) ∧
      EvalC (.fork .leaf tt) .leaf tt 1 :=
  ⟨compT_eval (Eval.k _ _) (Eval.stem _ _), EvalC.k _ _⟩


end Gat
end TreeCalculus
