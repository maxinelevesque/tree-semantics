/-
# Graded box types: Löb's reading, observable grades, and the total-Löb boundary

Consequences of the model `gbModel` (`GatBoxModel`) of `gbPres` (`GatBox`),
the type theory with graded box types and Löb as a term.

**Löb is the fixed-point combinator.** The term `löb : Π (Gd A n) (□ₙ A)[p]`
is interpreted by the program that returns `fixT` at every environment
(`gbLob_ev`), so for every closed step `s`, the application `löb · s` is
interpreted by a program that computes the fixed point `fixOf y` of the
step `y` that `s` denotes (`gbLobAt_fix`). Two runs: the derivable
`◇ ⊢ löb · lmap (λx. x) : □₂ Bool` (`gbLoop_check`) is the fixed point of a
step that runs the recursive call first, and never finishes (in fact no
fixed point of an `lmap` step finishes, `gbLmapFix_diverges`); the derivable
`◇ ⊢ löb · lk (next true) : □₂ Bool` is the fixed point of a constant step,
and returns `tt` (`gbStop_fix`). Löb gives partial correctness, not
termination.

**What the grades change, inside the theory.** No GAT judgement says "not",
so the grade shows in what is and is not derivable:
* the **total box** at grade 1 is inhabited and at grade 0 is not:
  `◇ ⊢ tnext true : ■₁ Bool` is derivable, and `◇ ⊢ t : ■₀ Bool` is
  derivable for no term `t` (`gbTBox_grade`);
* **the variable keeps its grade**: `x : □₁ Bool ⊢ down x : □₀ Bool` is
  derivable (`gbDownFn_check`), but `x : □₀ Bool ⊢ x : □₁ Bool` is not
  (`gbUp_not`), a judgement whose context contains a box: the variable cannot
  be reused unchanged at the higher grade (functions that raise the grade
  exist, `λx. next₁ true` or `λx. map id x`, but they change the term);
* the types and the universe codes differ: `◇ ⊢ □₀ Bool = □₁ Bool : Ty ◇`,
  `◇ ⊢ ■₀ Bool = ■₁ Bool : Ty ◇` and `◇ ⊢ box bool 0 = box bool 1 : U` are
  not derivable (`gbBoxTy_ne`, `gbTBoxTy_ne`, `gbBoxCode_ne`).
All the non-derivability results are proved by soundness of `gbModel`, so
they are metatheorems about the theory; the theory itself proves none of
them.

**The boundary.** `gbPresT` adds total steps, the identity total step `tid`
and total Löb `löbT : Π (TGd A n) (■ₙ A)[p]`, and derives
`◇ ⊢ löbT · tid : ■₀ Bool` (`gbLobT_derivable`). So **no model that
interprets the 99 symbols of `gbPres` as `gbModel` does is a model of
`gbPresT`**, whatever it does with the three new symbols (`gbLobT_no_model`).
At every grade `n`, over `◇` and `Bool`, the program of `tid` is a term of
`TGd Bool n`, and the program that interprets `löb`, `K fixT`, is a term of
`Π (Gd Bool n) (□ₙ Bool)[p]` but not of `Π (TGd Bool n) (■ₙ Bool)[p]`: the
fixed point of the identity never finishes (`gbLobT_fix_fails`). This is
`GatGradeLob`'s boundary, now with boxes as types and Löb as a term.

* `gbLob_ev`, **`gbLobAt_fix`**   `löb` is `K fixT`; `löb · s` computes `fixOf` of `s`'s step
* `gbLoop_fix`, `gbLmapFix_diverges`, **`gbLoop_diverges`**   `löb · lmap (λx. x)` never
                                  finishes
* `gbStop_fix`                    `löb · lk (next true)` returns `tt`
* **`gbTBox_grade`**              `■₁ Bool` has a derivable element and `■₀ Bool` none
* **`gbUp_not`**                  `x : □₀ Bool ⊢ x : □₁ Bool` is not derivable
* `gbPBox01_ne`, `gbTBox01_ne`, **`gbBoxTy_ne`**, `gbTBoxTy_ne`, **`gbBoxCode_ne`**   the
                                  grades `0` and `1` give different PERs, types and codes
* **`gbLobT_no_model`**, **`gbLobT_fix_fails`**   total Löb has no model of this kind, and
                                  fails for the fixed-point reading at every grade

Not proved here. Equality inside a partial box is trivial in `gbModel` (all
elements at an environment are equal) and every `□ₙ A` is inhabited in it
(by any thunk that never finishes; syntactically, `löb · lmap (λx. x)` is
such an element, checked here at `Bool`), so in the model each `□ₙ A` has
exactly one element up to equality: no equation between elements of a partial box tells grades apart,
and the grade shows only in which judgements are derivable (types,
coercions, the total box). `gbLobT_no_model` uses grade `0`, where `■₀ A` is
empty; at grades `n ≥ 1` the failure is shown for the fixed-point reading of
`löbT` only, not for every interpretation (a model could read `löbT` by some
other thunk). The non-derivability results are relative to the presentation:
they say these judgements have no derivation in `gbPres`, not that no
extension could derive them. The costs are `EvalC` steps of thunks of the
model's own programs, not costs of checking or of running the checker.
-/
import TreeCalculus.GatBoxModel
import TreeCalculus.GatGradeLob

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Löb is interpreted by the fixed-point combinator -/

/-- **`löb` is the constant program `K fixT`**, at every environment and every
`Γ`, `A`, `n`. -/
theorem gbLob_ev (ρ : List Tree) (g a n : Tm) :
    gbModel.ev ρ (gbLobTm g a n) = .fork .leaf fixT := rfl

/-- **`löb · s` computes the fixed point of the step of `s`**: if the program
of a closed `s` gives the step `y` at the one environment of `◇`, the program
of `löb · s` gives `fixOf y` there. -/
theorem gbLobAt_fix {s : Tm} {y : Tree} (h : Eval (gbModel.ev [] s) .leaf y) :
    Eval (gbModel.ev [] (gbLobAt s)) .leaf (fixOf y) := by
  show Eval (compT (uncurryT (.fork .leaf fixT)) (pairT idT (gbModel.ev [] s))) .leaf (fixOf y)
  exact compT_eval (pairT_eval (idT_eval _) h) (gpUncurry_eval (Eval.k _ _) (fixT_eval y))

/-- The program of `lmap (λx. x)`. -/
theorem gbStepId_ev : gbModel.ev [] gbStepId = gbLmapP (curryT sndT) := rfl

/-- `löb · lmap (λx. x)` computes the fixed point of the step `c ↦ λ_. id (c △)`. -/
theorem gbLoop_fix :
    Eval (gbModel.ev [] gbLoop) .leaf (fixOf (gbLmapAt (curryT sndT) .leaf)) := by
  apply gbLobAt_fix
  rw [gbStepId_ev]
  exact gbLmapP_eval _ _

/-- **No fixed point of an `lmap` step finishes**: its thunk runs the
recursive call first, strictly more cheaply, so a run would contain an
infinite descent of runs. -/
theorem gbLmapFix_diverges (f x r : Tree) (m : Nat) :
    ¬ EvalC (fixOf (gbLmapAt f x)) .leaf r m := by
  suffices H : ∀ N m, m < N → ∀ r, ¬ EvalC (fixOf (gbLmapAt f x)) .leaf r m from
    H (m + 1) m (by omega) r
  intro N
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro m hm r h
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold h
    obtain rfl := hfx.det (gbLmapAt_eval _ _ _)
    obtain ⟨g, r1, m1, -, hrun, hm1, -⟩ := gbLmapThunk_run h'
    exact ih m1 (by omega) r1 hrun

/-- **The thunk of `löb · lmap (λx. x)` never finishes**: it is in every `□ₙ
Bool`, vacuously. -/
theorem gbLoop_diverges (r : Tree) (m : Nat) :
    ¬ EvalC (fixOf (gbLmapAt (curryT sndT) .leaf)) .leaf r m :=
  gbLmapFix_diverges _ _ r m

/-- The program of `lk (next true)`. -/
theorem gbStepK_ev : gbModel.ev [] gbStepK = gdLkP (compT (.stem .leaf) (.fork .leaf tt)) := rfl

/-- The step of `lk (next true)` at the one environment. -/
def gbStepKAt : Tree := gdLkAt (compT (.stem .leaf) (.fork .leaf tt)) .leaf

/-- **`löb · lk (next true)` finishes**: its program gives the fixed point of
the constant step, whose thunk returns `tt`. -/
theorem gbStop_fix :
    Eval (gbModel.ev [] gbStop) .leaf (fixOf gbStepKAt) ∧ Eval (fixOf gbStepKAt) .leaf tt := by
  have hd : Eval (compT (.stem .leaf) (.fork .leaf tt)) .leaf (.fork .leaf tt) :=
    compT_eval (Eval.k _ _) (Eval.stem _ _)
  refine ⟨gbLobAt_fix (by rw [gbStepK_ev]; exact gdLkP_eval _ _), ?_⟩
  exact fixT_fold (gdLkAt_eval hd _) (Eval.k _ _)

/-! ## Grades observed: the total box -/

theorem gbKBool (R : PER) : gbTyRel R (.fork .leaf .leaf) (.fork .leaf .leaf) := gbKTy .bool R

/-- **`■₁ Bool` has a derivable element, `■₀ Bool` has none**: no thunk
finishes in zero steps, and the model is sound. -/
theorem gbTBox_grade :
    Derivable gbPres gbTNextJ ∧
      ∀ t, ¬ Derivable gbPres (.tm [] t (Examples.CwF.TmS Examples.TT.emp
        (gbTBoxTy Examples.TT.emp gbB gbZ))) := by
  refine ⟨gbTNext_derivable, fun t h => ?_⟩
  have H : gbTmRel grUnit (gbModP gbTag2 .leaf (.fork .leaf .leaf)) (gbModel.ev [] t)
      (gbModel.ev [] t) := gbModel_sound h [] [] trivial
  obtain ⟨S, c, c', -, -, -, -, r, r', m, m', e, hm, -⟩ :=
    (gbTm_tbox (gbKBool _)).1 H .leaf .leaf ⟨rfl, rfl⟩
  have h0 : m ≤ 0 := hm
  have := e.pos
  omega

/-! ## Grades observed: PERs, types, codes, coercions -/

/-- The thunk `K (△ △)`: it returns the non-boolean `△ △` in one step. -/
def gbJunk : Tree := .fork .leaf (.fork .leaf .leaf)

theorem gbJunk_not_PB1 : ¬ gdPB boolPER 1 gbJunk := by
  intro h
  have := h _ 1 (EvalC.k _ _) (Nat.le_refl 1)
  rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- **The partial boxes at grades `0` and `1` are different PERs**: `K (△ △)` is
in the first and not in the second. -/
theorem gbPBox01_ne : gdPBox 0 boolPER ≠ gdPBox 1 boolPER := by
  intro e
  have h : (gdPBox 0 boolPER).rel gbJunk gbJunk := ⟨gdPB_zero _ _, gdPB_zero _ _⟩
  rw [e] at h
  exact gbJunk_not_PB1 h.1

/-- **The total boxes at grades `0` and `1` are different PERs**: `K tt` is in
the second and not in the first. -/
theorem gbTBox01_ne : gdTBox 0 boolPER ≠ gdTBox 1 boolPER := by
  intro e
  have h : (gdTBox 1 boolPER).rel (.fork .leaf tt) (.fork .leaf tt) :=
    ⟨tt, tt, 1, 1, EvalC.k _ _, Nat.le_refl 1, EvalC.k _ _, Nat.le_refl 1, gpTt⟩
  rw [← e] at h
  obtain ⟨r, r', m, m', f, hm, -⟩ := h
  have := f.pos
  omega

/-- What the program of `□ₙ Bool` (tag `k`, grade `nt`) denotes at `△`. -/
theorem gbModBool_at {u : Option PER} {k nt : Tree} (hk : gdGrade k < 4) :
    gbAt u (gbModP k nt (.fork .leaf .leaf)) .leaf (gbMod (gdGrade k) (gdGrade nt) boolPER) :=
  gbModP_at hk (gbK_at .bool)

/-- **`◇ ⊢ □₀ Bool = □₁ Bool : Ty ◇` is not derivable.** -/
theorem gbBoxTy_ne :
    ¬ Derivable gbPres (.tmEq [] gbB0 gbB1 (Examples.CwF.Ty Examples.TT.emp)) := by
  intro h
  have H : gbTyRel grUnit (gbModP gbTag0 .leaf (.fork .leaf .leaf))
      (gbModP gbTag0 (.stem .leaf) (.fork .leaf .leaf)) := gbModel_sound h [] trivial
  obtain ⟨S, h1, h2⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  have e1 := gbAt_det h1 (gbModBool_at gbTag0_lt)
  have e2 := gbAt_det h2 (gbModBool_at gbTag0_lt)
  exact gbPBox01_ne (e1.symm.trans e2)

/-- **`◇ ⊢ ■₀ Bool = ■₁ Bool : Ty ◇` is not derivable.** -/
theorem gbTBoxTy_ne :
    ¬ Derivable gbPres (.tmEq [] (gbTBoxTy Examples.TT.emp gbB (gbNum 0))
      (gbTBoxTy Examples.TT.emp gbB (gbNum 1)) (Examples.CwF.Ty Examples.TT.emp)) := by
  intro h
  have H : gbTyRel grUnit (gbModP gbTag2 .leaf (.fork .leaf .leaf))
      (gbModP gbTag2 (.stem .leaf) (.fork .leaf .leaf)) := gbModel_sound h [] trivial
  obtain ⟨S, h1, h2⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  have e1 := gbAt_det h1 (gbModBool_at gbTag2_lt)
  have e2 := gbAt_det h2 (gbModBool_at gbTag2_lt)
  exact gbTBox01_ne (e1.symm.trans e2)

/-- **`◇ ⊢ box bool 0 = box bool 1 : U` is not derivable**: the universe
compares codes by what they denote. -/
theorem gbBoxCode_ne :
    ¬ Derivable gbPres (.tmEq [] (gbBoxCode Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp)
      (gbNum 0)) (gbBoxCode Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp) (gbNum 1))
      (Examples.CwF.TmS Examples.TT.emp (Examples.TT.uTy Examples.TT.emp))) := by
  intro h
  have H : gbTmRel grUnit (.fork .leaf (.stem .leaf)) (gbModP gbTag0 .leaf (.fork .leaf .leaf))
      (gbModP gbTag0 (.stem .leaf) (.fork .leaf .leaf)) := gbModel_sound h [] trivial
  obtain ⟨S, h1, h2⟩ := gbTmU_iff.1 H .leaf .leaf ⟨rfl, rfl⟩
  have e1 := gbAt_det h1 (gbModBool_at gbTag0_lt)
  have e2 := gbAt_det h2 (gbModBool_at gbTag0_lt)
  exact gbPBox01_ne (e1.symm.trans e2)

/-- The context `x : □₀ Bool`. -/
def gbCtxB0 : Tm := Examples.CwF.ext Examples.TT.emp gbB0

/-- **`x : □₀ Bool ⊢ x : □₁ Bool` is not derivable** (the variable `q`, at
the sort `(□₁ Bool)[p]`), while `x : □₁ Bool ⊢ down x : □₀ Bool` is
(`gbDownFn_check`): the environment whose `x` is the thunk `K (△ △)` is an
environment of `◇.□₀ Bool` but `K (△ △)` is not in `□₁ Bool`. -/
theorem gbUp_not :
    ¬ Derivable gbPres (.tm [] (Examples.CwF.qS Examples.TT.emp gbB0)
      (Examples.CwF.TmS gbCtxB0 (Examples.CwF.tySub gbCtxB0 Examples.TT.emp gbB1
        (Examples.CwF.pS Examples.TT.emp gbB0)))) := by
  intro h
  have H : gbTmRel (gbExt grUnit (gbModP gbTag0 .leaf (.fork .leaf .leaf)))
      (compT (gbModP gbTag0 (.stem .leaf) (.fork .leaf .leaf)) fstT) sndT sndT :=
    gbModel_sound h [] [] trivial
  have hp : (gbExt grUnit (gbModP gbTag0 .leaf (.fork .leaf .leaf))).rel (.fork .leaf gbJunk)
      (.fork .leaf gbJunk) :=
    gbExt_mk ⟨rfl, rfl⟩ (gbModBool_at gbTag0_lt) (gbModBool_at gbTag0_lt)
      ⟨gdPB_zero _ _, gdPB_zero _ _⟩
  obtain ⟨S, y, y', k1, -, e1, -, hy⟩ := H _ _ hp
  obtain rfl := gbAt_det k1 (gbAt_comp (fstT_eval _ _) (gbModBool_at gbTag0_lt))
  obtain rfl := e1.det (sndT_eval _ _)
  exact gbJunk_not_PB1 hy.1

/-! ## The boundary: total Löb -/

/-- **Total Löb has no model of this kind**: a model of `gbPresT` that
interprets the 99 symbols of `gbPres` as `gbModel` does would make the
derivable `◇ ⊢ löbT · tid : ■₀ Bool` hold, and `■₀ Bool` is empty. -/
theorem gbLobT_no_model (M : Model Tree)
    (hag : ∀ j, j < 99 → M.rel j = gbModel.rel j ∧ M.op j = gbModel.op j) :
    ¬ M.IsModel gbPresT := by
  intro hM
  have H := Model.sound_of_WF gbPresT_wf hM gbLobT_derivable [] [] trivial
  have hA : ggSymSrt 99 (Examples.CwF.TmS Examples.TT.emp (gbTBoxTy Examples.TT.emp gbB gbZ)) =
      true := rfl
  have e := ggRen_srel gbModel M id 99 hag _ hA []
  rw [ggRen_id_srt (rn := id) (fun _ _ => rfl) _ hA] at e
  rw [e] at H
  have H' : gbTmRel grUnit (gbModP gbTag2 .leaf (.fork .leaf .leaf)) (M.ev [] gbLobTT)
      (M.ev [] gbLobTT) := H
  obtain ⟨S, c, c', -, -, -, -, r, r', m, m', f, hm, -⟩ :=
    (gbTm_tbox (gbKBool _)).1 H' .leaf .leaf ⟨rfl, rfl⟩
  have h0 : m ≤ 0 := hm
  have := f.pos
  omega

/-- The program of `Π (TGd A n) (■ₙ A)[p]`, the type of `löbT`. -/
def gbTLobTyP (n a : Tree) : Tree := gpPiP (gbModP gbTag3 n a) (compT (gbModP gbTag2 n a) fstT)

/-- **Total Löb fails at every grade for the fixed-point reading**, and partial
Löb holds there. Over `◇` and `Bool`, at grade `n`: the program of `tid`
(`K idT`) is a term of `TGd Bool n`; the program of `löb` (`K fixT`) is a
term of `Π (Gd Bool n) (□ₙ Bool)[p]`; and the same program is not a term of
`Π (TGd Bool n) (■ₙ Bool)[p]`, since it sends the identity total step to its
fixed point, which never finishes. -/
theorem gbLobT_fix_fails (n : Nat) :
    gbTmRel grUnit (gbModP gbTag3 (gdNat n) (.fork .leaf .leaf)) (.fork .leaf idT)
        (.fork .leaf idT) ∧
      gbTmRel grUnit (gbLobTyP (gdNat n) (.fork .leaf .leaf)) (.fork .leaf fixT)
        (.fork .leaf fixT) ∧
      ¬ gbTmRel grUnit (gbTLobTyP (gdNat n) (.fork .leaf .leaf)) (.fork .leaf fixT)
        (.fork .leaf fixT) := by
  refine ⟨?_, gbLob_tm (gbKBool _), ?_⟩
  · refine (gbTm_tgd (gbKBool _)).2 ?_
    intro x x' hx
    exact ⟨boolPER, _, _, gbK_at .bool, gbK_at .bool, Eval.k _ _, Eval.k _ _, gdStepT_id,
      gdStepT_id⟩
  · intro H
    obtain ⟨Sa, Sb, g, g', a1, -, b1, -, e1, -, hg⟩ :=
      (gbArr_tm (gbModP_rel (n := gdNat n) gbTag3_lt (gbKBool _))
        (gbModP_rel (n := gdNat n) gbTag2_lt (gbKBool _))).1 H .leaf .leaf ⟨rfl, rfl⟩
    obtain rfl := gbAt_det a1 (gbModBool_at gbTag3_lt)
    obtain rfl := gbAt_det b1 (gbModBool_at gbTag2_lt)
    obtain rfl := e1.det (Eval.k _ _)
    obtain ⟨-, hm⟩ := hg
    have hid : (gdStepTP (gdGrade (gdNat n)) boolPER).rel idT idT := ⟨gdStepT_id, gdStepT_id⟩
    obtain ⟨y, y', ey, -, hy⟩ := hm idT idT hid
    obtain rfl := ey.det (fixT_eval idT)
    obtain ⟨r, r', m, m', f, -⟩ := hy
    exact gdFixId_diverges r m f

end Gat
end TreeCalculus
