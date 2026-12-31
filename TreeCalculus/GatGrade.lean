/-
# A cost-graded modality in the type theory: the presentation

A graded-box GAT extension of the type theory. `TT.pres` (`GatTT`, 73
declarations) extended by eighteen declarations
(positions 73 to 90) that add grades and two step-graded boxes over every
type, with Löb's rule for the first: `gdPres = TT.pres ++ gdExtra`, so the
old theory is a prefix and includes into the new one. A nineteenth
declaration, the same Löb rule for the second box (`gdLobTDecl`, position 91),
gives a second well-formed extension `gdPresT`; `GatGradeLob` shows that it has
no model of the kind built in `GatGradeModel`.

**How grades and boxes are represented.** A GAT has no Lean numbers and no
binders, so grades are a sort `Gr` with `0` and `succ` (73–75): a grade is a
numeral term `succⁿ 0`. The boxes are **new sorts**, not new types: the
program model of `TT.pres` (`gpModel`) reads every type as a program computing
a code of its closed universe of codes, which has no code for a box, so a
type former `Box : Ty Γ` could not be added without rebuilding that model.
So for `Γ : Con`, `A : Ty Γ` and a grade `n`:

* `□ₙ A` (`gdBxS Γ A n`, 76): what `GatGradeModel` reads as programs that, at
  each environment, give a thunk which, **if it finishes within `n` steps,
  returns an element of `A`** (partial correctness up to cost `n`);
* `Step Γ A n` (80): maps of boxes that turn a box good for `j` steps into one
  good for `j + 1` steps, for every `j < n`; this is the `▷`-hypothesis of
  Löb's rule;
* `■ₙ A` (`gdTBxS`, 84): thunks that **do finish within `n` steps** with an
  element of `A` (the total box), and `TStep Γ A n` (89), maps of total boxes
  that gain one step.

The operations: `next : Tm Γ A → □ₙ A` (77), `down : □ₙ₊₁ A → □ₙ A` (78), the
functor action `map : Tm (Γ.A) B[p] → □ₙ A → □ₙ B` (79), steps from a
function under the box `lmap : Tm (Γ.A) A[p] → Step Γ A n` (81) and constant
steps `lk : □ₙ A → Step Γ A n` (82), **Löb's rule `löb : Step Γ A n → □ₙ A`**
(83), `tnext : Tm Γ A → ■ₙ₊₁ A` (85), `run : ■ₙ A → Tm Γ A` (86) with
`run (tnext t) = t` (87), `forget : ■ₙ A → □ₙ A` (88), and the identity total
step `tid : TStep Γ A n` (90). The rejected rule is `löbT : TStep Γ A n → ■ₙ A`
(91).

* `gdGrS`, `gdZ`, `gdSuc`, `gdBxS`, `gdLtS`, `gdTBxS`, `gdLtTS`, `gdNextTm`, `gdDownTm`,
  `gdMapTm`, `gdLmapTm`, `gdLkTm`, `gdLobTm`, `gdTNextTm`, `gdTRunTm`, `gdForgetTm`,
  `gdLidTTm`, `gdLobTTm`         the new symbols
* `gdExtra`, **`gdPres`**, `gdLobTDecl`, `gdPresT`   the extension (73–90), and with total Löb (91)
* `gdCheckRange`, `gdCheckRange_sound`, `gdWF_append`   checking only the new declarations
* **`gdPres_wf`**, **`gdPresT_wf`**   both extensions are well formed (the new declarations
                                  checked by `checkDecl` on derivations found by `GatTTElab`)
* **`gdIncl_wf`**, `gdPolyId`     `TT.pres` includes into `gdPres` (`gmIncl_WF`), so its
                                  derivations move over
* **`gdLoop_check`**, `gdLoop_gx`   `◇ ⊢ löb (lmap q) : □₂ Bool` (the fixed point of "run the
                                  recursive call, return its result"), checked by `check` and
                                  accepted by the runnable checker tree `gxCheckT`
* **`gdRunNext_check`**, `gdRunNext_gx`   `◇ ⊢ run (tnext true) = true : Bool`
* `gdMapNext_check`               `◇ ⊢ map q (next true) : □₁ Bool`
* **`gdLobT_check`**              in `gdPresT`, `◇ ⊢ löbT (tid) : ■₀ Bool`

Not proved here. Everything semantic is in `GatGradeModel` and `GatGradeLob`.
(`GatBox*` later makes the box a type former, with a universe code and Löb as
a term read as the fixed point.) Here the boxes are sorts, not types: there is no `Π` over a box, no box in a
context extension `Γ.A`, and Löb's hypothesis is the sort `Step` of box maps
built from `lmap` and `lk`, not an arbitrary term of a function type. There is
no substitution operation on boxes and no equation in the sorts `□`, `Step`
or `TStep` (in the model of `GatGradeModel` all elements of these sorts are
equal, so equations there would hold trivially); the only new equation is
`run (tnext t) = t`. Closed grades are numerals (there is no addition);
declarations take grade parameters `n : Gr` as ordinary GAT variables. `löb`
is a postulated operation: Löb is not derived from the type theory, and its
reading (steps as grade-improving maps, `löb` as a fixed point) is
metatheoretic, given by the model.
-/
import TreeCalculus.GatTT
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The new symbols -/

/-- The sort of grades (73). -/
def gdGrS : Srt := ⟨73, []⟩
/-- The grade `0` (74). -/
def gdZ : Tm := .op 74 []
/-- The successor of a grade (75). -/
def gdSuc (n : Tm) : Tm := .op 75 [n]
/-- The numeral `succⁿ 0`. -/
def gdNum : Nat → Tm
  | 0 => gdZ
  | n + 1 => gdSuc (gdNum n)
/-- `□ₙ A` over `Γ`, the partial box (76). -/
def gdBxS (g a n : Tm) : Srt := ⟨76, [g, a, n]⟩
/-- `next t : □ₙ A` (77). -/
def gdNextTm (g a n t : Tm) : Tm := .op 77 [g, a, n, t]
/-- `down b : □ₙ A` for `b : □ₙ₊₁ A` (78). -/
def gdDownTm (g a n b : Tm) : Tm := .op 78 [g, a, n, b]
/-- `map f c : □ₙ B` for `f : Tm (Γ.A) B[p]`, `c : □ₙ A` (79). -/
def gdMapTm (g a b n f c : Tm) : Tm := .op 79 [g, a, b, n, f, c]
/-- `Step Γ A n`, the guarded steps (80). -/
def gdLtS (g a n : Tm) : Srt := ⟨80, [g, a, n]⟩
/-- `lmap f : Step Γ A n` for `f : Tm (Γ.A) A[p]` (81). -/
def gdLmapTm (g a n f : Tm) : Tm := .op 81 [g, a, n, f]
/-- `lk d : Step Γ A n`, the constant step, for `d : □ₙ A` (82). -/
def gdLkTm (g a n d : Tm) : Tm := .op 82 [g, a, n, d]
/-- `löb F : □ₙ A` for `F : Step Γ A n` (83). -/
def gdLobTm (g a n s : Tm) : Tm := .op 83 [g, a, n, s]
/-- `■ₙ A` over `Γ`, the total box (84). -/
def gdTBxS (g a n : Tm) : Srt := ⟨84, [g, a, n]⟩
/-- `tnext t : ■ₙ₊₁ A` (85). -/
def gdTNextTm (g a n t : Tm) : Tm := .op 85 [g, a, n, t]
/-- `run b : Tm Γ A` for `b : ■ₙ A` (86). -/
def gdTRunTm (g a n b : Tm) : Tm := .op 86 [g, a, n, b]
/-- `forget b : □ₙ A` for `b : ■ₙ A` (88). -/
def gdForgetTm (g a n b : Tm) : Tm := .op 88 [g, a, n, b]
/-- `TStep Γ A n`, the total steps (89). -/
def gdLtTS (g a n : Tm) : Srt := ⟨89, [g, a, n]⟩
/-- The identity total step `tid : TStep Γ A n` (90). -/
def gdLidTTm (g a n : Tm) : Tm := .op 90 [g, a, n]
/-- `löbT F : ■ₙ A` for `F : TStep Γ A n` (91, only in `gdPresT`). -/
def gdLobTTm (g a n s : Tm) : Tm := .op 91 [g, a, n, s]

/-- The context `Γ : Con, A : Ty Γ, n : Gr` of the box sorts. -/
def gdCtx3 : Ctx := [Con, Ty (v 0), gdGrS]
/-- `A[p]` over `Γ.A`, for `A = v 1`. -/
def gdAp : Tm := tySub (ext (v 0) (v 1)) (v 0) (v 1) (pS (v 0) (v 1))
/-- `B[p]` over `Γ.A`, for `A = v 1`, `B = v 2`. -/
def gdBp : Tm := tySub (ext (v 0) (v 1)) (v 0) (v 2) (pS (v 0) (v 1))

/-! ## The presentation -/

/-- **The graded boxes**: positions 73 to 90 of `gdPres`. -/
def gdExtra : Pres :=
  [ .sort [],                                                           -- 73  Gr
    .op [] gdGrS,                                                       -- 74  0
    .op [gdGrS] gdGrS,                                                  -- 75  succ
    .sort gdCtx3,                                                       -- 76  □ₙ A
    .op (gdCtx3 ++ [TmS (v 0) (v 1)]) (gdBxS (v 0) (v 1) (v 2)),        -- 77  next
    .op (gdCtx3 ++ [gdBxS (v 0) (v 1) (gdSuc (v 2))]) (gdBxS (v 0) (v 1) (v 2)),  -- 78  down
    .op [Con, Ty (v 0), Ty (v 0), gdGrS, TmS (ext (v 0) (v 1)) gdBp, gdBxS (v 0) (v 1) (v 3)]
      (gdBxS (v 0) (v 2) (v 3)),                                        -- 79  map
    .sort gdCtx3,                                                       -- 80  Step Γ A n
    .op (gdCtx3 ++ [TmS (ext (v 0) (v 1)) gdAp]) (gdLtS (v 0) (v 1) (v 2)),  -- 81  lmap
    .op (gdCtx3 ++ [gdBxS (v 0) (v 1) (v 2)]) (gdLtS (v 0) (v 1) (v 2)),  -- 82  lk
    .op (gdCtx3 ++ [gdLtS (v 0) (v 1) (v 2)]) (gdBxS (v 0) (v 1) (v 2)),  -- 83  löb
    .sort gdCtx3,                                                       -- 84  ■ₙ A
    .op (gdCtx3 ++ [TmS (v 0) (v 1)]) (gdTBxS (v 0) (v 1) (gdSuc (v 2))),  -- 85  tnext
    .op (gdCtx3 ++ [gdTBxS (v 0) (v 1) (v 2)]) (TmS (v 0) (v 1)),       -- 86  run
    .ax (gdCtx3 ++ [TmS (v 0) (v 1)])
      (gdTRunTm (v 0) (v 1) (gdSuc (v 2)) (gdTNextTm (v 0) (v 1) (v 2) (v 3))) (v 3)
      (TmS (v 0) (v 1)),                                                -- 87  run (tnext t) = t
    .op (gdCtx3 ++ [gdTBxS (v 0) (v 1) (v 2)]) (gdBxS (v 0) (v 1) (v 2)),  -- 88  forget
    .sort gdCtx3,                                                       -- 89  TStep Γ A n
    .op gdCtx3 (gdLtTS (v 0) (v 1) (v 2)) ]                             -- 90  tid

/-- **The type theory with graded boxes**: `TT.pres` followed by `gdExtra`. -/
def gdPres : Pres := Examples.TT.pres ++ gdExtra

theorem gdPres_length : gdPres.length = 91 := by decide +kernel

/-- **Total Löb**, the rule rejected by `GatGradeLob`: `löbT : TStep Γ A n → ■ₙ A`. -/
def gdLobTDecl : Decl := .op (gdCtx3 ++ [gdLtTS (v 0) (v 1) (v 2)]) (gdTBxS (v 0) (v 1) (v 2))

/-- `gdPres` with total Löb at position 91. -/
def gdPresT : Pres := gdPres ++ [gdLobTDecl]

/-! ## Well-formedness, checking the new declarations only -/

/-- Check the declarations at positions `a, …, a + n - 1` of `P`, each against
the ones before it, on derivations found by the elaborator of `GatTTElab`
(with the rewriting rules of `TT.pres`). -/
def gdCheckRange (P : Pres) (a n : Nat) : Bool :=
  (List.range' a n).all fun k => match P[k]? with
    | some D =>
      checkDecl (P.take k) D (ttAutoDecl ⟨P.take k, Examples.TT.rules, Examples.TT.nann⟩ D)
    | none => false

theorem gdCheckRange_split (P : Pres) (a m n : Nat) :
    gdCheckRange P a (m + n) = (gdCheckRange P a m && gdCheckRange P (a + m) n) := by
  unfold gdCheckRange
  rw [← List.range'_append_1, List.all_append]

theorem gdCheckRange_sound {P : Pres} {a n : Nat} (h : gdCheckRange P a n = true) {k : Nat}
    (hk1 : a ≤ k) (hk2 : k < a + n) {D : Decl} (hD : P[k]? = some D) : D.WF (P.take k) := by
  have hmem : k ∈ List.range' a n := List.mem_range'_1.2 ⟨hk1, hk2⟩
  have := List.all_eq_true.1 h k hmem
  simp only [hD] at this
  exact checkDecl_sound this

/-- An extension is well formed when the base is and the new declarations
check. -/
theorem gdWF_append {P E : Pres} (hP : P.WF) (h : gdCheckRange (P ++ E) P.length E.length = true) :
    (P ++ E).WF := by
  intro k D hk
  by_cases hlt : k < P.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hP k D hk
  · have hlen : k < (P ++ E).length := by
      rcases Nat.lt_or_ge k (P ++ E).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hk; cases hk
    rw [List.length_append] at hlen
    exact gdCheckRange_sound h (Nat.le_of_not_lt hlt) hlen hk

theorem gdChunk0 : gdCheckRange gdPres 73 3 = true := by decide +kernel
theorem gdChunk1 : gdCheckRange gdPres (73 + 3) 3 = true := by decide +kernel
theorem gdChunk2 : gdCheckRange gdPres (73 + (3 + 3)) 3 = true := by decide +kernel
theorem gdChunk3 : gdCheckRange gdPres (73 + (3 + 3 + 3)) 3 = true := by decide +kernel
theorem gdChunk4 : gdCheckRange gdPres (73 + (3 + 3 + 3 + 3)) 3 = true := by decide +kernel
theorem gdChunk5 : gdCheckRange gdPres (73 + (3 + 3 + 3 + 3 + 3)) 3 = true := by decide +kernel

theorem gdExtra_check : gdCheckRange gdPres 73 18 = true := by
  rw [show (18 : Nat) = 3 + 3 + 3 + 3 + 3 + 3 from rfl, gdCheckRange_split, gdCheckRange_split,
    gdCheckRange_split, gdCheckRange_split, gdCheckRange_split, gdChunk0, gdChunk1, gdChunk2,
    gdChunk3, gdChunk4, gdChunk5]
  all_goals rfl

/-- **The type theory with graded boxes is a well-formed GAT.** -/
theorem gdPres_wf : gdPres.WF := by
  have h : gdCheckRange (Examples.TT.pres ++ gdExtra) Examples.TT.pres.length gdExtra.length =
      true := by
    rw [Examples.TT.pres_length, show gdExtra.length = 18 from rfl]
    exact gdExtra_check
  exact gdWF_append Examples.TT.pres_wf h

theorem gdLobT_check1 : gdCheckRange gdPresT 91 1 = true := by decide +kernel

/-- **With total Löb the presentation is still well formed**: the rule is a
legitimate GAT declaration; what fails is its interpretation (`GatGradeLob`). -/
theorem gdPresT_wf : gdPresT.WF := by
  have h : gdCheckRange (gdPres ++ [gdLobTDecl]) gdPres.length [gdLobTDecl].length = true := by
    rw [gdPres_length]
    exact gdLobT_check1
  exact gdWF_append gdPres_wf h

/-! ## The old theory includes into the new one -/

/-- **`TT.pres` includes into `gdPres`**, a well-formed theory morphism. -/
theorem gdIncl_wf : gmWF Examples.TT.pres gdPres (gmIdM Examples.TT.pres) :=
  gmIncl_WF Examples.TT.pres_wf gdExtra

/-- The polymorphic identity of `GatTT` is still typed in the extension. -/
theorem gdPolyId : Derivable gdPres Examples.TT.polyIdJ :=
  gm_derivable_append gdExtra Examples.TT.polyId_derivable

/-! ## Derivations using the boxes -/

/-- The elaborator's configuration for `gdPres`. -/
def gdCfg : TtCfg := ⟨gdPres, Examples.TT.rules, Examples.TT.nann⟩

/-- `◇.Bool`, `Bool` over `◇`, and the variable `q : Tm (◇.Bool) Bool[p]`. -/
def gdQ : Tm := qS Examples.TT.emp Examples.TT.bool0

/-- The grade `2`. -/
def gdTwo : Tm := gdNum 2

/-- `löb (lmap q) : □₂ Bool` over `◇`: the fixed point of the step that runs
the recursive call and returns its result. -/
def gdLoop : Tm :=
  gdLobTm Examples.TT.emp Examples.TT.bool0 gdTwo
    (gdLmapTm Examples.TT.emp Examples.TT.bool0 gdTwo gdQ)
def gdLoopJ : Judgement := .tm [] gdLoop (gdBxS Examples.TT.emp Examples.TT.bool0 gdTwo)
def gdLoopD : Deriv := ttTm gdCfg [] gdLoop (gdBxS Examples.TT.emp Examples.TT.bool0 gdTwo)

theorem gdLoop_check : check gdPres gdLoopJ gdLoopD = true := by decide +kernel

/-- **The runnable checker tree accepts the use of Löb's rule.** -/
theorem gdLoop_gx : Tree.Eval gxCheckT (gtEnc gdPres gdLoopJ gdLoopD) Tree.tt :=
  gxCheckT_tt.2 gdLoop_check

/-- `◇ ⊢ run (tnext true) = true : Bool`, an instance of axiom 87 at grade `0`. -/
def gdRunNextJ : Judgement :=
  .tmEq [] (gdTRunTm Examples.TT.emp Examples.TT.bool0 (gdSuc gdZ)
      (gdTNextTm Examples.TT.emp Examples.TT.bool0 gdZ (Examples.TT.trueTm Examples.TT.emp)))
    (Examples.TT.trueTm Examples.TT.emp) (TmS Examples.TT.emp Examples.TT.bool0)
def gdRunNextD : Deriv :=
  axD gdPres [] 87 [Examples.TT.emp, Examples.TT.bool0, gdZ, Examples.TT.trueTm Examples.TT.emp]

theorem gdRunNext_check : check gdPres gdRunNextJ gdRunNextD = true := by decide +kernel

theorem gdRunNext_gx : Tree.Eval gxCheckT (gtEnc gdPres gdRunNextJ gdRunNextD) Tree.tt :=
  gxCheckT_tt.2 gdRunNext_check

/-- `◇ ⊢ map q (next true) : □₁ Bool`, the functor action. -/
def gdMapNext : Tm :=
  gdMapTm Examples.TT.emp Examples.TT.bool0 Examples.TT.bool0 (gdNum 1) gdQ
    (gdNextTm Examples.TT.emp Examples.TT.bool0 (gdNum 1) (Examples.TT.trueTm Examples.TT.emp))

theorem gdMapNext_check :
    check gdPres (.tm [] gdMapNext (gdBxS Examples.TT.emp Examples.TT.bool0 (gdNum 1)))
      (ttTm gdCfg [] gdMapNext (gdBxS Examples.TT.emp Examples.TT.bool0 (gdNum 1))) = true := by
  decide +kernel

/-- `löbT tid : ■₀ Bool` over `◇`, derivable once total Löb is added. -/
def gdLobTJ : Judgement :=
  .tm [] (gdLobTTm Examples.TT.emp Examples.TT.bool0 gdZ
      (gdLidTTm Examples.TT.emp Examples.TT.bool0 gdZ))
    (gdTBxS Examples.TT.emp Examples.TT.bool0 gdZ)
def gdLobTD : Deriv :=
  ttTm ⟨gdPresT, Examples.TT.rules, Examples.TT.nann⟩ []
    (gdLobTTm Examples.TT.emp Examples.TT.bool0 gdZ
      (gdLidTTm Examples.TT.emp Examples.TT.bool0 gdZ))
    (gdTBxS Examples.TT.emp Examples.TT.bool0 gdZ)

theorem gdLobT_check : check gdPresT gdLobTJ gdLobTD = true := by decide +kernel

theorem gdLobT_derivable : Derivable gdPresT gdLobTJ := check_sound _ gdLobT_check

end Gat
end TreeCalculus
