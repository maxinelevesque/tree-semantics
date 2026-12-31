/-
# Graded boxes as types, with Löb as a term: the presentation

`TT.pres` (`GatTT`, 73 declarations) extended by twenty-six declarations
(positions 73 to 98) that add grades and three graded type formers. Unlike
`GatGrade`, where the boxes were new sorts, here they are **types**: terms
of the sort `Ty Γ`, so everything the type theory does with types applies to
them: `Π` over a box, a box in a context extension `Γ.□ₙ A`, `if` into a
box, boxes of codes in the universe. `gbPres = TT.pres ++ gbExtra`, so the
old theory is a prefix and includes into the new one.

**The declarations.** Grades are a GAT sort `Gr` with `0` and `succ` (73–75),
as in `GatGrade`. For `Γ : Con`, `A : Ty Γ` and `n : Gr`:

* `□ₙ A = Box Γ A n : Ty Γ` (76), the **partial box**, with its substitution
  law `(□ₙ A)[σ] = □ₙ (A[σ])` (77); `next : Tm Γ A → Tm Γ (□ₙ A)` (78) with
  `(next t)[σ] = next (t[σ])` (79); `down : Tm Γ (□ₙ₊₁ A) → Tm Γ (□ₙ A)` (80);
  the **graded functor action** `map : Tm Γ (Π A B[p]) → Tm Γ (□ₙ A) →
  Tm Γ (□ₙ₊₁ B)` (81), which raises the grade by one;
* `Gd Γ A n : Ty Γ` (82), the type of **guarded steps** up to `n`, with
  `(Gd A n)[σ] = Gd (A[σ]) n` (83); steps from functions under the box,
  `lmap : Tm Γ (Π A A[p]) → Tm Γ (Gd A n)` (84), and constant steps
  `lk : Tm Γ (□ₙ A) → Tm Γ (Gd A n)` (85);
* **Löb's rule as a term**, `löb : Tm Γ (Π (Gd A n) (□ₙ A)[p])` (86), with
  `löb[σ] = löb` (87): an element of a function type, applied to a step by
  the application of `TT.pres` (`t · u`);
* `■ₙ A = TBox Γ A n : Ty Γ` (88), the **total box**, with its substitution
  law (89); `tnext : Tm Γ A → Tm Γ (■ₙ₊₁ A)` (90) and its substitution law
  (91); `run : Tm Γ (■ₙ A) → Tm Γ A` (92) and its substitution law (93);
  `run (tnext t) = t` (94); `forget : Tm Γ (■ₙ A) → Tm Γ (□ₙ A)` (95);
* a **universe code** `box a n : Tm Γ U` for `a : Tm Γ U` (96), with
  `El (box a n) = □ₙ (El a)` (97) and `(box a n)[σ] = box (a[σ]) n` (98).

`gbPresT` adds three more declarations, total steps `TGd Γ A n : Ty Γ` (99),
the identity total step `tid : Tm Γ (TGd A n)` (100) and **total Löb**
`löbT : Tm Γ (Π (TGd A n) (■ₙ A)[p])` (101); `GatBoxFacts` shows it has no
model of this kind.

* `gbGrS`, `gbZ`, `gbSuc`, `gbNum`, `gbBoxTy`, `gbNextTm`, `gbDownTm`, `gbMapTm`, `gbGdTy`,
  `gbLmapTm`, `gbLkTm`, `gbLobTm`, `gbTBoxTy`, `gbTNextTm`, `gbRunTm`, `gbForgetTm`,
  `gbBoxCode`, `gbTGdTy`, `gbTidTm`, `gbTLobTm`, `gbArr`, `gbLobTy`   the new symbols
* `gbExtra`, **`gbPres`**, `gbExtraT`, `gbPresT`   the extensions
* `gbRules`, `gbNann`, `gbCfg`    the rewriting elaborator of `GatTTElab` with the new
                                  substitution laws, `run (tnext t) = t` and `El (box a n)` added
                                  as rules
* **`gbPres_wf`**, **`gbPresT_wf`**   both are well formed (the new declarations checked
                                  by `checkDecl` on derivations found by the elaborator)
* **`gbIncl_wf`**, `gbPolyId`     `TT.pres` includes into `gbPres`
* **`gbLoop_check`**, `gbLoop_gx`   Löb applied to a guarded function:
                                  `◇ ⊢ löb · lmap (λx. x) : □₂ Bool`, checked by `check` and by the
                                  tree `gxCheckT`
* **`gbStop_check`**, `gbStop_gx`   `◇ ⊢ löb · lk (next true) : □₂ Bool`
* **`gbDownFn_check`**, `gbDownFn_gx`   a `Π` over a box and a box in a context:
                                  `◇ ⊢ λx. down x : Π (□₁ Bool) (□₀ Bool)[p]`
* `gbMapNext_check`               `◇ ⊢ map (λx. x) (next true) : □₁ Bool`
* `gbIfBox_check`                 `if` into a box: `x : Bool ⊢ if x (next true) (next false)`
* **`gbRunNext_check`**, `gbRunNext_gx`, `gbTNext_check`   `◇ ⊢ tnext true : ■₁ Bool` and
                                  `◇ ⊢ run (tnext true) = true : Bool`
* `gbElBox_check`                 `◇ ⊢ El (box bool 1) = □₁ Bool : Ty ◇`
* **`gbLobT_check`**              in `gbPresT`, `◇ ⊢ löbT · tid : ■₀ Bool`

Not proved here. Everything semantic is in `GatBoxModel` and `GatBoxFacts`.
`löb` is a declared constant of the theory, not derived: the type theory
has no general recursion from which a fixed-point combinator could be
defined, so it is a postulate whose *interpretation* (in `GatBoxModel`) is
the fixed-point combinator `fixT` (`GatBoxFix*` later adds its unfolding
equation, valid for a box equality that tells boxes apart). The guarded steps are a primitive type
with two introduction forms (`lmap`, `lk`) plus whatever the type theory
builds from them (`if`, projections, application); there is no rule turning
a function `Π (□ₙ A) (□ₙ₊₁ A)[p]` into a step. Löb's proof (`gdLob`) needs
the step at every grade `j < n`, and a function at one grade says nothing
about the lower ones; whether the single-grade form
`löb' : Π (Π (□ₙ A) (□ₙ₊₁ A)[p]) (□ₙ A)[p]` fails in this model (the tree
calculus can inspect a thunk's code, so a counterexample is plausible) is not
settled here. There is no fixed-point equation
`löb · s = …` (in the model of `GatBoxModel` all elements of a partial box
are equal, so it would hold trivially), and the substitution laws of
`down`, `map`, `lmap`, `lk` and `forget` are not declared. Grades are closed
numerals or GAT variables; there is no addition of grades and no grade
inside the type theory (no `Π` over grades).
-/
import TreeCalculus.GatGrade

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The new symbols -/

/-- The sort of grades (73). -/
def gbGrS : Srt := ⟨73, []⟩
/-- The grade `0` (74). -/
def gbZ : Tm := .op 74 []
/-- The successor of a grade (75). -/
def gbSuc (n : Tm) : Tm := .op 75 [n]
/-- The numeral `succⁿ 0`. -/
def gbNum : Nat → Tm
  | 0 => gbZ
  | n + 1 => gbSuc (gbNum n)
/-- `□ₙ A : Ty Γ`, the partial box (76). -/
def gbBoxTy (g a n : Tm) : Tm := .op 76 [g, a, n]
/-- `next t : Tm Γ (□ₙ A)` (78). -/
def gbNextTm (g a n t : Tm) : Tm := .op 78 [g, a, n, t]
/-- `down b : Tm Γ (□ₙ A)` for `b : Tm Γ (□ₙ₊₁ A)` (80). -/
def gbDownTm (g a n b : Tm) : Tm := .op 80 [g, a, n, b]
/-- `map f c : Tm Γ (□ₙ₊₁ B)` for `f : Tm Γ (Π A B[p])`, `c : Tm Γ (□ₙ A)` (81). -/
def gbMapTm (g a b n f c : Tm) : Tm := .op 81 [g, a, b, n, f, c]
/-- `Gd A n : Ty Γ`, the guarded steps (82). -/
def gbGdTy (g a n : Tm) : Tm := .op 82 [g, a, n]
/-- `lmap f : Tm Γ (Gd A n)` for `f : Tm Γ (Π A A[p])` (84). -/
def gbLmapTm (g a n f : Tm) : Tm := .op 84 [g, a, n, f]
/-- `lk d : Tm Γ (Gd A n)` for `d : Tm Γ (□ₙ A)` (85). -/
def gbLkTm (g a n d : Tm) : Tm := .op 85 [g, a, n, d]
/-- `löb : Tm Γ (Π (Gd A n) (□ₙ A)[p])` (86). -/
def gbLobTm (g a n : Tm) : Tm := .op 86 [g, a, n]
/-- `■ₙ A : Ty Γ`, the total box (88). -/
def gbTBoxTy (g a n : Tm) : Tm := .op 88 [g, a, n]
/-- `tnext t : Tm Γ (■ₙ₊₁ A)` (90). -/
def gbTNextTm (g a n t : Tm) : Tm := .op 90 [g, a, n, t]
/-- `run b : Tm Γ A` for `b : Tm Γ (■ₙ A)` (92). -/
def gbRunTm (g a n b : Tm) : Tm := .op 92 [g, a, n, b]
/-- `forget b : Tm Γ (□ₙ A)` for `b : Tm Γ (■ₙ A)` (95). -/
def gbForgetTm (g a n b : Tm) : Tm := .op 95 [g, a, n, b]
/-- The code `box a n : Tm Γ U` (96). -/
def gbBoxCode (g a n : Tm) : Tm := .op 96 [g, a, n]
/-- `TGd A n : Ty Γ`, total steps (99, only in `gbPresT`). -/
def gbTGdTy (g a n : Tm) : Tm := .op 99 [g, a, n]
/-- `tid : Tm Γ (TGd A n)` (100, only in `gbPresT`). -/
def gbTidTm (g a n : Tm) : Tm := .op 100 [g, a, n]
/-- `löbT : Tm Γ (Π (TGd A n) (■ₙ A)[p])` (101, only in `gbPresT`). -/
def gbTLobTm (g a n : Tm) : Tm := .op 101 [g, a, n]

/-- The non-dependent function type `Π A B[p]` over `Γ`, for `A B : Ty Γ`. -/
def gbArr (g a b : Tm) : Tm := TT.piTy g a (tySub (ext g a) g b (pS g a))
/-- The type of `löb`, `Π (Gd A n) (□ₙ A)[p]`. -/
def gbLobTy (g a n : Tm) : Tm := gbArr g (gbGdTy g a n) (gbBoxTy g a n)
/-- The type of `löbT`, `Π (TGd A n) (■ₙ A)[p]`. -/
def gbTLobTy (g a n : Tm) : Tm := gbArr g (gbTGdTy g a n) (gbTBoxTy g a n)

/-- `Γ : Con, A : Ty Γ, n : Gr`. -/
def gbC3 : Ctx := [Con, Ty (v 0), gbGrS]
/-- `Γ Δ : Con, A : Ty Δ, n : Gr, σ : Sub Γ Δ`. -/
def gbSubC : Ctx := [Con, Con, Ty (v 1), gbGrS, Sub (v 0) (v 1)]
/-- `Γ Δ : Con, A : Ty Δ, n : Gr`, a last entry `X`, and `σ : Sub Γ Δ`. -/
def gbSubC1 (X : Srt) : Ctx := [Con, Con, Ty (v 1), gbGrS, X, Sub (v 0) (v 1)]

/-- The substitution law of a type former `F Γ A n` at position `k`. -/
def gbTySubAx (F : Tm → Tm → Tm → Tm) : Decl :=
  .ax gbSubC (tySub (v 0) (v 1) (F (v 1) (v 2) (v 3)) (v 4)) (F (v 0) (tySub (v 0) (v 1) (v 2) (v 4)) (v 3))
    (Ty (v 0))

/-! ## The presentation -/

/-- **The graded boxes**: positions 73 to 98 of `gbPres`. -/
def gbExtra : Pres :=
  [ .sort [],                                                           -- 73  Gr
    .op [] gbGrS,                                                       -- 74  0
    .op [gbGrS] gbGrS,                                                  -- 75  succ
    .op gbC3 (Ty (v 0)),                                                -- 76  □ₙ A
    gbTySubAx gbBoxTy,                                                  -- 77  (□ₙ A)[σ]
    .op (gbC3 ++ [TmS (v 0) (v 1)]) (TmS (v 0) (gbBoxTy (v 0) (v 1) (v 2))),  -- 78  next
    .ax (gbSubC1 (TmS (v 1) (v 2)))                                     -- 79  (next t)[σ]
      (tmSub (v 0) (v 1) (gbBoxTy (v 1) (v 2) (v 3)) (gbNextTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (gbNextTm (v 0) (tySub (v 0) (v 1) (v 2) (v 5)) (v 3) (tmSub (v 0) (v 1) (v 2) (v 4) (v 5)))
      (TmS (v 0) (tySub (v 0) (v 1) (gbBoxTy (v 1) (v 2) (v 3)) (v 5))),
    .op (gbC3 ++ [TmS (v 0) (gbBoxTy (v 0) (v 1) (gbSuc (v 2)))])
      (TmS (v 0) (gbBoxTy (v 0) (v 1) (v 2))),                          -- 80  down
    .op [Con, Ty (v 0), Ty (v 0), gbGrS, TmS (v 0) (gbArr (v 0) (v 1) (v 2)),
        TmS (v 0) (gbBoxTy (v 0) (v 1) (v 3))]
      (TmS (v 0) (gbBoxTy (v 0) (v 2) (gbSuc (v 3)))),                  -- 81  map
    .op gbC3 (Ty (v 0)),                                                -- 82  Gd A n
    gbTySubAx gbGdTy,                                                   -- 83  (Gd A n)[σ]
    .op (gbC3 ++ [TmS (v 0) (gbArr (v 0) (v 1) (v 1))])
      (TmS (v 0) (gbGdTy (v 0) (v 1) (v 2))),                           -- 84  lmap
    .op (gbC3 ++ [TmS (v 0) (gbBoxTy (v 0) (v 1) (v 2))])
      (TmS (v 0) (gbGdTy (v 0) (v 1) (v 2))),                           -- 85  lk
    .op gbC3 (TmS (v 0) (gbLobTy (v 0) (v 1) (v 2))),                   -- 86  löb
    .ax gbSubC                                                          -- 87  löb[σ]
      (tmSub (v 0) (v 1) (gbLobTy (v 1) (v 2) (v 3)) (gbLobTm (v 1) (v 2) (v 3)) (v 4))
      (gbLobTm (v 0) (tySub (v 0) (v 1) (v 2) (v 4)) (v 3))
      (TmS (v 0) (tySub (v 0) (v 1) (gbLobTy (v 1) (v 2) (v 3)) (v 4))),
    .op gbC3 (Ty (v 0)),                                                -- 88  ■ₙ A
    gbTySubAx gbTBoxTy,                                                 -- 89  (■ₙ A)[σ]
    .op (gbC3 ++ [TmS (v 0) (v 1)]) (TmS (v 0) (gbTBoxTy (v 0) (v 1) (gbSuc (v 2)))),  -- 90 tnext
    .ax (gbSubC1 (TmS (v 1) (v 2)))                                     -- 91  (tnext t)[σ]
      (tmSub (v 0) (v 1) (gbTBoxTy (v 1) (v 2) (gbSuc (v 3))) (gbTNextTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (gbTNextTm (v 0) (tySub (v 0) (v 1) (v 2) (v 5)) (v 3) (tmSub (v 0) (v 1) (v 2) (v 4) (v 5)))
      (TmS (v 0) (tySub (v 0) (v 1) (gbTBoxTy (v 1) (v 2) (gbSuc (v 3))) (v 5))),
    .op (gbC3 ++ [TmS (v 0) (gbTBoxTy (v 0) (v 1) (v 2))]) (TmS (v 0) (v 1)),  -- 92  run
    .ax (gbSubC1 (TmS (v 1) (gbTBoxTy (v 1) (v 2) (v 3))))              -- 93  (run b)[σ]
      (tmSub (v 0) (v 1) (v 2) (gbRunTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (gbRunTm (v 0) (tySub (v 0) (v 1) (v 2) (v 5)) (v 3)
        (tmSub (v 0) (v 1) (gbTBoxTy (v 1) (v 2) (v 3)) (v 4) (v 5)))
      (TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 5))),
    .ax (gbC3 ++ [TmS (v 0) (v 1)])
      (gbRunTm (v 0) (v 1) (gbSuc (v 2)) (gbTNextTm (v 0) (v 1) (v 2) (v 3))) (v 3)
      (TmS (v 0) (v 1)),                                                -- 94  run (tnext t) = t
    .op (gbC3 ++ [TmS (v 0) (gbTBoxTy (v 0) (v 1) (v 2))])
      (TmS (v 0) (gbBoxTy (v 0) (v 1) (v 2))),                          -- 95  forget
    .op [Con, TmS (v 0) (TT.uTy (v 0)), gbGrS] (TmS (v 0) (TT.uTy (v 0))),  -- 96  box a n
    .ax [Con, TmS (v 0) (TT.uTy (v 0)), gbGrS]
      (TT.elTy (v 0) (gbBoxCode (v 0) (v 1) (v 2))) (gbBoxTy (v 0) (TT.elTy (v 0) (v 1)) (v 2))
      (Ty (v 0)),                                                       -- 97  El (box a n)
    .ax [Con, Con, TmS (v 1) (TT.uTy (v 1)), gbGrS, Sub (v 0) (v 1)]    -- 98  (box a n)[σ]
      (tmSub (v 0) (v 1) (TT.uTy (v 1)) (gbBoxCode (v 1) (v 2) (v 3)) (v 4))
      (gbBoxCode (v 0) (tmSub (v 0) (v 1) (TT.uTy (v 1)) (v 2) (v 4)) (v 3))
      (TmS (v 0) (TT.uTy (v 0))) ]

/-- **The type theory with graded box types**: `TT.pres` followed by `gbExtra`. -/
def gbPres : Pres := Examples.TT.pres ++ gbExtra

theorem gbPres_length : gbPres.length = 99 := by decide +kernel

/-- **Total steps and total Löb** (99–101), the extension rejected by
`GatBoxFacts`. -/
def gbExtraT : Pres :=
  [ .op gbC3 (Ty (v 0)),                                                -- 99  TGd A n
    .op gbC3 (TmS (v 0) (gbTGdTy (v 0) (v 1) (v 2))),                   -- 100 tid
    .op gbC3 (TmS (v 0) (gbTLobTy (v 0) (v 1) (v 2))) ]                 -- 101 löbT

/-- `gbPres` with total Löb. -/
def gbPresT : Pres := gbPres ++ gbExtraT

/-! ## The elaborator's configuration -/

/-- The rules of `TT.rules`, and the new substitution laws, `run (tnext t) = t`
and `El (box a n) = □ₙ (El a)`, all read left to right. -/
def gbRules : List (Nat × Bool) :=
  Examples.TT.rules ++ [(77, true), (79, true), (83, true), (87, true), (89, true), (91, true),
    (93, true), (94, true), (97, true), (98, true)]

/-- Annotation arguments: as in `TT.nann` below 73; the context of a type
former, and the context, type and grade of an operation. -/
def gbNann : List Nat :=
  Examples.TT.nann ++ List.replicate (73 - Examples.TT.nann.length) 0 ++
    [0, 0, 0, 1, 0, 3, 0, 3, 4, 1, 0, 3, 3, 3, 0, 1, 0, 3, 0, 3, 0, 0, 3, 1, 0, 0, 1, 3, 3]

/-- The elaborator's configuration for `gbPres`. -/
def gbCfg : TtCfg := ⟨gbPres, gbRules, gbNann⟩

/-- The same for `gbPresT`. -/
def gbCfgT : TtCfg := ⟨gbPresT, gbRules, gbNann⟩

/-- Check the declarations at positions `a, …, a + n - 1` of `P` with the
configuration above. -/
def gbCheckRange (P : Pres) (a n : Nat) : Bool :=
  (List.range' a n).all fun k => match P[k]? with
    | some D => checkDecl (P.take k) D (ttAutoDecl ⟨P.take k, gbRules, gbNann⟩ D)
    | none => false

theorem gbCheckRange_split (P : Pres) (a m n : Nat) :
    gbCheckRange P a (m + n) = (gbCheckRange P a m && gbCheckRange P (a + m) n) := by
  unfold gbCheckRange
  rw [← List.range'_append_1, List.all_append]

theorem gbCheckRange_sound {P : Pres} {a n : Nat} (h : gbCheckRange P a n = true) {k : Nat}
    (hk1 : a ≤ k) (hk2 : k < a + n) {D : Decl} (hD : P[k]? = some D) : D.WF (P.take k) := by
  have hmem : k ∈ List.range' a n := List.mem_range'_1.2 ⟨hk1, hk2⟩
  have := List.all_eq_true.1 h k hmem
  simp only [hD] at this
  exact checkDecl_sound this

/-- An extension is well formed when the base is and the new declarations
check. -/
theorem gbWF_append {P E : Pres} (hP : P.WF) (h : gbCheckRange (P ++ E) P.length E.length = true) :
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
    exact gbCheckRange_sound h (Nat.le_of_not_lt hlt) hlen hk

/-! ## Well-formedness -/

theorem gbChunk0 : gbCheckRange gbPres 73 4 = true := by decide +kernel
theorem gbChunk1 : gbCheckRange gbPres (73 + 4) 3 = true := by decide +kernel
theorem gbChunk2 : gbCheckRange gbPres (73 + (4 + 3)) 3 = true := by decide +kernel
theorem gbChunk3 : gbCheckRange gbPres (73 + (4 + 3 + 3)) 3 = true := by decide +kernel
theorem gbChunk4 : gbCheckRange gbPres (73 + (4 + 3 + 3 + 3)) 3 = true := by decide +kernel
theorem gbChunk5 : gbCheckRange gbPres (73 + (4 + 3 + 3 + 3 + 3)) 3 = true := by decide +kernel
theorem gbChunk6 : gbCheckRange gbPres (73 + (4 + 3 + 3 + 3 + 3 + 3)) 3 = true := by decide +kernel
theorem gbChunk7 : gbCheckRange gbPres (73 + (4 + 3 + 3 + 3 + 3 + 3 + 3)) 4 = true := by
  decide +kernel

theorem gbExtra_check : gbCheckRange gbPres 73 26 = true := by
  rw [show (26 : Nat) = 4 + 3 + 3 + 3 + 3 + 3 + 3 + 4 from rfl, gbCheckRange_split,
    gbCheckRange_split, gbCheckRange_split, gbCheckRange_split, gbCheckRange_split,
    gbCheckRange_split, gbCheckRange_split, gbChunk0, gbChunk1, gbChunk2, gbChunk3, gbChunk4,
    gbChunk5, gbChunk6, gbChunk7]
  all_goals rfl

/-- **The type theory with graded box types is a well-formed GAT.** -/
theorem gbPres_wf : gbPres.WF := by
  have h : gbCheckRange (Examples.TT.pres ++ gbExtra) Examples.TT.pres.length gbExtra.length =
      true := by
    rw [Examples.TT.pres_length, show gbExtra.length = 26 from rfl]
    exact gbExtra_check
  exact gbWF_append Examples.TT.pres_wf h

theorem gbExtraT_check : gbCheckRange gbPresT 99 3 = true := by decide +kernel

/-- **With total Löb the presentation is still well formed**: what fails is
its interpretation (`GatBoxFacts`). -/
theorem gbPresT_wf : gbPresT.WF := by
  have h : gbCheckRange (gbPres ++ gbExtraT) gbPres.length gbExtraT.length = true := by
    rw [gbPres_length]
    exact gbExtraT_check
  exact gbWF_append gbPres_wf h

/-! ## The old theory includes into the new one -/

/-- **`TT.pres` includes into `gbPres`**, a well-formed theory morphism. -/
theorem gbIncl_wf : gmWF Examples.TT.pres gbPres (gmIdM Examples.TT.pres) :=
  gmIncl_WF Examples.TT.pres_wf gbExtra

/-- The polymorphic identity of `GatTT` is still typed in the extension. -/
theorem gbPolyId : Derivable gbPres Examples.TT.polyIdJ :=
  gm_derivable_append gbExtra Examples.TT.polyId_derivable

/-! ## Derivations using the boxes -/

/-- `Bool` over `◇`, and its grades. -/
abbrev gbB : Tm := Examples.TT.bool0
/-- `true` and `false` over `◇`. -/
abbrev gbTrue : Tm := Examples.TT.trueTm Examples.TT.emp
abbrev gbFalse : Tm := Examples.TT.falseTm Examples.TT.emp

/-- The identity `λx. x : Π Bool Bool[p]` over `◇`. -/
def gbIdB : Tm :=
  TT.lamTm TT.emp gbB (tySub (ext TT.emp gbB) TT.emp gbB (pS TT.emp gbB)) (qS TT.emp gbB)

/-- The guarded step `lmap (λx. x) : Gd Bool 2`, which runs the recursive call
and returns its result. -/
def gbStepId : Tm := gbLmapTm TT.emp gbB (gbNum 2) gbIdB

/-- `löb · s` over `◇` at `Bool`, grade `2`, for a step `s : Gd Bool 2`. -/
def gbLobAt (s : Tm) : Tm :=
  TT.aplTm TT.emp (gbGdTy TT.emp gbB (gbNum 2))
    (tySub (ext TT.emp (gbGdTy TT.emp gbB (gbNum 2))) TT.emp (gbBoxTy TT.emp gbB (gbNum 2))
      (pS TT.emp (gbGdTy TT.emp gbB (gbNum 2))))
    (gbLobTm TT.emp gbB (gbNum 2)) s

/-- **Löb applied to a guarded function**: `◇ ⊢ löb · lmap (λx. x) : □₂ Bool`.
Its sort as an application is `(□₂ Bool)[p][⟨s⟩]`, converted by the
substitution laws. -/
def gbLoop : Tm := gbLobAt gbStepId
def gbLoopJ : Judgement := .tm [] gbLoop (TmS TT.emp (gbBoxTy TT.emp gbB (gbNum 2)))
def gbLoopD : Deriv := ttTm gbCfg [] gbLoop (TmS TT.emp (gbBoxTy TT.emp gbB (gbNum 2)))

theorem gbLoop_check : check gbPres gbLoopJ gbLoopD = true := by decide +kernel

theorem gbLoop_gx : Tree.Eval gxCheckT (gtEnc gbPres gbLoopJ gbLoopD) Tree.tt :=
  gxCheckT_tt.2 gbLoop_check

/-- The constant step `lk (next true) : Gd Bool 2`. -/
def gbStepK : Tm := gbLkTm TT.emp gbB (gbNum 2) (gbNextTm TT.emp gbB (gbNum 2) gbTrue)

/-- `◇ ⊢ löb · lk (next true) : □₂ Bool`, a fixed point that finishes
(`GatBoxFacts`). -/
def gbStop : Tm := gbLobAt gbStepK
def gbStopJ : Judgement := .tm [] gbStop (TmS TT.emp (gbBoxTy TT.emp gbB (gbNum 2)))
def gbStopD : Deriv := ttTm gbCfg [] gbStop (TmS TT.emp (gbBoxTy TT.emp gbB (gbNum 2)))

theorem gbStop_check : check gbPres gbStopJ gbStopD = true := by decide +kernel

theorem gbStop_gx : Tree.Eval gxCheckT (gtEnc gbPres gbStopJ gbStopD) Tree.tt :=
  gxCheckT_tt.2 gbStop_check

/-- `□₁ Bool` and `□₀ Bool` over `◇`. -/
def gbB1 : Tm := gbBoxTy TT.emp gbB (gbNum 1)
def gbB0 : Tm := gbBoxTy TT.emp gbB (gbNum 0)
/-- The context `x : □₁ Bool`, a box in a context. -/
def gbCtxB1 : Tm := ext TT.emp gbB1

/-- **A `Π` over a box, with a box in the context**:
`◇ ⊢ λx. down x : Π (□₁ Bool) (□₀ Bool)[p]`. The variable `x` has sort
`Tm (◇.□₁ Bool) ((□₁ Bool)[p])`, converted to `□₁ (Bool[p])` for `down`. -/
def gbDownFn : Tm :=
  TT.lamTm TT.emp gbB1 (tySub gbCtxB1 TT.emp gbB0 (pS TT.emp gbB1))
    (gbDownTm gbCtxB1 (TT.boolTy gbCtxB1) gbZ (qS TT.emp gbB1))
def gbDownFnJ : Judgement := .tm [] gbDownFn (TmS TT.emp (gbArr TT.emp gbB1 gbB0))
def gbDownFnD : Deriv := ttTm gbCfg [] gbDownFn (TmS TT.emp (gbArr TT.emp gbB1 gbB0))

theorem gbDownFn_check : check gbPres gbDownFnJ gbDownFnD = true := by decide +kernel

theorem gbDownFn_gx : Tree.Eval gxCheckT (gtEnc gbPres gbDownFnJ gbDownFnD) Tree.tt :=
  gxCheckT_tt.2 gbDownFn_check

/-- `◇ ⊢ map (λx. x) (next true) : □₁ Bool`: the graded action raises `0` to `1`. -/
def gbMapNext : Tm := gbMapTm TT.emp gbB gbB gbZ gbIdB (gbNextTm TT.emp gbB gbZ gbTrue)

theorem gbMapNext_check :
    check gbPres (.tm [] gbMapNext (TmS TT.emp gbB1))
      (ttTm gbCfg [] gbMapNext (TmS TT.emp gbB1)) = true := by
  decide +kernel

/-- `if` into a box: `x : Bool ⊢ if x (next true) (next false) : □₁ Bool`, the
motive being the constant family `□₁ Bool` over `Bool`. -/
def gbBoolCtx : Tm := ext TT.emp gbB
def gbIfBox : Tm :=
  TT.ifTm gbBoolCtx (gbBoxTy (TT.boolE gbBoolCtx) (TT.boolTy (TT.boolE gbBoolCtx)) (gbNum 1))
    (gbNextTm gbBoolCtx (TT.boolTy gbBoolCtx) (gbNum 1) (TT.trueTm gbBoolCtx))
    (gbNextTm gbBoolCtx (TT.boolTy gbBoolCtx) (gbNum 1) (TT.falseTm gbBoolCtx))
    (qS TT.emp gbB)
def gbIfBoxS : Srt := TmS gbBoolCtx (gbBoxTy gbBoolCtx (TT.boolTy gbBoolCtx) (gbNum 1))

theorem gbIfBox_check :
    check gbPres (.tm [] gbIfBox gbIfBoxS) (ttTm gbCfg [] gbIfBox gbIfBoxS) = true := by
  decide +kernel

/-- `◇ ⊢ tnext true : ■₁ Bool`. -/
def gbTNextJ : Judgement :=
  .tm [] (gbTNextTm TT.emp gbB gbZ gbTrue) (TmS TT.emp (gbTBoxTy TT.emp gbB (gbNum 1)))

theorem gbTNext_check :
    check gbPres gbTNextJ
      (ttTm gbCfg [] (gbTNextTm TT.emp gbB gbZ gbTrue) (TmS TT.emp (gbTBoxTy TT.emp gbB (gbNum 1))))
      = true := by
  decide +kernel

theorem gbTNext_derivable : Derivable gbPres gbTNextJ := check_sound _ gbTNext_check

/-- `◇ ⊢ run (tnext true) = true : Bool`, an instance of axiom 94. -/
def gbRunNextJ : Judgement :=
  .tmEq [] (gbRunTm TT.emp gbB (gbSuc gbZ) (gbTNextTm TT.emp gbB gbZ gbTrue)) gbTrue
    (TmS TT.emp gbB)
def gbRunNextD : Deriv := axD gbPres [] 94 [TT.emp, gbB, gbZ, gbTrue]

theorem gbRunNext_check : check gbPres gbRunNextJ gbRunNextD = true := by decide +kernel

theorem gbRunNext_gx : Tree.Eval gxCheckT (gtEnc gbPres gbRunNextJ gbRunNextD) Tree.tt :=
  gxCheckT_tt.2 gbRunNext_check

/-- `◇ ⊢ El (box bool 1) = □₁ Bool : Ty ◇`, the box of a universe code. -/
def gbElBoxJ : Judgement :=
  .tmEq [] (TT.elTy TT.emp (gbBoxCode TT.emp (TT.boolCode TT.emp) (gbNum 1))) gbB1 (Ty TT.emp)

theorem gbElBox_check :
    check gbPres gbElBoxJ
      (ttEq gbCfg [] (TT.elTy TT.emp (gbBoxCode TT.emp (TT.boolCode TT.emp) (gbNum 1))) gbB1
        (Ty TT.emp)) = true := by
  decide +kernel

/-- `löbT · tid : ■₀ Bool` over `◇`, derivable once total Löb is added. -/
def gbLobTT : Tm :=
  TT.aplTm TT.emp (gbTGdTy TT.emp gbB gbZ)
    (tySub (ext TT.emp (gbTGdTy TT.emp gbB gbZ)) TT.emp (gbTBoxTy TT.emp gbB gbZ)
      (pS TT.emp (gbTGdTy TT.emp gbB gbZ)))
    (gbTLobTm TT.emp gbB gbZ) (gbTidTm TT.emp gbB gbZ)
def gbLobTJ : Judgement := .tm [] gbLobTT (TmS TT.emp (gbTBoxTy TT.emp gbB gbZ))
def gbLobTD : Deriv := ttTm gbCfgT [] gbLobTT (TmS TT.emp (gbTBoxTy TT.emp gbB gbZ))

theorem gbLobT_check : check gbPresT gbLobTJ gbLobTD = true := by decide +kernel

theorem gbLobT_derivable : Derivable gbPresT gbLobTJ := check_sound _ gbLobT_check

end Gat
end TreeCalculus
