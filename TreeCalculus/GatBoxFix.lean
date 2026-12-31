/-
# Stage-indexed boxes with Löb's unfolding equation and grade arithmetic: the presentation

`TT.pres` (`GatTT`, 73 declarations) extended by thirty-seven declarations
(positions 73 to 109), `gblPres = TT.pres ++ gblExtra`. As in `GatBox`, the
boxes are **types** (terms of `Ty Γ`), Löb is a term of a function type, and
the old theory is a prefix. Unlike `GatBox`, equality in a box is meant to be
non-trivial (in the model of `GatBoxFixModel`, two elements of `□ₙ A` are
equal when they agree at the first `n` stages), so the theory now states
equations between boxes, and Löb comes with its **fixed-point equation**.

**The declarations.** For `Γ : Con`, `A B : Ty Γ`, grades `n m : Gr`:

* grades with **addition**: `Gr` (73), `0` (74), `succ` (75), `n + m` (76), with
  `n + 0 = n` (77) and `n + succ m = succ (n + m)` (78);
* the **box** `□ₙ A : Ty Γ` (79) and its substitution law (80);
  `now t : □ₙ A` for `t : Tm Γ A` (81); `later c : □ₙ₊₁ A` for `c : □ₙ A` (82);
  `down c : □ₙ A` for `c : □ₙ₊₁ A` (83); `map f c : □ₙ B` for
  `f : Π A B[p]`, `c : □ₙ A` (84), with `map f (now t) = now (f · t)` (85) and
  `map f (later c) = later (map f c)` (86); **all elements of `□₀ A` are equal**
  (87);
* **delays by a grade**: `delay m c : □ₙ₊ₘ A` for `c : □ₙ A` (88), with
  `delay 0 c = c` (89), `delay (succ m) c = later (delay m c)` (90), and the
  law across sums `map f (delay m c) = delay m (map f c) : □ₙ₊ₘ B` (91);
* **guarded steps** `Gd A n : Ty Γ` (92) and their substitution law (93);
  `lmap f : Gd A n` for `f : Π A A[p]` (94); `lk d : Gd A n` for `d : □ₙ₊₁ A`
  (95); **application of a step** `ap s c : □ₙ₊₁ A` for `s : Gd A n` and
  `c : □ₙ A` (96), with `ap (lmap f) c = later (map f c)` (97) and
  `ap (lk d) c = d` (98);
* **Löb** `löb : Tm Γ (Π (Gd A n) (□ₙ₊₁ A)[p])` (99), and **its fixed-point
  equation** `löb · s = ap s (down (löb · s)) : □ₙ₊₁ A` (100);
* **observing a stage**: `done? c : Bool` for `c : □ₙ₊₁ A` (101), with
  `done? (now t) = true` (102), `done? (later c) = done? c` one grade down
  (103) and `done? (later c) = false` at grade `0` (104);
* the **total box** `■ₙ A` (105) and its substitution law (106);
  `tnow t : ■ₙ₊₁ A` (107), `forget b : □ₙ A` for `b : ■ₙ A` (108),
  `forget (tnow t) = now t` (109).

`gblPresT` adds total steps `TGd A n` (110), `tid : TGd A n` (111) and total
Löb `löbT : Π (TGd A n) (■ₙ A)[p]` (112).

* `gblGrS`, `gblZ`, `gblSuc`, `gblPlusTm`, `gblNum`, `gblBoxTy`, `gblNowTm`, `gblLaterTm`,
  `gblDownTm`, `gblMapTm`, `gblDelayTm`, `gblGdTy`, `gblLmapTm`, `gblLkTm`, `gblApTm`,
  `gblLobTm`, `gblDoneTm`, `gblTBoxTy`, `gblTNowTm`, `gblForgetTm`, `gblTGdTy`, `gblTidTm`,
  `gblTLobTm`, `gblArr`, `gblLobTy`, `gblLobAt`   the new symbols
* `gblExtra`, **`gblPres`**, `gblExtraT`, `gblPresT`   the extensions
* `gblRules`, `gblNann`, `gblCfg`  the rewriting elaborator of `GatTTElab` with the new
                                  substitution laws, the grade equations and the computation
                                  rules of `map`, `delay`, `ap`, `done?`, `forget` added
* **`gblPres_wf`**, **`gblPresT_wf`**, `gblIncl_wf`   both are well formed; `TT.pres`
                                  includes into `gblPres`
* **`gblUnfoldK_check`**          an instance of the fixed-point equation computed:
                                  `◇ ⊢ löb · lk (now true) = now true : □₁ Bool`
* `gblUnfoldL_check`              `◇ ⊢ löb · lmap (λx. x) = later (map (λx. x)
                                  (down (löb · lmap (λx. x)))) : □₁ Bool`
* **`gblDone1_check`**, `gblDone0_check`   `◇ ⊢ done? (later (now true)) = true : Bool` at
                                  grade `1`, and `= false` at grade `0`
* **`gblLaterTriv_check`**        `◇ ⊢ later (now true) = later (now false) : □₁ Bool`
* `gblTriv0_check`                `◇ ⊢ now true = now false : □₀ Bool`
* **`gblPlus_check`**, `gblDelay1_check`, `gblMapDelay_check`   `◇ ⊢ 1 + 1 = 2 : Gr`;
                                  `◇ ⊢ delay 1 (now true) = later (now true) : □₁ Bool`;
                                  an instance of the law across sums
* **`gblLobT_check`**             in `gblPresT`, `◇ ⊢ löbT · tid : ■₀ Bool`

Not proved here. Everything semantic is in `GatBoxFixModel` and
`GatBoxFixFacts`. `löb` is still declared, not derived (the type theory has
no general recursion); what is new is that its declared equation (100) is
validated by a model with a non-trivial equality, and determines `löb · s` in
that model (`gblFix_unique`). Grades are a sort with numerals and addition;
their equations are the two recursion equations of `+`, so `0 + n = n` or
commutativity are derivable for each closed numeral but not for a variable
(there is no induction on grades), and there is no `Π` over grades. The
substitution laws of the operations (`now`, `later`, `map`, `ap`, `löb`,
`done?`, …) are not declared, only those of the three type formers; there is
no universe code for boxes. The guarded steps have two introduction forms
(`lmap`, `lk`) plus what the type theory builds from them; a function
`Π (□ₙ A) (□ₙ A)[p]` does not give a step.
-/
import TreeCalculus.GatGrade

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The new symbols -/

/-- The sort of grades (73). -/
def gblGrS : Srt := ⟨73, []⟩
/-- The grade `0` (74). -/
def gblZ : Tm := .op 74 []
/-- The successor of a grade (75). -/
def gblSuc (n : Tm) : Tm := .op 75 [n]
/-- The sum `n + m` of two grades (76). -/
def gblPlusTm (n m : Tm) : Tm := .op 76 [n, m]
/-- The numeral `succⁿ 0`. -/
def gblNum : Nat → Tm
  | 0 => gblZ
  | n + 1 => gblSuc (gblNum n)
/-- `□ₙ A : Ty Γ` (79). -/
def gblBoxTy (g a n : Tm) : Tm := .op 79 [g, a, n]
/-- `now t : Tm Γ (□ₙ A)` (81). -/
def gblNowTm (g a n t : Tm) : Tm := .op 81 [g, a, n, t]
/-- `later c : Tm Γ (□ₙ₊₁ A)` for `c : Tm Γ (□ₙ A)` (82). -/
def gblLaterTm (g a n c : Tm) : Tm := .op 82 [g, a, n, c]
/-- `down c : Tm Γ (□ₙ A)` for `c : Tm Γ (□ₙ₊₁ A)` (83). -/
def gblDownTm (g a n c : Tm) : Tm := .op 83 [g, a, n, c]
/-- `map f c : Tm Γ (□ₙ B)` (84). -/
def gblMapTm (g a b n f c : Tm) : Tm := .op 84 [g, a, b, n, f, c]
/-- `delay m c : Tm Γ (□ₙ₊ₘ A)` for `c : Tm Γ (□ₙ A)` (88). -/
def gblDelayTm (g a n m c : Tm) : Tm := .op 88 [g, a, n, m, c]
/-- `Gd A n : Ty Γ`, guarded steps (92). -/
def gblGdTy (g a n : Tm) : Tm := .op 92 [g, a, n]
/-- `lmap f : Tm Γ (Gd A n)` (94). -/
def gblLmapTm (g a n f : Tm) : Tm := .op 94 [g, a, n, f]
/-- `lk d : Tm Γ (Gd A n)` (95). -/
def gblLkTm (g a n d : Tm) : Tm := .op 95 [g, a, n, d]
/-- `ap s c : Tm Γ (□ₙ₊₁ A)` (96). -/
def gblApTm (g a n s c : Tm) : Tm := .op 96 [g, a, n, s, c]
/-- `löb : Tm Γ (Π (Gd A n) (□ₙ₊₁ A)[p])` (99). -/
def gblLobTm (g a n : Tm) : Tm := .op 99 [g, a, n]
/-- `done? c : Tm Γ Bool` for `c : Tm Γ (□ₙ₊₁ A)` (101). -/
def gblDoneTm (g a n c : Tm) : Tm := .op 101 [g, a, n, c]
/-- `■ₙ A : Ty Γ` (105). -/
def gblTBoxTy (g a n : Tm) : Tm := .op 105 [g, a, n]
/-- `tnow t : Tm Γ (■ₙ₊₁ A)` (107). -/
def gblTNowTm (g a n t : Tm) : Tm := .op 107 [g, a, n, t]
/-- `forget b : Tm Γ (□ₙ A)` (108). -/
def gblForgetTm (g a n b : Tm) : Tm := .op 108 [g, a, n, b]
/-- `TGd A n : Ty Γ` (110, only in `gblPresT`). -/
def gblTGdTy (g a n : Tm) : Tm := .op 110 [g, a, n]
/-- `tid : Tm Γ (TGd A n)` (111, only in `gblPresT`). -/
def gblTidTm (g a n : Tm) : Tm := .op 111 [g, a, n]
/-- `löbT : Tm Γ (Π (TGd A n) (■ₙ A)[p])` (112, only in `gblPresT`). -/
def gblTLobTm (g a n : Tm) : Tm := .op 112 [g, a, n]

/-- The non-dependent function type `Π A B[p]` over `Γ`. -/
def gblArr (g a b : Tm) : Tm := TT.piTy g a (tySub (ext g a) g b (pS g a))
/-- The type of `löb`, `Π (Gd A n) (□ₙ₊₁ A)[p]`. -/
def gblLobTy (g a n : Tm) : Tm := gblArr g (gblGdTy g a n) (gblBoxTy g a (gblSuc n))
/-- The type of `löbT`, `Π (TGd A n) (■ₙ A)[p]`. -/
def gblTLobTy (g a n : Tm) : Tm := gblArr g (gblTGdTy g a n) (gblTBoxTy g a n)
/-- `löb · s`, the application of `TT.pres`. -/
def gblLobAt (g a n s : Tm) : Tm :=
  TT.aplTm g (gblGdTy g a n)
    (tySub (ext g (gblGdTy g a n)) g (gblBoxTy g a (gblSuc n)) (pS g (gblGdTy g a n)))
    (gblLobTm g a n) s

/-- `Γ : Con, A : Ty Γ, n : Gr`. -/
def gblC3 : Ctx := [Con, Ty (v 0), gblGrS]
/-- `Γ : Con, A B : Ty Γ, n : Gr`. -/
def gblC4 : Ctx := [Con, Ty (v 0), Ty (v 0), gblGrS]
/-- `Γ Δ : Con, A : Ty Δ, n : Gr, σ : Sub Γ Δ`. -/
def gblSubC : Ctx := [Con, Con, Ty (v 1), gblGrS, Sub (v 0) (v 1)]

/-- The substitution law of a type former `F Γ A n`. -/
def gblTySubAx (F : Tm → Tm → Tm → Tm) : Decl :=
  .ax gblSubC (tySub (v 0) (v 1) (F (v 1) (v 2) (v 3)) (v 4))
    (F (v 0) (tySub (v 0) (v 1) (v 2) (v 4)) (v 3)) (Ty (v 0))

/-- `Tm Γ (□ₙ A)` in the contexts above. -/
abbrev gblBoxS (n : Tm) : Srt := TmS (v 0) (gblBoxTy (v 0) (v 1) n)

/-! ## The presentation -/

/-- **The stage-indexed boxes**: positions 73 to 109 of `gblPres`. -/
def gblExtra : Pres :=
  [ .sort [],                                                           -- 73  Gr
    .op [] gblGrS,                                                      -- 74  0
    .op [gblGrS] gblGrS,                                                -- 75  succ
    .op [gblGrS, gblGrS] gblGrS,                                        -- 76  n + m
    .ax [gblGrS] (gblPlusTm (v 0) gblZ) (v 0) gblGrS,                   -- 77  n + 0 = n
    .ax [gblGrS, gblGrS] (gblPlusTm (v 0) (gblSuc (v 1)))               -- 78  n + succ m
      (gblSuc (gblPlusTm (v 0) (v 1))) gblGrS,
    .op gblC3 (Ty (v 0)),                                               -- 79  □ₙ A
    gblTySubAx gblBoxTy,                                                -- 80  (□ₙ A)[σ]
    .op (gblC3 ++ [TmS (v 0) (v 1)]) (gblBoxS (v 2)),                   -- 81  now
    .op (gblC3 ++ [gblBoxS (v 2)]) (gblBoxS (gblSuc (v 2))),            -- 82  later
    .op (gblC3 ++ [gblBoxS (gblSuc (v 2))]) (gblBoxS (v 2)),            -- 83  down
    .op (gblC4 ++ [TmS (v 0) (gblArr (v 0) (v 1) (v 2)), gblBoxS (v 3)])
      (TmS (v 0) (gblBoxTy (v 0) (v 2) (v 3))),                         -- 84  map
    .ax (gblC4 ++ [TmS (v 0) (gblArr (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])  -- 85 map f (now t)
      (gblMapTm (v 0) (v 1) (v 2) (v 3) (v 4) (gblNowTm (v 0) (v 1) (v 3) (v 5)))
      (gblNowTm (v 0) (v 2) (v 3)
        (TT.aplTm (v 0) (v 1) (tySub (ext (v 0) (v 1)) (v 0) (v 2) (pS (v 0) (v 1))) (v 4) (v 5)))
      (TmS (v 0) (gblBoxTy (v 0) (v 2) (v 3))),
    .ax (gblC4 ++ [TmS (v 0) (gblArr (v 0) (v 1) (v 2)), gblBoxS (v 3)])  -- 86 map f (later c)
      (gblMapTm (v 0) (v 1) (v 2) (gblSuc (v 3)) (v 4) (gblLaterTm (v 0) (v 1) (v 3) (v 5)))
      (gblLaterTm (v 0) (v 2) (v 3) (gblMapTm (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
      (TmS (v 0) (gblBoxTy (v 0) (v 2) (gblSuc (v 3)))),
    .ax [Con, Ty (v 0), gblBoxS gblZ, gblBoxS gblZ]                    -- 87  □₀ A trivial
      (v 2) (v 3) (gblBoxS gblZ),
    .op [Con, Ty (v 0), gblGrS, gblGrS, gblBoxS (v 2)]                  -- 88  delay
      (gblBoxS (gblPlusTm (v 2) (v 3))),
    .ax [Con, Ty (v 0), gblGrS, gblBoxS (v 2)]                          -- 89  delay 0 c = c
      (gblDelayTm (v 0) (v 1) (v 2) gblZ (v 3)) (v 3) (gblBoxS (v 2)),
    .ax [Con, Ty (v 0), gblGrS, gblGrS, gblBoxS (v 2)]                  -- 90  delay (succ m) c
      (gblDelayTm (v 0) (v 1) (v 2) (gblSuc (v 3)) (v 4))
      (gblLaterTm (v 0) (v 1) (gblPlusTm (v 2) (v 3)) (gblDelayTm (v 0) (v 1) (v 2) (v 3) (v 4)))
      (gblBoxS (gblSuc (gblPlusTm (v 2) (v 3)))),
    .ax [Con, Ty (v 0), Ty (v 0), gblGrS, gblGrS, TmS (v 0) (gblArr (v 0) (v 1) (v 2)),
        gblBoxS (v 3)]                                                  -- 91  map across sums
      (gblMapTm (v 0) (v 1) (v 2) (gblPlusTm (v 3) (v 4)) (v 5)
        (gblDelayTm (v 0) (v 1) (v 3) (v 4) (v 6)))
      (gblDelayTm (v 0) (v 2) (v 3) (v 4) (gblMapTm (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)))
      (TmS (v 0) (gblBoxTy (v 0) (v 2) (gblPlusTm (v 3) (v 4)))),
    .op gblC3 (Ty (v 0)),                                               -- 92  Gd A n
    gblTySubAx gblGdTy,                                                 -- 93  (Gd A n)[σ]
    .op (gblC3 ++ [TmS (v 0) (gblArr (v 0) (v 1) (v 1))])
      (TmS (v 0) (gblGdTy (v 0) (v 1) (v 2))),                          -- 94  lmap
    .op (gblC3 ++ [gblBoxS (gblSuc (v 2))]) (TmS (v 0) (gblGdTy (v 0) (v 1) (v 2))),  -- 95 lk
    .op (gblC3 ++ [TmS (v 0) (gblGdTy (v 0) (v 1) (v 2)), gblBoxS (v 2)])
      (gblBoxS (gblSuc (v 2))),                                         -- 96  ap
    .ax (gblC3 ++ [TmS (v 0) (gblArr (v 0) (v 1) (v 1)), gblBoxS (v 2)])  -- 97 ap (lmap f) c
      (gblApTm (v 0) (v 1) (v 2) (gblLmapTm (v 0) (v 1) (v 2) (v 3)) (v 4))
      (gblLaterTm (v 0) (v 1) (v 2) (gblMapTm (v 0) (v 1) (v 1) (v 2) (v 3) (v 4)))
      (gblBoxS (gblSuc (v 2))),
    .ax (gblC3 ++ [gblBoxS (gblSuc (v 2)), gblBoxS (v 2)])              -- 98  ap (lk d) c = d
      (gblApTm (v 0) (v 1) (v 2) (gblLkTm (v 0) (v 1) (v 2) (v 3)) (v 4)) (v 3)
      (gblBoxS (gblSuc (v 2))),
    .op gblC3 (TmS (v 0) (gblLobTy (v 0) (v 1) (v 2))),                 -- 99  löb
    .ax (gblC3 ++ [TmS (v 0) (gblGdTy (v 0) (v 1) (v 2))])              -- 100 unfolding
      (gblLobAt (v 0) (v 1) (v 2) (v 3))
      (gblApTm (v 0) (v 1) (v 2) (v 3)
        (gblDownTm (v 0) (v 1) (v 2) (gblLobAt (v 0) (v 1) (v 2) (v 3))))
      (gblBoxS (gblSuc (v 2))),
    .op (gblC3 ++ [gblBoxS (gblSuc (v 2))]) (TmS (v 0) (TT.boolTy (v 0))),  -- 101 done?
    .ax (gblC3 ++ [TmS (v 0) (v 1)])                                    -- 102 done? (now t)
      (gblDoneTm (v 0) (v 1) (v 2) (gblNowTm (v 0) (v 1) (gblSuc (v 2)) (v 3)))
      (TT.trueTm (v 0)) (TmS (v 0) (TT.boolTy (v 0))),
    .ax (gblC3 ++ [gblBoxS (gblSuc (v 2))])                             -- 103 done? (later c)
      (gblDoneTm (v 0) (v 1) (gblSuc (v 2)) (gblLaterTm (v 0) (v 1) (gblSuc (v 2)) (v 3)))
      (gblDoneTm (v 0) (v 1) (v 2) (v 3)) (TmS (v 0) (TT.boolTy (v 0))),
    .ax [Con, Ty (v 0), gblBoxS gblZ]                                   -- 104 done?₀ (later c)
      (gblDoneTm (v 0) (v 1) gblZ (gblLaterTm (v 0) (v 1) gblZ (v 2)))
      (TT.falseTm (v 0)) (TmS (v 0) (TT.boolTy (v 0))),
    .op gblC3 (Ty (v 0)),                                               -- 105 ■ₙ A
    gblTySubAx gblTBoxTy,                                               -- 106 (■ₙ A)[σ]
    .op (gblC3 ++ [TmS (v 0) (v 1)])
      (TmS (v 0) (gblTBoxTy (v 0) (v 1) (gblSuc (v 2)))),               -- 107 tnow
    .op (gblC3 ++ [TmS (v 0) (gblTBoxTy (v 0) (v 1) (v 2))]) (gblBoxS (v 2)),  -- 108 forget
    .ax (gblC3 ++ [TmS (v 0) (v 1)])                                    -- 109 forget (tnow t)
      (gblForgetTm (v 0) (v 1) (gblSuc (v 2)) (gblTNowTm (v 0) (v 1) (v 2) (v 3)))
      (gblNowTm (v 0) (v 1) (gblSuc (v 2)) (v 3)) (gblBoxS (gblSuc (v 2))) ]

/-- **The type theory with stage-indexed boxes**: `TT.pres` followed by
`gblExtra`. -/
def gblPres : Pres := Examples.TT.pres ++ gblExtra

theorem gblPres_length : gblPres.length = 110 := by decide +kernel

/-- **Total steps and total Löb** (110–112). -/
def gblExtraT : Pres :=
  [ .op gblC3 (Ty (v 0)),                                               -- 110 TGd A n
    .op gblC3 (TmS (v 0) (gblTGdTy (v 0) (v 1) (v 2))),                 -- 111 tid
    .op gblC3 (TmS (v 0) (gblTLobTy (v 0) (v 1) (v 2))) ]               -- 112 löbT

/-- `gblPres` with total Löb. -/
def gblPresT : Pres := gblPres ++ gblExtraT

/-! ## The elaborator's configuration -/

/-- The rules of `TT.rules`, the substitution laws of the three type formers,
the grade equations, and the computation rules of `map`, `delay`, `ap`,
`done?` and `forget`, all read left to right. The fixed-point equation (100)
is not a rule (it would loop); it is used once, in `gblCfgU`. -/
def gblRules : List (Nat × Bool) :=
  Examples.TT.rules ++ [(77, true), (78, true), (80, true), (93, true), (106, true), (85, true),
    (86, true), (89, true), (90, true), (97, true), (98, true), (102, true), (103, true),
    (104, true), (109, true)]

/-- Annotation arguments: as in `TT.nann` below 73; the context of a type
former, and the context, types and grade of an operation. -/
def gblNann : List Nat :=
  Examples.TT.nann ++ List.replicate (73 - Examples.TT.nann.length) 0 ++
    [0, 0, 0, 0, 0, 0, 1, 0, 3, 3, 3, 4, 0, 0, 0, 3, 0, 0, 0, 1, 0, 3, 3, 3, 0, 0, 3, 0, 3, 0,
      0, 0, 1, 0, 3, 3, 0, 1, 3, 3]

/-- The elaborator's configuration for `gblPres`. -/
def gblCfg : TtCfg := ⟨gblPres, gblRules, gblNann⟩

/-- The same, trying the fixed-point equation first: one unfolding step. -/
def gblCfgU : TtCfg := ⟨gblPres, (100, true) :: gblRules, gblNann⟩

/-- The same for `gblPresT`. -/
def gblCfgT : TtCfg := ⟨gblPresT, gblRules, gblNann⟩

/-- Check the declarations at positions `a, …, a + n - 1` of `P` with the
configuration above. -/
def gblCheckRange (P : Pres) (a n : Nat) : Bool :=
  (List.range' a n).all fun k => match P[k]? with
    | some D => checkDecl (P.take k) D (ttAutoDecl ⟨P.take k, gblRules, gblNann⟩ D)
    | none => false

theorem gblCheckRange_split (P : Pres) (a m n : Nat) :
    gblCheckRange P a (m + n) = (gblCheckRange P a m && gblCheckRange P (a + m) n) := by
  unfold gblCheckRange
  rw [← List.range'_append_1, List.all_append]

theorem gblCheckRange_sound {P : Pres} {a n : Nat} (h : gblCheckRange P a n = true) {k : Nat}
    (hk1 : a ≤ k) (hk2 : k < a + n) {D : Decl} (hD : P[k]? = some D) : D.WF (P.take k) := by
  have hmem : k ∈ List.range' a n := List.mem_range'_1.2 ⟨hk1, hk2⟩
  have := List.all_eq_true.1 h k hmem
  simp only [hD] at this
  exact checkDecl_sound this

/-- An extension is well formed when the base is and the new declarations
check. -/
theorem gblWF_append {P E : Pres} (hP : P.WF)
    (h : gblCheckRange (P ++ E) P.length E.length = true) : (P ++ E).WF := by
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
    exact gblCheckRange_sound h (Nat.le_of_not_lt hlt) hlen hk

/-! ## Well-formedness -/

theorem gblChunk0 : gblCheckRange gblPres 73 6 = true := by decide +kernel
theorem gblChunk1 : gblCheckRange gblPres (73 + 6) 3 = true := by decide +kernel
theorem gblChunk2 : gblCheckRange gblPres (73 + (6 + 3)) 3 = true := by decide +kernel
theorem gblChunk3 : gblCheckRange gblPres (73 + (6 + 3 + 3)) 3 = true := by decide +kernel
theorem gblChunk4 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3)) 3 = true := by decide +kernel
theorem gblChunk5 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3)) 3 = true := by
  decide +kernel
theorem gblChunk6 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3 + 3)) 3 = true := by
  decide +kernel
theorem gblChunk7 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3 + 3 + 3)) 3 = true := by
  decide +kernel
theorem gblChunk8 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3 + 3 + 3 + 3)) 3 = true := by
  decide +kernel
theorem gblChunk9 : gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3)) 3 = true := by
  decide +kernel
theorem gblChunk10 :
    gblCheckRange gblPres (73 + (6 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3)) 4 = true := by
  decide +kernel

theorem gblExtra_check : gblCheckRange gblPres 73 37 = true := by
  rw [show (37 : Nat) = 6 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 4 from rfl, gblCheckRange_split,
    gblCheckRange_split, gblCheckRange_split, gblCheckRange_split, gblCheckRange_split,
    gblCheckRange_split, gblCheckRange_split, gblCheckRange_split, gblCheckRange_split,
    gblCheckRange_split, gblChunk0, gblChunk1, gblChunk2, gblChunk3, gblChunk4, gblChunk5,
    gblChunk6, gblChunk7, gblChunk8, gblChunk9, gblChunk10]
  all_goals rfl

/-- **The type theory with stage-indexed boxes is a well-formed GAT.** -/
theorem gblPres_wf : gblPres.WF := by
  have h : gblCheckRange (Examples.TT.pres ++ gblExtra) Examples.TT.pres.length
      gblExtra.length = true := by
    rw [Examples.TT.pres_length, show gblExtra.length = 37 from rfl]
    exact gblExtra_check
  exact gblWF_append Examples.TT.pres_wf h

theorem gblExtraT_check : gblCheckRange gblPresT 110 3 = true := by decide +kernel

/-- **With total Löb the presentation is still well formed.** -/
theorem gblPresT_wf : gblPresT.WF := by
  have h : gblCheckRange (gblPres ++ gblExtraT) gblPres.length gblExtraT.length = true := by
    rw [gblPres_length]
    exact gblExtraT_check
  exact gblWF_append gblPres_wf h

/-- **`TT.pres` includes into `gblPres`**, a well-formed theory morphism. -/
theorem gblIncl_wf : gmWF Examples.TT.pres gblPres (gmIdM Examples.TT.pres) :=
  gmIncl_WF Examples.TT.pres_wf gblExtra

/-! ## Derivations -/

/-- `Bool`, `true`, `false` over `◇`. -/
abbrev gblB : Tm := Examples.TT.bool0
abbrev gblTrue : Tm := Examples.TT.trueTm Examples.TT.emp
abbrev gblFalse : Tm := Examples.TT.falseTm Examples.TT.emp

/-- `now true`, `now false : □ₙ Bool` over `◇`. -/
def gblNowT (n : Nat) : Tm := gblNowTm TT.emp gblB (gblNum n) gblTrue
def gblNowF (n : Nat) : Tm := gblNowTm TT.emp gblB (gblNum n) gblFalse
/-- `Tm ◇ (□ₙ Bool)`. -/
def gblBS (n : Nat) : Srt := TmS TT.emp (gblBoxTy TT.emp gblB (gblNum n))

/-- The step `lk (now true) : Gd Bool 0`. -/
def gblStepK : Tm := gblLkTm TT.emp gblB gblZ (gblNowT 1)
/-- `löb · lk (now true) : □₁ Bool`. -/
def gblStop : Tm := gblLobAt TT.emp gblB gblZ gblStepK

/-- **The fixed-point equation computes**: `◇ ⊢ löb · lk (now true) =
now true : □₁ Bool`, by one unfolding (axiom 100) and `ap (lk d) c = d`. -/
def gblUnfoldKJ : Judgement := .tmEq [] gblStop (gblNowT 1) (gblBS 1)
def gblUnfoldKD : Deriv := ttEq gblCfgU [] gblStop (gblNowT 1) (gblBS 1)

theorem gblUnfoldK_check : check gblPres gblUnfoldKJ gblUnfoldKD = true := by decide +kernel

/-- The identity `λx. x : Π Bool Bool[p]` over `◇`. -/
def gblIdB : Tm :=
  TT.lamTm TT.emp gblB (tySub (ext TT.emp gblB) TT.emp gblB (pS TT.emp gblB)) (qS TT.emp gblB)

/-- The step `lmap (λx. x) : Gd Bool 0`, and `löb` applied to it. -/
def gblStepL : Tm := gblLmapTm TT.emp gblB gblZ gblIdB
def gblLoop : Tm := gblLobAt TT.emp gblB gblZ gblStepL

/-- `◇ ⊢ löb · lmap (λx. x) = later (map (λx. x) (down (löb · lmap (λx. x))))
: □₁ Bool`, one unfolding and `ap (lmap f) c = later (map f c)`. -/
def gblUnfoldLR : Tm :=
  gblLaterTm TT.emp gblB gblZ
    (gblMapTm TT.emp gblB gblB gblZ gblIdB (gblDownTm TT.emp gblB gblZ gblLoop))
def gblUnfoldLJ : Judgement := .tmEq [] gblLoop gblUnfoldLR (gblBS 1)
def gblUnfoldLD : Deriv := ttEq gblCfgU [] gblLoop gblUnfoldLR (gblBS 1)

theorem gblUnfoldL_check : check gblPres gblUnfoldLJ gblUnfoldLD = true := by decide +kernel

/-- `done? (later (now true))` at grade `k`: `later (now true) : □ₖ₊₁ Bool`. -/
def gblDoneLN (k : Nat) : Tm :=
  gblDoneTm TT.emp gblB (gblNum k) (gblLaterTm TT.emp gblB (gblNum k) (gblNowT k))

/-- **At grade `1`, `◇ ⊢ done? (later (now true)) = true : Bool`.** -/
def gblDone1J : Judgement := .tmEq [] (gblDoneLN 1) gblTrue (TmS TT.emp gblB)
def gblDone1D : Deriv := ttEq gblCfg [] (gblDoneLN 1) gblTrue (TmS TT.emp gblB)

theorem gblDone1_check : check gblPres gblDone1J gblDone1D = true := by decide +kernel

/-- At grade `0`, `◇ ⊢ done? (later (now true)) = false : Bool`. -/
def gblDone0J : Judgement := .tmEq [] (gblDoneLN 0) gblFalse (TmS TT.emp gblB)
def gblDone0D : Deriv := axD gblPres [] 104 [TT.emp, gblB, gblNowT 0]

theorem gblDone0_check : check gblPres gblDone0J gblDone0D = true := by decide +kernel

/-- `◇ ⊢ now true = now false : □₀ Bool`, an instance of axiom 87. -/
def gblTriv0J : Judgement := .tmEq [] (gblNowT 0) (gblNowF 0) (gblBS 0)
def gblTriv0D : Deriv := axD gblPres [] 87 [TT.emp, gblB, gblNowT 0, gblNowF 0]

theorem gblTriv0_check : check gblPres gblTriv0J gblTriv0D = true := by decide +kernel

/-- **At grade `1`, `◇ ⊢ later (now true) = later (now false) : □₁ Bool`**: by
congruence from axiom 87. -/
def gblLaterTrivJ : Judgement :=
  .tmEq [] (gblLaterTm TT.emp gblB gblZ (gblNowT 0)) (gblLaterTm TT.emp gblB gblZ (gblNowF 0))
    (gblBS 1)
def gblLaterTrivD : Deriv :=
  .opCong (eqsD gblPres [] [reflD gblPres [] TT.emp, reflD gblPres [] gblB, reflD gblPres [] gblZ,
    gblTriv0D])

theorem gblLaterTriv_check : check gblPres gblLaterTrivJ gblLaterTrivD = true := by
  decide +kernel

/-- **Grade arithmetic**: `◇ ⊢ 1 + 1 = 2 : Gr`. -/
def gblPlusJ : Judgement := .tmEq [] (gblPlusTm (gblNum 1) (gblNum 1)) (gblNum 2) gblGrS
def gblPlusD : Deriv := ttEq gblCfg [] (gblPlusTm (gblNum 1) (gblNum 1)) (gblNum 2) gblGrS

theorem gblPlus_check : check gblPres gblPlusJ gblPlusD = true := by decide +kernel

/-- `◇ ⊢ delay 1 (now true) = later (now true) : □₁ Bool`; the left side has
the sort `□₀₊₁ Bool`, converted by the grade equations. -/
def gblDelay1J : Judgement :=
  .tmEq [] (gblDelayTm TT.emp gblB gblZ (gblNum 1) (gblNowT 0))
    (gblLaterTm TT.emp gblB gblZ (gblNowT 0)) (gblBS 1)
def gblDelay1D : Deriv :=
  ttEq gblCfg [] (gblDelayTm TT.emp gblB gblZ (gblNum 1) (gblNowT 0))
    (gblLaterTm TT.emp gblB gblZ (gblNowT 0)) (gblBS 1)

theorem gblDelay1_check : check gblPres gblDelay1J gblDelay1D = true := by decide +kernel

/-- An instance of the law across sums, at `n = 1`, `m = 2`:
`◇ ⊢ map (λx. x) (delay 2 (now true)) = delay 2 (map (λx. x) (now true))
: □₁₊₂ Bool`. -/
def gblMapDelayJ : Judgement :=
  .tmEq [] (gblMapTm TT.emp gblB gblB (gblPlusTm (gblNum 1) (gblNum 2)) gblIdB
      (gblDelayTm TT.emp gblB (gblNum 1) (gblNum 2) (gblNowT 1)))
    (gblDelayTm TT.emp gblB (gblNum 1) (gblNum 2)
      (gblMapTm TT.emp gblB gblB (gblNum 1) gblIdB (gblNowT 1)))
    (TmS TT.emp (gblBoxTy TT.emp gblB (gblPlusTm (gblNum 1) (gblNum 2))))
def gblMapDelayD : Deriv :=
  axD gblPres [] 91 [TT.emp, gblB, gblB, gblNum 1, gblNum 2, gblIdB, gblNowT 1]

theorem gblMapDelay_check : check gblPres gblMapDelayJ gblMapDelayD = true := by decide +kernel

/-- `löbT · tid : ■₀ Bool` over `◇`, derivable once total Löb is added. -/
def gblLobTT : Tm :=
  TT.aplTm TT.emp (gblTGdTy TT.emp gblB gblZ)
    (tySub (ext TT.emp (gblTGdTy TT.emp gblB gblZ)) TT.emp (gblTBoxTy TT.emp gblB gblZ)
      (pS TT.emp (gblTGdTy TT.emp gblB gblZ)))
    (gblTLobTm TT.emp gblB gblZ) (gblTidTm TT.emp gblB gblZ)
def gblLobTJ : Judgement := .tm [] gblLobTT (TmS TT.emp (gblTBoxTy TT.emp gblB gblZ))
def gblLobTD : Deriv := ttTm gblCfgT [] gblLobTT (TmS TT.emp (gblTBoxTy TT.emp gblB gblZ))

theorem gblLobT_check : check gblPresT gblLobTJ gblLobTD = true := by decide +kernel

theorem gblLobT_derivable : Derivable gblPresT gblLobTJ := check_sound _ gblLobT_check

end Gat
end TreeCalculus
