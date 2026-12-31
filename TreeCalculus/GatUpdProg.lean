/-
# Theory updates as trees: codes and the first-order program

The data of `GatUpd`: codes for theory morphisms (`GatMorph`) and their inputs,
and the first-order program `guProg` that `GatUpd` proves exact. The program is
`gtProg` of `GatTree` (functions 0 to 30: equality, lookup, append,
substitution, the derivation checker and the presentation checker) followed by
65 new functions (31 to 95): the action of a morphism on terms, sorts, contexts
and judgements, the morphism checker `gmCheck` as a loop, regularity,
substitution in derivation trees (`gmSubD`), congruence of image terms
(`gmCongTm`) and the translation of derivation trees (`gmD`), one function per
rule as in `GatTree`. The de Bruijn terms were produced from a version with
named variables by a script outside the repository and tested there against a
port of `GatMorph`; `GatUpd` proves them correct directly, so nothing rests on
the script.

* `guImg`, `guMorph`, `guEncM`, `guEncJ`, `guEncD`, `guEncR`   codes
* `guImg_eq`, `guMorph_eq`, **`guEncM_injective`**, `guEncD_injective`, `guEncJ_injective`,
  `guEncR_injective`              the codes are injective
* `guImgSort`, `guImgOp`, `guObl`, `gu_obl_eq`   the obligation of a declaration, read off its
                                  image
* `guLoop`, **`gmCheck_eq_guLoop`**   `gmCheck` as a loop over the declarations and their images
* `guRegOK`, `guRegLoop`, `gmRegular_eq_guRegLoop`   `gmRegular` as a loop
* `guNew`, `guProg`, `guProg_wf`, `gu_lift`   the program; runs of `gtProg` are runs of `guProg`

Not proved here: that the program computes anything (`GatUpd`).
-/
import TreeCalculus.GatRun
import TreeCalculus.GatMorphExamples

namespace TreeCalculus
namespace Gat

/-! ## Codes -/

/-- An image as a tree: `sort A` is `△ (num 0) A`, `op t` is `△ (num 1) t`,
`none` is `△ (num 2) △`. -/
def guImg : GmImg → Tree
  | .sort A => .fork (Tree.num 0) (gtSrt A)
  | .op t => .fork (Tree.num 1) (gtTm t)
  | .none => .fork (Tree.num 2) .leaf

/-- A morphism as the fork-list of its images. -/
def guMorph (F : GmMorph) : Tree := Tree.encEnv (F.map guImg)

/-- **The input of the morphism checker**: source, target, morphism, and the
derivations of the obligations. -/
def guEncM (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Tree :=
  .fork (gtPres P) (.fork (gtPres Q) (.fork (guMorph F) (gtDerivs ds)))

/-- The input of the translation of judgements. -/
def guEncJ (F : GmMorph) (J : Judgement) : Tree := .fork (guMorph F) (gtJ J)

/-- **The input of the translation of derivations**: the morphism with its
obligations, a judgement of the source and a derivation. -/
def guEncD (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv) : Tree :=
  .fork (guEncM P Q F ds) (.fork (gtJ J) (gtDeriv d))

/-- The input of the regularity test. -/
def guEncR (P : Pres) (ds : List Deriv) : Tree := .fork (gtPres P) (gtDerivs ds)

theorem guImg_eq {I I' : GmImg} : guImg I = guImg I' ↔ I = I' := by
  cases I <;> cases I' <;> simp [guImg, gt_num_eq, gtSrt_eq, gtTm_eq]

theorem guMorph_eq {F G : GmMorph} : guMorph F = guMorph G ↔ F = G := gt_encEnv_map_eq guImg_eq

/-- **The code of a morphism with its obligations is injective.** -/
theorem guEncM_injective {P Q P' Q' : Pres} {F F' : GmMorph} {ds ds' : List Deriv}
    (h : guEncM P Q F ds = guEncM P' Q' F' ds') : P = P' ∧ Q = Q' ∧ F = F' ∧ ds = ds' := by
  simp only [guEncM, Tree.fork.injEq, gtPres_eq, guMorph_eq, gtDerivs_eq] at h
  exact h

theorem guEncD_injective {P Q P' Q' : Pres} {F F' : GmMorph} {ds ds' : List Deriv}
    {J J' : Judgement} {d d' : Deriv} (h : guEncD P Q F ds J d = guEncD P' Q' F' ds' J' d') :
    (P = P' ∧ Q = Q' ∧ F = F' ∧ ds = ds') ∧ J = J' ∧ d = d' := by
  simp only [guEncD, Tree.fork.injEq, gtJ_eq, gtDeriv_eq] at h
  exact ⟨guEncM_injective h.1, h.2⟩

theorem guEncJ_injective {F F' : GmMorph} {J J' : Judgement} (h : guEncJ F J = guEncJ F' J') :
    F = F' ∧ J = J' := by
  simp only [guEncJ, Tree.fork.injEq, guMorph_eq, gtJ_eq] at h
  exact h

theorem guEncR_injective {P P' : Pres} {ds ds' : List Deriv} (h : guEncR P ds = guEncR P' ds') :
    P = P' ∧ ds = ds' := by
  simp only [guEncR, Tree.fork.injEq, gtPres_eq, gtDerivs_eq] at h
  exact h

/-! ## The morphism checker as a loop

`gmCheck` reads the image of the `k`-th declaration with `gmSortImg F k` and
`gmOpImg F k`; the loop walks the declarations and the images together and
reads the image directly. -/

/-- The sort of an image (the default sort if it is not a sort image). -/
def guImgSort : GmImg → Srt
  | .sort A => A
  | _ => default

/-- The term of an image (`gmJunk` if it is not an operation image). -/
def guImgOp : GmImg → Tm
  | .op t => t
  | _ => gmJunk

/-- The obligation of a declaration `D` whose image is `I`. -/
def guObl (F : GmMorph) (D : Decl) (I : GmImg) : Judgement :=
  match D with
  | .sort Δ => .sort (gmCtx F Δ) (guImgSort I)
  | .op Δ B => .tm (gmCtx F Δ) (guImgOp I) (gmSrt F B)
  | .ax Δ l r A => .tmEq (gmCtx F Δ) (gmTm F l) (gmTm F r) (gmSrt F A)
  | .sortAx Δ A B => .sortEq (gmCtx F Δ) (gmSrt F A) (gmSrt F B)

theorem gu_obl_eq {F : GmMorph} {k : Nat} {I : GmImg} (h : F[k]? = some I) (D : Decl) :
    gmObl F k D = guObl F D I := by
  cases D <;> cases I <;> simp [gmObl, guObl, gmSortImg, gmOpImg, guImgSort, guImgOp, h]

/-- **The morphism checker as a loop**: `guLoop Q F P₀ F₀ ds` walks the
declarations `P₀` and the images `F₀` together, checking the kind of each
image and the derivation of its obligation; `F` is the whole morphism. -/
def guLoop (Q : Pres) (F : GmMorph) : Pres → GmMorph → List Deriv → Bool
  | [], [], _ => true
  | D :: Pr, I :: Fr, ds =>
    (gmImgKind D I && check Q (guObl F D I) (ds.headD default)) && guLoop Q F Pr Fr ds.tail
  | _, _, _ => false

theorem gu_getD_zero {α : Type} (l : List α) (d : α) : l.getD 0 d = l.headD d := by
  cases l <;> rfl

theorem gu_getD_succ {α : Type} (l : List α) (k : Nat) (d : α) :
    l.getD (k + 1) d = l.tail.getD k d := by
  cases l <;> simp

/-- What the loop checks. -/
def GuOK (Q : Pres) (F : GmMorph) (Pr : Pres) (Fr : GmMorph) (ds : List Deriv) : Prop :=
  Fr.length = Pr.length ∧ ∀ k D, Pr[k]? = some D →
    ∃ I, Fr[k]? = some I ∧ gmImgKind D I = true ∧ check Q (guObl F D I) (ds.getD k default) = true

theorem guLoop_iff (Q : Pres) (F : GmMorph) : ∀ (Pr : Pres) (Fr : GmMorph) (ds : List Deriv),
    guLoop Q F Pr Fr ds = true ↔ GuOK Q F Pr Fr ds
  | [], [], ds => by simp [guLoop, GuOK]
  | [], I :: Fr, ds => by
    show false = true ↔ _
    simp [GuOK]
  | D :: Pr, [], ds => by
    show false = true ↔ _
    simp [GuOK]
  | D :: Pr, I :: Fr, ds => by
    show ((gmImgKind D I && check Q (guObl F D I) (ds.headD default)) && guLoop Q F Pr Fr ds.tail)
      = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, guLoop_iff Q F Pr Fr ds.tail]
    simp only [GuOK, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨⟨hk, hc⟩, hl, H⟩
      refine ⟨hl, ?_⟩
      intro k D' hD'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hD'
        subst hD'
        exact ⟨I, rfl, hk, by rw [gu_getD_zero]; exact hc⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hD'
        obtain ⟨I', h1, h2, h3⟩ := H k D' hD'
        exact ⟨I', by simpa using h1, h2, by rw [gu_getD_succ]; exact h3⟩
    · rintro ⟨hl, H⟩
      obtain ⟨I', h1, h2, h3⟩ := H 0 D rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      refine ⟨⟨h2, by rw [← gu_getD_zero]; exact h3⟩, hl, ?_⟩
      intro k D' hD'
      obtain ⟨I'', h1, h2, h3⟩ := H (k + 1) D' (by simpa using hD')
      exact ⟨I'', by simpa using h1, h2, by rw [← gu_getD_succ]; exact h3⟩

theorem gu_gmCheck_iff {P Q : Pres} {F : GmMorph} {ds : List Deriv} :
    gmCheck P Q F ds = true ↔ GuOK Q F P F ds := by
  constructor
  · intro h
    have hs := gmCheck_shape h
    refine ⟨?_, ?_⟩
    · unfold gmShape at hs
      rw [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1
    · intro k D hk
      obtain ⟨I, hI, hK⟩ := gmShape_get hs hk
      exact ⟨I, hI, hK, by rw [← gu_obl_eq hI]; exact gmCheck_get h hk⟩
  · rintro ⟨hl, H⟩
    unfold gmCheck gmShape
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.all_eq_true]
    refine ⟨⟨hl, fun k hk => ?_⟩, fun k hk => ?_⟩
    · have hlt : k < P.length := List.mem_range.1 hk
      have hk' := List.getElem?_eq_getElem hlt
      obtain ⟨I, hI, hK, -⟩ := H k _ hk'
      rw [hk', hI]
      exact hK
    · have hlt : k < P.length := List.mem_range.1 hk
      have hk' := List.getElem?_eq_getElem hlt
      obtain ⟨I, hI, -, hc⟩ := H k _ hk'
      rw [hk']
      show check Q (gmObl F k P[k]) (ds.getD k default) = true
      rw [gu_obl_eq hI]
      exact hc

/-- **`gmCheck` is the loop.** -/
theorem gmCheck_eq_guLoop (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    gmCheck P Q F ds = guLoop Q F P F ds :=
  Bool.eq_iff_iff.2 (gu_gmCheck_iff.trans (guLoop_iff Q F P F ds).symm)

/-- The regularity condition on one declaration. -/
def guRegOK : Decl → Deriv → Bool
  | .sort _, d => gmConvFree d
  | .op _ _, d => gmConvFree d
  | _, _ => true

/-- `gmRegular` as a loop. -/
def guRegLoop : Pres → List Deriv → Bool
  | [], _ => true
  | D :: P, ds => guRegOK D (ds.headD default) && guRegLoop P ds.tail

theorem guRegLoop_iff : ∀ (P : Pres) (ds : List Deriv),
    guRegLoop P ds = true ↔ ∀ k D, P[k]? = some D → guRegOK D (ds.getD k default) = true
  | [], ds => by simp [guRegLoop]
  | D :: P, ds => by
    show (guRegOK D (ds.headD default) && guRegLoop P ds.tail) = true ↔ _
    rw [Bool.and_eq_true, guRegLoop_iff P ds.tail]
    constructor
    · rintro ⟨h0, H⟩ k D' hD'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hD'
        subst hD'
        rw [gu_getD_zero]; exact h0
      | succ k =>
        simp only [List.getElem?_cons_succ] at hD'
        rw [gu_getD_succ]; exact H k D' hD'
    · intro H
      refine ⟨by rw [← gu_getD_zero]; exact H 0 D rfl, fun k D' hD' => ?_⟩
      rw [← gu_getD_succ]
      exact H (k + 1) D' (by simpa using hD')

theorem gu_gmRegular_iff {P : Pres} {ds : List Deriv} :
    gmRegular P ds = true ↔ ∀ k D, P[k]? = some D → guRegOK D (ds.getD k default) = true := by
  constructor
  · intro h k D hk
    cases D with
    | sort Δ => exact gmRegular_sort h hk
    | op Δ B => exact gmRegular_op h hk
    | ax _ _ _ _ => rfl
    | sortAx _ _ _ => rfl
  · intro H
    unfold gmRegular
    rw [List.all_eq_true]
    intro k hk
    have hlt : k < P.length := List.mem_range.1 hk
    have hk' := List.getElem?_eq_getElem hlt
    have h := H k _ hk'
    rw [hk']
    generalize P[k] = D at h ⊢
    cases D <;> simp_all [guRegOK]

/-- **`gmRegular` is the loop.** -/
theorem gmRegular_eq_guRegLoop (P : Pres) (ds : List Deriv) : gmRegular P ds = guRegLoop P ds :=
  Bool.eq_iff_iff.2 (gu_gmRegular_iff.trans (guRegLoop_iff P ds).symm)

/-! ## The program

Functions 0 to 30 are `gtProg`. Each new function is a `case` tree over the
codes, with one argument; `△△` (`fork △ △`) is the default derivation
`teleNil`, the default sort `⟨0, []⟩` and the term `gmJunk` at once, and is
what a function returns on an input of the wrong form, as the Lean functions
return `default`. -/

/-- Function 31: `gmInst`: argument `fork τ u`; a variable outside `τ` becomes `gmJunk`. -/
def guInstF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.case (.call 1 (.fork (.var 0) (.var 2)))
        (.fork .leaf .leaf)
        (.var 0)
        (.fork .leaf .leaf))
      (.fork (.var 1) (.call 32 (.fork (.var 3) (.var 0))))))

/-- Function 32: `gmInst` on a list: argument `fork τ us`. -/
def guInstLF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      .leaf
      .leaf
      (.fork (.call 31 (.fork (.var 3) (.var 1))) (.call 32 (.fork (.var 3) (.var 0))))))

/-- Function 33: `gmTm`: argument `fork F t`. -/
def guTmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.var 1)
      (.call 31
        (.fork (.call 34 (.fork (.var 3) (.var 0))) (.call 40 (.fork (.var 3) (.var 1)))))))

/-- Function 34: `gmTm` on a list: argument `fork F ts`. -/
def guTmLF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      .leaf
      .leaf
      (.fork (.call 33 (.fork (.var 3) (.var 1))) (.call 34 (.fork (.var 3) (.var 0))))))

/-- Function 35: `gmSrt`: argument `fork F A`. -/
def guSrtF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.call 31
        (.fork (.call 34 (.fork (.var 3) (.var 0))) (.call 39 (.fork (.var 3) (.var 1)))))))

/-- Function 36: `gmCtx`: argument `fork F Γ`. -/
def guCtxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      .leaf
      .leaf
      (.fork (.call 35 (.fork (.var 3) (.var 1))) (.call 36 (.fork (.var 3) (.var 0))))))

/-- Function 37: the sort of an image (`guImgSort`): argument the code of the image. -/
def guImgSortF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1) (.var 0) (.fork .leaf .leaf) (.fork .leaf .leaf)))

/-- Function 38: the term of an image (`guImgOp`): argument the code of the image. -/
def guImgOpF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1)
      (.fork .leaf .leaf)
      (.case (.var 0) (.var 1) (.fork .leaf .leaf) (.fork .leaf .leaf))
      (.fork .leaf .leaf)))

/-- Function 39: `gmSortImg`: argument `fork F (num S)`. -/
def guSortImgF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.call 1 (.fork (.var 0) (.var 1)))
      (.fork .leaf .leaf)
      (.call 37 (.var 0))
      (.fork .leaf .leaf)))

/-- Function 40: `gmOpImg`: argument `fork F (num f)`. -/
def guOpImgF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.call 1 (.fork (.var 0) (.var 1)))
      (.fork .leaf .leaf)
      (.call 38 (.var 0))
      (.fork .leaf .leaf)))

/-- Function 41: `gmJ`: argument `fork F J`. -/
def guJF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 1)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.fork
            .leaf
            (.fork (.call 36 (.fork (.var 5) (.var 1))) (.call 36 (.fork (.var 5) (.var 0))))))
        (.case (.var 0)
          (.case (.var 1)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.fork
              (.stem .leaf)
              (.fork
                (.call 36 (.fork (.var 6) (.var 1)))
                (.call 35 (.fork (.var 6) (.var 0))))))
          (.case (.var 0)
            (.case (.var 2)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.fork .leaf .leaf)
                (.fork
                  (.stem (.stem .leaf))
                  (.fork
                    (.call 36 (.fork (.var 9) (.var 3)))
                    (.fork
                      (.call 33 (.fork (.var 9) (.var 1)))
                      (.call 35 (.fork (.var 9) (.var 0))))))))
            (.case (.var 0)
              (.case (.var 3)
                (.fork .leaf .leaf)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.fork
                      (.stem (.stem (.stem .leaf)))
                      (.fork
                        (.call 36 (.fork (.var 12) (.var 5)))
                        (.fork
                          (.call 33 (.fork (.var 12) (.var 3)))
                          (.fork
                            (.call 33 (.fork (.var 12) (.var 1)))
                            (.call 35 (.fork (.var 12) (.var 0))))))))))
              (.case (.var 0)
                (.case (.var 4)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.fork
                      (.stem (.stem (.stem (.stem .leaf))))
                      (.fork
                        (.call 36 (.fork (.var 11) (.var 3)))
                        (.fork
                          (.call 35 (.fork (.var 11) (.var 1)))
                          (.call 35 (.fork (.var 11) (.var 0))))))))
                (.case (.var 0)
                  (.case (.var 5)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.fork
                          (.stem (.stem (.stem (.stem (.stem .leaf)))))
                          (.fork
                            (.call 36 (.fork (.var 14) (.var 5)))
                            (.fork
                              (.call 34 (.fork (.var 14) (.var 3)))
                              (.fork
                                (.call 34 (.fork (.var 14) (.var 1)))
                                (.call 36 (.fork (.var 14) (.var 0))))))))))
                  (.case (.var 0)
                    (.case (.var 6)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                              (.fork
                                (.call 36 (.fork (.var 17) (.var 7)))
                                (.fork
                                  (.call 34 (.fork (.var 17) (.var 5)))
                                  (.fork
                                    (.call 34 (.fork (.var 17) (.var 3)))
                                    (.fork
                                      (.call 34 (.fork (.var 17) (.var 1)))
                                      (.call 36 (.fork (.var 17) (.var 0))))))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf))
        (.fork .leaf .leaf))))

/-- Function 42: `gmImgKind`: argument `fork D I`. -/
def guKindF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      .leaf
      .leaf
      (.case (.var 2)
        .leaf
        .leaf
        (.case (.var 3)
          (.case (.var 1) (.stem .leaf) .leaf .leaf)
          (.case (.var 0)
            (.case (.var 2) .leaf (.case (.var 0) (.stem .leaf) .leaf .leaf) .leaf)
            (.case (.var 0)
              (.case (.var 3)
                .leaf
                (.case (.var 0) .leaf (.case (.var 0) (.stem .leaf) .leaf .leaf) .leaf)
                .leaf)
              (.case (.var 0)
                (.case (.var 4)
                  .leaf
                  (.case (.var 0) .leaf (.case (.var 0) (.stem .leaf) .leaf .leaf) .leaf)
                  .leaf)
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 43: `guObl`: the obligation of a declaration with its image. Argument `fork F (fork D I)`. -/
def guOblF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 1)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 1)
          (.fork
            (.stem .leaf)
            (.fork (.call 36 (.fork (.var 5) (.var 0))) (.call 37 (.var 2))))
          (.case (.var 0)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.fork
                (.stem (.stem .leaf))
                (.fork
                  (.call 36 (.fork (.var 8) (.var 1)))
                  (.fork (.call 38 (.var 5)) (.call 35 (.fork (.var 8) (.var 0)))))))
            (.case (.var 0)
              (.case (.var 2)
                (.fork .leaf .leaf)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.fork
                      (.stem (.stem (.stem .leaf)))
                      (.fork
                        (.call 36 (.fork (.var 13) (.var 5)))
                        (.fork
                          (.call 33 (.fork (.var 13) (.var 3)))
                          (.fork
                            (.call 33 (.fork (.var 13) (.var 1)))
                            (.call 35 (.fork (.var 13) (.var 0))))))))))
              (.case (.var 0)
                (.case (.var 3)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.fork
                      (.stem (.stem (.stem (.stem .leaf))))
                      (.fork
                        (.call 36 (.fork (.var 12) (.var 3)))
                        (.fork
                          (.call 35 (.fork (.var 12) (.var 1)))
                          (.call 35 (.fork (.var 12) (.var 0))))))))
                (.fork .leaf .leaf)
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf)))))

/-- Function 44: `guLoop`: argument `fork (fork Q F) (fork P₀ (fork F₀ ds))`. -/
def guMLoopF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      .leaf
      .leaf
      (.case (.var 2)
        .leaf
        .leaf
        (.case (.var 0)
          .leaf
          .leaf
          (.case (.var 3)
            (.case (.var 1) (.stem .leaf) .leaf .leaf)
            .leaf
            (.case (.var 3)
              .leaf
              .leaf
              (.case (.case (.call 42 (.fork (.var 3) (.var 1)))
                       .leaf
                       (.call 5
                         (.fork
                           (.var 10)
                           (.fork
                             (.call 43 (.fork (.var 9) (.fork (.var 4) (.var 2))))
                             (.case (.var 5) (.fork .leaf .leaf) (.fork .leaf .leaf) (.var 1)))))
                       .leaf)
                .leaf
                (.call 44
                  (.fork
                    (.var 12)
                    (.fork (.var 3) (.fork (.var 1) (.case (.var 5) .leaf .leaf (.var 0))))))
                .leaf)))))))

/-- Function 45: **the morphism checker** `gmCheck`: argument `fork P (fork Q (fork F ds))`. -/
def guCheckF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 0)
        .leaf
        .leaf
        (.call 44
          (.fork (.fork (.var 3) (.var 1)) (.fork (.var 5) (.fork (.var 1) (.var 0))))))))

/-- Function 46: `gmConvFree`: argument the code of a derivation. -/
def guConvFreeF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      .leaf
      (.case (.var 0)
        .leaf
        (.case (.var 0)
          (.call 46 (.var 2))
          (.case (.var 0)
            (.stem .leaf)
            (.case (.var 0)
              (.call 46 (.var 4))
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  .leaf
                  (.case (.var 0)
                    .leaf
                    (.case (.var 0)
                      .leaf
                      (.case (.var 0)
                        .leaf
                        (.case (.var 0)
                          .leaf
                          (.case (.var 0)
                            .leaf
                            (.case (.var 0)
                              .leaf
                              (.case (.var 0)
                                .leaf
                                (.case (.var 0)
                                  .leaf
                                  (.case (.var 0)
                                    .leaf
                                    (.case (.var 0)
                                      .leaf
                                      (.case (.var 0)
                                        (.stem .leaf)
                                        (.case (.var 0)
                                          (.case (.var 18)
                                            .leaf
                                            .leaf
                                            (.case (.call 46 (.var 1))
                                              .leaf
                                              (.call 46 (.var 1))
                                              .leaf))
                                          .leaf
                                          .leaf)
                                        .leaf)
                                      .leaf)
                                    .leaf)
                                  .leaf)
                                .leaf)
                              .leaf)
                            .leaf)
                          .leaf)
                        .leaf)
                      .leaf)
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf)
        .leaf)
      .leaf))

/-- Function 47: **regularity** `gmRegular`, as the loop `guRegLoop`: argument `fork P ds`. -/
def guRegF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      (.stem .leaf)
      .leaf
      (.case (.case (.var 1)
               .leaf
               .leaf
               (.case (.var 1)
                 (.call 46 (.case (.var 4) (.fork .leaf .leaf) (.fork .leaf .leaf) (.var 1)))
                 (.case (.var 0)
                   (.call 46
                     (.case (.var 5) (.fork .leaf .leaf) (.fork .leaf .leaf) (.var 1)))
                   (.case (.var 0)
                     (.stem .leaf)
                     (.case (.var 0) (.stem .leaf) .leaf .leaf)
                     .leaf)
                   .leaf)
                 .leaf))
        .leaf
        (.call 47 (.fork (.var 1) (.case (.var 3) .leaf .leaf (.var 0))))
        .leaf)))

/-- Function 48: `gmArgsNth`: argument `fork d (num i)`. -/
def guArgsNthF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 1)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.case (.var 18)
                                              (.fork .leaf .leaf)
                                              (.fork .leaf .leaf)
                                              (.case (.var 22)
                                                (.var 1)
                                                (.call 48 (.fork (.var 1) (.var 0)))
                                                (.fork .leaf .leaf)))
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf))
        (.fork .leaf .leaf))))

/-- Function 49: `gmArgsCtx`: argument the code of a derivation. -/
def guArgsCtxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.var 17)
                                        (.case (.var 0)
                                          (.case (.var 18)
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf)
                                            (.call 49 (.var 0)))
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf))
        (.fork .leaf .leaf))
      (.fork .leaf .leaf)))

/-- Function 50: `gmArgsEqNth`: argument `fork d (num i)`. -/
def guArgsEqNthF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 1)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.fork .leaf .leaf)
                                            (.case (.var 0)
                                              (.fork .leaf .leaf)
                                              (.case (.var 0)
                                                (.case (.var 20)
                                                  (.fork .leaf .leaf)
                                                  (.fork .leaf .leaf)
                                                  (.case (.var 24)
                                                    (.var 1)
                                                    (.call 50 (.fork (.var 1) (.var 0)))
                                                    (.fork .leaf .leaf)))
                                                (.fork .leaf .leaf)
                                                (.fork .leaf .leaf))
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf))
        (.fork .leaf .leaf))))

/-- Function 51: `gmArgsEqCtx`: argument the code of a derivation. -/
def guArgsEqCtxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 1)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.var 19)
                                            (.case (.var 0)
                                              (.case (.var 20)
                                                (.fork .leaf .leaf)
                                                (.fork .leaf .leaf)
                                                (.call 51 (.var 0)))
                                              (.fork .leaf .leaf)
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf))
        (.fork .leaf .leaf))
      (.fork .leaf .leaf)))

/-- Function 52: `gmSubD`: argument `fork (fork Q (fork σ dσ)) (fork J d)`; it dispatches on the
tag of `d` (`teleNil` and `teleCons` are returned as they are). -/
def guSubDF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 1)
          (.var 2)
          (.case (.var 0)
            (.var 3)
            (.case (.var 0)
              (.call 53 (.fork (.var 7) (.fork (.var 5) (.var 2))))
              (.case (.var 0)
                (.call 54 (.fork (.var 8) (.fork (.var 6) (.var 3))))
                (.case (.var 0)
                  (.call 55 (.fork (.var 9) (.fork (.var 7) (.var 4))))
                  (.case (.var 0)
                    (.call 56 (.fork (.var 10) (.fork (.var 8) (.var 5))))
                    (.case (.var 0)
                      (.call 57 (.fork (.var 11) (.fork (.var 9) (.var 6))))
                      (.case (.var 0)
                        (.call 58 (.fork (.var 12) (.fork (.var 10) (.var 7))))
                        (.case (.var 0)
                          (.call 59 (.fork (.var 13) (.fork (.var 11) (.var 8))))
                          (.case (.var 0)
                            (.call 60 (.fork (.var 14) (.fork (.var 12) (.var 9))))
                            (.case (.var 0)
                              (.call 61 (.fork (.var 15) (.fork (.var 13) (.var 10))))
                              (.case (.var 0)
                                (.call 62 (.fork (.var 16) (.fork (.var 14) (.var 11))))
                                (.case (.var 0)
                                  (.call 63 (.fork (.var 17) (.fork (.var 15) (.var 12))))
                                  (.case (.var 0)
                                    (.call 64 (.fork (.var 18) (.fork (.var 16) (.var 13))))
                                    (.case (.var 0)
                                      (.call 65 (.fork (.var 19) (.fork (.var 17) (.var 14))))
                                      (.case (.var 0)
                                        (.call 66
                                          (.fork (.var 20) (.fork (.var 18) (.var 15))))
                                        (.case (.var 0)
                                          (.call 67
                                            (.fork (.var 21) (.fork (.var 19) (.var 16))))
                                          (.case (.var 0)
                                            (.call 68
                                              (.fork (.var 22) (.fork (.var 20) (.var 17))))
                                            (.case (.var 0)
                                              (.call 69
                                                (.fork (.var 23) (.fork (.var 21) (.var 18))))
                                              (.case (.var 0)
                                                (.call 70
                                                  (.fork
                                                    (.var 24)
                                                    (.fork (.var 22) (.var 19))))
                                                (.case (.var 0)
                                                  (.call 71
                                                    (.fork
                                                      (.var 25)
                                                      (.fork (.var 23) (.var 20))))
                                                  (.fork .leaf .leaf)
                                                  (.fork .leaf .leaf))
                                                (.fork .leaf .leaf))
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf)))))

/-- Function 53: `gmSubD` at the rule `sortSym`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortSymF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.case (.var 1)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.call 1 (.fork (.var 1) (.var 10)))
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 1)
                          (.fork
                            (.stem (.stem .leaf))
                            (.call 52
                              (.fork
                                (.var 17)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                    (.fork
                                      (.var 6)
                                      (.fork (.var 3) (.fork (.var 3) (.var 0)))))
                                  (.var 14)))))
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)))
                      (.fork .leaf .leaf))))
                (.fork .leaf .leaf)
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 54: `gmSubD` at the rule `var`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSVarF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.case (.var 2)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 1)
                        (.fork .leaf .leaf)
                        (.call 48 (.fork (.var 9) (.var 0)))
                        (.fork .leaf .leaf))))
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 55: `gmSubD` at the rule `op`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSOpF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.case (.var 2)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 1)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.call 1 (.fork (.var 1) (.var 13)))
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 1)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.case (.var 1)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.fork
                                    (.stem (.stem (.stem (.stem .leaf))))
                                    (.call 52
                                      (.fork
                                        (.var 23)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                            (.fork
                                              (.var 11)
                                              (.fork (.var 6) (.fork (.var 6) (.var 1)))))
                                          (.var 20))))))
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf)))
                          (.fork .leaf .leaf)))))
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 56: `gmSubD` at the rule `conv`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSConvF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.case (.var 2)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 12)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem .leaf)))))
                            (.fork
                              (.call 3 (.fork (.var 13) (.var 3)))
                              (.fork
                                (.call 52
                                  (.fork
                                    (.var 19)
                                    (.fork
                                      (.fork
                                        (.stem (.stem .leaf))
                                        (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                      (.var 1))))
                                (.call 52
                                  (.fork
                                    (.var 19)
                                    (.fork
                                      (.fork
                                        (.stem (.stem (.stem (.stem .leaf))))
                                        (.fork (.var 7) (.fork (.var 3) (.var 4))))
                                      (.var 0)))))))))))
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 57: `gmSubD` at the rule `refl`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSReflF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                            (.call 52
                              (.fork
                                (.var 18)
                                (.fork
                                  (.fork
                                    (.stem (.stem .leaf))
                                    (.fork (.var 5) (.fork (.var 3) (.var 0))))
                                  (.var 15))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 58: `gmSubD` at the rule `symm`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSymmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))
                            (.call 52
                              (.fork
                                (.var 18)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem .leaf)))
                                    (.fork
                                      (.var 5)
                                      (.fork (.var 1) (.fork (.var 3) (.var 0)))))
                                  (.var 15))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 59: `gmSubD` at the rule `trans`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSTransF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 15)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.fork
                                (.stem
                                  (.stem
                                    (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))
                                (.fork
                                  (.call 3 (.fork (.var 16) (.var 3)))
                                  (.fork
                                    (.call 52
                                      (.fork
                                        (.var 22)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem .leaf)))
                                            (.fork
                                              (.var 9)
                                              (.fork (.var 7) (.fork (.var 3) (.var 4)))))
                                          (.var 1))))
                                    (.call 52
                                      (.fork
                                        (.var 22)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem .leaf)))
                                            (.fork
                                              (.var 9)
                                              (.fork (.var 3) (.fork (.var 5) (.var 4)))))
                                          (.var 0))))))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 60: `gmSubD` at the rule `convEq`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSConvEqF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 15)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.fork
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))
                                (.fork
                                  (.call 3 (.fork (.var 16) (.var 3)))
                                  (.fork
                                    (.call 52
                                      (.fork
                                        (.var 22)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem .leaf)))
                                            (.fork
                                              (.var 9)
                                              (.fork (.var 7) (.fork (.var 5) (.var 3)))))
                                          (.var 1))))
                                    (.call 52
                                      (.fork
                                        (.var 22)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem (.stem .leaf))))
                                            (.fork (.var 9) (.fork (.var 3) (.var 4))))
                                          (.var 0))))))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 61: `gmSubD` at the rule `opCong`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSOpCongF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 3)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 3)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.call 1 (.fork (.var 3) (.var 18)))
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 1)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.case (.var 1)
                                        (.fork .leaf .leaf)
                                        (.fork .leaf .leaf)
                                        (.fork
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf))))))))))
                                          (.call 52
                                            (.fork
                                              (.var 28)
                                              (.fork
                                                (.fork
                                                  (.stem
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf))))))
                                                  (.fork
                                                    (.var 15)
                                                    (.fork
                                                      (.var 8)
                                                      (.fork
                                                        (.var 8)
                                                        (.fork (.var 6) (.var 1))))))
                                                (.var 25))))))
                                      (.fork .leaf .leaf)
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf)))
                                (.fork .leaf .leaf)))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 62: `gmSubD` at the rule `ax`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSAxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 3)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 15)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.call 1 (.fork (.var 3) (.var 18)))
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 1)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.case (.var 2)
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf)
                                          (.fork
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem (.stem (.stem .leaf)))))))))))
                                            (.fork
                                              (.var 10)
                                              (.fork
                                                (.call 4 (.fork (.var 23) (.var 8)))
                                                (.call 52
                                                  (.fork
                                                    (.var 29)
                                                    (.fork
                                                      (.fork
                                                        (.stem
                                                          (.stem
                                                            (.stem (.stem (.stem .leaf)))))
                                                        (.fork
                                                          (.var 16)
                                                          (.fork
                                                            (.var 8)
                                                            (.fork (.var 8) (.var 1)))))
                                                      (.var 7))))))))
                                        (.fork .leaf .leaf)
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf)))
                                (.fork .leaf .leaf)))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 63: `gmSubD` at the rule `sortRefl`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortReflF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 4)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.fork
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))
                            (.call 52
                              (.fork
                                (.var 17)
                                (.fork
                                  (.fork (.stem .leaf) (.fork (.var 3) (.var 1)))
                                  (.var 14)))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 64: `gmSubD` at the rule `sortSymm`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortSymmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 4)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.fork
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))
                            (.call 52
                              (.fork
                                (.var 17)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem (.stem .leaf))))
                                    (.fork (.var 3) (.fork (.var 0) (.var 1))))
                                  (.var 14)))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 65: `gmSubD` at the rule `sortTrans`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortTransF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 4)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 14)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.fork
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem .leaf))))))))))))))
                                (.fork
                                  (.call 3 (.fork (.var 15) (.var 3)))
                                  (.fork
                                    (.call 52
                                      (.fork
                                        (.var 21)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem (.stem .leaf))))
                                            (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                          (.var 1))))
                                    (.call 52
                                      (.fork
                                        (.var 21)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem (.stem .leaf))))
                                            (.fork (.var 7) (.fork (.var 3) (.var 4))))
                                          (.var 0)))))))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 66: `gmSubD` at the rule `sortCong`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortCongF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 4)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 1)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 2)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.call 1 (.fork (.var 3) (.var 17)))
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 1)
                                    (.fork
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem (.stem (.stem .leaf)))))))))))))))
                                      (.call 52
                                        (.fork
                                          (.var 24)
                                          (.fork
                                            (.fork
                                              (.stem
                                                (.stem (.stem (.stem (.stem (.stem .leaf))))))
                                              (.fork
                                                (.var 10)
                                                (.fork
                                                  (.var 5)
                                                  (.fork (.var 5) (.fork (.var 3) (.var 0))))))
                                            (.var 21)))))
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)))
                                (.fork .leaf .leaf))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 67: `gmSubD` at the rule `sortAx`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSSortAxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 4)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 14)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.call 1 (.fork (.var 3) (.var 17)))
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 1)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.case (.var 3)
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf)
                                            (.fork
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem
                                                                            (.stem .leaf))))))))))))))))
                                              (.fork
                                                (.var 11)
                                                (.fork
                                                  (.call 4 (.fork (.var 23) (.var 9)))
                                                  (.call 52
                                                    (.fork
                                                      (.var 29)
                                                      (.fork
                                                        (.fork
                                                          (.stem
                                                            (.stem
                                                              (.stem (.stem (.stem .leaf)))))
                                                          (.fork
                                                            (.var 15)
                                                            (.fork
                                                              (.var 9)
                                                              (.fork (.var 9) (.var 1)))))
                                                        (.var 8))))))))
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf)))
                                (.fork .leaf .leaf))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 68: `gmSubD` at the rule `argsNil`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSArgsNilF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.fork
            (.stem
              (.stem
                (.stem
                  (.stem
                    (.stem
                      (.stem
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))))
            (.call 49 (.var 0)))))))

/-- Function 69: `gmSubD` at the rule `argsCons`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSArgsConsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 5)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 1)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.var 2)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 21)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.fork
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem (.stem .leaf))))))))))))))))))
                                      (.fork
                                        (.call 52
                                          (.fork
                                            (.var 26)
                                            (.fork
                                              (.fork
                                                (.stem (.stem .leaf))
                                                (.fork
                                                  (.var 11)
                                                  (.fork
                                                    (.var 5)
                                                    (.call 3 (.fork (.var 9) (.var 3))))))
                                              (.var 1))))
                                        (.call 52
                                          (.fork
                                            (.var 26)
                                            (.fork
                                              (.fork
                                                (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                                (.fork
                                                  (.var 11)
                                                  (.fork (.var 9) (.fork (.var 4) (.var 2)))))
                                              (.var 0))))))))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 70: `gmSubD` at the rule `argsEqNil`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSArgsEqNilF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.fork
            (.stem
              (.stem
                (.stem
                  (.stem
                    (.stem
                      (.stem
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))))))
            (.call 49 (.var 0)))))))

/-- Function 71: `gmSubD` at the rule `argsEqCons`; argument `fork (fork Q (fork σ dσ)) (fork J payload)`. -/
def guSArgsEqConsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 5)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 1)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.case (.var 6)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 3)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 3)
                                      (.fork .leaf .leaf)
                                      (.fork .leaf .leaf)
                                      (.case (.var 4)
                                        (.fork .leaf .leaf)
                                        (.fork .leaf .leaf)
                                        (.case (.var 26)
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf)
                                          (.fork
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem
                                                                            (.stem
                                                                              (.stem
                                                                                (.stem
                                                                                  (.stem
                                                                                    .leaf))))))))))))))))))))
                                            (.fork
                                              (.call 52
                                                (.fork
                                                  (.var 31)
                                                  (.fork
                                                    (.fork
                                                      (.stem (.stem (.stem .leaf)))
                                                      (.fork
                                                        (.var 15)
                                                        (.fork
                                                          (.var 7)
                                                          (.fork
                                                            (.var 5)
                                                            (.call 3
                                                              (.fork (.var 13) (.var 3)))))))
                                                    (.var 1))))
                                              (.call 52
                                                (.fork
                                                  (.var 31)
                                                  (.fork
                                                    (.fork
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem (.stem (.stem .leaf))))))
                                                      (.fork
                                                        (.var 15)
                                                        (.fork
                                                          (.var 13)
                                                          (.fork
                                                            (.var 6)
                                                            (.fork (.var 4) (.var 2))))))
                                                    (.var 0))))))))))))))
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf)))))))

/-- Function 72: `gmCongTm`: argument `fork e (fork u d)`. -/
def guCongTmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 3)
          (.fork .leaf .leaf)
          (.case (.var 2)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.call 50 (.fork (.var 9) (.var 3)))
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.case (.var 3)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork
                      (.stem
                        (.stem
                          (.stem
                            (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))
                      (.call 73 (.fork (.var 11) (.fork (.var 4) (.var 6)))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))))))

/-- Function 73: `gmCongArgs`: argument `fork e (fork ts d)`. -/
def guCongArgsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 3)
          (.case (.var 1)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.fork .leaf .leaf)
                                            (.case (.var 0)
                                              (.fork
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem
                                                                            (.stem
                                                                              (.stem
                                                                                (.stem
                                                                                  (.stem
                                                                                    (.stem
                                                                                      .leaf)))))))))))))))))))
                                                (.call 51 (.var 22)))
                                              (.fork .leaf .leaf)
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf)
          (.case (.var 3)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.case (.var 0)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.fork .leaf .leaf)
                                            (.case (.var 0)
                                              (.fork .leaf .leaf)
                                              (.case (.var 0)
                                                (.case (.var 20)
                                                  (.fork .leaf .leaf)
                                                  (.fork .leaf .leaf)
                                                  (.fork
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem
                                                                            (.stem
                                                                              (.stem
                                                                                (.stem
                                                                                  (.stem
                                                                                    (.stem
                                                                                      (.stem
                                                                                        (.stem
                                                                                          (.stem
                                                                                            .leaf))))))))))))))))))))
                                                    (.fork
                                                      (.call 72
                                                        (.fork
                                                          (.var 27)
                                                          (.fork (.var 21) (.var 1))))
                                                      (.call 73
                                                        (.fork
                                                          (.var 27)
                                                          (.fork (.var 20) (.var 0)))))))
                                                (.fork .leaf .leaf)
                                                (.fork .leaf .leaf))
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))))))

/-- Function 74: `gmCongSrt`: argument `fork e (fork A d)`. -/
def guCongSrtF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 3)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 3)
            (.fork .leaf .leaf)
            (.case (.var 0)
              (.fork .leaf .leaf)
              (.case (.var 0)
                (.fork
                  (.stem
                    (.stem
                      (.stem
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))
                  (.call 73 (.fork (.var 9) (.fork (.var 2) (.var 4)))))
                (.fork .leaf .leaf)
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))))))

/-- Function 75: **the translation of derivations** `gmD`: argument `fork (fork P (fork Q (fork F ds))) (fork J d)`;
it dispatches on the tag of `d`. -/
def guDF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 0)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 1)
          (.var 2)
          (.case (.var 0)
            (.call 76 (.fork (.var 6) (.fork (.var 4) (.var 1))))
            (.case (.var 0)
              (.call 77 (.fork (.var 7) (.fork (.var 5) (.var 2))))
              (.case (.var 0)
                (.call 78 (.fork (.var 8) (.fork (.var 6) (.var 3))))
                (.case (.var 0)
                  (.call 79 (.fork (.var 9) (.fork (.var 7) (.var 4))))
                  (.case (.var 0)
                    (.call 80 (.fork (.var 10) (.fork (.var 8) (.var 5))))
                    (.case (.var 0)
                      (.call 81 (.fork (.var 11) (.fork (.var 9) (.var 6))))
                      (.case (.var 0)
                        (.call 82 (.fork (.var 12) (.fork (.var 10) (.var 7))))
                        (.case (.var 0)
                          (.call 83 (.fork (.var 13) (.fork (.var 11) (.var 8))))
                          (.case (.var 0)
                            (.call 84 (.fork (.var 14) (.fork (.var 12) (.var 9))))
                            (.case (.var 0)
                              (.call 85 (.fork (.var 15) (.fork (.var 13) (.var 10))))
                              (.case (.var 0)
                                (.call 86 (.fork (.var 16) (.fork (.var 14) (.var 11))))
                                (.case (.var 0)
                                  (.call 87 (.fork (.var 17) (.fork (.var 15) (.var 12))))
                                  (.case (.var 0)
                                    (.call 88 (.fork (.var 18) (.fork (.var 16) (.var 13))))
                                    (.case (.var 0)
                                      (.call 89 (.fork (.var 19) (.fork (.var 17) (.var 14))))
                                      (.case (.var 0)
                                        (.call 90
                                          (.fork (.var 20) (.fork (.var 18) (.var 15))))
                                        (.case (.var 0)
                                          (.call 91
                                            (.fork (.var 21) (.fork (.var 19) (.var 16))))
                                          (.case (.var 0)
                                            (.call 92
                                              (.fork (.var 22) (.fork (.var 20) (.var 17))))
                                            (.case (.var 0)
                                              (.call 93
                                                (.fork (.var 23) (.fork (.var 21) (.var 18))))
                                              (.case (.var 0)
                                                (.call 94
                                                  (.fork
                                                    (.var 24)
                                                    (.fork (.var 22) (.var 19))))
                                                (.case (.var 0)
                                                  (.call 95
                                                    (.fork
                                                      (.var 25)
                                                      (.fork (.var 23) (.var 20))))
                                                  (.fork .leaf .leaf)
                                                  (.fork .leaf .leaf))
                                                (.fork .leaf .leaf))
                                              (.fork .leaf .leaf))
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf))
                                    (.fork .leaf .leaf))
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf))
                              (.fork .leaf .leaf))
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))
              (.fork .leaf .leaf))
            (.fork .leaf .leaf))
          (.fork .leaf .leaf)))))

/-- Function 76: `gmD` at the rule `teleCons`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDTeleConsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 12)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.fork
                        (.stem .leaf)
                        (.fork
                          (.call 75
                            (.fork
                              (.var 17)
                              (.fork (.fork (.stem .leaf) (.fork (.var 5) (.var 3))) (.var 1))))
                          (.call 75
                            (.fork
                              (.var 17)
                              (.fork
                                (.fork
                                  .leaf
                                  (.fork
                                    (.call 2 (.fork (.var 5) (.fork (.var 3) .leaf)))
                                    (.var 2)))
                                (.var 0)))))))))
                (.fork .leaf .leaf)
                (.fork .leaf .leaf))))))))

/-- Function 77: `gmD` at the rule `sortSym`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortSymF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.case (.var 1)
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.call 1 (.fork (.var 1) (.var 12)))
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 1)
                            (.call 52
                              (.fork
                                (.fork
                                  (.var 13)
                                  (.fork
                                    (.call 34 (.fork (.var 11) (.var 3)))
                                    (.call 75
                                      (.fork
                                        (.var 19)
                                        (.fork
                                          (.fork
                                            (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                            (.fork
                                              (.var 6)
                                              (.fork (.var 3) (.fork (.var 3) (.var 0)))))
                                          (.var 16))))))
                                (.fork
                                  (.fork
                                    (.stem .leaf)
                                    (.fork
                                      (.call 36 (.fork (.var 11) (.var 0)))
                                      (.call 39 (.fork (.var 11) (.var 4)))))
                                  (.call 27 (.fork (.var 4) (.var 10))))))
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)))
                        (.fork .leaf .leaf))))
                  (.fork .leaf .leaf)
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 78: `gmD` at the rule `var`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDVarF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 2)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.fork
                        (.stem (.stem (.stem .leaf)))
                        (.call 75
                          (.fork
                            (.var 15)
                            (.fork (.fork .leaf (.fork .leaf (.var 1))) (.var 12))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 79: `gmD` at the rule `op`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDOpF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 2)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 1)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.call 1 (.fork (.var 1) (.var 15)))
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 1)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.case (.var 1)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.call 52
                                      (.fork
                                        (.fork
                                          (.var 19)
                                          (.fork
                                            (.call 34 (.fork (.var 17) (.var 6)))
                                            (.call 75
                                              (.fork
                                                (.var 25)
                                                (.fork
                                                  (.fork
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf)))))
                                                    (.fork
                                                      (.var 11)
                                                      (.fork
                                                        (.var 6)
                                                        (.fork (.var 6) (.var 1)))))
                                                  (.var 22))))))
                                        (.fork
                                          (.fork
                                            (.stem (.stem .leaf))
                                            (.fork
                                              (.call 36 (.fork (.var 17) (.var 1)))
                                              (.fork
                                                (.call 40 (.fork (.var 17) (.var 7)))
                                                (.call 35 (.fork (.var 17) (.var 0))))))
                                          (.call 27 (.fork (.var 7) (.var 16)))))))
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf))
                                (.fork .leaf .leaf)))
                            (.fork .leaf .leaf)))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 80: `gmD` at the rule `conv`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDConvF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.case (.var 2)
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 14)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem .leaf)))))
                              (.fork
                                (.call 35 (.fork (.var 13) (.var 3)))
                                (.fork
                                  (.call 75
                                    (.fork
                                      (.var 21)
                                      (.fork
                                        (.fork
                                          (.stem (.stem .leaf))
                                          (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                        (.var 1))))
                                  (.call 75
                                    (.fork
                                      (.var 21)
                                      (.fork
                                        (.fork
                                          (.stem (.stem (.stem (.stem .leaf))))
                                          (.fork (.var 7) (.fork (.var 3) (.var 4))))
                                        (.var 0)))))))))))
                    (.fork .leaf .leaf)
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 81: `gmD` at the rule `refl`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDReflF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                              (.call 75
                                (.fork
                                  (.var 20)
                                  (.fork
                                    (.fork
                                      (.stem (.stem .leaf))
                                      (.fork (.var 5) (.fork (.var 3) (.var 0))))
                                    (.var 17))))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 82: `gmD` at the rule `symm`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSymmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))
                              (.call 75
                                (.fork
                                  (.var 20)
                                  (.fork
                                    (.fork
                                      (.stem (.stem (.stem .leaf)))
                                      (.fork
                                        (.var 5)
                                        (.fork (.var 1) (.fork (.var 3) (.var 0)))))
                                    (.var 17))))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 83: `gmD` at the rule `trans`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDTransF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 17)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.fork
                                  (.stem
                                    (.stem
                                      (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))
                                  (.fork
                                    (.call 33 (.fork (.var 16) (.var 3)))
                                    (.fork
                                      (.call 75
                                        (.fork
                                          (.var 24)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem .leaf)))
                                              (.fork
                                                (.var 9)
                                                (.fork (.var 7) (.fork (.var 3) (.var 4)))))
                                            (.var 1))))
                                      (.call 75
                                        (.fork
                                          (.var 24)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem .leaf)))
                                              (.fork
                                                (.var 9)
                                                (.fork (.var 3) (.fork (.var 5) (.var 4)))))
                                            (.var 0))))))))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 84: `gmD` at the rule `convEq`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDConvEqF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 17)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.fork
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))
                                  (.fork
                                    (.call 35 (.fork (.var 16) (.var 3)))
                                    (.fork
                                      (.call 75
                                        (.fork
                                          (.var 24)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem .leaf)))
                                              (.fork
                                                (.var 9)
                                                (.fork (.var 7) (.fork (.var 5) (.var 3)))))
                                            (.var 1))))
                                      (.call 75
                                        (.fork
                                          (.var 24)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem (.stem .leaf))))
                                              (.fork (.var 9) (.fork (.var 3) (.var 4))))
                                            (.var 0))))))))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 85: `gmD` at the rule `opCong`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDOpCongF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 3)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 3)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.call 1 (.fork (.var 3) (.var 20)))
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 1)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.case (.var 1)
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf)
                                          (.call 72
                                            (.fork
                                              (.call 75
                                                (.fork
                                                  (.var 30)
                                                  (.fork
                                                    (.fork
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem (.stem (.stem .leaf))))))
                                                      (.fork
                                                        (.var 15)
                                                        (.fork
                                                          (.var 8)
                                                          (.fork
                                                            (.var 8)
                                                            (.fork (.var 6) (.var 1))))))
                                                    (.var 27))))
                                              (.fork
                                                (.call 40 (.fork (.var 22) (.var 9)))
                                                (.call 27 (.fork (.var 9) (.var 21)))))))
                                        (.fork .leaf .leaf)
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf)))
                                  (.fork .leaf .leaf)))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 86: `gmD` at the rule `ax`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDAxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.case (.var 3)
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 17)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.call 1 (.fork (.var 3) (.var 20)))
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 1)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.case (.var 2)
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf)
                                            (.case (.var 0)
                                              (.fork .leaf .leaf)
                                              (.fork .leaf .leaf)
                                              (.case (.var 0)
                                                (.fork .leaf .leaf)
                                                (.fork .leaf .leaf)
                                                (.call 52
                                                  (.fork
                                                    (.fork
                                                      (.var 29)
                                                      (.fork
                                                        (.call 34 (.fork (.var 27) (.var 12)))
                                                        (.call 75
                                                          (.fork
                                                            (.var 35)
                                                            (.fork
                                                              (.fork
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem (.stem .leaf)))))
                                                                (.fork
                                                                  (.var 20)
                                                                  (.fork
                                                                    (.var 12)
                                                                    (.fork (.var 12) (.var 5)))))
                                                              (.var 11))))))
                                                    (.fork
                                                      (.fork
                                                        (.stem (.stem (.stem .leaf)))
                                                        (.fork
                                                          (.call 36
                                                            (.fork (.var 27) (.var 5)))
                                                          (.fork
                                                            (.call 33
                                                              (.fork (.var 27) (.var 3)))
                                                            (.fork
                                                              (.call 33
                                                                (.fork (.var 27) (.var 1)))
                                                              (.call 35
                                                                (.fork (.var 27) (.var 0)))))))
                                                      (.call 27 (.fork (.var 14) (.var 26)))))))))
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf)))
                                  (.fork .leaf .leaf)))))))
                      (.fork .leaf .leaf)
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 87: `gmD` at the rule `sortRefl`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortReflF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 4)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))
                              (.call 75
                                (.fork
                                  (.var 19)
                                  (.fork
                                    (.fork (.stem .leaf) (.fork (.var 3) (.var 1)))
                                    (.var 16)))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 88: `gmD` at the rule `sortSymm`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortSymmF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 4)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))
                              (.call 75
                                (.fork
                                  (.var 19)
                                  (.fork
                                    (.fork
                                      (.stem (.stem (.stem (.stem .leaf))))
                                      (.fork (.var 3) (.fork (.var 0) (.var 1))))
                                    (.var 16)))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 89: `gmD` at the rule `sortTrans`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortTransF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 4)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 16)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.fork
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf))))))))))))))
                                  (.fork
                                    (.call 35 (.fork (.var 15) (.var 3)))
                                    (.fork
                                      (.call 75
                                        (.fork
                                          (.var 23)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem (.stem .leaf))))
                                              (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                            (.var 1))))
                                      (.call 75
                                        (.fork
                                          (.var 23)
                                          (.fork
                                            (.fork
                                              (.stem (.stem (.stem (.stem .leaf))))
                                              (.fork (.var 7) (.fork (.var 3) (.var 4))))
                                            (.var 0)))))))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 90: `gmD` at the rule `sortCong`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortCongF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 4)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 1)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 2)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.call 1 (.fork (.var 3) (.var 19)))
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 1)
                                      (.call 74
                                        (.fork
                                          (.call 75
                                            (.fork
                                              (.var 26)
                                              (.fork
                                                (.fork
                                                  (.stem
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf))))))
                                                  (.fork
                                                    (.var 10)
                                                    (.fork
                                                      (.var 5)
                                                      (.fork
                                                        (.var 5)
                                                        (.fork (.var 3) (.var 0))))))
                                                (.var 23))))
                                          (.fork
                                            (.call 39 (.fork (.var 18) (.var 6)))
                                            (.call 27 (.fork (.var 6) (.var 17))))))
                                      (.fork .leaf .leaf)
                                      (.fork .leaf .leaf)))
                                  (.fork .leaf .leaf))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 91: `gmD` at the rule `sortAx`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDSortAxF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.case (.var 4)
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 16)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.call 1 (.fork (.var 3) (.var 19)))
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 1)
                                      (.fork .leaf .leaf)
                                      (.case (.var 0)
                                        (.fork .leaf .leaf)
                                        (.case (.var 0)
                                          (.fork .leaf .leaf)
                                          (.case (.var 0)
                                            (.case (.var 3)
                                              (.fork .leaf .leaf)
                                              (.fork .leaf .leaf)
                                              (.case (.var 0)
                                                (.fork .leaf .leaf)
                                                (.fork .leaf .leaf)
                                                (.call 52
                                                  (.fork
                                                    (.fork
                                                      (.var 27)
                                                      (.fork
                                                        (.call 34 (.fork (.var 25) (.var 11)))
                                                        (.call 75
                                                          (.fork
                                                            (.var 33)
                                                            (.fork
                                                              (.fork
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem (.stem .leaf)))))
                                                                (.fork
                                                                  (.var 17)
                                                                  (.fork
                                                                    (.var 11)
                                                                    (.fork (.var 11) (.var 3)))))
                                                              (.var 10))))))
                                                    (.fork
                                                      (.fork
                                                        (.stem (.stem (.stem (.stem .leaf))))
                                                        (.fork
                                                          (.call 36
                                                            (.fork (.var 25) (.var 3)))
                                                          (.fork
                                                            (.call 35
                                                              (.fork (.var 25) (.var 1)))
                                                            (.call 35
                                                              (.fork (.var 25) (.var 0))))))
                                                      (.call 27 (.fork (.var 13) (.var 24))))))))
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf))
                                          (.fork .leaf .leaf))
                                        (.fork .leaf .leaf))
                                      (.fork .leaf .leaf)))
                                  (.fork .leaf .leaf))))))
                        (.fork .leaf .leaf)
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 92: `gmD` at the rule `argsNil`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDArgsNilF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.case (.var 5)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.fork
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem (.stem (.stem (.stem .leaf)))))))))))))))))
                              (.call 75
                                (.fork
                                  (.var 18)
                                  (.fork (.fork .leaf (.fork .leaf (.var 1))) (.var 15))))))
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 93: `gmD` at the rule `argsCons`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDArgsConsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.case (.var 5)
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf)
                            (.case (.var 0)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.var 1)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 2)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 23)
                                      (.fork .leaf .leaf)
                                      (.fork .leaf .leaf)
                                      (.fork
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem (.stem .leaf))))))))))))))))))
                                        (.fork
                                          (.call 75
                                            (.fork
                                              (.var 28)
                                              (.fork
                                                (.fork
                                                  (.stem (.stem .leaf))
                                                  (.fork
                                                    (.var 11)
                                                    (.fork
                                                      (.var 5)
                                                      (.call 3 (.fork (.var 9) (.var 3))))))
                                                (.var 1))))
                                          (.call 75
                                            (.fork
                                              (.var 28)
                                              (.fork
                                                (.fork
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem .leaf)))))
                                                  (.fork
                                                    (.var 11)
                                                    (.fork (.var 9) (.fork (.var 4) (.var 2)))))
                                                (.var 0))))))))))))
                          (.fork .leaf .leaf)
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 94: `gmD` at the rule `argsEqNil`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDArgsEqNilF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.case (.var 6)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.fork
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem (.stem (.stem .leaf)))))))))))))))))))
                                (.call 75
                                  (.fork
                                    (.var 19)
                                    (.fork (.fork .leaf (.fork .leaf (.var 1))) (.var 16))))))
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- Function 95: `gmD` at the rule `argsEqCons`; argument `fork (fork P (fork Q (fork F ds))) (fork J payload)`. -/
def guDArgsEqConsF : Tree.FO :=
  (.case (.var 0)
    (.fork .leaf .leaf)
    (.fork .leaf .leaf)
    (.case (.var 0)
      (.fork .leaf .leaf)
      (.fork .leaf .leaf)
      (.case (.var 3)
        (.fork .leaf .leaf)
        (.fork .leaf .leaf)
        (.case (.var 0)
          (.fork .leaf .leaf)
          (.fork .leaf .leaf)
          (.case (.var 0)
            (.fork .leaf .leaf)
            (.fork .leaf .leaf)
            (.case (.var 7)
              (.fork .leaf .leaf)
              (.fork .leaf .leaf)
              (.case (.var 1)
                (.fork .leaf .leaf)
                (.case (.var 0)
                  (.fork .leaf .leaf)
                  (.case (.var 0)
                    (.fork .leaf .leaf)
                    (.case (.var 0)
                      (.fork .leaf .leaf)
                      (.case (.var 0)
                        (.fork .leaf .leaf)
                        (.case (.var 0)
                          (.fork .leaf .leaf)
                          (.case (.var 0)
                            (.case (.var 6)
                              (.fork .leaf .leaf)
                              (.fork .leaf .leaf)
                              (.case (.var 0)
                                (.fork .leaf .leaf)
                                (.fork .leaf .leaf)
                                (.case (.var 0)
                                  (.fork .leaf .leaf)
                                  (.fork .leaf .leaf)
                                  (.case (.var 0)
                                    (.fork .leaf .leaf)
                                    (.fork .leaf .leaf)
                                    (.case (.var 3)
                                      (.fork .leaf .leaf)
                                      (.fork .leaf .leaf)
                                      (.case (.var 3)
                                        (.fork .leaf .leaf)
                                        (.fork .leaf .leaf)
                                        (.case (.var 4)
                                          (.fork .leaf .leaf)
                                          (.fork .leaf .leaf)
                                          (.case (.var 28)
                                            (.fork .leaf .leaf)
                                            (.fork .leaf .leaf)
                                            (.fork
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem
                                                                            (.stem
                                                                              (.stem
                                                                                (.stem
                                                                                  (.stem
                                                                                    (.stem
                                                                                      .leaf))))))))))))))))))))
                                              (.fork
                                                (.call 75
                                                  (.fork
                                                    (.var 33)
                                                    (.fork
                                                      (.fork
                                                        (.stem (.stem (.stem .leaf)))
                                                        (.fork
                                                          (.var 15)
                                                          (.fork
                                                            (.var 7)
                                                            (.fork
                                                              (.var 5)
                                                              (.call 3
                                                                (.fork (.var 13) (.var 3)))))))
                                                      (.var 1))))
                                                (.call 75
                                                  (.fork
                                                    (.var 33)
                                                    (.fork
                                                      (.fork
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem (.stem (.stem .leaf))))))
                                                        (.fork
                                                          (.var 15)
                                                          (.fork
                                                            (.var 13)
                                                            (.fork
                                                              (.var 6)
                                                              (.fork (.var 4) (.var 2))))))
                                                      (.var 0))))))))))))))
                            (.fork .leaf .leaf)
                            (.fork .leaf .leaf))
                          (.fork .leaf .leaf))
                        (.fork .leaf .leaf))
                      (.fork .leaf .leaf))
                    (.fork .leaf .leaf))
                  (.fork .leaf .leaf))
                (.fork .leaf .leaf))))))))

/-- The new functions, numbered from 31. -/
def guNew : List Tree.FO :=
  [guInstF,
   guInstLF,
   guTmF,
   guTmLF,
   guSrtF,
   guCtxF,
   guImgSortF,
   guImgOpF,
   guSortImgF,
   guOpImgF,
   guJF,
   guKindF,
   guOblF,
   guMLoopF,
   guCheckF,
   guConvFreeF,
   guRegF,
   guArgsNthF,
   guArgsCtxF,
   guArgsEqNthF,
   guArgsEqCtxF,
   guSubDF,
   guSSortSymF,
   guSVarF,
   guSOpF,
   guSConvF,
   guSReflF,
   guSSymmF,
   guSTransF,
   guSConvEqF,
   guSOpCongF,
   guSAxF,
   guSSortReflF,
   guSSortSymmF,
   guSSortTransF,
   guSSortCongF,
   guSSortAxF,
   guSArgsNilF,
   guSArgsConsF,
   guSArgsEqNilF,
   guSArgsEqConsF,
   guCongTmF,
   guCongArgsF,
   guCongSrtF,
   guDF,
   guDTeleConsF,
   guDSortSymF,
   guDVarF,
   guDOpF,
   guDConvF,
   guDReflF,
   guDSymmF,
   guDTransF,
   guDConvEqF,
   guDOpCongF,
   guDAxF,
   guDSortReflF,
   guDSortSymmF,
   guDSortTransF,
   guDSortCongF,
   guDSortAxF,
   guDArgsNilF,
   guDArgsConsF,
   guDArgsEqNilF,
   guDArgsEqConsF]

/-- **The program**: `gtProg` followed by the new functions. -/
def guProg : List Tree.FO := gtProg ++ guNew

theorem guProg_wf : Tree.WFP guProg := by
  intro f body h
  have hall : guProg.all (fun b => gtWfeB guProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

theorem gu_prog_lookup {f : Nat} {b : Tree.FO} (h : gtProg[f]? = some b) : guProg[f]? = some b := by
  have hlt : f < gtProg.length := by
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none hc] at h
    cases h
  unfold guProg
  rw [List.getElem?_append_left hlt]
  exact h

/-- Runs of `gtProg` are runs of `guProg`. -/
theorem gu_lift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run gtProg env e r) :
    Tree.Run guProg env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih (gu_prog_lookup hP) ihb

end Gat
end TreeCalculus
