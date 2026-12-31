/-
Actual GAT validity and semantic migration for the frozen descent fragment.
The direction is source E → target map(f,E), with contravariant restriction
of target models. Symbol maps may identify operations. No validity or
morphism obligation is stored as an assumed endpoint field.

UNCOMPILED pending a separately authorized remote check.
Not proved here: arbitrary dependent GAT descent or classifying topoi.
-/
import TreeCalculus.GatDescent15Validity

namespace TreeCalculus.Gat

universe u v w a b

theorem r15DescMigration_sortImage (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) :
    gmSortImg (r15DescGatMigration f E) 0 = r15DescSort := rfl

theorem r15DescMigration_sort (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) :
    gmSrt (r15DescGatMigration f E) r15DescSort = r15DescSort := rfl

theorem r15DescMigration_ctx (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) :
    gmCtx (r15DescGatMigration f E) [r15DescSort] = [r15DescSort] := rfl

/-- The actual executable `gmTm` translation is word relabeling. -/
theorem r15DescMigration_word (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) (os : List (Fin 3)) :
    gmTm (r15DescGatMigration f E) (r15DescWordTm os) = r15DescWordTm (os.map f) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [r15DescWordTm, gmTm_op, List.map_cons, List.map_nil,
      r15DescGatMigration_image]
    simp only [gmInst_op, List.map_cons, List.map_nil, gmInst_var]
    simpa only [List.getD_cons_zero] using congrArg (fun t => Tm.op ((f o).val + 1) [t]) ih

theorem r15DescMigration_shape (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) :
    gmShape (r15DescPres E) (r15DescGatMigration f E) = true := by
  simp only [gmShape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨by simp [r15DescGatMigration, r15DescPres], ?_⟩
  apply List.all_eq_true.2
  intro k hk
  have hlt := List.mem_range.1 hk
  rcases k with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · have hkE : k < E.length := by simp [r15DescPres] at hlt; omega
    obtain ⟨q, hq⟩ : ∃ q, E[k]? = some q := ⟨_, List.getElem?_eq_getElem hkE⟩
    simp [r15DescPres, r15DescGatMigration, List.getElem?_map, hq, gmImgKind, r15DescAx]

/-- Explicitly discharge every actual declaration obligation in the target.
This closes the second literal residual of the frozen checkpoint. -/
theorem r15DescMigration_WF (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) :
    gmWF (r15DescPres E) (r15DescPres (E.map (r15DescMapEq f)))
      (r15DescGatMigration f E) := by
  refine ⟨r15DescMigration_shape f E, ?_⟩
  intro k D hk
  rcases k with _ | _ | _ | _ | k
  · simp only [r15DescPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact r15DescSort_derivable (r15DescPres_sort _) .teleNil
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescWord_pres _ [f 0]
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescWord_pres _ [f 1]
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescWord_pres _ [f 2]
  · simp only [r15DescPres, List.getElem?_cons_succ] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
    have hm : r15DescMapEq f q ∈ E.map (r15DescMapEq f) := List.mem_map.2 ⟨q, hq, rfl⟩
    have hd := r15DescAx_pres (E.map (r15DescMapEq f)) hm
    simpa only [gmObl, r15DescAx, r15DescMigration_ctx, r15DescMigration_sort,
      r15DescMigration_word, r15DescMapEq] using hd

/-- Actual existing GAT model restriction, with no `gmWF` premise left over. -/
theorem r15DescMigration_model {X : Type u} [Inhabited X]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    {N : SetModel X} (hN : N.IsModel (r15DescPres (E.map (r15DescMapEq f)))) :
    (gmSetModel (r15DescGatMigration f E) N).IsModel (r15DescPres E) :=
  gmSet_isModel (r15DescPres_scoped _) (r15DescMigration_WF f E) hN

theorem r15DescMigration_relModel {X : Type u} [Inhabited X]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    {M : Model X} (hM : M.IsModel (r15DescPres (E.map (r15DescMapEq f)))) :
    (gmModel (r15DescGatMigration f E) M).IsModel (r15DescPres E) :=
  gm_isModel (r15DescPres_scoped _) (r15DescMigration_WF f E) hM

/-- Every derivable source judgement transports to the same actual target
model, through the repository's existing GAT soundness/migration machinery. -/
theorem r15DescMigration_satisfaction {X : Type u} [Inhabited X]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    {N : SetModel X} (hN : N.IsModel (r15DescPres (E.map (r15DescMapEq f))))
    {J : Judgement} (hJ : gmArgsOK J) (h : Derivable (r15DescPres E) J) :
    N.Holds (gmJ (r15DescGatMigration f E) J) :=
  gmSet_holds_of_derivable (r15DescPres_scoped _) (r15DescPres_scoped _)
    (r15DescMigration_WF f E) hN hJ h

theorem r15DescMigration_relSatisfaction {X : Type u} [Inhabited X]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    {M : Model X} (hM : M.IsModel (r15DescPres (E.map (r15DescMapEq f))))
    {J : Judgement} (hJ : gmArgsOK J) (h : Derivable (r15DescPres E) J) :
    M.Holds (gmJ (r15DescGatMigration f E) J) :=
  gm_holds_of_derivable (r15DescPres_scoped _) (r15DescPres_scoped _)
    (r15DescMigration_WF f E) hM hJ h

theorem r15DescMigration_equation_iff {X : Type u} [Inhabited X]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (N : SetModel X) (q : List (Fin 3) × List (Fin 3)) :
    (gmSetModel (r15DescGatMigration f E) N).Holds
      (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) ↔
    N.Holds (.tmEq [r15DescSort] (r15DescWordTm (q.1.map f))
      (r15DescWordTm (q.2.map f)) r15DescSort) := by
  have h := gmSet_holds (r15DescGatMigration f E) N
    (J := .tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) trivial
  simpa only [gmJ, r15DescMigration_ctx, r15DescMigration_sort, r15DescMigration_word] using h

/-- The same embedded native algebra is restricted by the actual well-formed
GAT morphism. The earlier typed value square identifies its operations. -/
theorem r15DescMigration_embedded {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3)))
    (hA : r15DescHolds A (E.map (r15DescMapEq f))) :
    (gmSetModel (r15DescGatMigration f E) (r15DescToGat A junk)).IsModel (r15DescPres E) :=
  r15DescMigration_model f E (r15DescToGat_isModel A junk _ hA)

/-- Model homomorphisms migrate through the proved actual GAT morphism. -/
theorem r15DescMigration_hom {X : Type u} {Y : Type v} [Inhabited X] [Inhabited Y]
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    {M : SetModel X} {N : SetModel Y} {h : X → Y}
    (hM : M.IsModel (r15DescPres (E.map (r15DescMapEq f))))
    (hN : N.IsModel (r15DescPres (E.map (r15DescMapEq f))))
    (hh : ggSetIsHom (r15DescPres (E.map (r15DescMapEq f))) M N h) :
    ggSetIsHom (r15DescPres E)
      (gmSetModel (r15DescGatMigration f E) M) (gmSetModel (r15DescGatMigration f E) N) h :=
  ggSetIsHom_gm (r15DescPres_WF E) (r15DescPres_WF _) (r15DescMigration_WF f E) hM hN hh

def r15DescIso_restrict {O : Type u} {P : Type a} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (f : P → O) (e : r15DescIso A B) :
    r15DescIso (r15DescRestrict f A) (r15DescRestrict f B) where
  toFun := e.toFun
  invFun := e.invFun
  map_op := fun p x => e.map_op (f p) x
  left_inv := e.left_inv
  right_inv := e.right_inv

end TreeCalculus.Gat
