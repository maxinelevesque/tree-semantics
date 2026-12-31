/-
An explicit embedding into the existing actual GAT semantics.

The finite presentation fragment has one nullary sort, three unary operation
symbols and any finite list of universally quantified word equations. The
typed carrier X embeds as `some x` in `Option X`; `none` is ill-typed. Raw
entries at malformed arguments are arbitrary `junk`, and are never assumed
equal across models. The embedding proves `SetModel.IsModel` and hence the
actual `Model.IsModel`, rather than just defining a similarly named record.

Not proved here: arbitrary dependent GATs, a general equivalence of model
categories, or compatibility with every presentation morphism. The actual
`gmSetModel` square below covers unary symbol selection on typed arguments.
-/
import TreeCalculus.GatDescent15Family

namespace TreeCalculus.Gat

universe u v

def r15DescSort : Srt := ⟨0, []⟩

def r15DescWordTm : List (Fin 3) → Tm
  | [] => .var 0
  | o :: os => .op (o.val + 1) [r15DescWordTm os]

def r15DescAx (e : List (Fin 3) × List (Fin 3)) : Decl :=
  .ax [r15DescSort] (r15DescWordTm e.1) (r15DescWordTm e.2) r15DescSort

def r15DescPres (E : List (List (Fin 3) × List (Fin 3))) : Pres :=
  .sort [] :: .op [r15DescSort] r15DescSort ::
    .op [r15DescSort] r15DescSort :: .op [r15DescSort] r15DescSort :: E.map r15DescAx

theorem r15DescWordTm_scoped (os : List (Fin 3)) : (r15DescWordTm os).scoped 1 = true := by
  induction os with
  | nil => rfl
  | cons o os ih => simpa only [r15DescWordTm, Tm.scoped, Tm.scopedL, Bool.and_true] using ih

theorem r15DescPres_scoped (E : List (List (Fin 3) × List (Fin 3))) :
    (r15DescPres E).scoped = true := by
  have hax : ∀ e, (r15DescAx e).scoped = true := by
    intro e
    simp [r15DescAx, Decl.scoped, Ctx.scoped, Srt.scoped, r15DescSort,
      Tm.scopedL, r15DescWordTm_scoped]
  change (E.map r15DescAx).all Decl.scoped = true
  apply List.all_eq_true.2
  intro D hD
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hD
  exact hax e

/-- The arbitrary raw fallback is deliberately an explicit parameter. -/
def r15DescToGat {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) : SetModel (Option X) where
  mem s as x := s = 0 ∧ as = [] ∧ ∃ y, x = some y
  op k xs := match k, xs with
    | 1, [some x] => some (A.op 0 x)
    | 2, [some x] => some (A.op 1 x)
    | 3, [some x] => some (A.op 2 x)
    | _, _ => junk k xs

theorem r15DescToGat_op {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (o : Fin 3) (x : X) :
    (r15DescToGat A junk).op (o.val + 1) [some x] = some (A.op o x) := by
  obtain ⟨o, ho⟩ := o
  match o with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

theorem r15DescToGat_word {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (os : List (Fin 3)) (x : X) :
    (r15DescToGat A junk).ev [some x] (r15DescWordTm os) =
      some (r15DescEval A os x) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change (r15DescToGat A junk).op (o.val + 1)
      [(r15DescToGat A junk).ev [some x] (r15DescWordTm os)] = _
    rw [ih, r15DescToGat_op]
    rfl

theorem r15DescToGat_ctx {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (xs : List (Option X))
    (h : (r15DescToGat A junk).inCtx [r15DescSort] xs) :
    ∃ x, xs = [some x] := by
  cases xs with
  | nil => simp [SetModel.inCtx, SetModel.argsIn] at h
  | cons x xs =>
    cases xs with
    | cons y ys => simp [SetModel.inCtx, SetModel.argsIn] at h
    | nil =>
      change ((0 = 0 ∧ [] = [] ∧ ∃ y, x = some y) ∧ True) at h
      obtain ⟨y, rfl⟩ := h.1.2.2
      exact ⟨y, rfl⟩

/-- Equational models of this finite typed fragment are actual GAT models. -/
theorem r15DescToGat_isModel {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X)
    (E : List (List (Fin 3) × List (Fin 3))) (hA : r15DescHolds A E) :
    (r15DescToGat A junk).IsModel (r15DescPres E) := by
  intro k D hk
  rcases k with _ | _ | _ | _ | k
  · simp only [r15DescPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    trivial
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    intro xs hxs
    obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junk xs hxs
    exact ⟨rfl, rfl, A.op 0 x, rfl⟩
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    intro xs hxs
    obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junk xs hxs
    exact ⟨rfl, rfl, A.op 1 x, rfl⟩
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    intro xs hxs
    obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junk xs hxs
    exact ⟨rfl, rfl, A.op 2 x, rfl⟩
  · simp only [r15DescPres, List.getElem?_cons_succ] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
    intro xs hxs
    obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junk xs hxs
    refine ⟨?_, ?_⟩
    · change 0 = 0 ∧ [] = [] ∧ ∃ y,
        (r15DescToGat A junk).ev [some x] (r15DescWordTm q.1) = some y
      exact ⟨rfl, rfl, r15DescEval A q.1 x, r15DescToGat_word A junk q.1 x⟩
    · change (r15DescToGat A junk).ev [some x] (r15DescWordTm q.1) =
        (r15DescToGat A junk).ev [some x] (r15DescWordTm q.2)
      rw [r15DescToGat_word, r15DescToGat_word, hA q hq x]

theorem r15DescToGat_model {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X)
    (E : List (List (Fin 3) × List (Fin 3))) (hA : r15DescHolds A E) :
    (r15DescToGat A junk).toModel.IsModel (r15DescPres E) :=
  SetModel.toModel_isModel (r15DescToGat_isModel A junk E hA)

/-- The embedded typed carrier is precisely X, with junk excluded. -/
theorem r15DescToGat_carrier {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (x : Option X) :
    (r15DescToGat A junk).mem 0 [] x ↔ ∃ y, x = some y := by
  simp [r15DescToGat]

/-- Native homomorphisms extend to actual `ggSetIsHom` maps, independently
of the raw fallback values on malformed environments. -/
theorem r15DescToGat_hom {X : Type u} {Y : Type v}
    {A : r15DescAlg (Fin 3) X} {B : r15DescAlg (Fin 3) Y}
    (f : r15DescHom A B)
    (junkA : Nat → List (Option X) → Option X)
    (junkB : Nat → List (Option Y) → Option Y)
    (E : List (List (Fin 3) × List (Fin 3))) :
    ggSetIsHom (r15DescPres E) (r15DescToGat A junkA) (r15DescToGat B junkB)
      (Option.map f.toFun) := by
  constructor
  · intro s Δ hs xs hxs x hx
    rcases s with _ | _ | _ | _ | s
    · simp only [r15DescPres, List.getElem?_cons_zero, Option.some.injEq,
        Decl.sort.injEq] at hs
      subst Δ
      have hnil : xs = [] := by
        cases xs <;> simp_all [SetModel.inCtx, SetModel.argsIn]
      subst xs
      have hx' := (r15DescToGat_carrier A junkA x).1 hx
      obtain ⟨y, rfl⟩ := hx'
      exact ⟨rfl, rfl, f.toFun y, rfl⟩
    · simp [r15DescPres] at hs
    · simp [r15DescPres] at hs
    · simp [r15DescPres] at hs
    · simp only [r15DescPres, List.getElem?_cons_succ] at hs
      obtain ⟨q, _, hq⟩ := List.mem_map.1 (List.mem_of_getElem? hs)
      cases hq
  · intro k Δ S hk xs hxs
    rcases k with _ | _ | _ | _ | k
    · simp [r15DescPres] at hk
    · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Decl.op.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junkA xs hxs
      exact congrArg some (f.map_op 0 x)
    · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Decl.op.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junkA xs hxs
      exact congrArg some (f.map_op 1 x)
    · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Decl.op.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨x, rfl⟩ := r15DescToGat_ctx A junkA xs hxs
      exact congrArg some (f.map_op 2 x)
    · simp only [r15DescPres, List.getElem?_cons_succ] at hk
      obtain ⟨q, _, hq⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
      cases hq

/-- Actual GAT image data for selecting three unary symbols. Equation
obligations and `gmWF` are separate: no validity is silently assumed here. -/
def r15DescGatMigration (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) : GmMorph :=
  .sort r15DescSort :: .op (r15DescWordTm [f 0]) ::
    .op (r15DescWordTm [f 1]) :: .op (r15DescWordTm [f 2]) :: E.map (fun _ => .none)

theorem r15DescGatMigration_image (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) (o : Fin 3) :
    gmOpImg (r15DescGatMigration f E) (o.val + 1) = r15DescWordTm [f o] := by
  obtain ⟨o, ho⟩ := o
  match o with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

/-- The actual GAT migration/typed-restriction square commutes on operations.
The raw tables may still differ on malformed argument lists. -/
theorem r15DescGatMigration_square {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) (o : Fin 3) (x : X) :
    (gmSetModel (r15DescGatMigration f E) (r15DescToGat A junk)).op (o.val + 1) [some x] =
      (r15DescToGat (r15DescRestrict f A) junk).op (o.val + 1) [some x] := by
  change (r15DescToGat A junk).toModel.gmEvC [some x]
    (gmOpImg (r15DescGatMigration f E) (o.val + 1)) = _
  rw [r15DescGatMigration_image]
  change (r15DescToGat A junk).op ((f o).val + 1) [some x] = _
  rw [r15DescToGat_op, r15DescToGat_op]
  rfl

theorem r15DescGatMigration_sort {X : Type u} (A : r15DescAlg (Fin 3) X)
    (junk : Nat → List (Option X) → Option X) (f : Fin 3 → Fin 3)
    (E : List (List (Fin 3) × List (Fin 3))) (x : Option X) :
    (gmSetModel (r15DescGatMigration f E) (r15DescToGat A junk)).mem 0 [] x ↔
      (r15DescToGat (r15DescRestrict f A) junk).mem 0 [] x := Iff.rfl

end TreeCalculus.Gat
