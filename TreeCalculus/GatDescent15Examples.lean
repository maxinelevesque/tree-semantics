/-
Positive and adversarial controls for typed descent and its actual GAT model
embedding. The overlap coordinate change is Boolean negation. Malformed raw
operation entries deliberately disagree. A twisted three-chart transition
family has no realization, even after changing the candidate carrier.

All proofs in this burst are UNCOMPILED until the separately authorized
remote check. No local Lean/lake invocation is permitted.
-/
import TreeCalculus.GatDescent15Gat

namespace TreeCalculus.Gat

def r15DescBoolOverlap : r15DescAlg Unit Bool := ⟨fun _ x => !x⟩

def r15DescFlipIso : r15DescIso r15DescBoolOverlap r15DescBoolOverlap where
  toFun := Bool.not
  invFun := Bool.not
  map_op := fun _ _ => rfl
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem r15DescFlip_nonidentity : r15DescFlipIso.toFun false ≠ false := by decide

def r15DescBoolLeft : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => fun _ => false

def r15DescBoolRight : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => fun _ => true

def r15DescBoolGlue : r15DescAlg (Sum Unit (Sum Unit Unit)) Bool :=
  r15DescGlue r15DescBoolLeft r15DescBoolRight r15DescFlipIso

theorem r15DescBoolGlue_computes (x : Bool) :
    r15DescBoolGlue.op (.inl ()) x = !x ∧
    r15DescBoolGlue.op (.inr (.inl ())) x = false ∧
    r15DescBoolGlue.op (.inr (.inr ())) x = false := by
  exact ⟨rfl, rfl, rfl⟩

def r15DescBoolLocalEquations : List (List (Sum Unit Unit) × List (Sum Unit Unit)) :=
  [([.inl (), .inl ()], []), ([.inr (), .inr ()], [.inr ()])]

theorem r15DescBoolLeft_equations : r15DescHolds r15DescBoolLeft r15DescBoolLocalEquations := by
  intro q hq x
  simp only [r15DescBoolLocalEquations, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · cases x <;> rfl
  · rfl

theorem r15DescBoolRight_equations : r15DescHolds r15DescBoolRight r15DescBoolLocalEquations := by
  intro q hq x
  simp only [r15DescBoolLocalEquations, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · cases x <;> rfl
  · rfl

theorem r15DescBoolGlue_equations :
    r15DescHolds r15DescBoolGlue
      (r15DescBoolLocalEquations.map (r15DescMapEq r15DescLeft) ++
        r15DescBoolLocalEquations.map (r15DescMapEq r15DescRight)) :=
  r15DescGlue_equations r15DescBoolLeft r15DescBoolRight r15DescFlipIso _ _
    r15DescBoolLeft_equations r15DescBoolRight_equations

def r15DescBoolChartIso : r15DescIso r15DescBoolLeft r15DescBoolRight where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl
  map_op := by intro o x; cases o <;> rfl

/-- A nonidentity compatible pair of chart homomorphisms really glues. -/
def r15DescBoolGluedHom : r15DescHom r15DescBoolGlue
    (r15DescGlue r15DescBoolRight r15DescBoolLeft r15DescFlipIso) :=
  r15DescGlue_hom (A := r15DescBoolLeft) (B := r15DescBoolRight)
    (A' := r15DescBoolRight) (B' := r15DescBoolLeft)
    r15DescFlipIso r15DescFlipIso r15DescBoolChartIso.tor15DescHom
    (r15DescIso_symm r15DescBoolChartIso).tor15DescHom (fun _ => rfl)

theorem r15DescBoolGluedHom_nonidentity : r15DescBoolGluedHom.toFun false = true := rfl

def r15DescThreeCode (o : Fin 3) : Sum Unit (Sum Unit Unit) :=
  if o.val = 0 then .inl () else if o.val = 1 then .inr (.inl ()) else .inr (.inr ())

def r15DescEmbeddedGlue : r15DescAlg (Fin 3) Bool :=
  r15DescRestrict r15DescThreeCode r15DescBoolGlue

def r15DescEmbeddedRight : r15DescAlg (Fin 3) Bool where
  op o := if o.val = 0 then Bool.not else fun _ => true

def r15DescEmbeddedIso : r15DescIso r15DescEmbeddedGlue r15DescEmbeddedRight where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl
  map_op := by
    intro o x
    obtain ⟨o, ho⟩ := o
    match o with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => omega

def r15DescFiniteEquations : List (List (Fin 3) × List (Fin 3)) :=
  [([0, 0], []), ([1, 1], [1]), ([2, 2], [2])]

theorem r15DescFinite_wf : (r15DescPres r15DescFiniteEquations).WF :=
  checkPres_sound (dss := autoPres (r15DescPres r15DescFiniteEquations)) (by decide +kernel)

theorem r15DescEmbeddedGlue_equations : r15DescHolds r15DescEmbeddedGlue r15DescFiniteEquations := by
  intro q hq x
  simp only [r15DescFiniteEquations, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · cases x <;> rfl
  · rfl
  · rfl

def r15DescRawLeft : SetModel (Option Bool) :=
  r15DescToGat r15DescEmbeddedGlue (fun _ _ => none)

def r15DescRawRight : SetModel (Option Bool) :=
  r15DescToGat r15DescEmbeddedRight (fun _ _ => some false)

theorem r15DescRawLeft_model : r15DescRawLeft.IsModel (r15DescPres r15DescFiniteEquations) :=
  r15DescToGat_isModel _ _ _ r15DescEmbeddedGlue_equations

theorem r15DescRawRight_model : r15DescRawRight.IsModel (r15DescPres r15DescFiniteEquations) :=
  r15DescToGat_isModel _ _ _
    ((r15DescIso_holds r15DescEmbeddedIso _).1 r15DescEmbeddedGlue_equations)

/-- Genuine isomorphism on typed GAT elements, despite raw-table mismatch. -/
theorem r15DescRaw_forward :
    ggSetIsHom (r15DescPres r15DescFiniteEquations) r15DescRawLeft r15DescRawRight
      (Option.map Bool.not) :=
  r15DescToGat_hom r15DescEmbeddedIso.tor15DescHom _ _ _

theorem r15DescRaw_backward :
    ggSetIsHom (r15DescPres r15DescFiniteEquations) r15DescRawRight r15DescRawLeft
      (Option.map Bool.not) :=
  r15DescToGat_hom (r15DescIso_symm r15DescEmbeddedIso).tor15DescHom _ _ _

theorem r15DescRaw_inverse (x : Option Bool) :
    Option.map Bool.not (Option.map Bool.not x) = x := by
  cases x with
  | none => rfl
  | some x => cases x <;> rfl

/-- Empty arguments are ill-typed for the shared unary operation. -/
theorem r15DescRaw_illTyped : ¬ r15DescRawLeft.inCtx [r15DescSort] [] := by
  simp [SetModel.inCtx, SetModel.argsIn]

/-- The original raw agreement premise on the common symbol cannot hold. -/
theorem r15DescRaw_disagree : r15DescRawLeft.op 1 [] ≠ r15DescRawRight.op 1 [] := by
  decide

theorem r15DescRaw_noAgreement : ¬ (∀ xs, r15DescRawLeft.op 1 xs = r15DescRawRight.op 1 xs) := by
  intro h
  exact r15DescRaw_disagree (h [])

/-- Even raw conjugacy at malformed entries is unnecessary for typed descent. -/
theorem r15DescRaw_notRawConjugacy :
    Option.map Bool.not (r15DescRawLeft.op 1 []) ≠
      r15DescRawRight.op 1 ([].map (Option.map Bool.not)) := by decide

/-- The two local private operations really differ before transport. -/
theorem r15DescBool_privateDifferent :
    r15DescBoolLeft.op (.inr ()) false ≠ r15DescBoolRight.op (.inr ()) false := by decide

/-- Three charts with two genuinely different coordinate systems. -/
def r15DescPatch (i : Fin 3) : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => fun _ => if i = 1 then true else false

def r15DescGauge (i : Fin 3) : r15DescIso r15DescBoolOverlap r15DescBoolOverlap :=
  if i = 1 then r15DescFlipIso else r15DescIso_refl _

def r15DescGoodTransition (i j : Fin 3) :
    r15DescIso (r15DescRestrict Sum.inl (r15DescPatch i))
      (r15DescRestrict Sum.inl (r15DescPatch j)) :=
  r15DescIso_comp (r15DescIso_symm (r15DescGauge i)) (r15DescGauge j)

theorem r15DescGood_cocycle (i j k : Fin 3) (x : Bool) :
    (r15DescGoodTransition j k).toFun ((r15DescGoodTransition i j).toFun x) =
      (r15DescGoodTransition i k).toFun x := by
  change (r15DescGauge k).toFun ((r15DescGauge j).invFun
    ((r15DescGauge j).toFun ((r15DescGauge i).invFun x))) = _
  rw [(r15DescGauge j).left_inv]
  rfl

theorem r15DescGood_nonidentity :
    (r15DescGoodTransition 0 1).toFun false = true := rfl

theorem r15DescThree_positive :
    ∃ (C : r15DescAlg (Sum Unit (Sigma (fun _ : Fin 3 => Unit))) Bool)
      (d : ∀ i : Fin 3, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (r15DescPatch i)),
      ∀ i j x, (r15DescGoodTransition i j).toFun ((d i).toFun x) = (d j).toFun x :=
  (r15DescFamily_realizable_iff r15DescPatch r15DescGoodTransition).2 r15DescGood_cocycle

def r15DescBadTransition (i j : Fin 3) :
    r15DescIso (r15DescRestrict Sum.inl (r15DescPatch i))
      (r15DescRestrict Sum.inl (r15DescPatch j)) :=
  if i = 0 ∧ j = 1 then r15DescFlipIso else r15DescIso_refl _

theorem r15DescBad_notCocycle :
    ¬ (∀ i j k x, (r15DescBadTransition j k).toFun ((r15DescBadTransition i j).toFun x) =
      (r15DescBadTransition i k).toFun x) := by
  intro h
  have hx := h 0 1 2 false
  change true = false at hx
  cases hx

theorem r15DescThree_negative {Z : Type u}
    (C : r15DescAlg (Sum Unit (Sigma (fun _ : Fin 3 => Unit))) Z)
    (d : ∀ i : Fin 3, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (r15DescPatch i)) :
    ¬ (∀ i j x, (r15DescBadTransition i j).toFun ((d i).toFun x) = (d j).toFun x) := by
  intro h
  exact r15DescBad_notCocycle
    (r15DescFamily_cocycle_necessary r15DescPatch r15DescBadTransition C d h)

end TreeCalculus.Gat
