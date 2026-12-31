/-
# The program model of the type theory: consistency, the identity, and the CwF part

Consequences of the model `gpModel` of all of `TT.pres` made of programs
(`GatPerModel`), by soundness (`gpModel_sound`).

**Consistency.** `◇ ⊢ true = false : Bool` holds in no model where the two
terms differ, and here `true` and `false` are the programs `K tt` and `K ff`,
which give different booleans at the empty environment; so the judgement is
not derivable (`gpConsistent`). The universe is not degenerate either: the
codes `bool` and `π bool bool` denote different PERs (the booleans, and the
functions on them), so `◇ ⊢ bool = π bool bool : U` is not derivable
(`gpU_bool_ne_pi`). These are the statements `GatTTSem` proves with the set
model, now obtained from a model whose elements are trees.

**The polymorphic identity runs as the identity.** `λ A. λ x. x` is
interpreted as the tree `curryT (curryT sndT)` (`gpEv_polyId`): at the empty
environment, given any tree `A` and then any `x`, it returns `x`
(`gpPolyId_id`). And the β-instance `id bool true = true` checked in `GatTT`
becomes a run: the program interpreting `id bool true` evaluates, at the empty
environment, to `tt` (`gpEv_idBoolTrue`).

**Comparison with the program model of the CwF part.** `ttCwF`
(`GatTTModel`) is a model of positions 0 to 25 of `TT.pres` whose types are
programs computing codes of the simple types of `Tree.Ty`.
* The two models have the same operations there (`gpOp_cwf`), so every term
  built from those 26 symbols denotes the same tree in both
  (`gpEv_cwf`): substitution, comprehension, `◇` and `ε` are the same programs.
* They differ in which trees are types and when types are equal. On the
  simple types without `ℕ` and `box`, the codes of this model
  (`gpCode`, where a family is a constant program) denote the same PERs as in
  `Typed` (`gpCode_dec`), and these codes lie in the universe (`gpCode_inU`).
  On that simply typed fragment the two models agree: a telescope of constant
  simple types has the same environments in both (`gpCtxEl_tele`), and
  substitutions between such telescopes, and terms of a constant simple type
  over one, are the same trees with the same equality (`gpSub_simpleCtx`,
  `gpTm_simpleCtx`).
* Restricted along the inclusion of the CwF fragment (`TT.incl_wf`), `gpModel`
  is a model of `CwF.pres` (`gpCwF_isModel`), like `ttCwF`.

* `gpTrue_ne_false`, **`gpConsistent`**   **`¬ Derivable TT.pres (◇ ⊢ true = false : Bool)`**
* **`gpU_bool_ne_pi`**             `¬ Derivable TT.pres (◇ ⊢ bool = π bool bool : U)`
* **`gpEv_polyId`**, **`gpPolyId_id`**   `⟦λ A. λ x. x⟧ = curryT (curryT sndT)`; applied to
                                  `△` (the empty environment), then to any `A`, then to any
                                  `x`, it returns `x`
* `gpPolyId_typed`, `gpEv_idBoolTrue`   it is a term of its Π-type in the model;
                                  `⟦id bool true⟧` applied to `△` evaluates to `tt`
* `gpOp_cwf`, `gpBelow`, **`gpEv_cwf`**   same operations, same trees for CwF terms
* `gpCode`, `gpSimple`, `gpPi_const`, `gpSg_const`, `gpCode_dec`, `gpCode_inU`, `gpTm_simple`,
  `gpExt_simple`, `gpTele`, `gpTeleTT`, `gpCtxEl_tele`, **`gpSub_simpleCtx`**,
  **`gpTm_simpleCtx`**   agreement on the simply typed fragment without `ℕ`, `box`
* `gpCwF_isModel`                  the restriction to the CwF fragment is a model of it

Not proved here. A full comparison of `gpModel` restricted to the CwF part with
`ttCwF`: no map of models between them is constructed. `ttCwF` has types that
this model lacks (`ℕ`, `box`), its types are compared by their codes rather
than their meanings, and a type of `ttCwF` computing different simple codes at
different environments would need a tree translating `grCode` codes into codes
of `GpDec` to be compared with one here; only constant simple types, and
telescopes of them, are compared. The polymorphic identity is shown to
return its argument by evaluation; it is not shown to be equal, in the model,
to some other program for the identity. Normalization and canonicity are not
addressed: the β-instance above is a consequence of soundness, not of a
reduction strategy.
-/
import TreeCalculus.GatPerModel
import TreeCalculus.GatTTModel

namespace TreeCalculus
namespace Gat

open Tree

theorem gpTt_ne_ff : tt ≠ ff := by decide

/-! ## Consistency -/

/-- **The booleans of the model are distinct**: `true` and `false` are not
equal terms of `Bool` over `◇`. -/
theorem gpTrue_ne_false :
    ¬ gpModel.srel (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0) []
      (gpModel.ev [] (Examples.TT.trueTm Examples.TT.emp))
      (gpModel.ev [] (Examples.TT.falseTm Examples.TT.emp)) := by
  intro H
  simp only [Examples.TT.bool0] at H
  gp_simp
  obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e1.det (Eval.k _ _)
  obtain rfl := e2.det (Eval.k _ _)
  obtain rfl := gpAt_det k1 (gpK_at .bool)
  rcases hy with ⟨-, h⟩ | ⟨h, -⟩
  · exact gpTt_ne_ff h.symm
  · exact gpTt_ne_ff h

/-- **Consistency of the type theory, from the model made of programs**:
`◇ ⊢ true = false : Bool` is not derivable from `TT.pres`. -/
theorem gpConsistent : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  exact gpTrue_ne_false (gpModel_sound h [] trivial)

/-- The code `π bool bool` (the family is the code `bool` over `◇.El bool`). -/
def gpPiBoolBool : Tm :=
  Examples.TT.piCode Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp)
    (Examples.TT.boolCode (Examples.TT.elE Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp)))

/-- **The universe distinguishes `bool` from `π bool bool`**: they denote the
booleans and the functions on them, and `◇ ⊢ bool = π bool bool : U` is not
derivable. -/
theorem gpU_bool_ne_pi : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.boolCode Examples.TT.emp) gpPiBoolBool
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.u0)) := by
  intro h
  have H := gpModel_sound h [] trivial
  simp only [gpPiBoolBool, Examples.TT.u0] at H
  gp_simp
  obtain ⟨S, ⟨c1, e1, d1⟩, ⟨c2, e2, d2⟩⟩ := gpTmU_iff.1 H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e1.det (Eval.k _ _)
  obtain rfl := e2.det (gpPiP_eval (Eval.k _ _))
  have hS : S = boolPER := gpDec_det (gpSame_hu none) d1 .bool
  cases d2 with
  | @pi a f A B ha hf hB hr =>
    have hA : A = boolPER := gpDec_det (gpSame_hu none) ha .bool
    subst hA
    have h1 : (gpPi boolPER B).rel tt tt := by rw [hS]; exact gpTt
    obtain ⟨-, hm⟩ := h1
    obtain ⟨y, y', m1, -, hy⟩ := hm tt tt gpTt
    obtain rfl := m1.det (Eval.stem _ _)
    have hc : Eval (curryAt (.fork .leaf .leaf) .leaf) tt .leaf :=
      (curry_beta _ _ _ _).2 (Eval.k _ _)
    have hB' : B tt = boolPER := gpDec_det (gpSame_hu none) (hB tt .leaf gpTt hc) .bool
    rw [hB'] at hy
    rcases hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-! ## The polymorphic identity -/

/-- **The polymorphic identity is interpreted by the tree `curryT (curryT sndT)`.** -/
theorem gpEv_polyId : gpModel.ev [] Examples.TT.polyId = curryT (curryT sndT) := rfl

/-- **It runs as the identity**: at the empty environment, given any `A` and
then any `x`, it returns `x`. -/
theorem gpPolyId_id (A x : Tree) :
    ∃ g h, Eval (gpModel.ev [] Examples.TT.polyId) .leaf g ∧ Eval g A h ∧ Eval h x x := by
  rw [gpEv_polyId]
  exact ⟨_, _, curry_eval _ _, (curry_beta _ _ _ _).2 (curry_eval _ _),
    (curry_beta _ _ _ _).2 (sndT_eval _ _)⟩

/-- It is a term of `Π (A : U). Π (x : El A). (El A)[p]` in the model. -/
theorem gpPolyId_typed : gpModel.Holds Examples.TT.polyIdJ :=
  gpModel_sound Examples.TT.polyId_derivable

/-- **`id bool true` runs to `tt`**: by soundness of the derivation
`TT.idBoolTrue_check`, the program interpreting `id bool true` evaluates to
`tt` at the empty environment. -/
theorem gpEv_idBoolTrue :
    Eval (gpModel.ev [] (Examples.TT.aplTm Examples.TT.emp Examples.TT.bool0 Examples.TT.bool1
      Examples.TT.idAtBool (Examples.TT.trueTm Examples.TT.emp))) .leaf tt := by
  have H := gpModel_sound (check_sound _ Examples.TT.idBoolTrue_check) [] trivial
  simp only [Examples.TT.bool0] at H
  gp_simp
  obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e2.det (Eval.k _ _)
  obtain rfl := gpAt_det k1 (gpK_at .bool)
  rcases hy with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [h1] at e1
    exact e1
  · exact absurd h2 gpTt_ne_ff

/-! ## Comparison with the program model of the CwF part -/

/-- **The CwF operations are the same trees** as in `ttCwF`. -/
theorem gpOp_cwf (f : Nat) (hf : f < 26) (as : List Tree) : gpModel.op f as = ttCwF.op f as := by
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | f
  all_goals first | rfl | omega

mutual
/-- The term uses only the symbols of the CwF part (positions below 26). -/
def gpBelow : Tm → Bool
  | .var _ => true
  | .op f ts => decide (f < 26) && gpBelowL ts
/-- The same, for a list of terms. -/
def gpBelowL : List Tm → Bool
  | [] => true
  | t :: ts => gpBelow t && gpBelowL ts
end

mutual
/-- **Every term of the CwF part denotes the same tree in both models.** -/
theorem gpEv_cwf (ρ : List Tree) : ∀ t : Tm, gpBelow t = true → gpModel.ev ρ t = ttCwF.ev ρ t
  | .var i, _ => by simp only [Model.ev_var]
  | .op f ts, h => by
    simp only [gpBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Model.ev_op, Model.ev_op, gpEvL_cwf ρ ts h.2]
    exact gpOp_cwf f h.1 _
/-- The same, for a list of terms. -/
theorem gpEvL_cwf (ρ : List Tree) :
    ∀ ts : List Tm, gpBelowL ts = true → gpModel.evL ρ ts = ttCwF.evL ρ ts
  | [], _ => by simp only [Model.evL_nil]
  | t :: ts, h => by
    simp only [gpBelowL, Bool.and_eq_true] at h
    rw [Model.evL_cons, Model.evL_cons, gpEv_cwf ρ t h.1, gpEvL_cwf ρ ts h.2]
end

/-- The simple types without `ℕ` and `box`. -/
def gpSimple : Tree.Ty → Prop
  | .bool => True
  | .nat => False
  | .arr A B => gpSimple A ∧ gpSimple B
  | .prod A B => gpSimple A ∧ gpSimple B
  | .box _ => False

/-- The code of a simple type in this model: like `grCode`, except that the
family of `→` and `×` is the constant program `K ⌜B⌝` rather than the code
`⌜B⌝`. (`ℕ` and `box` have no code here; they get the junk tree
`stem (stem △)`.) -/
def gpCode : Tree.Ty → Tree
  | .bool => .leaf
  | .nat => .stem (.stem .leaf)
  | .arr A B => .fork .leaf (.fork (gpCode A) (.fork .leaf (gpCode B)))
  | .prod A B => .fork (.stem .leaf) (.fork (gpCode A) (.fork .leaf (gpCode B)))
  | .box _ => .stem (.stem .leaf)

/-- A dependent product over a constant family is the function space. -/
theorem gpPi_const (A B : PER) : gpPi A (fun _ => B) = A.arrow B := by
  apply grPER_eq
  intro g g'
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨fun _ _ _ => rfl, h⟩

/-- A dependent sum over a constant family is the product. -/
theorem gpSg_const (A B : PER) : gpSg A (fun _ => B) = A.prod B := by
  apply grPER_eq
  intro p q
  constructor
  · intro h
    obtain ⟨-, x, y, x', y', rfl, rfl, hx, hy⟩ := h
    exact ⟨x, y, x', y', rfl, rfl, hx, hy⟩
  · intro h
    obtain ⟨x, y, x', y', rfl, rfl, hx, hy⟩ := h
    exact ⟨fun _ _ _ => rfl, x, y, x', y', rfl, rfl, hx, hy⟩

/-- **Simple types are small codes with their usual meaning** (`Ty.den`). -/
theorem gpCode_dec : ∀ {T : Tree.Ty}, gpSimple T → GpDec none (gpCode T) T.den
  | .bool, _ => .bool
  | .nat, h => False.elim h
  | .box _, h => False.elim h
  | .arr A B, h => by
    have h' : gpSimple A ∧ gpSimple B := h
    have hA := gpCode_dec h'.1
    have hB := gpCode_dec h'.2
    show GpDec none (.fork .leaf (.fork (gpCode A) (.fork .leaf (gpCode B))))
      (A.den.arrow B.den)
    rw [← gpPi_const]
    exact gpDec_piB hA (fun _ _ => gpK_at hB) (fun _ _ _ => rfl)
  | .prod A B, h => by
    have h' : gpSimple A ∧ gpSimple B := h
    have hA := gpCode_dec h'.1
    have hB := gpCode_dec h'.2
    show GpDec none (.fork (.stem .leaf) (.fork (gpCode A) (.fork .leaf (gpCode B))))
      (A.den.prod B.den)
    rw [← gpSg_const]
    exact gpDec_sgB hA (fun _ _ => gpK_at hB) (fun _ _ _ => rfl)

/-- The simple types lie in the universe. -/
theorem gpCode_inU {T : Tree.Ty} (hT : gpSimple T) : gpU.rel (gpCode T) (gpCode T) :=
  ⟨_, gpCode_dec hT, gpCode_dec hT⟩

/-- **Constant simple types agree with `ttCwF`**: over any context, the terms
of the constant type `T` and their equality are the same in this model (type
`K (gpCode T)`) and in `ttCwF` (type `K (grCode T)`). -/
theorem gpTm_simple {T : Tree.Ty} (hT : gpSimple T) (R : PER) (t t' : Tree) :
    gpTmRel R (.fork .leaf (gpCode T)) t t' ↔ grTmRel R (.fork .leaf (grCode T)) t t' := by
  have d : GpDec gpL (gpCode T) T.den := gpDec_lift (gpCode_dec hT)
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain rfl := gpAt_det k1 (gpK_at d)
    refine ⟨grCode T, y, y', Eval.k _ _, Eval.k _ _, e1, e2, ?_⟩
    rw [grEl_code]
    exact hy
  · intro h x x' hx
    obtain ⟨c, u, u', f1, -, f3, f4, hu⟩ := h x x' hx
    obtain rfl := f1.det (Eval.k _ _)
    rw [grEl_code] at hu
    exact ⟨T.den, u, u', gpK_at d, gpK_at d, f3, f4, hu⟩

/-- Extending by a constant simple type gives the same environments in both
models. -/
theorem gpExt_simple {T : Tree.Ty} (hT : gpSimple T) (R : PER) :
    gpExt R (.fork .leaf (gpCode T)) = grSigma R (.fork .leaf (grCode T)) := by
  have d : GpDec gpL (gpCode T) T.den := gpDec_lift (gpCode_dec hT)
  apply grPER_eq
  intro p q
  constructor
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, k1, -, hy⟩ := h
    obtain rfl := gpAt_det k1 (gpK_at d)
    refine ⟨x, y, x', y', rfl, rfl, hx, grCode T, Eval.k _ _, Eval.k _ _, ?_⟩
    rw [grEl_code]
    exact hy
  · intro h
    obtain ⟨x, y, x', y', rfl, rfl, hx, c, e1, -, hy⟩ := h
    obtain rfl := e1.det (Eval.k _ _)
    rw [grEl_code] at hy
    exact ⟨x, y, x', y', _, rfl, rfl, hx, gpK_at d, gpK_at d, hy⟩

/-- A telescope of constant simple types, as a context of this model. -/
def gpTele : List Tree.Ty → Tree
  | [] => .leaf
  | T :: Ts => .fork (gpTele Ts) (.fork .leaf (gpCode T))

/-- The same telescope as a context of `ttCwF`. -/
def gpTeleTT : List Tree.Ty → Tree
  | [] => .leaf
  | T :: Ts => .fork (gpTeleTT Ts) (.fork .leaf (grCode T))

/-- **Telescopes of simple types have the same environments in both models.** -/
theorem gpCtxEl_tele : ∀ {Ts : List Tree.Ty}, (∀ T ∈ Ts, gpSimple T) →
    gpCtxEl (gpTele Ts) = grCtxEl (gpTeleTT Ts)
  | [], _ => rfl
  | T :: Ts, h => by
    show gpExt (gpCtxEl (gpTele Ts)) (.fork .leaf (gpCode T)) =
      grSigma (grCtxEl (gpTeleTT Ts)) (.fork .leaf (grCode T))
    rw [gpCtxEl_tele (fun U hU => h U (by simp [hU]))]
    exact gpExt_simple (h T (by simp)) _

/-- **Substitutions between such telescopes are the same in both models**,
with the same equality. -/
theorem gpSub_simpleCtx {Ts Us : List Tree.Ty} (hTs : ∀ T ∈ Ts, gpSimple T)
    (hUs : ∀ U ∈ Us, gpSimple U) (s s' : Tree) :
    gpModel.rel 1 [gpTele Ts, gpTele Us] s s' ↔ ttCwF.rel 1 [gpTeleTT Ts, gpTeleTT Us] s s' := by
  show ((gpCtxEl (gpTele Ts)).arrow (gpCtxEl (gpTele Us))).rel s s' ↔
    ((grCtxEl (gpTeleTT Ts)).arrow (grCtxEl (gpTeleTT Us))).rel s s'
  rw [gpCtxEl_tele hTs, gpCtxEl_tele hUs]

/-- **Terms of a constant simple type over such a telescope are the same in
both models**, with the same equality. -/
theorem gpTm_simpleCtx {Ts : List Tree.Ty} {T : Tree.Ty} (hTs : ∀ U ∈ Ts, gpSimple U)
    (hT : gpSimple T) (t t' : Tree) :
    gpModel.rel 3 [gpTele Ts, .fork .leaf (gpCode T)] t t' ↔
      ttCwF.rel 3 [gpTeleTT Ts, .fork .leaf (grCode T)] t t' := by
  show gpTmRel (gpCtxEl (gpTele Ts)) (.fork .leaf (gpCode T)) t t' ↔
    grTmRel (grCtxEl (gpTeleTT Ts)) (.fork .leaf (grCode T)) t t'
  rw [gpCtxEl_tele hTs]
  exact gpTm_simple hT _ t t'

/-- Restricted along the inclusion of the CwF fragment, `gpModel` is a model
of `CwF.pres`. -/
theorem gpCwF_isModel :
    (gmModel (gmIdM Examples.CwF.pres) gpModel).IsModel Examples.CwF.pres :=
  gm_isModel Examples.TT.pres_scoped Examples.TT.incl_wf gpModel_isModel

end Gat
end TreeCalculus
