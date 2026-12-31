/-
# A model of the whole type theory, and its consistency

`TT.pres` (`GatTT`) presents a dependent type theory as a GAT: categories
with families with all their axioms, Π, Σ, booleans with dependent
elimination, a Tarski universe `U`/`El` with codes `π`, `σ`, `bool`, and a
sort `Fam` defined by a sort axiom, 73 declarations. This module gives it a
model in sets, the standard model in Lean's types, and derives from it that
the theory is consistent: `◇ ⊢ true = false : Bool` is not derivable.

**The model** (`tsModel : SetModel TsV`). Its values (`TsV`) are
* contexts `con Γ`, a type `Γ : Type` (the environments);
* types `ty Γ A`, a family `A : Γ → Type`;
* terms `tm Γ A t`, a section `t : (γ : Γ) → A γ`;
* substitutions `sub Γ Δ f`, a function `f : Γ → Δ`;
and `junk`, the value of an operation at arguments of the wrong form. Each
value carries its context, and an operation finds what it needs in its
arguments by lookups (`tsTy`, `tsSub`, `tsTmL`) at the contexts given by its
context arguments. The sorts are the evident subsets: `Sub Γ Δ` holds the
functions `Γ → Δ`, `Ty Γ` the families over `Γ`, `Tm Γ A` the sections of `A`,
`Fam Γ A` the families over `Γ.A`. Then `Γ.A = Σ γ, A γ`, `p` and `q` are the
projections, `◇ = PUnit`, `Π A B = fun γ => (x : A γ) → B ⟨γ, x⟩`, `Σ` is the
dependent pair type, `Bool` is Lean's `Bool` and `if` is dependent case
analysis, `U` is the type of codes `TsCode` of `GatTTSemCode` (finite types
closed under `π`, `σ` and `bool`), and `El a = fun γ => tsDecode (a γ)`. Every
type is in `Type`, `U` included, so `El a` is literally a type of the model
and `El (π a b) = Π (El a) (El b)` is an equality of families
(`tsDecode_piDec`). All the other axioms hold by computation: each of the
73 declarations is checked by taking an environment of its context apart one
entry at a time and evaluating both sides (the tactics `ts_intro`, `ts_eval`).

* `TsV`, `tsCon`, `tsTy`, `tsSub`, `tsTmL`, `tsIf`   values and lookups
* `tsOpId` … `tsOpBoolC`, `tsOpTable`, `tsOp`, `tsMem`, `tsModel`   the model
* **`tsModel_isModel`**, `tsModel_isModel'`   **`tsModel` is a model of all of `TT.pres`**,
                                  in sets and as a model with partial equivalence relations
* `tsModel_sound`                  so every derivable judgement holds in it (`gat_sound_of_WF`)
* **`tsConsistent`**              **`¬ Derivable TT.pres (◇ ⊢ true = false : Bool)`**
* `tsU_bool_ne_pi`                 `◇ ⊢ bool = π bool bool : U` is not derivable either
* `tsEv_true`, `tsEv_false`, `tsTrue_ne_false`   the booleans have two distinct elements
* `tsEv_boolCode`, `tsEv_piCode`, `tsEv_elPi`   `U` contains the codes `bool` and
                                  `π bool bool`, and `El (π bool bool)` is `Bool → Bool`
* **`tsEv_polyId`**               the polymorphic identity `λ A. λ x. x` is interpreted as
                                  `fun _ A x => x`, the identity at every code
* `tsEv_idBoolTrue`                `id bool true` and `true` have the same value (by soundness)
* `tsCwF_isModel`                  restricted along the inclusion of the CwF fragment
                                  (`gm_isModel`), it is a model of `CwF.pres`

Not proved here. A model made of programs (types as programs computing
dependent type codes, terms as trees, as `grDCwF` does for the CwF part; one
is built later, in `GatPerModel`): the model here is in Lean's types and its functions are Lean functions, not
trees. Other metatheory of `TT.pres` (normalization, canonicity, decidability
of equality); in particular non-derivability is shown only for judgements that
fail in this one model. The model is not compared with the program models
`grDCwF` and `ttCwF` of the CwF part, which have different carriers.
-/
import TreeCalculus.GatTT
import TreeCalculus.GatTTSemCode
import TreeCalculus.GatMorphModel

namespace TreeCalculus
namespace Gat

/-! ## Values -/

/-- **The values of the set model**: contexts (types of environments), types
over a context (families), terms (sections), substitutions (functions), and
`junk`. -/
inductive TsV : Type 1 where
  | junk
  | con (Γ : Type)
  | ty (Γ : Type) (A : Γ → Type)
  | tm (Γ : Type) (A : Γ → Type) (t : (γ : Γ) → A γ)
  | sub (Γ Δ : Type) (f : Γ → Δ)

instance : Inhabited TsV := ⟨.junk⟩

/-! ## Lookups -/

/-- The type of environments of a context value. -/
def tsCon : TsV → Option Type
  | .con Γ => some Γ
  | _ => none

/-- The family of a type value over `Γ`. -/
noncomputable def tsTy (Γ : Type) (v : TsV) : Option (Γ → Type) :=
  open Classical in if h : ∃ A, v = .ty Γ A then some h.choose else none

/-- The function of a substitution value from `Γ` to `Δ`. -/
noncomputable def tsSub (Γ Δ : Type) (v : TsV) : Option (Γ → Δ) :=
  open Classical in if h : ∃ f, v = .sub Γ Δ f then some h.choose else none

/-- The section of a term value of type `A` over `Γ`. -/
noncomputable def tsTmL (Γ : Type) (A : Γ → Type) (v : TsV) : Option ((γ : Γ) → A γ) :=
  open Classical in if h : ∃ t, v = .tm Γ A t then some h.choose else none

theorem tsCon_con (Γ : Type) : tsCon (.con Γ) = some Γ := rfl

theorem tsTy_ty (Γ : Type) (A : Γ → Type) : tsTy Γ (.ty Γ A) = some A := by
  unfold tsTy
  split
  · rename_i h
    exact congrArg some (eq_of_heq (TsV.ty.inj h.choose_spec).2).symm
  · rename_i h
    exact (h ⟨A, rfl⟩).elim

theorem tsSub_sub (Γ Δ : Type) (f : Γ → Δ) : tsSub Γ Δ (.sub Γ Δ f) = some f := by
  unfold tsSub
  split
  · rename_i h
    exact congrArg some (eq_of_heq (TsV.sub.inj h.choose_spec).2.2).symm
  · rename_i h
    exact (h ⟨f, rfl⟩).elim

theorem tsTmL_tm (Γ : Type) (A : Γ → Type) (t : (γ : Γ) → A γ) :
    tsTmL Γ A (.tm Γ A t) = some t := by
  unfold tsTmL
  split
  · rename_i h
    exact congrArg some (eq_of_heq (TsV.tm.inj h.choose_spec).2.2).symm
  · rename_i h
    exact (h ⟨t, rfl⟩).elim

theorem tsBind_some.{u, w} {α : Type u} {β : Type w} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

theorem tsGetD_some.{u} {α : Type u} (a d : α) : (some a).getD d = a := rfl

/-- Dependent case analysis on the booleans. -/
def tsIf {C : Bool → Type} (ct : C true) (cf : C false) : (b : Bool) → C b
  | true => ct
  | false => cf

/-! ## The model -/

/-- 4: id -/
noncomputable def tsOpId : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.sub Γ Γ fun γ => γ)).getD .junk
  | _ => .junk

/-- 5: u ∘ s -/
noncomputable def tsOpComp : List TsV → TsV
  | [g, d, t, s, u] => ((tsCon g).bind fun Γ => (tsCon d).bind fun Δ => (tsCon t).bind fun Θ =>
    (tsSub Γ Δ s).bind fun f => (tsSub Δ Θ u).bind fun h =>
    some (TsV.sub Γ Θ fun γ => h (f γ))).getD .junk
  | _ => .junk

/-- 9: A[σ] -/
noncomputable def tsOpTySub : List TsV → TsV
  | [g, d, a, s] => ((tsCon g).bind fun Γ => (tsCon d).bind fun Δ =>
    (tsTy Δ a).bind fun A => (tsSub Γ Δ s).bind fun f =>
    some (TsV.ty Γ fun γ => A (f γ))).getD .junk
  | _ => .junk

/-- 12: t[σ] -/
noncomputable def tsOpTmSub : List TsV → TsV
  | [g, d, a, t, s] => ((tsCon g).bind fun Γ => (tsCon d).bind fun Δ =>
    (tsTy Δ a).bind fun A => (tsTmL Δ A t).bind fun u => (tsSub Γ Δ s).bind fun f =>
    some (TsV.tm Γ (fun γ => A (f γ)) fun γ => u (f γ))).getD .junk
  | _ => .junk

/-- 14: Γ.A -/
noncomputable def tsOpExt : List TsV → TsV
  | [g, a] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    some (TsV.con (Sigma A))).getD .junk
  | _ => .junk

/-- 15: p -/
noncomputable def tsOpP : List TsV → TsV
  | [g, a] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    some (TsV.sub (Sigma A) Γ fun x => x.1)).getD .junk
  | _ => .junk

/-- 16: q -/
noncomputable def tsOpQ : List TsV → TsV
  | [g, a] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    some (TsV.tm (Sigma A) (fun x => A x.1) fun x => x.2)).getD .junk
  | _ => .junk

/-- 17: ⟨σ, t⟩ -/
noncomputable def tsOpPair : List TsV → TsV
  | [g, d, a, s, t] => ((tsCon g).bind fun Γ => (tsCon d).bind fun Δ =>
    (tsTy Δ a).bind fun A => (tsSub Γ Δ s).bind fun f =>
    (tsTmL Γ (fun γ => A (f γ)) t).bind fun u =>
    some (TsV.sub Γ (Sigma A) fun γ => ⟨f γ, u γ⟩)).getD .junk
  | _ => .junk

/-- 21: ◇ -/
noncomputable def tsOpEmp : List TsV → TsV
  | [] => TsV.con PUnit
  | _ => .junk

/-- 22: ε -/
noncomputable def tsOpEps : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.sub Γ PUnit fun _ => PUnit.unit)).getD .junk
  | _ => .junk

/-- 26: Π A B -/
noncomputable def tsOpPi : List TsV → TsV
  | [g, a, b] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    some (TsV.ty Γ fun γ => (x : A γ) → B ⟨γ, x⟩)).getD .junk
  | _ => .junk

/-- 27: λ t -/
noncomputable def tsOpLam : List TsV → TsV
  | [g, a, b, t] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B => (tsTmL (Sigma A) B t).bind fun u =>
    some (TsV.tm Γ (fun γ => (x : A γ) → B ⟨γ, x⟩) fun γ x => u ⟨γ, x⟩)).getD .junk
  | _ => .junk

/-- 28: app t -/
noncomputable def tsOpApp : List TsV → TsV
  | [g, a, b, t] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    (tsTmL Γ (fun γ => (x : A γ) → B ⟨γ, x⟩) t).bind fun u =>
    some (TsV.tm (Sigma A) B fun p => u p.1 p.2)).getD .junk
  | _ => .junk

/-- 31: σ↑ -/
noncomputable def tsOpLift : List TsV → TsV
  | [g, d, a, s] => ((tsCon g).bind fun Γ => (tsCon d).bind fun Δ =>
    (tsTy Δ a).bind fun A => (tsSub Γ Δ s).bind fun f =>
    some (TsV.sub (Sigma fun γ => A (f γ)) (Sigma A) fun x => ⟨f x.1, x.2⟩)).getD .junk
  | _ => .junk

/-- 35: ⟨u⟩ -/
noncomputable def tsOpSg : List TsV → TsV
  | [g, a, u] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTmL Γ A u).bind fun x =>
    some (TsV.sub Γ (Sigma A) fun γ => ⟨γ, x γ⟩)).getD .junk
  | _ => .junk

/-- 37: t · u -/
noncomputable def tsOpApl : List TsV → TsV
  | [g, a, b, t, u] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    (tsTmL Γ (fun γ => (x : A γ) → B ⟨γ, x⟩) t).bind fun f => (tsTmL Γ A u).bind fun x =>
    some (TsV.tm Γ (fun γ => B ⟨γ, x γ⟩) fun γ => f γ (x γ))).getD .junk
  | _ => .junk

/-- 39: Σ A B -/
noncomputable def tsOpSgTy : List TsV → TsV
  | [g, a, b] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    some (TsV.ty Γ fun γ => (x : A γ) × B ⟨γ, x⟩)).getD .junk
  | _ => .junk

/-- 40: (x, y) -/
noncomputable def tsOpPr : List TsV → TsV
  | [g, a, b, x, y] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B => (tsTmL Γ A x).bind fun u =>
    (tsTmL Γ (fun γ => B ⟨γ, u γ⟩) y).bind fun w =>
    some (TsV.tm Γ (fun γ => (z : A γ) × B ⟨γ, z⟩) fun γ => ⟨u γ, w γ⟩)).getD .junk
  | _ => .junk

/-- 41: fst -/
noncomputable def tsOpFst : List TsV → TsV
  | [g, a, b, t] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    (tsTmL Γ (fun γ => (z : A γ) × B ⟨γ, z⟩) t).bind fun u =>
    some (TsV.tm Γ A fun γ => (u γ).1)).getD .junk
  | _ => .junk

/-- 42: snd -/
noncomputable def tsOpSnd : List TsV → TsV
  | [g, a, b, t] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTy (Sigma A) b).bind fun B =>
    (tsTmL Γ (fun γ => (z : A γ) × B ⟨γ, z⟩) t).bind fun u =>
    some (TsV.tm Γ (fun γ => B ⟨γ, (u γ).1⟩) fun γ => (u γ).2)).getD .junk
  | _ => .junk

/-- 48: Bool -/
noncomputable def tsOpBool : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.ty Γ fun _ => Bool)).getD .junk
  | _ => .junk

/-- 50: true -/
noncomputable def tsOpTrue : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.tm Γ (fun _ => Bool) fun _ => true)).getD .junk
  | _ => .junk

/-- 51: false -/
noncomputable def tsOpFalse : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.tm Γ (fun _ => Bool) fun _ => false)).getD .junk
  | _ => .junk

/-- 54: if C ct cf b -/
noncomputable def tsOpIf : List TsV → TsV
  | [g, c, ct, cf, b] => ((tsCon g).bind fun Γ =>
    (tsTy (Sigma fun _ : Γ => Bool) c).bind fun C =>
    (tsTmL Γ (fun γ => C ⟨γ, true⟩) ct).bind fun u =>
    (tsTmL Γ (fun γ => C ⟨γ, false⟩) cf).bind fun w =>
    (tsTmL Γ (fun _ => Bool) b).bind fun e =>
    some (TsV.tm Γ (fun γ => C ⟨γ, e γ⟩) fun γ =>
      tsIf (C := fun x => C ⟨γ, x⟩) (u γ) (w γ) (e γ))).getD .junk
  | _ => .junk

/-- 58: U -/
noncomputable def tsOpU : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.ty Γ fun _ => TsCode)).getD .junk
  | _ => .junk

/-- 60: El a -/
noncomputable def tsOpEl : List TsV → TsV
  | [g, a] => ((tsCon g).bind fun Γ => (tsTmL Γ (fun _ => TsCode) a).bind fun c =>
    some (TsV.ty Γ fun γ => tsDecode (c γ))).getD .junk
  | _ => .junk

/-- 62: π a b -/
noncomputable def tsOpPiC : List TsV → TsV
  | [g, a, b] => ((tsCon g).bind fun Γ => (tsTmL Γ (fun _ => TsCode) a).bind fun c =>
    (tsTmL (Sigma fun γ => tsDecode (c γ)) (fun _ => TsCode) b).bind fun e =>
    some (TsV.tm Γ (fun _ => TsCode) fun γ =>
      TsCode.pi (c γ) fun i => e ⟨γ, tsDec (c γ) i⟩)).getD .junk
  | _ => .junk

/-- 65: σ a b -/
noncomputable def tsOpSgC : List TsV → TsV
  | [g, a, b] => ((tsCon g).bind fun Γ => (tsTmL Γ (fun _ => TsCode) a).bind fun c =>
    (tsTmL (Sigma fun γ => tsDecode (c γ)) (fun _ => TsCode) b).bind fun e =>
    some (TsV.tm Γ (fun _ => TsCode) fun γ =>
      TsCode.sg (c γ) fun i => e ⟨γ, tsDec (c γ) i⟩)).getD .junk
  | _ => .junk

/-- 68: bool -/
noncomputable def tsOpBoolC : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ =>
    some (TsV.tm Γ (fun _ => TsCode) fun _ => TsCode.bool)).getD .junk
  | _ => .junk

/-- The operation that is not one. -/
def tsOpZ : List TsV → TsV := fun _ => .junk

/-- The operations, by position. -/
noncomputable def tsOpTable : List (List TsV → TsV) :=
  [tsOpZ, tsOpZ, tsOpZ, tsOpZ, tsOpId, tsOpComp, tsOpZ, tsOpZ,
   tsOpZ, tsOpTySub, tsOpZ, tsOpZ, tsOpTmSub, tsOpZ, tsOpExt, tsOpP,
   tsOpQ, tsOpPair, tsOpZ, tsOpZ, tsOpZ, tsOpEmp, tsOpEps, tsOpZ,
   tsOpZ, tsOpZ, tsOpPi, tsOpLam, tsOpApp, tsOpZ, tsOpZ, tsOpLift,
   tsOpZ, tsOpZ, tsOpZ, tsOpSg, tsOpZ, tsOpApl, tsOpZ, tsOpSgTy,
   tsOpPr, tsOpFst, tsOpSnd, tsOpZ, tsOpZ, tsOpZ, tsOpZ, tsOpZ,
   tsOpBool, tsOpZ, tsOpTrue, tsOpFalse, tsOpZ, tsOpZ, tsOpIf, tsOpZ,
   tsOpZ, tsOpZ, tsOpU, tsOpZ, tsOpEl, tsOpZ, tsOpPiC, tsOpZ,
   tsOpZ, tsOpSgC, tsOpZ, tsOpZ, tsOpBoolC]

/-- **The operations of the model**, at the positions of `TT.pres`; the
arguments are those of the declaration's context, in order. -/
noncomputable def tsOp (k : Nat) (as : List TsV) : TsV := (tsOpTable.getD k tsOpZ) as

theorem tsOp_4 (as : List TsV) : tsOp 4 as = tsOpId as := rfl
theorem tsOp_5 (as : List TsV) : tsOp 5 as = tsOpComp as := rfl
theorem tsOp_9 (as : List TsV) : tsOp 9 as = tsOpTySub as := rfl
theorem tsOp_12 (as : List TsV) : tsOp 12 as = tsOpTmSub as := rfl
theorem tsOp_14 (as : List TsV) : tsOp 14 as = tsOpExt as := rfl
theorem tsOp_15 (as : List TsV) : tsOp 15 as = tsOpP as := rfl
theorem tsOp_16 (as : List TsV) : tsOp 16 as = tsOpQ as := rfl
theorem tsOp_17 (as : List TsV) : tsOp 17 as = tsOpPair as := rfl
theorem tsOp_21 (as : List TsV) : tsOp 21 as = tsOpEmp as := rfl
theorem tsOp_22 (as : List TsV) : tsOp 22 as = tsOpEps as := rfl
theorem tsOp_26 (as : List TsV) : tsOp 26 as = tsOpPi as := rfl
theorem tsOp_27 (as : List TsV) : tsOp 27 as = tsOpLam as := rfl
theorem tsOp_28 (as : List TsV) : tsOp 28 as = tsOpApp as := rfl
theorem tsOp_31 (as : List TsV) : tsOp 31 as = tsOpLift as := rfl
theorem tsOp_35 (as : List TsV) : tsOp 35 as = tsOpSg as := rfl
theorem tsOp_37 (as : List TsV) : tsOp 37 as = tsOpApl as := rfl
theorem tsOp_39 (as : List TsV) : tsOp 39 as = tsOpSgTy as := rfl
theorem tsOp_40 (as : List TsV) : tsOp 40 as = tsOpPr as := rfl
theorem tsOp_41 (as : List TsV) : tsOp 41 as = tsOpFst as := rfl
theorem tsOp_42 (as : List TsV) : tsOp 42 as = tsOpSnd as := rfl
theorem tsOp_48 (as : List TsV) : tsOp 48 as = tsOpBool as := rfl
theorem tsOp_50 (as : List TsV) : tsOp 50 as = tsOpTrue as := rfl
theorem tsOp_51 (as : List TsV) : tsOp 51 as = tsOpFalse as := rfl
theorem tsOp_54 (as : List TsV) : tsOp 54 as = tsOpIf as := rfl
theorem tsOp_58 (as : List TsV) : tsOp 58 as = tsOpU as := rfl
theorem tsOp_60 (as : List TsV) : tsOp 60 as = tsOpEl as := rfl
theorem tsOp_62 (as : List TsV) : tsOp 62 as = tsOpPiC as := rfl
theorem tsOp_65 (as : List TsV) : tsOp 65 as = tsOpSgC as := rfl
theorem tsOp_68 (as : List TsV) : tsOp 68 as = tsOpBoolC as := rfl

/-- `Con`. -/
def tsMemCon : List TsV → TsV → Prop
  | [], x => ∃ Γ, x = .con Γ
  | _, _ => False

/-- `Sub Γ Δ`. -/
def tsMemSub : List TsV → TsV → Prop
  | [g, d], x => ∃ Γ, g = .con Γ ∧ ∃ Δ, d = .con Δ ∧ ∃ f, x = .sub Γ Δ f
  | _, _ => False

/-- `Ty Γ`. -/
def tsMemTy : List TsV → TsV → Prop
  | [g], x => ∃ Γ, g = .con Γ ∧ ∃ A, x = .ty Γ A
  | _, _ => False

/-- `Tm Γ A`. -/
def tsMemTm : List TsV → TsV → Prop
  | [g, a], x => ∃ Γ, g = .con Γ ∧ ∃ A, a = .ty Γ A ∧ ∃ t, x = .tm Γ A t
  | _, _ => False

/-- `Fam Γ A`: the types over `Γ.A`. -/
def tsMemFam : List TsV → TsV → Prop
  | [g, a], x => ∃ Γ, tsOp 14 [g, a] = .con Γ ∧ ∃ A, x = .ty Γ A
  | _, _ => False

/-- **The sorts of the model**: `Con` (0), `Sub Γ Δ` (1), `Ty Γ` (2),
`Tm Γ A` (3) and `Fam Γ A` (71), as subsets of `TsV`. -/
def tsMem (S : Nat) : List TsV → TsV → Prop :=
  if S = 0 then tsMemCon else if S = 1 then tsMemSub else if S = 2 then tsMemTy
  else if S = 3 then tsMemTm else if S = 71 then tsMemFam else fun _ _ => False

theorem tsMem_0 : tsMem 0 = tsMemCon := rfl
theorem tsMem_1 : tsMem 1 = tsMemSub := rfl
theorem tsMem_2 : tsMem 2 = tsMemTy := rfl
theorem tsMem_3 : tsMem 3 = tsMemTm := rfl
theorem tsMem_71 : tsMem 71 = tsMemFam := rfl

/-- **The standard model of the type theory**, in Lean's types. -/
noncomputable def tsModel : SetModel TsV := ⟨tsMem, tsOp⟩

theorem tsModel_mem : tsModel.mem = tsMem := rfl
theorem tsModel_op : tsModel.toModel.op = tsOp := rfl
theorem tsModel_op' : tsModel.op = tsOp := rfl

theorem tsArgsIn_cons (A : Srt) (Δ : Ctx) (η xs : List TsV) :
    tsModel.argsIn (A :: Δ) η xs ↔
      ∃ x xs', xs = x :: xs' ∧ tsModel.inSort A η x ∧ tsModel.argsIn Δ η xs' := by
  cases xs with
  | nil => simp [SetModel.argsIn]
  | cons x xs =>
    show (tsModel.inSort A η x ∧ tsModel.argsIn Δ η xs) ↔ _
    constructor
    · intro h
      exact ⟨x, xs, rfl, h⟩
    · rintro ⟨y, ys, h, h'⟩
      cases h
      exact h'

theorem tsArgsIn_nil (η xs : List TsV) : tsModel.argsIn [] η xs ↔ xs = [] := by
  cases xs <;> simp [SetModel.argsIn]

/-! ## Checking the declarations -/

/-- Unfold the syntax of `TT.pres`, evaluate in the model, and compute the
operations. -/
macro "ts_eval" : tactic => `(tactic| simp only [Nat.reduceAdd, SetModel.inSort, SetModel.ev,
  tsModel_mem, tsModel_op, tsModel_op', Model.ev_op, Model.ev_var, Model.evL_cons, Model.evL_nil,
  List.getD_cons_zero, List.getD_cons_succ, tsOp_4, tsOp_5, tsOp_9, tsOp_12, tsOp_14, tsOp_15,
  tsOp_16, tsOp_17, tsOp_21, tsOp_22, tsOp_26, tsOp_27, tsOp_28, tsOp_31, tsOp_35, tsOp_37,
  tsOp_39, tsOp_40, tsOp_41, tsOp_42, tsOp_48, tsOp_50, tsOp_51, tsOp_54, tsOp_58, tsOp_60,
  tsOp_62, tsOp_65, tsOp_68, tsOpId, tsOpComp, tsOpTySub, tsOpTmSub, tsOpExt, tsOpP, tsOpQ,
  tsOpPair, tsOpEmp, tsOpEps, tsOpPi, tsOpLam, tsOpApp, tsOpLift, tsOpSg, tsOpApl, tsOpSgTy,
  tsOpPr, tsOpFst, tsOpSnd, tsOpBool, tsOpTrue, tsOpFalse, tsOpIf, tsOpU, tsOpEl, tsOpPiC,
  tsOpSgC, tsOpBoolC, tsCon_con, tsTy_ty, tsSub_sub, tsTmL_tm, tsBind_some, tsGetD_some,
  Examples.CwF.Con, Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS,
  Examples.CwF.compS, Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS,
  Examples.CwF.qS, Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy,
  Examples.TT.lamTm, Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm,
  Examples.TT.sgTy, Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy,
  Examples.TT.trueTm, Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy,
  Examples.TT.piCode, Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS, Examples.TT.e01,
  Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4, Examples.TT.boolE, Examples.TT.sgB,
  Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU, Examples.TT.cLift, Examples.TT.cAt])

/-- The same, in a hypothesis, followed by the full simplifier (which resolves
the equations between context and type values). -/
macro "ts_hyp " h:ident : tactic => `(tactic| simp [SetModel.inSort, SetModel.ev, tsModel_mem,
  tsModel_op, tsModel_op', tsMem_0, tsMem_1, tsMem_2, tsMem_3, tsMem_71, tsMemCon, tsMemSub,
  tsMemTy, tsMemTm, tsMemFam, tsOp_4, tsOp_5, tsOp_9, tsOp_12, tsOp_14, tsOp_15, tsOp_16, tsOp_17,
  tsOp_21, tsOp_22, tsOp_26, tsOp_27, tsOp_28, tsOp_31, tsOp_35, tsOp_37, tsOp_39, tsOp_40,
  tsOp_41, tsOp_42, tsOp_48, tsOp_50, tsOp_51, tsOp_54, tsOp_58, tsOp_60, tsOp_62, tsOp_65,
  tsOp_68, tsOpId, tsOpComp, tsOpTySub, tsOpTmSub, tsOpExt, tsOpP, tsOpQ, tsOpPair, tsOpEmp,
  tsOpEps, tsOpPi, tsOpLam, tsOpApp, tsOpLift, tsOpSg, tsOpApl, tsOpSgTy, tsOpPr, tsOpFst,
  tsOpSnd, tsOpBool, tsOpTrue, tsOpFalse, tsOpIf, tsOpU, tsOpEl, tsOpPiC, tsOpSgC, tsOpBoolC,
  tsCon_con, tsTy_ty, tsSub_sub, tsTmL_tm, tsBind_some, tsGetD_some, Examples.CwF.Con,
  Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS,
  Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS,
  Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy, Examples.TT.lamTm,
  Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm, Examples.TT.sgTy,
  Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy, Examples.TT.trueTm,
  Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy, Examples.TT.piCode,
  Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS, Examples.TT.e01, Examples.TT.aSig3,
  Examples.TT.aSig4, Examples.TT.bLift4, Examples.TT.boolE, Examples.TT.sgB, Examples.TT.elE,
  Examples.TT.aSigU, Examples.TT.bLiftU, Examples.TT.cLift, Examples.TT.cAt]
  at $h:ident)

/-- Introduce an environment of a declaration's context and take it apart,
one entry at a time: each entry, once the earlier ones are known, is a
context, type, term or substitution value of the expected form. -/
macro "ts_intro" : tactic => `(tactic| (
  intro ρ h
  simp only [SetModel.inCtx, Examples.CwF.pairCtx, Examples.TT.piCtx, Examples.TT.liftCtx,
    Examples.TT.subCtx, Examples.TT.codeCtx, Examples.TT.codeSubCtx, Examples.TT.ifCtx4,
    Examples.TT.ifCtx, Examples.TT.ifSubCtx, List.cons_append, List.nil_append] at h
  repeat (
    rw [tsArgsIn_cons] at h
    obtain ⟨_, _, he, hx, h⟩ := h
    subst he
    ts_hyp hx
    obtain ⟨_, he⟩ := hx
    subst he)
  rw [tsArgsIn_nil] at h
  subst h))

/-- Close a membership goal `tsMem S as x` whose arguments are computed. -/
macro "ts_close" : tactic => `(tactic| (
  simp only [tsMem_0, tsMem_1, tsMem_2, tsMem_3, tsMemCon, tsMemSub, tsMemTy, tsMemTm]
  first
    | exact ⟨_, rfl, _, rfl, _, rfl⟩
    | exact ⟨_, rfl, _, rfl⟩
    | exact ⟨_, rfl⟩))

/-- An operation declaration. -/
macro "ts_op" : tactic => `(tactic| (ts_intro; ts_eval; ts_close))

/-- An axiom whose two sides compute to the same value. -/
macro "ts_ax" : tactic =>
  `(tactic| (ts_intro; ts_eval; exact ⟨by ts_close, by first | rfl | trivial⟩))

/-- `El (π a b) = Π (El a) (El b)` in the model. -/
theorem tsElPi (Γ : Type) (a : Γ → TsCode) (b : (Sigma fun γ => tsDecode (a γ)) → TsCode) :
    TsV.ty Γ (fun γ => tsDecode (.pi (a γ) fun i => b ⟨γ, tsDec (a γ) i⟩)) =
      TsV.ty Γ (fun γ => (x : tsDecode (a γ)) → tsDecode (b ⟨γ, x⟩)) :=
  congrArg (TsV.ty Γ) (funext fun γ => tsDecode_piDec (a γ) fun x => b ⟨γ, x⟩)

/-- `El (σ a b) = Σ (El a) (El b)` in the model. -/
theorem tsElSg (Γ : Type) (a : Γ → TsCode) (b : (Sigma fun γ => tsDecode (a γ)) → TsCode) :
    TsV.ty Γ (fun γ => tsDecode (.sg (a γ) fun i => b ⟨γ, tsDec (a γ) i⟩)) =
      TsV.ty Γ (fun γ => (x : tsDecode (a γ)) × tsDecode (b ⟨γ, x⟩)) :=
  congrArg (TsV.ty Γ) (funext fun γ => tsDecode_sgDec (a γ) fun x => b ⟨γ, x⟩)

set_option maxHeartbeats 4000000 in
/-- **The standard model satisfies all 73 declarations of the type theory.** -/
theorem tsModel_isModel : tsModel.IsModel Examples.TT.pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | (cases hk)
    | (simp [Examples.TT.pres, Examples.CwF.pres, Examples.TT.extra, Examples.TT.extraCwF,
        Examples.TT.extraTT] at hk)
  · trivial   -- 0  Con
  · trivial   -- 1  Sub
  · trivial   -- 2  Ty
  · trivial   -- 3  Tm
  · ts_op     -- 4  id
  · ts_op     -- 5  ∘
  · ts_ax     -- 6
  · ts_ax     -- 7
  · ts_ax     -- 8
  · ts_op     -- 9  A[σ]
  · ts_ax     -- 10
  · ts_ax     -- 11
  · ts_op     -- 12 t[σ]
  · ts_ax     -- 13
  · ts_op     -- 14 Γ.A
  · ts_op     -- 15 p
  · ts_op     -- 16 q
  · ts_op     -- 17 ⟨σ, t⟩
  · ts_ax     -- 18
  · ts_ax     -- 19
  · ts_ax     -- 20
  · ts_op     -- 21 ◇
  · ts_op     -- 22 ε
  · ts_ax     -- 23 σ = ε
  · ts_ax     -- 24
  · ts_ax     -- 25
  · ts_op     -- 26 Π
  · ts_op     -- 27 λ
  · ts_op     -- 28 app
  · ts_ax     -- 29 β
  · ts_ax     -- 30 η
  · ts_op     -- 31 σ↑
  · ts_ax     -- 32
  · ts_ax     -- 33
  · ts_ax     -- 34
  · ts_op     -- 35 ⟨u⟩
  · ts_ax     -- 36
  · ts_op     -- 37 t · u
  · ts_ax     -- 38
  · ts_op     -- 39 Σ
  · ts_op     -- 40 (x, y)
  · ts_op     -- 41 fst
  · ts_op     -- 42 snd
  · ts_ax     -- 43
  · ts_ax     -- 44
  · ts_ax     -- 45
  · ts_ax     -- 46
  · ts_ax     -- 47
  · ts_op     -- 48 Bool
  · ts_ax     -- 49
  · ts_op     -- 50 true
  · ts_op     -- 51 false
  · ts_ax     -- 52
  · ts_ax     -- 53
  · ts_op     -- 54 if
  · ts_ax     -- 55
  · ts_ax     -- 56
  · ts_ax     -- 57
  · ts_op     -- 58 U
  · ts_ax     -- 59
  · ts_op     -- 60 El
  · ts_ax     -- 61
  · ts_op     -- 62 π
  · ts_intro; ts_eval; exact ⟨by ts_close, tsElPi _ _ _⟩   -- 63 El (π a b)
  · ts_ax     -- 64
  · ts_op     -- 65 σ
  · ts_intro; ts_eval; exact ⟨by ts_close, tsElSg _ _ _⟩   -- 66 El (σ a b)
  · ts_ax     -- 67
  · ts_op     -- 68 bool
  · ts_ax     -- 69
  · ts_ax     -- 70
  · trivial   -- 71 Fam
  · intro ρ _ x; exact Iff.rfl   -- 72 Fam Γ A = Ty (Γ.A)

/-- The standard model as a model with partial equivalence relations
(equality on each subset). -/
theorem tsModel_isModel' : tsModel.toModel.IsModel Examples.TT.pres :=
  SetModel.toModel_isModel tsModel_isModel

/-- Every judgement derivable in the type theory holds in the standard model. -/
theorem tsModel_sound {J : Judgement} (h : Derivable Examples.TT.pres J) : tsModel.Holds J :=
  SetModel.gat_sound_of_WF Examples.TT.pres_wf tsModel_isModel h

/-! ## Consistency and non-degeneracy -/

section
open Examples.TT

theorem tsEv_true : tsModel.ev [] (trueTm emp) = .tm PUnit (fun _ => Bool) fun _ => true := by
  ts_eval

theorem tsEv_false : tsModel.ev [] (falseTm emp) = .tm PUnit (fun _ => Bool) fun _ => false := by
  ts_eval

/-- **The booleans of the model have two distinct elements.** -/
theorem tsTrue_ne_false : tsModel.ev [] (trueTm emp) ≠ tsModel.ev [] (falseTm emp) := by
  rw [tsEv_true, tsEv_false]
  intro h
  have := congrFun (eq_of_heq (TsV.tm.inj h).2.2) PUnit.unit
  exact Bool.noConfusion this

/-- **Consistency of the type theory**: `◇ ⊢ true = false : Bool` is not
derivable from `TT.pres`. -/
theorem tsConsistent : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  exact tsTrue_ne_false ((tsModel_sound h [] trivial).2)

theorem tsEv_boolCode :
    tsModel.ev [] (boolCode emp) = .tm PUnit (fun _ => TsCode) fun _ => .bool := by
  ts_eval

end

/-- The code `π bool bool` (the family is the code `bool` over `◇.El bool`). -/
def tsPiBoolBool : Tm :=
  Examples.TT.piCode Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp)
    (Examples.TT.boolCode (Examples.TT.elE Examples.TT.emp (Examples.TT.boolCode Examples.TT.emp)))

theorem tsEv_piCode :
    tsModel.ev [] tsPiBoolBool = .tm PUnit (fun _ => TsCode) fun _ => .pi .bool fun _ => .bool := by
  simp only [tsPiBoolBool]
  ts_eval

/-- `El (π bool bool)` is `Bool → Bool`. -/
theorem tsEv_elPi :
    tsModel.ev [] (Examples.TT.elTy Examples.TT.emp tsPiBoolBool) =
      .ty PUnit fun _ => Bool → Bool := by
  simp only [tsPiBoolBool]
  ts_eval
  all_goals rfl

/-- `◇ ⊢ bool = π bool bool : U` is not derivable either: the universe of the
model distinguishes the two codes. -/
theorem tsU_bool_ne_pi : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.boolCode Examples.TT.emp) tsPiBoolBool
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.u0)) := by
  intro h
  have H := (tsModel_sound h [] trivial).2
  rw [tsEv_boolCode, tsEv_piCode] at H
  have := congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit
  exact TsCode.noConfusion this

/-- **The polymorphic identity is the identity**: `λ A. λ x. x` is interpreted
as the section `fun _ A x => x` of `(A : TsCode) → El A → El A`. -/
theorem tsEv_polyId : tsModel.ev [] Examples.TT.polyId =
    .tm PUnit (fun _ => (A : TsCode) → tsDecode A → tsDecode A) fun _ _ x => x := by
  simp only [Examples.TT.polyId, Examples.TT.u0, Examples.TT.g1, Examples.TT.q1, Examples.TT.e1,
    Examples.TT.g2, Examples.TT.e1p, Examples.TT.idInner]
  ts_eval
  all_goals rfl

/-- The β-instance `id bool true = true` checked in `GatTT` holds in the model:
the polymorphic identity at the code `bool`, applied to `true`, is `true`. -/
theorem tsEv_idBoolTrue :
    tsModel.ev [] (Examples.TT.aplTm Examples.TT.emp Examples.TT.bool0 Examples.TT.bool1
      Examples.TT.idAtBool (Examples.TT.trueTm Examples.TT.emp)) =
      tsModel.ev [] (Examples.TT.trueTm Examples.TT.emp) :=
  (tsModel_sound (check_sound _ Examples.TT.idBoolTrue_check) [] trivial).2

/-! ## Restriction to the CwF fragment -/

/-- Restricted along the inclusion of the CwF fragment, a well-formed theory
morphism (`TT.incl_wf`), the standard model is a model of `CwF.pres`. -/
theorem tsCwF_isModel :
    (gmModel (gmIdM Examples.CwF.pres) tsModel.toModel).IsModel Examples.CwF.pres :=
  gm_isModel Examples.TT.pres_scoped Examples.TT.incl_wf tsModel_isModel'

end Gat
end TreeCalculus
