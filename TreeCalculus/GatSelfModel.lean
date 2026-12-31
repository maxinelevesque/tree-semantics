/-
# The self-describing loop, stage 1: a model of ℕ and identity types

`giPres` (`GatSelf`) is the type theory `TT.pres` with natural numbers and
identity types, 90 declarations. This module extends the standard set model
`tsModel` of `TT.pres` (`GatTTSem`, types are Lean types) to the seventeen new
declarations and proves that the result is a model of `giPres`; so the
extension is consistent, and the natural numbers and paths of the theory
mean what they should.

**The model** (`giModel : SetModel TsV`). The same values and sorts as
`tsModel` (no new sort), and the same operations below position 73. The new
operations: `ℕ` is the constant family `Nat`, `0` and `succ` are Lean's,
`natrec C cz cs n` is the section `γ ↦ Nat.rec (cz γ) (fun m c => cs ⟨⟨γ, m⟩, c⟩) (n γ)`
of `γ ↦ C ⟨γ, n γ⟩`; `Id A a b` is the family `γ ↦ PLift (a γ = b γ)` (so a
type in `Type`, inhabited exactly when `a γ = b γ`), `refl` is
`⟨rfl⟩`, and `J C d b e` is `γ ↦ giJElim (d γ) (b γ) (e γ)`, path induction on
Lean's equality (`giJElim`). Every new declaration is checked by taking an
environment of its context apart and evaluating both sides (`gi_intro`,
`gi_eval`), as `GatTTSem` does; the 73 declarations of `TT.pres` are moved
from `tsModel_isModel` along the symbols they use (`ggRen_declHolds`).

* `giEqT`, `giJElim`             paths `PLift (a = b)` and path induction on them
* `giOpNat`, `giOpZero`, `giOpSucc`, `giOpRec`, `giOpId`, `giOpRefl`, `giOpJ`, `giOp`,
  **`giModel`**                   the model: `tsModel` below 73, the new operations above
* `giSetDecl_of_toModel`         a declaration that holds in `N.toModel` holds in `N`
* `giExtra_holds`, **`giModel_isModel`**   **`giModel` is a model of all 90 declarations**
* `giModel_sound`                every judgement derivable in `giPres` holds in it
* **`giConsistent`**             `◇ ⊢ true = false : Bool` is not derivable in `giPres`
* **`giZero_ne_one`**            `◇ ⊢ 0 = 1 : ℕ` is not derivable
* **`giId01_empty`**             no closed term `t` has `◇ ⊢ t : Id ℕ 0 1`
* `giEv_num`                     the numeral `succⁿ 0` is interpreted as `n`
* `giTT_isModel`                 restricted along `TT.pres ⊆ giPres`, it is a model of
                                 `TT.pres` (`gm_isModel`)

Not proved here. The model is in Lean's types (it is `tsModel` extended), not
made of programs: there is no program model of `ℕ` or `Id` (`gpModel` of
`GatPerModel` is not extended). Being a set model, it validates the
uniqueness of identity proofs and function extensionality on its own
families, so it shows that neither is refuted, not that either is derivable.
Non-derivability is shown only for judgements that fail in this one model.
-/
import TreeCalculus.GatSelf
import TreeCalculus.GatTTSem
import TreeCalculus.GatMigPush

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The new operations -/

/-- The paths from `a` to `b`, `PLift (a = b)`, as a type (named, so that the
simplifier does not rewrite `a = a` inside it). -/
abbrev giEqT {A : Type} (a b : A) : Type := PLift (a = b)

/-- **Path induction** for `PLift (a = b)`: a motive over the paths from `a`,
its value at `refl`, and the value at any path. It computes on `⟨rfl⟩`. -/
def giJElim {A : Type} {a : A} {C : (b : A) → PLift (a = b) → Type} (d : C a ⟨rfl⟩)
    (b : A) (h : PLift (a = b)) : C b h :=
  @Eq.rec A a (fun b e => C b ⟨e⟩) d b h.down

/-- 73: ℕ -/
noncomputable def giOpNat : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.ty Γ fun _ => Nat)).getD .junk
  | _ => .junk

/-- 75: 0 -/
noncomputable def giOpZero : List TsV → TsV
  | [g] => ((tsCon g).bind fun Γ => some (TsV.tm Γ (fun _ => Nat) fun _ => 0)).getD .junk
  | _ => .junk

/-- 76: succ -/
noncomputable def giOpSucc : List TsV → TsV
  | [g, n] => ((tsCon g).bind fun Γ => (tsTmL Γ (fun _ => Nat) n).bind fun u =>
    some (TsV.tm Γ (fun _ => Nat) fun γ => u γ + 1)).getD .junk
  | _ => .junk

/-- 79: natrec C cz cs n -/
noncomputable def giOpRec : List TsV → TsV
  | [g, c, cz, cs, n] => ((tsCon g).bind fun Γ =>
    (tsTy (Sigma fun _ : Γ => Nat) c).bind fun C =>
    (tsTmL Γ (fun γ => C ⟨γ, 0⟩) cz).bind fun z =>
    (tsTmL (Sigma C) (fun x => C ⟨x.1.1, x.1.2 + 1⟩) cs).bind fun s =>
    (tsTmL Γ (fun _ => Nat) n).bind fun e =>
    some (TsV.tm Γ (fun γ => C ⟨γ, e γ⟩) fun γ =>
      Nat.rec (motive := fun m => C ⟨γ, m⟩) (z γ) (fun m r => s ⟨⟨γ, m⟩, r⟩) (e γ))).getD .junk
  | _ => .junk

/-- 83: Id A x y -/
noncomputable def giOpId : List TsV → TsV
  | [g, a, x, y] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTmL Γ A x).bind fun u => (tsTmL Γ A y).bind fun w =>
    some (TsV.ty Γ fun γ => giEqT (u γ) (w γ))).getD .junk
  | _ => .junk

/-- 85: refl x -/
noncomputable def giOpRefl : List TsV → TsV
  | [g, a, x] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTmL Γ A x).bind fun u =>
    some (TsV.tm Γ (fun γ => giEqT (u γ) (u γ)) fun _ => ⟨rfl⟩)).getD .junk
  | _ => .junk

/-- 87: J C d y e -/
noncomputable def giOpJ : List TsV → TsV
  | [g, a, x, c, d, y, e] => ((tsCon g).bind fun Γ => (tsTy Γ a).bind fun A =>
    (tsTmL Γ A x).bind fun u =>
    (tsTy (Sigma fun p : Sigma A => giEqT (u p.1) p.2) c).bind fun C =>
    (tsTmL Γ (fun γ => C ⟨⟨γ, u γ⟩, ⟨rfl⟩⟩) d).bind fun dd =>
    (tsTmL Γ A y).bind fun w =>
    (tsTmL Γ (fun γ => giEqT (u γ) (w γ)) e).bind fun ee =>
    some (TsV.tm Γ (fun γ => C ⟨⟨γ, w γ⟩, ee γ⟩) fun γ =>
      giJElim (C := fun b h => C ⟨⟨γ, b⟩, h⟩) (dd γ) (w γ) (ee γ))).getD .junk
  | _ => .junk

/-- The new operations, at `73 + k`. -/
noncomputable def giOpX (k : Nat) (as : List TsV) : TsV :=
  match k with
  | 0 => giOpNat as
  | 2 => giOpZero as
  | 3 => giOpSucc as
  | 6 => giOpRec as
  | 10 => giOpId as
  | 12 => giOpRefl as
  | 14 => giOpJ as
  | _ => .junk

/-- **The operations of the model**: those of `tsModel` below 73, the new ones
above. -/
noncomputable def giOp (k : Nat) (as : List TsV) : TsV :=
  if k < 73 then tsOp k as else giOpX (k - 73) as

/-- **The standard model of the type theory with ℕ and identity types.** -/
noncomputable def giModel : SetModel TsV := ⟨tsMem, giOp⟩

theorem giModel_mem : giModel.mem = tsMem := rfl
theorem giModel_op : giModel.toModel.op = giOp := rfl
theorem giModel_op' : giModel.op = giOp := rfl

theorem giOp_4 (as : List TsV) : giOp 4 as = tsOpId as := rfl
theorem giOp_5 (as : List TsV) : giOp 5 as = tsOpComp as := rfl
theorem giOp_9 (as : List TsV) : giOp 9 as = tsOpTySub as := rfl
theorem giOp_12 (as : List TsV) : giOp 12 as = tsOpTmSub as := rfl
theorem giOp_14 (as : List TsV) : giOp 14 as = tsOpExt as := rfl
theorem giOp_15 (as : List TsV) : giOp 15 as = tsOpP as := rfl
theorem giOp_16 (as : List TsV) : giOp 16 as = tsOpQ as := rfl
theorem giOp_17 (as : List TsV) : giOp 17 as = tsOpPair as := rfl
theorem giOp_21 (as : List TsV) : giOp 21 as = tsOpEmp as := rfl
theorem giOp_22 (as : List TsV) : giOp 22 as = tsOpEps as := rfl
theorem giOp_26 (as : List TsV) : giOp 26 as = tsOpPi as := rfl
theorem giOp_27 (as : List TsV) : giOp 27 as = tsOpLam as := rfl
theorem giOp_28 (as : List TsV) : giOp 28 as = tsOpApp as := rfl
theorem giOp_31 (as : List TsV) : giOp 31 as = tsOpLift as := rfl
theorem giOp_35 (as : List TsV) : giOp 35 as = tsOpSg as := rfl
theorem giOp_37 (as : List TsV) : giOp 37 as = tsOpApl as := rfl
theorem giOp_39 (as : List TsV) : giOp 39 as = tsOpSgTy as := rfl
theorem giOp_40 (as : List TsV) : giOp 40 as = tsOpPr as := rfl
theorem giOp_41 (as : List TsV) : giOp 41 as = tsOpFst as := rfl
theorem giOp_42 (as : List TsV) : giOp 42 as = tsOpSnd as := rfl
theorem giOp_48 (as : List TsV) : giOp 48 as = tsOpBool as := rfl
theorem giOp_50 (as : List TsV) : giOp 50 as = tsOpTrue as := rfl
theorem giOp_51 (as : List TsV) : giOp 51 as = tsOpFalse as := rfl
theorem giOp_54 (as : List TsV) : giOp 54 as = tsOpIf as := rfl
theorem giOp_58 (as : List TsV) : giOp 58 as = tsOpU as := rfl
theorem giOp_60 (as : List TsV) : giOp 60 as = tsOpEl as := rfl
theorem giOp_62 (as : List TsV) : giOp 62 as = tsOpPiC as := rfl
theorem giOp_65 (as : List TsV) : giOp 65 as = tsOpSgC as := rfl
theorem giOp_68 (as : List TsV) : giOp 68 as = tsOpBoolC as := rfl
theorem giOp_73 (as : List TsV) : giOp 73 as = giOpNat as := rfl
theorem giOp_75 (as : List TsV) : giOp 75 as = giOpZero as := rfl
theorem giOp_76 (as : List TsV) : giOp 76 as = giOpSucc as := rfl
theorem giOp_79 (as : List TsV) : giOp 79 as = giOpRec as := rfl
theorem giOp_83 (as : List TsV) : giOp 83 as = giOpId as := rfl
theorem giOp_85 (as : List TsV) : giOp 85 as = giOpRefl as := rfl
theorem giOp_87 (as : List TsV) : giOp 87 as = giOpJ as := rfl

theorem giArgsIn_cons (A : Srt) (Δ : Ctx) (η xs : List TsV) :
    giModel.argsIn (A :: Δ) η xs ↔
      ∃ x xs', xs = x :: xs' ∧ giModel.inSort A η x ∧ giModel.argsIn Δ η xs' := by
  cases xs with
  | nil => simp [SetModel.argsIn]
  | cons x xs =>
    show (giModel.inSort A η x ∧ giModel.argsIn Δ η xs) ↔ _
    constructor
    · intro h
      exact ⟨x, xs, rfl, h⟩
    · rintro ⟨y, ys, h, h'⟩
      cases h
      exact h'

theorem giArgsIn_nil (η xs : List TsV) : giModel.argsIn [] η xs ↔ xs = [] := by
  cases xs <;> simp [SetModel.argsIn]

/-! ## Checking the new declarations -/

/-- Unfold the syntax of `giPres`, evaluate in the model, and compute the
operations. -/
macro "gi_eval" : tactic => `(tactic| simp only [Nat.reduceAdd, SetModel.inSort, SetModel.ev,
  giModel_mem, giModel_op, giModel_op', Model.ev_op, Model.ev_var, Model.evL_cons, Model.evL_nil,
  List.getD_cons_zero, List.getD_cons_succ, giOp_4, giOp_5, giOp_9, giOp_12, giOp_14, giOp_15,
  giOp_16, giOp_17, giOp_21, giOp_22, giOp_26, giOp_27, giOp_28, giOp_31, giOp_35, giOp_37,
  giOp_39, giOp_40, giOp_41, giOp_42, giOp_48, giOp_50, giOp_51, giOp_54, giOp_58, giOp_60,
  giOp_62, giOp_65, giOp_68, giOp_73, giOp_75, giOp_76, giOp_79, giOp_83, giOp_85, giOp_87,
  tsOpId, tsOpComp, tsOpTySub, tsOpTmSub, tsOpExt, tsOpP, tsOpQ,
  tsOpPair, tsOpEmp, tsOpEps, tsOpPi, tsOpLam, tsOpApp, tsOpLift, tsOpSg, tsOpApl, tsOpSgTy,
  tsOpPr, tsOpFst, tsOpSnd, tsOpBool, tsOpTrue, tsOpFalse, tsOpIf, tsOpU, tsOpEl, tsOpPiC,
  tsOpSgC, tsOpBoolC, giOpNat, giOpZero, giOpSucc, giOpRec, giOpId, giOpRefl, giOpJ,
  tsCon_con, tsTy_ty, tsSub_sub, tsTmL_tm, tsBind_some, tsGetD_some,
  Examples.CwF.Con, Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS,
  Examples.CwF.compS, Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS,
  Examples.CwF.qS, Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy,
  Examples.TT.lamTm, Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm,
  Examples.TT.sgTy, Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy,
  Examples.TT.trueTm, Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy,
  Examples.TT.piCode, Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS,
  Examples.TT.bool0, Examples.TT.bool1, Examples.TT.e01, Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4,
  Examples.TT.boolE, Examples.TT.sgB, Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU,
  Examples.TT.cLift, Examples.TT.cAt,
  giNatTy, giZero, giSucc, giRec, giIdTy, giRefl, giJ, giNE, giSgN, giPredV, giStepS, giRecTyZ,
  giRecTyS, giRecTyN, giLiftN, giCLift, giLiftNC, giAp, giXp, giIdM, giJE, giJS, giJTy, giAs,
  giAsS, giLiftA, giLiftAI, giCJ])

/-- The same, in a hypothesis, followed by the full simplifier (which resolves
the equations between context and type values). -/
macro "gi_hyp " h:ident : tactic => `(tactic| simp [SetModel.inSort, SetModel.ev, giModel_mem,
  giModel_op, giModel_op', tsMem_0, tsMem_1, tsMem_2, tsMem_3, tsMem_71, tsMemCon, tsMemSub,
  tsMemTy, tsMemTm, tsMemFam, giOp_4, giOp_5, giOp_9, giOp_12, giOp_14, giOp_15, giOp_16, giOp_17,
  giOp_21, giOp_22, giOp_26, giOp_27, giOp_28, giOp_31, giOp_35, giOp_37, giOp_39, giOp_40,
  giOp_41, giOp_42, giOp_48, giOp_50, giOp_51, giOp_54, giOp_58, giOp_60, giOp_62, giOp_65,
  giOp_68, giOp_73, giOp_75, giOp_76, giOp_79, giOp_83, giOp_85, giOp_87,
  tsOpId, tsOpComp, tsOpTySub, tsOpTmSub, tsOpExt, tsOpP, tsOpQ, tsOpPair, tsOpEmp,
  tsOpEps, tsOpPi, tsOpLam, tsOpApp, tsOpLift, tsOpSg, tsOpApl, tsOpSgTy, tsOpPr, tsOpFst,
  tsOpSnd, tsOpBool, tsOpTrue, tsOpFalse, tsOpIf, tsOpU, tsOpEl, tsOpPiC, tsOpSgC, tsOpBoolC,
  giOpNat, giOpZero, giOpSucc, giOpRec, giOpId, giOpRefl, giOpJ,
  tsCon_con, tsTy_ty, tsSub_sub, tsTmL_tm, tsBind_some, tsGetD_some, Examples.CwF.Con,
  Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS,
  Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS,
  Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy, Examples.TT.lamTm,
  Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm, Examples.TT.sgTy,
  Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy, Examples.TT.trueTm,
  Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy, Examples.TT.piCode,
  Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS, Examples.TT.e01, Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4,
  Examples.TT.boolE, Examples.TT.sgB, Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU,
  Examples.TT.cLift, Examples.TT.cAt,
  giNatTy, giZero, giSucc, giRec, giIdTy, giRefl, giJ, giNE, giSgN, giPredV, giStepS, giRecTyZ,
  giRecTyS, giRecTyN, giLiftN, giCLift, giLiftNC, giAp, giXp, giIdM, giJE, giJS, giJTy, giAs,
  giAsS, giLiftA, giLiftAI, giCJ]
  at $h:ident)

/-- Introduce an environment of a declaration's context and take it apart,
one entry at a time. -/
macro "gi_intro" : tactic => `(tactic| (
  intro ρ h
  simp only [SetModel.inCtx, giRecCtx4, giRecCtx, giRecSubCtx, giJCtx5, giJCtx, giJSubCtx,
    List.cons_append, List.nil_append] at h
  repeat (
    rw [giArgsIn_cons] at h
    obtain ⟨_, _, he, hx, h⟩ := h
    subst he
    gi_hyp hx
    obtain ⟨_, he⟩ := hx
    subst he)
  rw [giArgsIn_nil] at h
  subst h))

/-- Close a membership goal whose arguments are computed. -/
macro "gi_close" : tactic => `(tactic| (
  simp only [tsMem_0, tsMem_1, tsMem_2, tsMem_3, tsMemCon, tsMemSub, tsMemTy, tsMemTm]
  first
    | exact ⟨_, rfl, _, rfl, _, rfl⟩
    | exact ⟨_, rfl, _, rfl⟩
    | exact ⟨_, rfl⟩))

/-- An operation declaration. -/
macro "gi_op" : tactic => `(tactic| (gi_intro; gi_eval; gi_close))

/-- An axiom whose two sides compute to the same value. -/
macro "gi_ax" : tactic =>
  `(tactic| (gi_intro; gi_eval; exact ⟨by gi_close, by first | rfl | trivial⟩))

set_option maxHeartbeats 4000000 in
/-- **The seventeen new declarations hold in the model.** -/
theorem giExtra_holds : ∀ (i : Nat) (D : Decl), giExtra[i]? = some D →
    giModel.DeclHolds (73 + i) D := by
  intro i D hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    <;> simp [giExtra] at hi <;> subst hi
  · gi_op     -- 73 ℕ
  · gi_ax     -- 74 ℕ[σ]
  · gi_op     -- 75 0
  · gi_op     -- 76 succ
  · gi_ax     -- 77 0[σ]
  · gi_ax     -- 78 (succ n)[σ]
  · gi_op     -- 79 natrec
  · gi_ax     -- 80 natrec on 0
  · gi_ax     -- 81 natrec on succ
  · gi_ax     -- 82 natrec[σ]
  · gi_op     -- 83 Id
  · gi_ax     -- 84 Id[σ]
  · gi_op     -- 85 refl
  · gi_ax     -- 86 refl[σ]
  · gi_op     -- 87 J
  · gi_ax     -- 88 J on refl
  · gi_ax     -- 89 J[σ]

/-- Below 73 the model is `tsModel`. -/
theorem giAgree (j : Nat) (hj : j < 73) :
    giModel.toModel.rel (id j) = tsModel.toModel.rel j ∧
      giModel.toModel.op (id j) = tsModel.toModel.op j := by
  constructor
  · rfl
  · funext as
    show giOp j as = tsOp j as
    simp [giOp, hj]

/-- A declaration that holds in the model with equality relations holds in
the model in sets. -/
theorem giSetDecl_of_toModel {V : Type u} [Inhabited V] {N : SetModel V} {k : Nat} {D : Decl}
    (h : N.toModel.DeclHolds k D) : N.DeclHolds k D := by
  cases D with
  | sort Δ => trivial
  | op Δ B =>
    intro ρ hρ
    exact (h ρ ρ ((N.envRel_iff Δ ρ ρ).2 ⟨rfl, hρ⟩)).2
  | ax Δ l r A =>
    intro ρ hρ
    obtain ⟨h1, h2⟩ := h ρ ((N.envRel_iff Δ ρ ρ).2 ⟨rfl, hρ⟩)
    exact ⟨h2, h1⟩
  | sortAx Δ A B =>
    intro ρ hρ x
    have := h ρ ((N.envRel_iff Δ ρ ρ).2 ⟨rfl, hρ⟩) x x
    exact ⟨fun hx => (this.1 ⟨rfl, hx⟩).2, fun hx => (this.2 ⟨rfl, hx⟩).2⟩

/-- **The standard model of `giPres`**: all 90 declarations hold, the 73 of
`TT.pres` as in `tsModel` (`tsModel_isModel`, moved along the symbols each
declaration uses), the seventeen new ones by `giExtra_holds`. -/
theorem giModel_isModel : giModel.IsModel giPres := by
  intro k D hk
  by_cases hk73 : k < 73
  · have hk' : Examples.TT.pres[k]? = some D := by
      rw [giPres, List.getElem?_append_left (by rw [Examples.TT.pres_length]; exact hk73)] at hk
      exact hk
    have hsym : ggSymDecl 73 D = true :=
      ggSymDecl_mono (Nat.le_of_lt hk73) D (ggSym_of_WF Examples.TT.pres_wf k D hk')
    have h := (ggRen_declHolds tsModel.toModel giModel.toModel id 73 giAgree k hk73 D hsym).2
      (tsModel_isModel'.decl k D hk')
    rw [ggRen_id_decl (rn := id) (fun _ _ => rfl) D hsym] at h
    exact giSetDecl_of_toModel h
  · obtain ⟨i, rfl⟩ : ∃ i, k = 73 + i := ⟨k - 73, by omega⟩
    have hi : giExtra[i]? = some D := by
      rw [giPres, List.getElem?_append_right (by rw [Examples.TT.pres_length]; omega),
        Examples.TT.pres_length, Nat.add_sub_cancel_left] at hk
      exact hk
    exact giExtra_holds i D hi

/-- Every judgement derivable in `giPres` holds in the standard model. -/
theorem giModel_sound {J : Judgement} (h : Derivable giPres J) : giModel.Holds J :=
  SetModel.gat_sound_of_WF giPres_wf giModel_isModel h

/-! ## Consistency -/

theorem giEv_true : giModel.ev [] (Examples.TT.trueTm Examples.TT.emp) =
    .tm PUnit (fun _ => Bool) fun _ => true := by
  gi_eval

theorem giEv_false : giModel.ev [] (Examples.TT.falseTm Examples.TT.emp) =
    .tm PUnit (fun _ => Bool) fun _ => false := by
  gi_eval

/-- **Consistency**: `◇ ⊢ true = false : Bool` is not derivable in `giPres`. -/
theorem giConsistent : ¬ Derivable giPres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  have H := (giModel_sound h [] trivial).2
  rw [giEv_true, giEv_false] at H
  have := congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit
  exact Bool.noConfusion this

/-- The numeral `succⁿ 0` over `◇`. -/
theorem giEv_num (n : Nat) :
    giModel.ev [] (giNum Examples.TT.emp n) = .tm PUnit (fun _ => Nat) fun _ => n := by
  induction n with
  | zero => simp only [giNum]; gi_eval
  | succ n ih =>
    simp only [giNum, giSucc, SetModel.ev, Model.ev_op, Model.evL_cons, Model.evL_nil]
    simp only [SetModel.ev] at ih
    rw [ih]
    gi_eval

/-- **`0 ≠ 1`**: `◇ ⊢ 0 = succ 0 : ℕ` is not derivable. -/
theorem giZero_ne_one : ¬ Derivable giPres
    (.tmEq [] (giZero Examples.TT.emp) (giSucc Examples.TT.emp (giZero Examples.TT.emp))
      (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) := by
  intro h
  have H := (giModel_sound h [] trivial).2
  have e0 := giEv_num 0
  have e1 := giEv_num 1
  simp only [giNum] at e0 e1
  rw [e0, e1] at H
  have := congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit
  exact absurd this (by decide)

/-- A value in `Tm Γ A` is a section of the family `A`. -/
theorem giInSort_tm {ρ : List TsV} {g a : Tm} {x : TsV} {Γ : Type} {A : Γ → Type}
    (hg : giModel.toModel.ev ρ g = .con Γ) (ha : giModel.toModel.ev ρ a = .ty Γ A)
    (h : giModel.inSort (TmS g a) ρ x) : ∃ f : (γ : Γ) → A γ, x = .tm Γ A f := by
  simp only [SetModel.inSort, TmS, giModel_mem, Model.evL_cons, Model.evL_nil] at h
  rw [hg, ha, tsMem_3] at h
  simp only [tsMemTm] at h
  obtain ⟨Γ', h1, A', h2, f, h3⟩ := h
  cases h1
  cases h2
  exact ⟨f, h3⟩

/-- **`Id ℕ 0 1` is empty**: no closed term `t` has `◇ ⊢ t : Id ℕ 0 1`. -/
theorem giId01_empty (t : Tm) : ¬ Derivable giPres
    (.tm [] t (TmS Examples.TT.emp (giIdTy Examples.TT.emp (giNatTy Examples.TT.emp)
      (giZero Examples.TT.emp) (giSucc Examples.TT.emp (giZero Examples.TT.emp))))) := by
  intro h
  have H := giModel_sound h [] trivial
  have hg : giModel.toModel.ev [] Examples.TT.emp = .con PUnit := by gi_eval
  have ha : giModel.toModel.ev [] (giIdTy Examples.TT.emp (giNatTy Examples.TT.emp)
      (giZero Examples.TT.emp) (giSucc Examples.TT.emp (giZero Examples.TT.emp))) =
      .ty PUnit (fun _ => giEqT 0 1) := by gi_eval
  obtain ⟨f, -⟩ := giInSort_tm hg ha H
  exact absurd (f PUnit.unit).down (by decide)

/-! ## Restriction to the type theory -/

/-- Restricted along the inclusion `TT.pres ⊆ giPres`, a well-formed theory
morphism (`giIncl_wf`), the model is a model of `TT.pres`. -/
theorem giTT_isModel :
    (gmModel (gmIdM Examples.TT.pres) giModel.toModel).IsModel Examples.TT.pres :=
  gm_isModel giPres_scoped giIncl_wf (SetModel.toModel_isModel giModel_isModel)

end Gat
end TreeCalculus
