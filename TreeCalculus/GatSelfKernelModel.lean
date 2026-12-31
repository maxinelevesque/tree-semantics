/-
# The checker as a term, stage 4: what it denotes, and the bridge to the tree

In the set model `giModel` of `giPres` (`GatSelfModel`), the closed checker
`gskChkF` of `GatSelfKernelSyn` denotes the function on numbers of
`GatSelfKernelCode`, which is `check` on codes. So, in the model, the term
checks a supplied derivation for every GAT, exactly, given fuel above its
height; derivability itself is `∃ d` of that (it is not decided).

**How.** Each operation of the algebra of terms denotes, over an arbitrary
context whose value is a Lean type `H`, the corresponding operation on numbers
(`gskEv_eq`, `gskEv_l`, …, `gskEv_subLc`, `gskEv_app`): first the function that
the model computes (`gskPairM`, `gskOddM`, `gskHalfM`, `gskDblM` and the
`…M` functions of `GatSelfCheck`), then Lean's (`gskPairM_eq`, …, `gskOpsM_eq`).
These make denotation a relation preserved by every operation (`gskRelM`), so the
21 cases of the step denote the step on numbers by the one generic argument
`gskStepA_rel`, and the `natrec` on the fuel denotes `gskChkG`
(`gskEv_chk`, `gskEv_chkF`).

* `GskEvN`, `GskEvB`               "the term denotes this function"
* `gskOpsM`, **`gskOpsM_eq`**      the model's operations are Lean's
* **`gskEv_chkF`**                 **`⟦gskChkF⟧ = λ n p x. gskChkG gskNice p n x`**
* **`gskChkF_check`**              `⟦chk · n · ⌜P⌝ · ⟨⌜J⌝, ⌜d⌝⟩⟧ = check P J d` for `n > gskHt d`:
                                   true exactly when `check` accepts, false exactly when it rejects
* **`gskChkF_derivable`**          `Derivable P J ↔ ∃ d, ⟦chk · (ht d + 1) · ⌜P⌝ · ⟨⌜J⌝, ⌜d⌝⟩⟧ = true`
* **`gskChkF_gx`**                 **the bridge to the tree checker**: for every `P J d` and
                                   `n > gskHt d`, `⟦chk · n · ⌜P⌝ · ⟨⌜J⌝, ⌜d⌝⟩⟧ = true` exactly
                                   when `gxCheckT` evaluates to `tt` on `gtEnc P J d`

**Related work.** B. Jay's *Typing Rules Become Programs in Tree Calculus*
(Rocq development github.com/barry-jay-personal/typing-rules-as-programs, read at
its README, 4 Nov 2026) makes type inference a tree-calculus program `infer` and
proves `infer : infer`, through "concrete programs are self-typed" (each gets its
own singleton type). Here the object is different: a checker of derivations of
every GAT, `giPres` among them, written as a term of the dependent type theory
`giPres` and typed in it at the informative type `ℕ → ℕ → ℕ → Bool` by a
derivation that `check` accepts; its correctness is proved in a set model. MetaCoq
gives a verified checker inside Coq with internal correctness, postulating strong
normalization; nothing like that is attempted here.

Not proved here. Everything is about the meaning in one model, metatheoretic:
that `chk · n · ⌜P⌝ · ⌜(J, d)⌝ = true` is a *derivable equation* of `giPres` for each
accepted instance is not shown (it holds in principle, by computation, but the
unary numerals of codes are huge; see `GatSelfKernelInt` for what is internal). The
bridge to `gxCheckT` passes through `check` (both compute it), not through a
simulation of the tree by the term or conversely. On numbers that are not codes of
problems the term computes something unspecified.
-/
import TreeCalculus.GatSelfKernelTyped
import TreeCalculus.GatSelfCheck

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## What the model computes -/

noncomputable def gskAddM (x y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun _ r => r + 1) y
noncomputable def gskTriM (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun m r => gskAddM r m + 1) n
noncomputable def gskPairM (a b : Nat) : Nat := gskAddM (gskTriM (gskAddM a b)) b
noncomputable def gskOddM (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun _ r => tsIf (C := fun _ => Bool) false true r) n
noncomputable def gskDblM (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 1 + 1) n
noncomputable def gskHalfM (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun m r => tsIf (C := fun _ => Nat) (r + 1) r (gskOddM m)) n

theorem gskAddM_eq (x : Nat) : ∀ y, gskAddM x y = x + y
  | 0 => rfl
  | y + 1 => by show gskAddM x y + 1 = _; rw [gskAddM_eq x y]; omega

theorem gskTriM_eq : ∀ n, gskTriM n = ginTri n
  | 0 => rfl
  | n + 1 => by show gskAddM (gskTriM n) n + 1 = _; rw [gskAddM_eq, gskTriM_eq n]; rfl

theorem gskPairM_eq (a b : Nat) : gskPairM a b = ginPair a b := by
  simp only [gskPairM, gskAddM_eq, gskTriM_eq, ginPair]

theorem gskOddM_eq : ∀ n, gskOddM n = decide (n % 2 = 1)
  | 0 => rfl
  | n + 1 => by
    show tsIf (C := fun _ => Bool) false true (gskOddM n) = _
    rw [gskOddM_eq n]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem gskDblM_eq : ∀ n, gskDblM n = 2 * n
  | 0 => rfl
  | n + 1 => by show gskDblM n + 1 + 1 = _; rw [gskDblM_eq n]; omega

theorem gskHalfM_eq : ∀ n, gskHalfM n = n / 2
  | 0 => rfl
  | n + 1 => by
    show tsIf (C := fun _ => Nat) (gskHalfM n + 1) (gskHalfM n) (gskOddM n) = _
    rw [gskHalfM_eq n, gskOddM_eq]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h]; show n / 2 + 1 = (n + 1) / 2; omega
    · rw [decide_eq_false h]; show n / 2 = (n + 1) / 2; omega

/-- The operations as the model computes them. -/
noncomputable def gskOpsM : GskOps where
  eq := ginEqM
  isZ := ginIsZM
  l n := (ginUnpairM n).1
  r n := (ginUnpairM n).2
  pair := gskPairM
  hd := ginHdM
  tl := ginTlM
  drop := ginDropM
  nth := ginNthM
  odd := gskOddM
  half := gskHalfM
  dbl := gskDblM

/-- **The model's operations are Lean's.** -/
theorem gskOpsM_eq : gskOpsM = gskNice := by
  have e1 : ginEqM = fun a b => decide (a = b) := funext fun a => funext fun b => ginEqM_eq a b
  have e2 : ginIsZM = fun a => decide (a = 0) := funext ginIsZM_eq
  have e3 : (fun n => (ginUnpairM n).1) = fun n => (ginUnpair n).1 :=
    funext fun n => by rw [ginUnpairM_eq]
  have e4 : (fun n => (ginUnpairM n).2) = fun n => (ginUnpair n).2 :=
    funext fun n => by rw [ginUnpairM_eq]
  have e5 : gskPairM = ginPair := funext fun a => funext fun b => gskPairM_eq a b
  have e6 : ginHdM = ginHd := funext ginHdM_eq
  have e7 : ginTlM = ginTl := funext ginTlM_eq
  have e8 : ginDropM = ginDrop := funext fun l => funext fun i => ginDropM_eq l i
  have e9 : ginNthM = ginNth := funext fun l => funext fun i => ginNthM_eq l i
  have e10 : gskOddM = fun n => decide (n % 2 = 1) := funext gskOddM_eq
  have e11 : gskHalfM = fun n => n / 2 := funext gskHalfM_eq
  have e12 : gskDblM = fun n => 2 * n := funext gskDblM_eq
  simp only [gskOpsM, gskNice, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

/-! ## Denotations over an arbitrary context -/

/-- `t` denotes the family of numbers `f` over the context value `H`. -/
abbrev GskEvN (H : Type) (t : Tm) (f : H → Nat) : Prop :=
  giModel.toModel.ev [] t = .tm H (fun _ => Nat) f
/-- `t` denotes the family of booleans `f`. -/
abbrev GskEvB (H : Type) (t : Tm) (f : H → Bool) : Prop :=
  giModel.toModel.ev [] t = .tm H (fun _ => Bool) f

/-- `gi_eval`, with extra rewriting rules (the denotations of the arguments). -/
macro "gsk_eval" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [GskEvN, GskEvB] at *); simp only [Nat.reduceAdd, SetModel.inSort, SetModel.ev,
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
  Examples.TT.trueTm, Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.boolE, Examples.TT.sgB,
  giNatTy, giZero, giSucc, giRec, giIdTy, giRefl, giJ, giNE, giSgN, giPredV, giStepS, giRecTyZ,
  giRecTyS, giRecTyN, $args,*]))

/-- Unfold the macros of the checker's pieces. -/
macro "gsk_unfold" : tactic => `(tactic| simp only [ginEqI, ginEqFI, ginEqStep, ginEqRec,
  ginEqBase, ginEH, ginER, ginEK, ginEB, ginNB, giIsZeroI, giPredI, giAddI, giMotN, giMotB,
  giStepE, giRV, ginUnpairI, ginStepI, ginUH, ginUR, ginST, ginPr, ginFst, ginSnd, ginTlI, ginHdI,
  ginDropI, ginNthI, ginOddI, ginDblI, ginBN, giNotI, gskLI, gskRI, gskTriI, gskPairI, gskHalfI,
  gskIfN, gskIfB, gskApN, gskApB, gskNN, gskWk, gskH, gskK, gskLv, gskRv, gskUp, gskBaseN,
  gskSubHdI, gskSubBody, gskSubStep, gskSubLcI, gskSubTI, gskSubSI, gskAppBody, gskAppStep,
  gskAppI])

section
variable {h a b s : Tm} {H : Type} {fa fb fs : H → Nat}

theorem gskEv_eq (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa)
    (hb : GskEvN H b fb) : GskEvB H (ginEqI h a b) (fun x => decide (fa x = fb x)) := by
  gsk_unfold; gsk_eval [hh, ha, hb]
  exact congrArg (TsV.tm H _) (funext fun x => ginEqM_eq (fa x) (fb x))

theorem gskEv_isZ (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvB H (giIsZeroI h a) (fun x => decide (fa x = 0)) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => ginIsZM_eq (fa x))

theorem gskEv_l (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (gskLI h a) (fun x => (ginUnpair (fa x)).1) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => by
    show (ginUnpairM (fa x)).1 = _; rw [ginUnpairM_eq])

theorem gskEv_r (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (gskRI h a) (fun x => (ginUnpair (fa x)).2) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => by
    show (ginUnpairM (fa x)).2 = _; rw [ginUnpairM_eq])

theorem gskEv_pair (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa)
    (hb : GskEvN H b fb) : GskEvN H (gskPairI h a b) (fun x => ginPair (fa x) (fb x)) := by
  gsk_unfold; gsk_eval [hh, ha, hb]
  exact congrArg (TsV.tm H _) (funext fun x => gskPairM_eq (fa x) (fb x))

theorem gskEv_hd (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (ginHdI h a) (fun x => ginHd (fa x)) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => ginHdM_eq (fa x))

theorem gskEv_tl (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (ginTlI h a) (fun x => ginTl (fa x)) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => ginTlM_eq (fa x))

theorem gskEv_drop (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa)
    (hb : GskEvN H b fb) : GskEvN H (ginDropI h a b) (fun x => ginDrop (fa x) (fb x)) := by
  gsk_unfold; gsk_eval [hh, ha, hb]
  exact congrArg (TsV.tm H _) (funext fun x => ginDropM_eq (fa x) (fb x))

theorem gskEv_nth (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa)
    (hb : GskEvN H b fb) : GskEvN H (ginNthI h a b) (fun x => ginNth (fa x) (fb x)) := by
  gsk_unfold; gsk_eval [hh, ha, hb]
  exact congrArg (TsV.tm H _) (funext fun x => ginNthM_eq (fa x) (fb x))

theorem gskEv_odd (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvB H (ginOddI h a) (fun x => decide (fa x % 2 = 1)) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => gskOddM_eq (fa x))

theorem gskEv_half (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (gskHalfI h a) (fun x => fa x / 2) := by
  gsk_unfold; gsk_eval [hh, ha]
  exact congrArg (TsV.tm H _) (funext fun x => gskHalfM_eq (fa x))

theorem gskEv_num (hh : giModel.toModel.ev [] h = .con H) :
    ∀ k : Nat, GskEvN H (giNum h k) (fun _ => k)
  | 0 => by simp only [giNum]; gsk_eval [hh]
  | k + 1 => by
    have ih := gskEv_num hh k
    simp only [giNum]
    gsk_eval [hh, ih]

theorem gskEv_succ (hh : giModel.toModel.ev [] h = .con H) (ha : GskEvN H a fa) :
    GskEvN H (giSucc h a) (fun x => fa x + 1) := by
  gsk_eval [hh, ha]

theorem gskEv_ite {c : Tm} {fc : H → Bool} {fx fy : H → Bool} {x y : Tm}
    (hh : giModel.toModel.ev [] h = .con H) (hc : GskEvB H c fc) (hx : GskEvB H x fx)
    (hy : GskEvB H y fy) : GskEvB H (gskIfB h c x y) (fun z => cond (fc z) (fx z) (fy z)) := by
  gsk_unfold; gsk_eval [hh, hc, hx, hy]
  exact congrArg (TsV.tm H _) (funext fun z => by cases fc z <;> rfl)

theorem gskEv_ff (hh : giModel.toModel.ev [] h = .con H) :
    GskEvB H (Examples.TT.falseTm h) (fun _ => false) := by
  gsk_eval [hh]

/-- Substitution in a coded list denotes substitution on codes. -/
theorem gskEv_subLc (hh : giModel.toModel.ev [] h = .con H) (hs : GskEvN H s fs)
    (ha : GskEvN H a fa) :
    GskEvN H (gskSubLcI h s a) (fun x => gskSubLc gskNice (fs x) (fa x)) := by
  gsk_unfold; gsk_eval [hh, hs, ha]
  rw [← gskOpsM_eq]
  rfl

theorem gskEv_app (hh : giModel.toModel.ev [] h = .con H) (hs : GskEvN H s fs)
    (ha : GskEvN H a fa) :
    GskEvN H (gskAppI h s a) (fun x => gskAppc gskNice (fs x) (fa x)) := by
  gsk_unfold; gsk_eval [hh, hs, ha]
  rw [← gskOpsM_eq]
  rfl

theorem gskEv_subT (hh : giModel.toModel.ev [] h = .con H) (hs : GskEvN H s fs)
    (ha : GskEvN H a fa) :
    GskEvN H (gskSubTI h s a) (fun x => gskSubT gskNice (fs x) (fa x)) := by
  have h0 : GskEvN H (giZero h) (fun _ => 0) := gskEv_num hh 0
  have h1 : GskEvN H (giSucc h (gskPairI h a (giZero h))) (fun x => ginPair (fa x) 0 + 1) :=
    gskEv_succ hh (gskEv_pair hh ha h0)
  exact gskEv_hd hh (gskEv_subLc hh hs h1)

theorem gskEv_subS (hh : giModel.toModel.ev [] h = .con H) (hs : GskEvN H s fs)
    (ha : GskEvN H a fa) :
    GskEvN H (gskSubSI h s a) (fun x => gskSubS gskNice (fs x) (fa x)) :=
  gskEv_pair hh (gskEv_l hh ha) (gskEv_subLc hh hs (gskEv_r hh ha))

end

/-- **Denotation as a relation** over a context with value `H`, preserved by every
operation. -/
def gskRelM (h : Tm) (H : Type) (hh : giModel.toModel.ev [] h = .con H) :
    GskRel (gskAlgT h) (gskAlgOf gskNice) H where
  RN t f := GskEvN H t f
  RB t f := GskEvB H t f
  eq ha hb := gskEv_eq hh ha hb
  isZ ha := gskEv_isZ hh ha
  l ha := gskEv_l hh ha
  r ha := gskEv_r hh ha
  pair ha hb := gskEv_pair hh ha hb
  hd ha := gskEv_hd hh ha
  tl ha := gskEv_tl hh ha
  drop ha hb := gskEv_drop hh ha hb
  nth ha hb := gskEv_nth hh ha hb
  odd ha := gskEv_odd hh ha
  half ha := gskEv_half hh ha
  num k := gskEv_num hh k
  subS ha hb := gskEv_subS hh ha hb
  subT ha hb := gskEv_subT hh ha hb
  app ha hb := gskEv_app hh ha hb
  ite ha hb hc := gskEv_ite hh ha hb hc
  ff := gskEv_ff hh

/-! ## The checker -/

section
variable {g n p : Tm} {Γ : Type} {fn fp : Γ → Nat}

theorem gskEv_EK (hg : giModel.toModel.ev [] g = .con Γ) :
    giModel.toModel.ev [] (ginEK g) = .con (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) := by
  gsk_unfold; gsk_eval [hg]

theorem gskEv_EB (hg : giModel.toModel.ev [] g = .con Γ) :
    GskEvN (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) (ginEB g) (fun e => e.2) := by
  gsk_unfold; gsk_eval [hg]

theorem gskEv_chkP (hg : giModel.toModel.ev [] g = .con Γ) (hp : GskEvN Γ p fp) :
    GskEvN (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) (gskChkP g p) (fun e => fp e.1.1.1) := by
  simp only [gskChkP]; gsk_unfold; gsk_eval [hg, hp]

theorem gskEv_call (hg : giModel.toModel.ev [] g = .con Γ) {u : Tm} {fu : ((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat) → Nat}
    (hu : GskEvN (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) u fu) :
    GskEvB (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) (gskApB (ginEK g) (gskChkR g) u) (fun e => e.1.2 (fu e)) := by
  simp only [gskChkR]; gsk_unfold; gsk_eval [hg, hu]

/-- **The body of the step denotes the step on numbers.** -/
theorem gskEv_chkBody (hg : giModel.toModel.ev [] g = .con Γ) (hp : GskEvN Γ p fp) :
    GskEvB (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) (gskChkBody g p)
      (fun e => gskStepG gskNice (fp e.1.1.1) e.1.2 e.2) :=
  gskStepA_rel (gskRelM (ginEK g) (((_ : (_ : (_ : Γ) × Nat) × (Nat → Bool)) × Nat)) (gskEv_EK hg)) (fr := fun e => e.1.2)
    (gskEv_chkP hg hp) (fun hu => gskEv_call hg hu) (gskEv_EB hg)

/-- **The checker with fuel denotes `gskChkG`.** -/
theorem gskEv_chk (hg : giModel.toModel.ev [] g = .con Γ) (hn : GskEvN Γ n fn)
    (hp : GskEvN Γ p fp) :
    giModel.toModel.ev [] (gskChkI g n p) =
      .tm Γ (fun _ => (x : Nat) → Bool) (fun γ => gskChkG gskNice (fp γ) (fn γ)) := by
  have hb := gskEv_chkBody hg hp
  simp only [gskChkI, gskChkStep, gskChkBase]
  gsk_unfold
  gsk_eval [hg, hn, hb]
  rfl

end

/-- **The closed checker denotes the checker on numbers**:
`⟦gskChkF⟧ = λ n p x. gskChkG gskNice p n x`. -/
theorem gskEv_chkF : giModel.toModel.ev [] gskChkF =
    .tm PUnit (fun _ => (x : Nat) → (y : Nat) → (z : Nat) → Bool)
      fun _ n p x => gskChkG gskNice p n x := by
  have hG : giModel.toModel.ev [] ginG3 =
      .con ((_ : (_ : (_ : PUnit) × Nat) × Nat) × Nat) := by
    simp only [ginG3, giG2, giG1]; gsk_eval []
  have hn : GskEvN ((_ : (_ : (_ : PUnit) × Nat) × Nat) × Nat) ginV3a (fun e => e.1.1.2) := by
    simp only [ginV3a, ginG3, ginN2, giG2, giG1, giN1, giV1, giN0, giVa]; gsk_eval []
  have hp : GskEvN ((_ : (_ : (_ : PUnit) × Nat) × Nat) × Nat) ginV3b (fun e => e.1.2) := by
    simp only [ginV3b, ginG3, ginN2, giG2, giG1, giN1, giVb]; gsk_eval []
  have hc := gskEv_chk hG hn hp
  simp only [gskChkF, gskApB]
  generalize gskChkI ginG3 ginV3a ginV3b = X at hc ⊢
  simp only [ginNNB2, ginNNB3, ginG3, ginN2, ginV3c, giN0, giN1, giG1, giG2]
  gsk_eval [hc]

/-! ## Correctness in the model, and the bridge to the tree -/

/-- The numeral of a code over `◇`. -/
def gskQ (n : Nat) : Tm := giNum Examples.TT.emp n

/-- `chk · n · p · x` over `◇`. -/
def gskChkAp (n p x : Nat) : Tm := ginAp3 gskChkF (gskQ n) (gskQ p) (gskQ x)

theorem gskEv_chkAp (n p x : Nat) :
    giModel.toModel.ev [] (gskChkAp n p x) =
      .tm PUnit (fun _ => Bool) fun _ => gskChkG gskNice p n x :=
  ginEv_ap3 (f := fun n p x => gskChkG gskNice p n x) gskEv_chkF (giEv_num n) (giEv_num p)
    (giEv_num x)

/-- **In the model the term computes `check`**: with fuel above the height of `d`,
`chk · n · ⌜P⌝ · ⟨⌜J⌝, ⌜d⌝⟩` denotes `check P J d`. -/
theorem gskChkF_check (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    giModel.toModel.ev [] (gskChkAp n (gskCodePres P) (gskProb J d)) =
      .tm PUnit (fun _ => Bool) fun _ => check P J d := by
  rw [gskEv_chkAp, gskChk_code P d J n hn]

theorem gskTm_inj {b c : Bool}
    (h : (TsV.tm PUnit (fun _ => Bool) fun _ => b) = .tm PUnit (fun _ => Bool) fun _ => c) :
    b = c :=
  congrFun (eq_of_heq (TsV.tm.inj h).2.2) PUnit.unit

/-- Both directions: the term denotes `true` exactly when `check` accepts. -/
theorem gskChkF_true_iff (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    giModel.toModel.ev [] (gskChkAp n (gskCodePres P) (gskProb J d)) =
        .tm PUnit (fun _ => Bool) (fun _ => true) ↔ check P J d = true := by
  rw [gskChkF_check P J d n hn]
  exact ⟨gskTm_inj, fun h => by rw [h]⟩

/-- **Derivability, read off the term in the model.** -/
theorem gskChkF_derivable (P : Pres) (J : Judgement) :
    Derivable P J ↔ ∃ d, giModel.toModel.ev [] (gskChkAp (gskHt d + 1) (gskCodePres P)
      (gskProb J d)) = .tm PUnit (fun _ => Bool) (fun _ => true) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := check_complete h
    exact ⟨d, (gskChkF_true_iff P J d _ (Nat.lt_succ_self _)).2 hd⟩
  · rintro ⟨d, hd⟩
    exact check_sound d ((gskChkF_true_iff P J d _ (Nat.lt_succ_self _)).1 hd)

/-- **The bridge to the tree checker**: on the same problem, the internal checker
denotes `true` exactly when the checker tree `gxCheckT` evaluates to `tt` (both
compute `check`). -/
theorem gskChkF_gx (P : Pres) (J : Judgement) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    giModel.toModel.ev [] (gskChkAp n (gskCodePres P) (gskProb J d)) =
        .tm PUnit (fun _ => Bool) (fun _ => true) ↔
      Tree.Eval gxCheckT (gtEnc P J d) Tree.tt := by
  rw [gskChkF_true_iff P J d n hn, gxCheckT_tt]

end Gat
end TreeCalculus
