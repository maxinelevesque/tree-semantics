/-
# An executable recursive transformer of the existing source AST encoding

`r15CodeTransform` reads unpaired `irs14TmCode` data and recursively folds
the closed successor/predecessor grammar. It constructs a new source AST
and its literal executable slot. All tree programs here are computable
definitions: finite tag tests use saturating predecessor and zero-test,
and recursion uses `fixOf`, with a structural termination proof on inputs.

Not proved here. Arbitrary malformed trees need not terminate or be rejected.
The adequacy contract requires the displayed source grammar. No time,
allocation, retained-storage or expanded-output bound is asserted.
-/
import TreeCalculus.IntRecTransform15Syntax

namespace TreeCalculus

open Tree
open Expr

/-- Actual program composition, not a host-language application. -/
def r15CodeThen (f g : Tree) : Tree :=
  lam ρ0 (.app (.const f) (.app (.const g) (.var none)))

theorem r15CodeThen_eval {f g x y z : Tree} (hg : Eval g x y) (hf : Eval f y z) :
    Eval (r15CodeThen f g) x z :=
  lam_spec (Ev.app (.const _) (Ev.app (.const _) (.var none) hg) hf)

theorem r15CodePred_run (n : Nat) : Eval irs14NatPred (num n) (num (n - 1)) := by
  cases n with
  | zero => exact Eval.tleaf _ _ _
  | succ n => exact Eval.tstem (idT_eval _)

theorem r15CodeZero_run (n : Nat) :
    Eval irs14NatZero (num n) (if n = 0 then tt else ff) := by
  cases n with
  | zero => exact Eval.tleaf _ _ _
  | succ n => exact Eval.tstem (Eval.k _ _)

/-- A fixed finite numeral test compiled to actual tree operations. -/
def r15CodeDrop : Nat → Tree
  | 0 => idT
  | k + 1 => r15CodeThen irs14NatPred (r15CodeDrop k)

theorem r15CodeDrop_run (k n : Nat) : Eval (r15CodeDrop k) (num n) (num (n - k)) := by
  induction k with
  | zero => exact idT_eval _
  | succ k ih =>
    simpa only [r15CodeDrop, Nat.sub_sub] using
      r15CodeThen_eval ih (r15CodePred_run (n - k))

/-- Root tags in this grammar are 3 (application) or 14 (numeral). -/
def r15CodeIsApp : Tree := r15CodeThen irs14NatZero (r15CodeThen (r15CodeDrop 3) fstT)

theorem r15CodeIsApp_app (f a : irs14Tm) :
    Eval r15CodeIsApp (irs14TmCode (.app f a)) tt := by
  apply r15CodeThen_eval
    (r15CodeThen_eval (fstT_eval _ _) (r15CodeDrop_run 3 3))
  exact r15CodeZero_run 0

theorem r15CodeIsApp_lit (n : Nat) :
    Eval r15CodeIsApp (irs14TmCode (.numeral n)) ff := by
  apply r15CodeThen_eval
    (r15CodeThen_eval (fstT_eval _ _) (r15CodeDrop_run 3 14))
  exact r15CodeZero_run 11

/-- The applied operator's tag is 15 (successor) or 16 (predecessor). -/
def r15CodeOpTag : Tree := r15CodeThen fstT (r15CodeThen fstT sndT)

def r15CodeIsSucc : Tree :=
  r15CodeThen irs14NatZero (r15CodeThen (r15CodeDrop 15) r15CodeOpTag)

theorem r15CodeOpTag_run (f a : irs14Tm) (t p : Tree)
    (hf : irs14TmCode f = .fork t p) :
    Eval r15CodeOpTag (irs14TmCode (.app f a)) t := by
  apply r15CodeThen_eval
    (r15CodeThen_eval (sndT_eval _ _) (fstT_eval _ _))
  rw [hf]
  exact fstT_eval _ _

theorem r15CodeIsSucc_succ (a : irs14Tm) :
    Eval r15CodeIsSucc (irs14TmCode (.app .succ a)) tt := by
  apply r15CodeThen_eval
    (r15CodeThen_eval (r15CodeOpTag_run .succ a (num 15) .leaf rfl)
      (r15CodeDrop_run 15 15))
  exact r15CodeZero_run 0

theorem r15CodeIsSucc_pred (a : irs14Tm) :
    Eval r15CodeIsSucc (irs14TmCode (.app .pred a)) ff := by
  apply r15CodeThen_eval
    (r15CodeThen_eval (r15CodeOpTag_run .pred a (num 16) .leaf rfl)
      (r15CodeDrop_run 15 16))
  exact r15CodeZero_run 1

/-- Argument AST, read from the existing application encoding. -/
def r15CodeArg : Tree := r15CodeThen sndT sndT

theorem r15CodeArg_run (f a : irs14Tm) :
    Eval r15CodeArg (irs14TmCode (.app f a)) (irs14TmCode a) :=
  r15CodeThen_eval (sndT_eval _ _) (sndT_eval _ _)

/-- Select program *values*, then call the selected one: no eager recursion
is performed in the unselected branch. -/
def r15CodeSelectE {V : Type} (b t f : Expr V) : Expr V :=
  .app (tri f
    (.app (.const (.stem .leaf)) t) (.const .leaf)) b

theorem r15CodeSelectE_true {V : Type} {ρ : V → Tree} {b t f : Expr V} {x y : Tree}
    (hb : Ev ρ b tt) (ht : Ev ρ t x) (hf : Ev ρ f y) :
    Ev ρ (r15CodeSelectE b t f) x :=
  Ev.app (tri_ev hf
    (Ev.app (.const _) ht (Eval.stem _ _)) (.const _)) hb (Eval.tstem (Eval.k _ _))

theorem r15CodeSelectE_false {V : Type} {ρ : V → Tree} {b t f : Expr V} {x y : Tree}
    (hb : Ev ρ b ff) (ht : Ev ρ t x) (hf : Ev ρ f y) :
    Ev ρ (r15CodeSelectE b t f) y :=
  Ev.app (tri_ev hf
    (Ev.app (.const _) ht (Eval.stem _ _)) (.const _)) hb (Eval.tleaf _ _ _)

/-- Two binders: recursive tree program, then input source AST. -/
def r15CodeStepBody : Expr (Option (Option Empty)) :=
  .app (r15CodeSelectE (.app (.const r15CodeIsSucc) (.var none))
    (.const .leaf) (.const irs14NatPred))
    (.app (.var (some none)) (.app (.const r15CodeArg) (.var none)))

def r15CodeStepF : Tree := lam ρ0 (abs r15CodeStepBody)

theorem r15CodeStepF_first (rec : Tree) :
    Eval r15CodeStepF rec (lam (ext ρ0 rec) r15CodeStepBody) :=
  lam_spec (lam_ev _ _)

theorem r15CodeStep_succ {rec : Tree} {a : irs14Tm} {n : Nat}
    (hr : Eval rec (irs14TmCode a) (num n)) :
    Eval (lam (ext ρ0 rec) r15CodeStepBody)
      (irs14TmCode (.app .succ a)) (num (n + 1)) := by
  apply lam_spec
  exact Ev.app
    (r15CodeSelectE_true (Ev.app (.const _) (.var none) (r15CodeIsSucc_succ a))
      (.const _) (.const _))
    (Ev.app (.var (some none))
      (Ev.app (.const _) (.var none) (r15CodeArg_run .succ a)) hr)
    (Eval.leaf _)

theorem r15CodeStep_pred {rec : Tree} {a : irs14Tm} {n : Nat}
    (hr : Eval rec (irs14TmCode a) (num n)) :
    Eval (lam (ext ρ0 rec) r15CodeStepBody)
      (irs14TmCode (.app .pred a)) (num (n - 1)) := by
  apply lam_spec
  exact Ev.app
    (r15CodeSelectE_false (Ev.app (.const _) (.var none) (r15CodeIsSucc_pred a))
      (.const _) (.const _))
    (Ev.app (.var (some none))
      (Ev.app (.const _) (.var none) (r15CodeArg_run .pred a)) hr)
    (r15CodePred_run n)

def r15CodeEvalBody : Expr (Option (Option Empty)) :=
  .app (r15CodeSelectE (.app (.const r15CodeIsApp) (.var none))
    (.app (.const r15CodeStepF) (.var (some none))) (.const sndT)) (.var none)

def r15CodeEvalF : Tree := lam ρ0 (abs r15CodeEvalBody)

def r15CodeEval : Tree := fixOf r15CodeEvalF

theorem r15CodeEvalF_first (rec : Tree) :
    Eval r15CodeEvalF rec (lam (ext ρ0 rec) r15CodeEvalBody) :=
  lam_spec (lam_ev _ _)

/-- Structural induction proves termination and exact arithmetic for the
single fixed tree program, for all depths and all numeral payloads. -/
theorem r15CodeEval_run (e : r15CodeNat) :
    Eval r15CodeEval (irs14TmCode (r15CodeSource e)) (num (r15CodeValue e)) := by
  induction e with
  | lit n =>
    apply fixT_fold (r15CodeEvalF_first r15CodeEval)
    apply lam_spec
    exact Ev.app
      (r15CodeSelectE_false
        (Ev.app (.const _) (.var none) (r15CodeIsApp_lit n))
        (Ev.app (.const _) (.var (some none)) (r15CodeStepF_first _)) (.const _))
      (.var none) (sndT_eval _ _)
  | succ e ih =>
    apply fixT_fold (r15CodeEvalF_first r15CodeEval)
    apply lam_spec
    exact Ev.app
      (r15CodeSelectE_true
        (Ev.app (.const _) (.var none) (r15CodeIsApp_app .succ (r15CodeSource e)))
        (Ev.app (.const _) (.var (some none)) (r15CodeStepF_first _)) (.const _))
      (.var none) (r15CodeStep_succ ih)
  | pred e ih =>
    apply fixT_fold (r15CodeEvalF_first r15CodeEval)
    apply lam_spec
    exact Ev.app
      (r15CodeSelectE_true
        (Ev.app (.const _) (.var none) (r15CodeIsApp_app .pred (r15CodeSource e)))
        (Ev.app (.const _) (.var (some none)) (r15CodeStepF_first _)) (.const _))
      (.var none) (r15CodeStep_pred ih)

def r15CodeForkE {V : Type} (a b : Expr V) : Expr V :=
  .app (.app (.const .leaf) a) b

theorem r15CodeForkE_run {V : Type} {ρ : V → Tree} {a b : Expr V} {x y : Tree}
    (ha : Ev ρ a x) (hb : Ev ρ b y) : Ev ρ (r15CodeForkE a b) (.fork x y) :=
  Ev.app (Ev.app (.const _) ha (Eval.leaf _)) hb (Eval.stem _ _)

/-- Build `(AST numeral n, K numeralPayload)` by data constructors. The
executable slot is constructed at runtime, not supplied in the input. -/
def r15CodePackBody : Expr (Option Empty) :=
  r15CodeForkE (r15CodeForkE (.const (num 14)) (.var none))
    (r15CodeForkE (.const .leaf) (.var none))

def r15CodePack : Tree := lam ρ0 r15CodePackBody

theorem r15CodePack_run (n : Nat) :
    Eval r15CodePack (num n) (.fork (irs14TmCode (.numeral n)) (.fork .leaf (num n))) :=
  lam_spec (r15CodeForkE_run (r15CodeForkE_run (.const _) (.var none))
    (r15CodeForkE_run (.const _) (.var none)))

/-- A single closed executable code transformer on the existing source encoding. -/
def r15CodeTransform : Tree := r15CodeThen r15CodePack r15CodeEval

/-- Literal AST specification and executable same-source invariant together. -/
theorem r15CodeTransform_exact (e : r15CodeNat) (δ : Nat → Tree) :
    Eval r15CodeTransform (irs14TmCode (r15CodeSource e))
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e))) := by
  simpa only [r15CodeTransform, r15CodeFolded, irs14FullC, irs14FullTmpl, ircK, IrcT.plug,
    IrcT.plug_ofTree] using
    r15CodeThen_eval (r15CodeEval_run e) (r15CodePack_run (r15CodeValue e))

/-- Coherence of the actual runtime transformer with ordinary substitution.
No conditions on the assignment are needed because this fragment is closed. -/
theorem r15CodeTransform_osubst (e : r15CodeNat) (δ : Nat → Tree)
    (σ : Nat → irs14Tm) :
    Eval r15CodeTransform (irs14TmCode ((r15CodeSource e).osubst σ))
      (.fork (irs14TmCode ((r15CodeFolded e).osubst σ))
        (irs14FullC δ ((r15CodeFolded e).osubst σ))) := by
  simpa only [r15CodeSource_osubst, r15CodeFolded_osubst] using
    r15CodeTransform_exact e δ

/-- Modal substitution likewise commutes with the returned literal code.
The separate binder lemmas specify the lifted assignments under let-box. -/
theorem r15CodeTransform_msubst (e : r15CodeNat) (δ : Nat → Tree)
    (τ : Nat → irs14Tm) :
    Eval r15CodeTransform (irs14TmCode ((r15CodeSource e).msubst τ))
      (.fork (irs14TmCode ((r15CodeFolded e).msubst τ))
        (irs14FullC δ ((r15CodeFolded e).msubst τ))) := by
  simpa only [r15CodeSource_msubst, r15CodeFolded_msubst] using
    r15CodeTransform_exact e δ

/-- Every returned pair represents exactly the folded, typed source. -/
theorem r15CodeTransform_typed (e : r15CodeNat) (δ : Nat → Tree) {ast exe : Tree}
    (h : Eval r15CodeTransform (irs14TmCode (r15CodeSource e)) (.fork ast exe)) :
    ast = irs14TmCode (r15CodeFolded e) ∧
      exe = irs14FullC δ (r15CodeFolded e) ∧ irs14Has [] [] (r15CodeFolded e) .nat := by
  have he := Tree.fork.inj (h.det (r15CodeTransform_exact e δ))
  exact ⟨he.1, he.2, r15CodeFolded_typed e [] []⟩

/-- Actual returned-code execution simulation; the compiler slot is not assumed. -/
theorem r15CodeReturned_simulation (e : r15CodeNat) (δ : Nat → Tree) {ast exe γ r : Tree}
    (ht : Eval r15CodeTransform (irs14TmCode (r15CodeSource e)) (.fork ast exe))
    (hs : Eval (irs14FullC δ (r15CodeSource e)) γ r) : Eval exe γ r := by
  obtain ⟨_, he, _⟩ := r15CodeTransform_typed e δ ht
  rw [he]
  exact r15CodeExecution_simulation e δ γ r hs

end TreeCalculus
