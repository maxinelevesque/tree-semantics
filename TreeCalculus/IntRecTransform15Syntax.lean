/-
# Closed arithmetic constant folding in the native full source language

`r15CodeNat` permits arbitrary nesting of successor and saturating predecessor.
`r15CodeFolded` replaces the entire expression by its computed numeral.
Typing, both substitutions, explicit binder placement, actual execution,
directed simulation and the declared observation grammar are separate claims.

Not proved here. There is no transform of arbitrary open source, no hole
under quotation or fix in the observation grammar, no quotation congruence,
no categorical exposure law and no resource bound. The executable AST reader
and reflective client are constructed in the following modules.
-/
import TreeCalculus.IntRecSourceFullEquations

namespace TreeCalculus

open Tree

/-- A closed, unbounded arithmetic fragment; predecessor saturates at zero. -/
inductive r15CodeNat where
  | lit : Nat → r15CodeNat
  | succ : r15CodeNat → r15CodeNat
  | pred : r15CodeNat → r15CodeNat
  deriving DecidableEq, Repr

def r15CodeSource : r15CodeNat → irs14Tm
  | .lit n => .numeral n
  | .succ e => .app .succ (r15CodeSource e)
  | .pred e => .app .pred (r15CodeSource e)

def r15CodeValue : r15CodeNat → Nat
  | .lit n => n
  | .succ e => r15CodeValue e + 1
  | .pred e => r15CodeValue e - 1

def r15CodeFolded (e : r15CodeNat) : irs14Tm := .numeral (r15CodeValue e)

theorem r15CodeSource_typed (e : r15CodeNat) (Δ Γ : List irs14Ty) :
    irs14Has Δ Γ (r15CodeSource e) .nat := by
  induction e with
  | lit n => exact .numeral n
  | succ e ih => exact .app .succ ih
  | pred e ih => exact .app .pred ih

theorem r15CodeFolded_typed (e : r15CodeNat) (Δ Γ : List irs14Ty) :
    irs14Has Δ Γ (r15CodeFolded e) .nat := .numeral _

/-- Closedness is syntactic and holds for arbitrary, even untyped assignments. -/
theorem r15CodeSource_osubst (e : r15CodeNat) (σ : Nat → irs14Tm) :
    (r15CodeSource e).osubst σ = r15CodeSource e := by
  induction e <;> simp_all [r15CodeSource, irs14Tm.osubst]

theorem r15CodeSource_msubst (e : r15CodeNat) (τ : Nat → irs14Tm) :
    (r15CodeSource e).msubst τ = r15CodeSource e := by
  induction e <;> simp_all [r15CodeSource, irs14Tm.msubst]

theorem r15CodeSource_oren (e : r15CodeNat) (ξ : Nat → Nat) :
    (r15CodeSource e).oren ξ = r15CodeSource e := by
  induction e <;> simp_all [r15CodeSource, irs14Tm.oren]

theorem r15CodeSource_mren (e : r15CodeNat) (ξ : Nat → Nat) :
    (r15CodeSource e).mren ξ = r15CodeSource e := by
  induction e <;> simp_all [r15CodeSource, irs14Tm.mren]

theorem r15CodeFolded_osubst (e : r15CodeNat) (σ : Nat → irs14Tm) :
    (r15CodeFolded e).osubst σ = r15CodeFolded e := rfl

theorem r15CodeFolded_msubst (e : r15CodeNat) (τ : Nat → irs14Tm) :
    (r15CodeFolded e).msubst τ = r15CodeFolded e := rfl

/-- The ordinary binder lifts the assignment; the closed fragment is unaffected. -/
theorem r15CodeOrdBinder (e : r15CodeNat) (A : irs14Ty) (σ : Nat → irs14Tm) :
    (irs14Tm.lam A (r15CodeSource e)).osubst σ = .lam A (r15CodeSource e) ∧
    (irs14Tm.lam A (r15CodeFolded e)).osubst σ = .lam A (r15CodeFolded e) := by
  simp only [irs14Tm.osubst, r15CodeSource_osubst, r15CodeFolded_osubst,
    and_self]

/-- Let-box lifts modal substitution in its body, preserving the fresh index. -/
theorem r15CodeModalBinder (e : r15CodeNat) (Q : irs14Tm) (τ : Nat → irs14Tm) :
    (irs14Tm.letbox Q (r15CodeSource e)).msubst τ =
      .letbox (Q.msubst τ) (r15CodeSource e) ∧
    (irs14Tm.letbox Q (r15CodeFolded e)).msubst τ =
      .letbox (Q.msubst τ) (r15CodeFolded e) := by
  simp only [irs14Tm.msubst, r15CodeSource_msubst, r15CodeFolded_msubst,
    and_self]

/-- Ordinary substitution under let-box shifts its substituends modally. -/
theorem r15CodeModalOrdBinder (e : r15CodeNat) (Q : irs14Tm) (σ : Nat → irs14Tm) :
    (irs14Tm.letbox Q (r15CodeSource e)).osubst σ =
      .letbox (Q.osubst σ) (r15CodeSource e) ∧
    (irs14Tm.letbox Q (r15CodeFolded e)).osubst σ =
      .letbox (Q.osubst σ) (r15CodeFolded e) := by
  simp only [irs14Tm.osubst, r15CodeSource_osubst, r15CodeFolded_osubst,
    and_self]

/-- Placement beneath quotation is typed because the ordinary context is empty.
This is a typing fact, not a quotation-congruence assertion. -/
theorem r15CodeQuotation_typed (e : r15CodeNat) (Δ Γ : List irs14Ty) :
    irs14Has Δ Γ (.box (r15CodeSource e)) (.box .nat) ∧
    irs14Has Δ Γ (.box (r15CodeFolded e)) (.box .nat) :=
  ⟨.box (r15CodeSource_typed e Δ []), .box (r15CodeFolded_typed e Δ [])⟩

theorem r15CodeSource_bound (e : r15CodeNat) (d : Nat) :
    irs14FullMBound d (r15CodeSource e) := by
  induction e <;> simp_all [r15CodeSource, irs14FullMBound]

theorem r15CodeSource_ast (e : r15CodeNat) (d : Nat) (δ : Nat → Tree) :
    (irs14FullAstT d (r15CodeSource e)).plug δ = irs14TmCode (r15CodeSource e) := by
  induction e <;>
    simp_all [r15CodeSource, irs14FullAstT, irs14TmCode, irs14AstNode,
      IrcT.plug, IrcT.plug_ofTree]

/-- Execution of the original source, proved from the actual CBN primitive runs. -/
theorem r15CodeSource_run (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (r15CodeSource e)) γ (num (r15CodeValue e)) := by
  induction e with
  | lit n => exact irs14Full_numeral δ γ n
  | succ e ih =>
    apply irs14Full_app
    · simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
      exact Eval.k _ _
    · exact irs14FullNatSucc _ (irs14Force_eval ih)
  | pred e ih =>
    apply irs14Full_app
    · simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
      exact Eval.k _ _
    · exact irs14FullNatPred _ (irs14Force_eval ih)

theorem r15CodeFolded_run (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (r15CodeFolded e)) γ (num (r15CodeValue e)) :=
  irs14Full_numeral δ γ _

/-- Directed simulation is stated separately from structural and observed equality. -/
theorem r15CodeExecution_simulation (e : r15CodeNat) (δ : Nat → Tree) (γ r : Tree)
    (h : Eval (irs14FullC δ (r15CodeSource e)) γ r) :
    Eval (irs14FullC δ (r15CodeFolded e)) γ r := by
  cases h.det (r15CodeSource_run e δ γ)
  exact r15CodeFolded_run e δ γ

theorem r15CodeExecution_exact (e : r15CodeNat) (δ : Nat → Tree) (γ r : Tree) :
    Eval (irs14FullC δ (r15CodeSource e)) γ r ↔
      Eval (irs14FullC δ (r15CodeFolded e)) γ r :=
  irs14FullKnown_exact (r15CodeSource_run e δ γ) (r15CodeFolded_run e δ γ) r

/-- Exactly `irs14FullCtx`: ordinary/modal binders are admitted as specified
there, but no hole beneath box or fix is admitted. -/
theorem r15CodeObservation_preserved (e : r15CodeNat) (Δ Γ : List irs14Ty) :
    irs14FullObsEq irs14FullC Δ Γ (r15CodeSource e) (r15CodeFolded e) .nat :=
  irs14FullObs_binary (irs14FullExact (r15CodeSource_typed e Δ Γ)
    (r15CodeFolded_typed e Δ Γ) (r15CodeExecution_exact e))

end TreeCalculus
