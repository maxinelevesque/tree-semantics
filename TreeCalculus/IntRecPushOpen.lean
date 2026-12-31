/-
# An independently embedded open runtime grammar

UNCOMPILED draft. This grammar contains genuinely used de Bruijn variables
and arbitrarily nested ordinary let binders (represented by source lambda/app).
The full-syntax residual theorem is reused only after its typing hypotheses
are discharged. All binder parameters have type Nat; there is no modal, box,
fix, arbitrary function-parameter or conditional constructor in this runtime
subgrammar. The source transformation in IntRecPushResidual is broader.

Not proved here. Host parsing/compilation is not itself an executing tree
program. Runtime realization, raw rejection and receiver costs are separate.
-/
import TreeCalculus.IntRecPushResidual

namespace TreeCalculus
open Tree

inductive irpNat where
  | var : Nat → irpNat
  | lit : Nat → irpNat
  | succ : irpNat → irpNat
  | pred : irpNat → irpNat
  | letE : irpNat → irpNat → irpNat
  deriving DecidableEq, Repr

def irpNatSource : irpNat → irs14Tm
  | .var i => .v i
  | .lit n => .numeral n
  | .succ e => .app .succ (irpNatSource e)
  | .pred e => .app .pred (irpNatSource e)
  | .letE a b => .app (.lam .nat (irpNatSource b)) (irpNatSource a)

/-- Minimal number of ordinary Nat slots required by the syntax. -/
def irpNatNeed : irpNat → Nat
  | .var i => i + 1
  | .lit _ => 0
  | .succ e | .pred e => irpNatNeed e
  | .letE a b => max (irpNatNeed a) (irpNatNeed b - 1)

theorem irpNat_typed (e : irpNat) : ∀ d, irpNatNeed e ≤ d →
    irs14Has [] (List.replicate d .nat) (irpNatSource e) .nat := by
  induction e with
  | var i =>
      intro d hd
      change i + 1 ≤ d at hd
      exact .v (by simp [show i < d by omega])
  | lit n => intro d hd; exact .numeral n
  | succ e ih => intro d hd; exact .app .succ (ih d hd)
  | pred e ih => intro d hd; exact .app .pred (ih d hd)
  | letE a b ih ih' =>
      intro d hd
      have ha : irpNatNeed a ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
      have hb : irpNatNeed b ≤ d + 1 := by
        have := Nat.le_trans (Nat.le_max_right (irpNatNeed a) (irpNatNeed b - 1)) hd
        omega
      exact .app (.lam (by simpa only [List.replicate_succ] using ih' (d + 1) hb)) (ih d ha)

def irpNatSucc : irpNat → irpNat
  | .lit n => .lit (n + 1)
  | e => .succ e

def irpNatPred : irpNat → irpNat
  | .lit n => .lit (n - 1)
  | e => .pred e

def irpNatFold : irpNat → irpNat
  | .var i => .var i
  | .lit n => .lit n
  | .succ e => irpNatSucc (irpNatFold e)
  | .pred e => irpNatPred (irpNatFold e)
  | .letE a b => .letE (irpNatFold a) (irpNatFold b)

theorem irpNatSucc_source (e : irpNat) :
    irpNatSource (irpNatSucc e) = irpApp .succ (irpNatSource e) := by cases e <;> rfl
theorem irpNatPred_source (e : irpNat) :
    irpNatSource (irpNatPred e) = irpApp .pred (irpNatSource e) := by cases e <;> rfl

theorem irpNatFold_source (e : irpNat) :
    irpNatSource (irpNatFold e) = irpTransform (irpNatSource e) := by
  induction e with
  | var i => rfl
  | lit n => rfl
  | succ e ih => simp only [irpNatFold, irpNatSource, irpTransform, irpNatSucc_source, ih]
  | pred e ih => simp only [irpNatFold, irpNatSource, irpTransform, irpNatPred_source, ih]
  | letE a b ih ih' => simp only [irpNatFold, irpNatSource, irpTransform, irpApp, ih, ih']

theorem irpNatFold_need (e : irpNat) : irpNatNeed (irpNatFold e) ≤ irpNatNeed e := by
  induction e with
  | var i => exact Nat.le_refl _
  | lit n => exact Nat.le_refl _
  | succ e ih => cases h : irpNatFold e <;> simp_all [irpNatFold, irpNatSucc, irpNatNeed]
  | pred e ih => cases h : irpNatFold e <;> simp_all [irpNatFold, irpNatPred, irpNatNeed]
  | letE a b ih ih' =>
      simp only [irpNatFold, irpNatNeed]
      omega

def irpNatRen (ξ : Nat → Nat) : irpNat → irpNat
  | .var i => .var (ξ i)
  | .lit n => .lit n
  | .succ e => .succ (irpNatRen ξ e)
  | .pred e => .pred (irpNatRen ξ e)
  | .letE a b => .letE (irpNatRen ξ a) (irpNatRen (ircLift ξ) b)

def irpNatUp (σ : Nat → irpNat) : Nat → irpNat
  | 0 => .var 0
  | i + 1 => irpNatRen Nat.succ (σ i)

def irpNatSub (σ : Nat → irpNat) : irpNat → irpNat
  | .var i => σ i
  | .lit n => .lit n
  | .succ e => .succ (irpNatSub σ e)
  | .pred e => .pred (irpNatSub σ e)
  | .letE a b => .letE (irpNatSub σ a) (irpNatSub (irpNatUp σ) b)

theorem irpNatRen_source (e : irpNat) : ∀ ξ,
    irpNatSource (irpNatRen ξ e) = (irpNatSource e).oren ξ := by
  induction e <;> intro ξ <;> simp_all [irpNatRen, irpNatSource, irs14Tm.oren]

theorem irpNatUp_source (σ : Nat → irpNat) :
    (fun i => irpNatSource (irpNatUp σ i)) = irs14FullOUp (fun i => irpNatSource (σ i)) := by
  funext i
  cases i <;> simp [irpNatUp, irs14FullOUp, irpNatSource, irpNatRen_source]

theorem irpNatSub_source (e : irpNat) : ∀ σ,
    irpNatSource (irpNatSub σ e) = (irpNatSource e).osubst (fun i => irpNatSource (σ i)) := by
  induction e <;> intro σ <;>
    simp_all [irpNatSub, irpNatSource, irs14Tm.osubst, irpNatUp_source]

/-- The actual compiler on this subgrammar is computable: it has no source
equality primitive or free-modal template slots. -/
def irpK (c : Tree) : Tree := .fork .leaf c
def irpS (c d : Tree) : Tree := .fork (.stem c) d
def irpThunk (c : Tree) : Tree := irpS (irpK (.stem c)) idT
def irpLam (c : Tree) : Tree :=
  .fork (.stem (irpK (.stem (.stem (irpK c))))) .leaf
def irpApply (f a : Tree) : Tree := irpS f (irpThunk a)
def irpVar (i : Nat) : Tree := irpS (irpK irs14Force) (ircProj i)

def irpNatCompile : irpNat → Tree
  | .var i => irpVar i
  | .lit n => irpK (num n)
  | .succ e => irpApply (irpK (irs14NatThunk .leaf)) (irpNatCompile e)
  | .pred e => irpApply (irpK (irs14NatThunk irs14NatPred)) (irpNatCompile e)
  | .letE a b => irpApply (irpLam (irpNatCompile b)) (irpNatCompile a)

/-- Literal executable identity with the existing source compiler, for every
modal assignment (the admitted grammar has no modal occurrences). -/
theorem irpNatCompile_source (e : irpNat) (δ : Nat → Tree) :
    irpNatCompile e = irs14FullC δ (irpNatSource e) := by
  induction e <;> simp_all [irpNatCompile, irpNatSource, irpVar, irpApply, irpLam,
    irpThunk, irpK, irpS, irs14FullC, irs14FullTmpl, irs14ThunkT, ircLamT,
    ircK, ircS, IrcT.plug, IrcT.plug_ofTree]

def irpNatCons (n : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => ρ i

/-- Protected observation specified without referring to optimizer/compiler. -/
def irpNatValue (ρ : Nat → Nat) : irpNat → Nat
  | .var i => ρ i
  | .lit n => n
  | .succ e => irpNatValue ρ e + 1
  | .pred e => irpNatValue ρ e - 1
  | .letE a b => irpNatValue (irpNatCons (irpNatValue ρ a) ρ) b

theorem irpNatSucc_value (e : irpNat) (ρ) :
    irpNatValue ρ (irpNatSucc e) = irpNatValue ρ e + 1 := by cases e <;> rfl
theorem irpNatPred_value (e : irpNat) (ρ) :
    irpNatValue ρ (irpNatPred e) = irpNatValue ρ e - 1 := by cases e <;> rfl
theorem irpNatFold_value (e : irpNat) : ∀ ρ,
    irpNatValue ρ (irpNatFold e) = irpNatValue ρ e := by
  induction e <;> intro ρ <;>
    simp_all only [irpNatFold, irpNatValue, irpNatSucc_value, irpNatPred_value]

/-- A used outer variable passes two genuinely used local binders. -/
def irpNatFamily (n : Nat) : irpNat :=
  .letE (.succ (.var 0))
    (.letE (.succ (.var 0))
      (.letE (.succ (.pred (.lit (n + 1)))) (.succ (.var 2))))

theorem irpNatFamily_need (n) : irpNatNeed (irpNatFamily n) = 1 := rfl

theorem irpNatFamily_different_envs :
    irpNatValue (fun _ => 2) (irpNatFamily 4) = 4 ∧
    irpNatValue (fun _ => 8) (irpNatFamily 4) = 10 := by decide

/-- This substitution enters three ordinary binders and retains the outer index. -/
theorem irpNatFamily_capture (n) :
    irpNatSub (fun _ => irpNat.var 5) (irpNatFamily n) =
      .letE (.succ (.var 5))
        (.letE (.succ (.var 0))
          (.letE (.succ (.pred (.lit (n + 1)))) (.succ (.var 2)))) := rfl

end TreeCalculus
