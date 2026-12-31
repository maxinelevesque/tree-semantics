/-
# Finite constructor schemas for the literal compiler and self-code wrapper

**`rpu14CompilerPattern_comp`** gives exact constructor templates for every
FO compiler rule. **`rpu14CompilerPattern_self`** covers the actual finite
fixed-point wrapper, including bracket abstraction and its quoted function
table. **`rpu14CompilerPattern_entry`** matches the literal final entry.
All templates are finite constructor patterns used by the runtime equality
checker, rather than extensional code replacements.

Not proved here. The corresponding Horn proof rules and canonical source
certificate generator must still assemble these templates into a valid root.
-/
import TreeCalculus.ReflPolyUniformCertClaims

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

inductive Rpu14PExpr (V : Type) where
  | var : V → Rpu14PExpr V
  | const : Rpu14Pattern → Rpu14PExpr V
  | app : Rpu14PExpr V → Rpu14PExpr V → Rpu14PExpr V

def rpu14PatternLiteral : Tree → Rpu14Pattern
  | leaf => .leaf
  | stem t => .stem (rpu14PatternLiteral t)
  | fork a b => .fork (rpu14PatternLiteral a) (rpu14PatternLiteral b)

theorem rpu14PatternLiteral_value (t : Tree) (ρ : Nat → Tree) :
    (rpu14PatternLiteral t).value ρ=t := by
  induction t with
  | leaf => rfl
  | stem t ih => exact congrArg Tree.stem ih
  | fork a b iha ihb => change fork _ _=fork _ _;rw [iha,ihb]

def rpu14PAbs {V : Type} : Rpu14PExpr (Option V) → Rpu14PExpr V
  | .var none => .const (.fork (.stem (.stem .leaf)) .leaf)
  | .var (some x) => .app (.const (.stem .leaf)) (.var x)
  | .const p => .const (.fork .leaf p)
  | .app a b => .app (.app (.const .leaf) (.app (.const .leaf) (rpu14PAbs a))) (rpu14PAbs b)

def rpu14PLam {V : Type} (γ : V → Rpu14Pattern) : Rpu14PExpr (Option V) → Rpu14Pattern
  | .var none => .fork (.stem (.stem .leaf)) .leaf
  | .var (some x) => .fork .leaf (γ x)
  | .const p => .fork .leaf p
  | .app a b => .fork (.stem (rpu14PLam γ a)) (rpu14PLam γ b)

def rpu14PEmpty : Empty → Rpu14Pattern := fun x => nomatch x

def rpu14PExt {V : Type} (γ : V → Rpu14Pattern) (p : Rpu14Pattern) : Option V → Rpu14Pattern
  | none => p
  | some x => γ x

def rpu14PTri {V : Type} (a b c : Rpu14PExpr V) : Rpu14PExpr V :=
  .app (.app (.const .leaf) (.app (.app (.const .leaf) a) b)) c

def rpu14PBranch1 (c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (rpu14PAbs (.app (.const c)
    (.app (.app (.const .leaf) (.app (.const (rpu14PatternLiteral fstT)) (.var none)))
      (.app (.app (.const .leaf) (.var (some none)))
        (.app (.const (rpu14PatternLiteral sndT)) (.var none))))))

def rpu14PBranch2 (c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (rpu14PAbs (rpu14PAbs (.app (.const c)
    (.app (.app (.const .leaf) (.app (.const (rpu14PatternLiteral fstT)) (.var none)))
      (.app (.app (.const .leaf) (.var (some none)))
        (.app (.app (.const .leaf) (.var (some (some none))))
          (.app (.const (rpu14PatternLiteral sndT)) (.var none))))))))

def rpu14PVarCompiler (nth : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app (.const nth)
    (.app (.const (rpu14PatternLiteral sndT)) (.var none)))

def rpu14PStemCompiler (c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app (.const .leaf) (.app (.const c) (.var none)))

def rpu14PForkCompiler (a b : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app (.app (.const .leaf) (.app (.const a) (.var none)))
    (.app (.const b) (.var none)))

def rpu14PCaseCompiler (e a b c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app
    (.app (rpu14PTri (.const a) (.const (rpu14PBranch1 b)) (.const (rpu14PBranch2 c)))
      (.app (.const e) (.var none))) (.var none))

def rpu14PCallCompiler (index e : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app
    (.app (.app (.const (rpu14PatternLiteral fstT)) (.var none)) (.const index))
    (.app (.const e) (.var none)))

def rpu14PBody (c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (rpu14PAbs (.app (.const c)
    (.app (.app (.const .leaf) (.var (some none)))
      (.app (.app (.const .leaf) (.var none)) (.const .leaf)))))

def rpu14PInner : Rpu14PExpr (Option (Option Empty)) :=
  .app (.app (.var (some none)) (.var (some none))) (.var none)

def rpu14POmega (f : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam rpu14PEmpty (.app (.const f) (rpu14PAbs rpu14PInner))

def rpu14PFix (f : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam (rpu14PExt rpu14PEmpty (rpu14POmega f)) rpu14PInner

def rpu14PSelf (table : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PFix (rpu14PLam rpu14PEmpty (rpu14PAbs
    (.app (.app (.const table) (.var none)) (.var (some none)))))

def rpu14PBodyArg : Rpu14PExpr (Option (Option Empty)) :=
  .app (.app (.const .leaf) (.var (some none)))
    (.app (.app (.const .leaf) (.var none)) (.const .leaf))

def rpu14PEntry (self body : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PLam (rpu14PExt rpu14PEmpty self) (.app (.const body) rpu14PBodyArg)

theorem rpu14CompilerPattern_comp (i f : Nat) (e a b c : FO) :
    (rpu14PVarCompiler (.var 0)).value (fun _ => nthT i)=comp (.var i) ∧
    (rpu14PStemCompiler (.var 0)).value (fun _ => comp e)=comp (.stem e) ∧
    (rpu14PForkCompiler (.var 0) (.var 1)).value
      (fun j => if j=0 then comp a else comp b)=comp (.fork a b) ∧
    (rpu14PCaseCompiler (.var 0) (.var 1) (.var 2) (.var 3)).value
      (fun j => match j with | 0 => comp e | 1 => comp a | 2 => comp b | _ => comp c)=
        comp (.case e a b c) ∧
    (rpu14PCallCompiler (.var 0) (.var 1)).value
      (fun j => if j=0 then num f else comp e)=comp (.call f e) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem rpu14CompilerPattern_body (body : FO) :
    (rpu14PBody (.var 0)).value (fun _ => comp body)=bodyT body := by rfl

theorem rpu14CompilerPattern_self (P : List FO) :
    (rpu14PSelf (.var 0)).value (fun _ => sel P)=fxCompile P := by rfl

theorem rpu14CompilerPattern_entry {P : List FO} {f : Nat} {body : FO} (h : P[f]?=some body) :
    (rpu14PEntry (.var 0) (.var 1)).value
      (fun j => if j=0 then fxCompile P else comp body)=fxEntry P f := by
  rw [fxEntry_eq h]
  rfl

end Tree
end TreeCalculus
