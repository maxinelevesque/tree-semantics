/-
# Exact arbitrary-field values of literal compiler templates

**`rpu14PVar_value`**, **`rpu14PStem_value`**, **`rpu14PFork_value`**,
**`rpu14PCase_value`** and **`rpu14PCall_value`** compute the real original
compiler closure from arbitrary authenticated child tree fields. The proofs
are literal constructor equalities, including case branch abstraction.

Not proved here. Compiler-rule soundness/canonical generation and final
table/self-code/resource-root assembly remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileRules

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PVar_value (p : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PVarCompiler p).value ρ=lam ρ0
      (.app (.const (p.value ρ)) (.app (.const sndT) (.var none))) := by rfl

theorem rpu14PStem_value (p : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PStemCompiler p).value ρ=lam ρ0
      (.app (.const leaf) (.app (.const (p.value ρ)) (.var none))) := by rfl

theorem rpu14PFork_value (a b : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PForkCompiler a b).value ρ=lam ρ0
      (.app (.app (.const leaf) (.app (.const (a.value ρ)) (.var none)))
        (.app (.const (b.value ρ)) (.var none))) := by rfl

theorem rpu14PCase_value (e a b c : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PCaseCompiler e a b c).value ρ=lam ρ0
      (.app (.app (tri (.const (a.value ρ)) (.const (branch1 (b.value ρ))) (.const (branch2 (c.value ρ))))
        (.app (.const (e.value ρ)) (.var none))) (.var none)) := by rfl

theorem rpu14PCall_value (index e : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PCallCompiler index e).value ρ=lam ρ0
      (.app (.app (.app (.const fstT) (.var none)) (.const (index.value ρ)))
        (.app (.const (e.value ρ)) (.var none))) := by rfl

theorem rpu14PBody_value (p : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PBody p).value ρ=lam ρ0 (abs (.app (.const (p.value ρ))
      (.app (.app (.const leaf) (.var (some none)))
        (.app (.app (.const leaf) (.var none)) (.const leaf))))) := by rfl

theorem rpu14PSelf_value (p : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PSelf p).value ρ=fxFix (lam ρ0 (abs
      (.app (.app (.const (p.value ρ)) (.var none)) (.var (some none))))) := by rfl

theorem rpu14PEntry_value (self body : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PEntry self body).value ρ=lam (ext ρ0 (self.value ρ))
      (.app (.const (body.value ρ)) bodyArg) := by rfl

end Tree
end TreeCalculus
