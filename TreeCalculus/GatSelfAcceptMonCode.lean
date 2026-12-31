/-
# Concrete certificate data for the two-generator monoid fragment

The data grammar has exactly the previously specified equation constructors.
Its interpretation is an actual `Deriv`, using the original rule tags and
original monoid axiom indices. No existence choice selects certificates.

* **`gsa14MonData_check`**: every grammar datum's concrete certificate passes
  the actual external checker on its literal two-variable conclusion.
* **`gsa14MonDataAccept`**: that very certificate's original numeric code is
  accepted by the whole literal internal checker.

Not proved here. A numeric grammar recognizer or an internal soundness term
for accepted numeric fragment codes. The syntactic data-to-code link here is
one prerequisite for that theorem.
-/
import TreeCalculus.GatSelfAcceptMonFrag

namespace TreeCalculus
namespace Gat

/-- Computational proof data for exactly the useful equation fragment. -/
inductive gsa14MonD : gsa14MonT → gsa14MonT → Type where
  | refl (a) : gsa14MonD a a
  | symm {a b} : gsa14MonD a b → gsa14MonD b a
  | trans {a c} (b) : gsa14MonD a b → gsa14MonD b c → gsa14MonD a c
  | mul {a a' b b'} : gsa14MonD a a' → gsa14MonD b b' → gsa14MonD (.mul a b) (.mul a' b')
  | unitL (a) : gsa14MonD (.mul .unit a) a
  | unitR (a) : gsa14MonD (.mul a .unit) a
  | assoc (a b c) : gsa14MonD (.mul (.mul a b) c) (.mul a (.mul b c))

theorem gsa14MonData_forget {a b : gsa14MonT} : gsa14MonD a b → gsa14MonEq a b
  | .refl a => .refl a
  | .symm h => .symm (gsa14MonData_forget h)
  | .trans _ h1 h2 => .trans (gsa14MonData_forget h1) (gsa14MonData_forget h2)
  | .mul h1 h2 => .mul (gsa14MonData_forget h1) (gsa14MonData_forget h2)
  | .unitL a => .unitL a
  | .unitR a => .unitR a
  | .assoc a b c => .assoc a b c

/-- The literal typing certificate for each syntactic monoid term. -/
def gsa14MonTermD : gsa14MonT → Deriv
  | .x => .var Examples.Mon.dCtx2
  | .y => .var Examples.Mon.dCtx2
  | .unit => .op (.argsNil Examples.Mon.dCtx2)
  | .mul a b => .op (.argsCons (gsa14MonTermD a) (.argsCons (gsa14MonTermD b) (.argsNil Examples.Mon.dCtx2)))

/-- The literal original-rule certificate for each equation datum. -/
def gsa14MonDeriv {a b : gsa14MonT} : gsa14MonD a b → Deriv
  | .refl a => .refl (gsa14MonTermD a)
  | .symm h => .symm (gsa14MonDeriv h)
  | .trans b h1 h2 => .trans (gsa14MonTerm b) (gsa14MonDeriv h1) (gsa14MonDeriv h2)
  | .mul h1 h2 => .opCong (.argsEqCons (gsa14MonDeriv h1) (.argsEqCons (gsa14MonDeriv h2) (.argsEqNil Examples.Mon.dCtx2)))
  | .unitL a => .ax 3 [gsa14MonTerm a] (.argsCons (gsa14MonTermD a) (.argsNil Examples.Mon.dCtx2))
  | .unitR a => .ax 4 [gsa14MonTerm a] (.argsCons (gsa14MonTermD a) (.argsNil Examples.Mon.dCtx2))
  | .assoc a b c => .ax 5 [gsa14MonTerm a, gsa14MonTerm b, gsa14MonTerm c] (.argsCons (gsa14MonTermD a)
      (.argsCons (gsa14MonTermD b) (.argsCons (gsa14MonTermD c) (.argsNil Examples.Mon.dCtx2))))

theorem gsa14MonTermD_check (a : gsa14MonT) :
    check Examples.Mon.pres (.tm gsa14MonCtx2 (gsa14MonTerm a) Examples.Mon.M) (gsa14MonTermD a) = true := by
  have hCtx := gsa14MonCtxCheck
  induction a <;> simp_all [gsa14MonTermD, gsa14MonTerm, check, gsa14MonCtx2,
    Examples.Mon.pres, Examples.Mon.M, Examples.Mon.e, Examples.Mon.mul, Srt.subst, Tm.substL]

theorem gsa14MonData_check {a b : gsa14MonT} (h : gsa14MonD a b) :
    check Examples.Mon.pres (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M)
      (gsa14MonDeriv h) = true := by
  induction h <;> simp_all [gsa14MonDeriv, gsa14MonTerm, check, gsa14MonCtx2,
    Examples.Mon.pres, Examples.Mon.M, Examples.Mon.e, Examples.Mon.mul, Srt.subst, Tm.substL, Tm.subst]
  all_goals repeat' (first | exact gsa14MonCtxCheck | exact gsa14MonTermD_check _ | constructor)

/-- The exact numeric certificate is the original `gskCodeD` encoding. -/
def gsa14MonDataCode {a b : gsa14MonT} (h : gsa14MonD a b) : Nat := gskCodeD (gsa14MonDeriv h)

/-- The actual whole closed checker accepts this very concrete certificate. -/
theorem gsa14MonDataAccept {a b : gsa14MonT} (h : gsa14MonD a b) :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp (gskHt (gsa14MonDeriv h) + 1))
      (giNum Examples.TT.emp (gskCodePres Examples.Mon.pres))
      (giNum Examples.TT.emp (gskProb (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M)
        (gsa14MonDeriv h)))) (ginTt Examples.TT.emp) (Examples.CwF.TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14Accept _ _ _ _ (gsa14MonData_check h) (Nat.lt_succ_self _)

end Gat
end TreeCalculus
