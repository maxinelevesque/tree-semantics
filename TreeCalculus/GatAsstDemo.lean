/-
# The assistant: examples

Open terms of the simply typed fragment, their normal forms, and the
assistant's answers, all computed by the kernel (`decide +kernel`) or shown
by `#eval`. Variables are de Bruijn indices `#i` (`#0` the most recent).

* **open β**: `x : Bool ⊢ (λy. y) x = x` (`gjEx_beta_derivable`);
* **open η**: `f : Bool ⇒ Bool ⊢ f = λy. f y` (`gjEx_etaArr_derivable`),
  `p : Bool × Bool ⊢ p = (fst p, snd p)` (`gjEx_etaPrd_derivable`), and η at a
  higher type, `F : (Bool ⇒ Bool) ⇒ Bool ⊢ λg. F g = F` (`gjEx_etaHi_derivable`);
* β under a neutral `if`: `x y : Bool ⊢ if x then (λz. z) y else false =
  if x then y else false` (`gjEx_ite_derivable`);
* **refuted**: `x y : Bool ⊢ if x then y else false = x` is not derivable; the
  normal forms differ and the set model separates the sides at `x = true`,
  `y = false` (`gjEx_and_not`);
* **no answer from the decision procedure**: `x : Bool ⊢ if x then true else
  false = x` (η for `Bool`, which `TT.pres` lacks) and
  `x : Bool, f : Bool ⇒ Bool ⊢ f (f (f x)) = f x` (true for every function on a
  two-element set): the normal forms differ and the set model agrees on both
  sides (`gjEx_etaBool_unknown`, `gjEx_f3_unknown`); neither is a
  βη-conversion of the fragment (`gjEx_etaBool_notConv`, `gjEx_f3_notConv`, by
  completeness); with a small search budget the assistant has no answer
  either (`gjEx_etaBool_assist`);
* **the assistant on raw judgements**: the recognizer reads the η-equation
  back from its translation and proves it (`gjEx_assist_eta`), refutes the
  `if` equation (`gjEx_assist_and`), and a judgement that is not a translated
  equation, `◇ ⊢ true[id] = true : Bool` with `TT.pres`'s own annotations, goes
  to the search, which proves it (`gjEx_assist_search`).

Not proved here. The certificates are not re-checked in the kernel (computing
one unfolds every scheme derivation, which the kernel would rebuild by running
the elaborator); their acceptance is the theorem `gjCert_check`. The
undecided examples are not shown to be underivable in `TT.pres`.
-/
import TreeCalculus.GatAsstAssist
import TreeCalculus.GatAsstComplete
import TreeCalculus.GatAsstProg

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- `x : Bool ⊢ (λy. y) x`. -/
def gjEx_betaL : GnTm [.bool] .bool := .app (.lam (.var .zero)) (.var .zero)
def gjEx_betaR : GnTm [.bool] .bool := .var .zero

/-- `f : Bool ⇒ Bool ⊢ f` and `λy. f y`. -/
def gjEx_etaArrL : GnTm [.arr .bool .bool] (.arr .bool .bool) := .var .zero
def gjEx_etaArrR : GnTm [.arr .bool .bool] (.arr .bool .bool) :=
  .lam (.app (.var (.succ .zero)) (.var .zero))

/-- `p : Bool × Bool ⊢ p` and `(fst p, snd p)`. -/
def gjEx_etaPrdL : GnTm [.prod .bool .bool] (.prod .bool .bool) := .var .zero
def gjEx_etaPrdR : GnTm [.prod .bool .bool] (.prod .bool .bool) := .pair (.fst (.var .zero)) (.snd (.var .zero))

/-- `F : (Bool ⇒ Bool) ⇒ Bool ⊢ λg. F g` and `F`. -/
def gjEx_etaHiL : GnTm [.arr (.arr .bool .bool) .bool] (.arr (.arr .bool .bool) .bool) :=
  .lam (.app (.var (.succ .zero)) (.var .zero))
def gjEx_etaHiR : GnTm [.arr (.arr .bool .bool) .bool] (.arr (.arr .bool .bool) .bool) := .var .zero

/-- `x y : Bool ⊢ if x then (λz. z) y else false` and `if x then y else false`
(`x` is `#0`, `y` is `#1`). -/
def gjEx_iteL : GnTm [.bool, .bool] .bool :=
  .ite (.var .zero) (.app (.lam (.var .zero)) (.var (.succ .zero))) .ff
def gjEx_iteR : GnTm [.bool, .bool] .bool := .ite (.var .zero) (.var (.succ .zero)) .ff

/-- `x y : Bool ⊢ x`, against `if x then y else false`. -/
def gjEx_andR : GnTm [.bool, .bool] .bool := .var .zero

/-- `x : Bool ⊢ if x then true else false` and `x`. -/
def gjEx_etaBoolL : GnTm [.bool] .bool := .ite (.var .zero) .tt .ff
def gjEx_etaBoolR : GnTm [.bool] .bool := .var .zero

/-- `x : Bool, f : Bool ⇒ Bool ⊢ f (f (f x))` and `f x` (`x` is `#0`, `f` is `#1`). -/
def gjEx_f3L : GnTm [.bool, .arr .bool .bool] .bool :=
  .app (.var (.succ .zero)) (.app (.var (.succ .zero)) (.app (.var (.succ .zero)) (.var .zero)))
def gjEx_f3R : GnTm [.bool, .arr .bool .bool] .bool := .app (.var (.succ .zero)) (.var .zero)

/-! ## Normal forms -/

#eval gjShowNf (gjNorm gjEx_betaL)     -- #0
#eval gjShowNf (gjNorm gjEx_etaArrL)   -- (λ. (#1 #0))
#eval gjShowNf (gjNorm gjEx_etaPrdL)   -- (fst #0, snd #0)
#eval gjShowNf (gjNorm gjEx_etaHiR)    -- (λ. (#1 (λ. (#1 #0))))
#eval gjShowNf (gjNorm gjEx_iteL)      -- (if #0 then #1 else false)
#eval gjShowNf (gjNorm gjEx_etaBoolL)  -- (if #0 then true else false)
#eval gjShowNf (gjNorm (.var .zero : GnTm [.arr .bool .bool] (.arr .bool .bool)))
#eval gjShowNf (gjNorm (.ite (.var .zero) (.var (.succ .zero)) (.lam (.var .zero)) :
  GnTm [.bool, .arr .bool .bool] (.arr .bool .bool)))   -- an `if` at a function type, η-expanded

/-! ## Equations proved by normalization -/

theorem gjEx_beta_norm : gjNormTm gjEx_betaL = gjNormTm gjEx_betaR := by decide +kernel
theorem gjEx_beta_derivable : Derivable TT.pres (gjEqJ gjEx_betaL gjEx_betaR) := gjEq_of_norm gjEx_beta_norm

theorem gjEx_etaArr_norm : gjNormTm gjEx_etaArrL = gjNormTm gjEx_etaArrR := by decide +kernel
theorem gjEx_etaArr_derivable : Derivable TT.pres (gjEqJ gjEx_etaArrL gjEx_etaArrR) :=
  gjEq_of_norm gjEx_etaArr_norm

theorem gjEx_etaPrd_norm : gjNormTm gjEx_etaPrdL = gjNormTm gjEx_etaPrdR := by decide +kernel
theorem gjEx_etaPrd_derivable : Derivable TT.pres (gjEqJ gjEx_etaPrdL gjEx_etaPrdR) :=
  gjEq_of_norm gjEx_etaPrd_norm

theorem gjEx_etaHi_norm : gjNormTm gjEx_etaHiL = gjNormTm gjEx_etaHiR := by decide +kernel
theorem gjEx_etaHi_derivable : Derivable TT.pres (gjEqJ gjEx_etaHiL gjEx_etaHiR) :=
  gjEq_of_norm gjEx_etaHi_norm

theorem gjEx_ite_norm : gjNormTm gjEx_iteL = gjNormTm gjEx_iteR := by decide +kernel
theorem gjEx_ite_derivable : Derivable TT.pres (gjEqJ gjEx_iteL gjEx_iteR) := gjEq_of_norm gjEx_ite_norm

/-! ## A refutation -/

theorem gjEx_and_normNe : gjNormTm gjEx_iteR ≠ gjNormTm gjEx_andR := by decide +kernel
theorem gjEx_and_refute : gjRefute gjEx_iteR gjEx_andR = true := by decide +kernel
/-- **`x y : Bool ⊢ if x then y else false = x` is not derivable.** -/
theorem gjEx_and_not : ¬ Derivable TT.pres (gjEqJ gjEx_iteR gjEx_andR) := gjRefute_sound gjEx_and_refute

/-! ## No answer from the decision procedure -/

theorem gjEx_etaBool_unknown :
    gjNormTm gjEx_etaBoolL ≠ gjNormTm gjEx_etaBoolR ∧ gjRefute gjEx_etaBoolL gjEx_etaBoolR = false := by
  decide +kernel

theorem gjEx_f3_unknown :
    gjNormTm gjEx_f3L ≠ gjNormTm gjEx_f3R ∧ gjRefute gjEx_f3L gjEx_f3R = false := by
  decide +kernel

theorem gjEx_etaBool_decide :
    (gjDecideV gjEx_etaBoolL gjEx_etaBoolR).isProved = false ∧
      (gjDecideV gjEx_etaBoolL gjEx_etaBoolR).isRefuted = false := by
  decide +kernel

/-- **Neither is a βη-conversion of the fragment**: their normal forms differ
(`gjNot_conv`, from completeness). -/
theorem gjEx_etaBool_notConv : ¬ GjConv gjEx_etaBoolL gjEx_etaBoolR := gjNot_conv gjEx_etaBool_unknown.1

theorem gjEx_f3_notConv : ¬ GjConv gjEx_f3L gjEx_f3R := gjNot_conv gjEx_f3_unknown.1

/-- With fuel 2 the search finds nothing either: no answer. -/
theorem gjEx_etaBool_assist :
    (gjAssistFrag [] 2 0 gjEx_etaBoolL gjEx_etaBoolR).isProved = false ∧
      (gjAssistFrag [] 2 0 gjEx_etaBoolL gjEx_etaBoolR).isRefuted = false := by
  decide +kernel

/-! ## The assistant on raw judgements -/

/-- The recognizer reads the η-equation back from its translation. -/
theorem gjEx_recog_eta : (gjRecog (gjEqJ gjEx_etaArrL gjEx_etaArrR)).isSome = true := by decide +kernel

/-- **The assistant proves the η-equation**, given as a judgement of `TT.pres`. -/
theorem gjEx_assist_eta : (gjAssist [] 0 0 (gjEqJ gjEx_etaArrL gjEx_etaArrR)).isProved = true := by
  decide +kernel

/-- **The assistant refutes** `if x then y else false = x`, given as a judgement. -/
theorem gjEx_assist_and : (gjAssist [] 0 0 (gjEqJ gjEx_iteR gjEx_andR)).isRefuted = true := by
  decide +kernel

/-- `◇ ⊢ true[id] = true : Bool`, written with `TT.pres`'s own annotations (axiom 52):
not the translation of an equation of the fragment. -/
def gjEx_trueId : Judgement :=
  .tmEq [] (tmSub emp emp (boolTy emp) (trueTm emp) (idS emp)) (trueTm emp) (TmS emp (boolTy emp))

theorem gjEx_trueId_unrecognized : (gjRecog gjEx_trueId).isSome = false := by decide +kernel

/-- **Normalization does not apply; the search proves it.** -/
theorem gjEx_assist_search : (gjAssist [] 10 0 gjEx_trueId).isProved = true := by decide +kernel

theorem gjEx_trueId_derivable : Derivable TT.pres gjEx_trueId :=
  GjVerdict.derivable_of_isProved gjEx_assist_search

/-! ## Axioms used -/

#print axioms gjCert_check
#print axioms gjNorm_complete
#print axioms gjAssist_correct
#print axioms gjAssist_complete
#print axioms gjEx_and_not
#print axioms gjEx_assist_search
#print axioms gjDecT_iff

end Gat
end TreeCalculus
