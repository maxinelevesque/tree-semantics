/-
# The assistant: deciding equations of open terms, three ways

For two terms `t u : GnTm Γ A` of the simply typed fragment, open, at any
type, `gjDecideV t u` answers, about `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧` in `TT.pres`:

* **proved**, with a derivation that `check` accepts, when the normal forms of
  `GatAsstNbE` agree (the certificates of `GatAsstCert`);
* **refuted**, with a proof that the equation is not derivable, when the two
  terms take different values in the set model of `GatTTSem` at one of the
  environments it tries (`gjEnvs`): the set model is sound for every
  derivable equation, and it interprets the translation of an open term as
  its standard value, a function of the environment (`gjSem_eq`, extending
  round 4's `gnComplete` from closed booleans to open terms at all types);
* **unknown** otherwise.

Both definite answers are correct by construction (`gjDecideV_sound`). The
answer is *unknown* exactly when the normal forms differ and no tried
environment separates the values (`gjDecideV_unknown`). That happens, for
instance, for `x ⊢ if x then true else false = x` (`GatAsstDemo`): the
normal forms differ (`TT.pres` has no η-law for `Bool`), but the set model,
which has η for `Bool`, identifies the two; and for `f ⊢ f (f (f x)) = f x`
over `f : Bool ⇒ Bool`, which holds in the set model because `Bool` is
finite. Whether such equations are derivable in `TT.pres` is not decided
here (`GatAsstComplete` shows they are not βη-conversions of the fragment).

The environments tried are a fixed finite list: all of them for contexts of
booleans and products, and at a function type `Bool ⇒ B` the functions
built from the values tried at `B` (all functions when `B`'s list is
exhaustive, for instance `B = Bool`, but not in general: at
`B = (Bool × Bool) ⇒ Bool` the inner functions are constant), while at other
function types only constant functions; a refutation needs
only one separating environment, so the list need not be complete.

* `gjSem_eq`, **`gjNot_derivable`**   a derivable equation has equal values in the set model
* `gjVals`, `gjDiff`, `gjDiff_ne`, `gjEnvs`, `gjRefute`, **`gjRefute_sound`**
* **`GjVerdict`**, `GjVerdict.isProved`, `GjVerdict.isRefuted`, `gjDecideV`,
  **`gjDecideV_sound`**, **`gjDecideV_proved`**, `gjDecideV_unknown`

Not proved here. That the set model separates all equations it could
(completeness of the tried environments), and anything about the unknown
cases beyond what is stated.
-/
import TreeCalculus.GatAsstCert
import TreeCalculus.GatNbESem

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## The set model refutes -/

/-- A derivable equation between translated open terms has equal values in the
set model: the translations denote `gnEval t` and `gnEval u` (`gnS_tm`). -/
theorem gjSem_eq {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A))) : gnEval t = gnEval u := by
  have H : tsModel.toModel.ev [] (gnTm t) = tsModel.toModel.ev [] (gnTm u) :=
    (tsModel_sound h [] trivial).2
  rw [gnS_tm t, gnS_tm u] at H
  exact eq_of_heq (TsV.tm.inj H).2.2

/-- **Different values, at one environment: not derivable.** -/
theorem gjNot_derivable {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (ρ : GnEnv Γ)
    (h : gnEval t ρ ≠ gnEval u ρ) : ¬ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A)) :=
  fun hd => h (congrFun (gjSem_eq hd) ρ)

/-- Some values of each type (all of them for booleans and products, all
functions on `Bool` into a type whose values are all listed, constant
functions otherwise). -/
def gjVals : (A : GnTy) → List (GnDen A)
  | .bool => [true, false]
  | .prod A B => (gjVals A).flatMap (fun a => (gjVals B).map (fun b => (⟨a, b⟩ : GnDen (.prod A B))))
  | .arr .bool B => (gjVals B).flatMap (fun x => (gjVals B).map (fun y => (fun c => cond c x y : GnDen (.arr .bool B))))
  | .arr (.arr _ _) B => (gjVals B).map (fun b => fun _ => b)
  | .arr (.prod _ _) B => (gjVals B).map (fun b => fun _ => b)

/-- A test that two values differ: at booleans, by comparison; at products,
componentwise; at functions, at one of the listed arguments. -/
def gjDiff : (A : GnTy) → GnDen A → GnDen A → Bool
  | .bool, x, y => x != y
  | .prod A B, x, y => gjDiff A x.1 y.1 || gjDiff B x.2 y.2
  | .arr A B, f, g => (gjVals A).any (fun a => gjDiff B (f a) (g a))

theorem gjDiff_ne : ∀ (A : GnTy) (x y : GnDen A), gjDiff A x y = true → x ≠ y
  | .bool, x, y, h => by simpa [gjDiff] using h
  | .prod A B, x, y, h => by
    intro e
    subst e
    simp only [gjDiff, Bool.or_eq_true] at h
    rcases h with h | h
    · exact gjDiff_ne A _ _ h rfl
    · exact gjDiff_ne B _ _ h rfl
  | .arr A B, f, g, h => by
    intro e
    subst e
    simp only [gjDiff, List.any_eq_true] at h
    obtain ⟨a, _, ha⟩ := h
    exact gjDiff_ne B _ _ ha rfl

/-- The environments tried: all combinations of the listed values. -/
def gjEnvs : (Γ : List GnTy) → List (GnEnv Γ)
  | [] => [PUnit.unit]
  | A :: Γ => (gjEnvs Γ).flatMap (fun ρ => (gjVals A).map (fun a => (⟨ρ, a⟩ : GnEnv (A :: Γ))))

/-- **The refutation test**: some tried environment separates the values. -/
def gjRefute {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : Bool :=
  (gjEnvs Γ).any (fun ρ => gjDiff A (gnEval t ρ) (gnEval u ρ))

theorem gjRefute_sound {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : gjRefute t u = true) :
    ¬ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A)) := by
  simp only [gjRefute, List.any_eq_true] at h
  obtain ⟨ρ, _, hρ⟩ := h
  exact gjNot_derivable ρ (gjDiff_ne A _ _ hρ)

/-! ## Verdicts -/

/-- **A verdict on a judgement of `TT.pres`**: a derivation that `check`
accepts, a proof that it is not derivable, or no answer. -/
inductive GjVerdict (J : Judgement) : Type where
  | proved (d : Deriv) (h : check TT.pres J d = true)
  | refuted (h : ¬ Derivable TT.pres J)
  | unknown

def GjVerdict.isProved {J : Judgement} : GjVerdict J → Bool
  | .proved _ _ => true
  | _ => false

def GjVerdict.isRefuted {J : Judgement} : GjVerdict J → Bool
  | .refuted _ => true
  | _ => false

/-- What a verdict claims, as a proposition. -/
def GjVerdict.Correct {J : Judgement} : GjVerdict J → Prop
  | .proved d _ => check TT.pres J d = true ∧ Derivable TT.pres J
  | .refuted _ => ¬ Derivable TT.pres J
  | .unknown => True

/-- **Every verdict is correct**: by construction. -/
theorem GjVerdict.correct {J : Judgement} : (v : GjVerdict J) → v.Correct
  | .proved _ h => ⟨h, check_sound _ h⟩
  | .refuted h => h
  | .unknown => trivial

theorem GjVerdict.derivable_of_isProved {J : Judgement} {v : GjVerdict J} (h : v.isProved = true) :
    Derivable TT.pres J := by
  cases v with
  | proved d hd => exact check_sound _ hd
  | refuted _ => cases h
  | unknown => cases h

theorem GjVerdict.not_derivable_of_isRefuted {J : Judgement} {v : GjVerdict J} (h : v.isRefuted = true) :
    ¬ Derivable TT.pres J := by
  cases v with
  | proved _ _ => cases h
  | refuted hr => exact hr
  | unknown => cases h

/-- The judgement `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧`. -/
abbrev gjEqJ {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : Judgement :=
  .tmEq [] (gnTm t) (gnTm u) (gnSort Γ A)

/-- **The decision procedure**: compare normal forms (with a certificate), else
look for a separating environment, else no answer. -/
def gjDecideV {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : GjVerdict (gjEqJ t u) :=
  if h : gjNormTm t = gjNormTm u then .proved (gjEqCert t u h).1 (gjEqCert t u h).2
  else if hr : gjRefute t u = true then .refuted (gjRefute_sound hr)
  else .unknown

theorem gjDecideV_sound {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : (gjDecideV t u).Correct :=
  GjVerdict.correct _

/-- **Equal normal forms: proved.** -/
theorem gjDecideV_proved {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : gjNormTm t = gjNormTm u) :
    (gjDecideV t u).isProved = true := by
  unfold gjDecideV
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- No answer only when the normal forms differ and no tried environment separates
the values. -/
theorem gjDecideV_unknown {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : (gjDecideV t u).isProved = false ∧ (gjDecideV t u).isRefuted = false) :
    gjNormTm t ≠ gjNormTm u ∧ gjRefute t u = false := by
  unfold gjDecideV at h
  by_cases h1 : gjNormTm t = gjNormTm u
  · rw [dite_eq_left_of_eq_true (eq_true h1)] at h
    exact absurd h.1 (by simp [GjVerdict.isProved])
  · rw [dite_eq_right_of_eq_false (eq_false h1)] at h
    by_cases h2 : gjRefute t u = true
    · rw [dite_eq_left_of_eq_true (eq_true h2)] at h
      exact absurd h.2 (by simp [GjVerdict.isRefuted])
    · exact ⟨h1, by simpa using h2⟩

end Gat
end TreeCalculus
