/-
# The assistant completed, IV: conservativity, and a decision with no "unknown"

**Conservativity of `TT.pres` over the simply typed fragment, for equations.**
If `TT.pres` derives `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧` for open terms `t u : GnTm Γ A` of
the fragment (`→`, `×`, `Bool`, at any type, in any context), then `t` and `u`
have the same normal form (`gjaConservative`). The derivation may pass through
anything `TT.pres` has (dependent Π and Σ, `if` into dependent motives, the
universe and `El`, `Fam`): the proof is soundness of the normalizing model of
`GatAsst2Model`, which satisfies all 73 declarations, interprets `⟦t⟧` by
`gjaEval t` (`GatAsst2Frag`), and reads `gjaEval t` back to `gjNorm t`
(`GatAsst2Rel`). With round 7's certificates (`gjEq_of_norm`) this is a
decision procedure:

  `Derivable TT.pres (⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧) ↔ gjNorm t = gjNorm u`   (`gjaDecide_iff`).

So the equational theory that `TT.pres` induces on the fragment is exactly
equality of normal forms; it has no η-law for `Bool` (`if x then true else
false = x` is not derivable, `gjaEx_etaBool_not`), no law of finite types
(`f (f (f x)) = f x` is not derivable, `gjaEx_f3_not`), and contains
βη-conversion (`gjConv_derivable`).

**The decision with certificates** (`gjaDecide`) answers *proved*, with a
derivation that `check` accepts, or *refuted*, with a proof of
non-derivability, for every equation of the fragment: never *unknown*
(`gjaDecide_decided`), and correctly (`gjaDecide_proved_iff`,
`gjaDecide_refuted_iff`). Every equation that round 7's `gjDecideV` left
open is now known not to be derivable (`gjaDecideV_unknown_not`). The
assistant `gjaAssist` uses it on every recognized equation (`gjaAssist_decided`)
and searches otherwise; every answer is correct (`gjaAssist_correct`).

* **`gjaConservative`**           `Derivable TT.pres (gjEqJ t u) → gjNorm t = gjNorm u`
* **`gjaDecide_iff`**             `Derivable TT.pres (gjEqJ t u) ↔ gjNorm t = gjNorm u`
* `gjaNormTm_iff`, `gjaDecide_iff'`   the same with the translated normal forms `gjNormTm`
* `gjaConv_derivable_iff_norm`    `GjConv t u → Derivable …`, and `Derivable …` ↔ equal normal forms
* **`gjaDecide`**, **`gjaDecide_decided`**, `gjaDecide_proved_iff`, `gjaDecide_refuted_iff`
* **`gjaDecideV_unknown_not`**    round 7's "unknown" means "not derivable"
* `gjaEx_etaBool_not`, `gjaEx_f3_not`   the two equations round 7 left open
* `gjaAssist`, `gjaAssist_correct`, **`gjaAssist_decided`**, `gjaAssist_complete`

Not proved here. The statement with βη-conversion of the fragment
(`GjConv`) instead of normal forms needs that every term converts to its
normal form by the fragment's own rules; that is `GatAsst2Conv`
(`gjaConv_iff`). Equations at types or between terms outside the fragment
(dependent types, the universe) are not decided. The recognizer `gjRecog` is still not shown to recognize every
translated equation (on those it misses, the assistant searches). The
decision runs as a Lean function; `GatAsst2Prog` compiles it to a tree.
-/
import TreeCalculus.GatAsst2Rel
import TreeCalculus.GatAsstComplete
import TreeCalculus.GatAsstAssist
import TreeCalculus.GatAsstDemo

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## Conservativity -/

/-- **Conservativity**: an equation between translated fragment terms that
`TT.pres` derives is an equality of normal forms. -/
theorem gjaConservative {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : Derivable TT.pres (gjEqJ t u)) : gjNorm t = gjNorm u :=
  gjNorm_eq_of_gjaEval (gjaEval_eq_of_derivable h)

/-- **Equality of open fragment terms in `TT.pres` is decided by normal forms.** -/
theorem gjaDecide_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Derivable TT.pres (gjEqJ t u) ↔ gjNorm t = gjNorm u :=
  ⟨gjaConservative, fun h => gjEq_of_norm (by unfold gjNormTm; rw [h])⟩

/-- Comparing the normal forms or their translations is the same. -/
theorem gjaNormTm_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    gjNormTm t = gjNormTm u ↔ gjNorm t = gjNorm u :=
  ⟨fun h => gjaConservative (gjEq_of_norm h), fun h => by unfold gjNormTm; rw [h]⟩

theorem gjaDecide_iff' {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Derivable TT.pres (gjEqJ t u) ↔ gjNormTm t = gjNormTm u :=
  (gjaDecide_iff t u).trans (gjaNormTm_iff t u).symm

/-- βη-conversion of the fragment gives derivability, and derivability is
equality of normal forms. -/
theorem gjaConv_derivable_iff_norm {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} :
    (GjConv t u → Derivable TT.pres (gjEqJ t u)) ∧
      (Derivable TT.pres (gjEqJ t u) ↔ gjNorm t = gjNorm u) :=
  ⟨gjConv_derivable, gjaDecide_iff t u⟩

/-! ## The decision, with no "unknown" -/

/-- **The decision procedure**: a certified derivation when the normal forms
agree, a refutation (by conservativity) when they differ. -/
def gjaDecide {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : GjVerdict (gjEqJ t u) :=
  if h : gjNormTm t = gjNormTm u then .proved (gjEqCert t u h).1 (gjEqCert t u h).2
  else .refuted (fun hd => h ((gjaDecide_iff' t u).1 hd))

/-- **Every equation of the fragment gets a definite answer.** -/
theorem gjaDecide_decided {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    ((gjaDecide t u).isProved || (gjaDecide t u).isRefuted) = true := by
  unfold gjaDecide
  split <;> rfl

theorem gjaDecide_proved_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    (gjaDecide t u).isProved = true ↔ Derivable TT.pres (gjEqJ t u) := by
  rw [gjaDecide_iff']
  unfold gjaDecide
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun e => by simp [GjVerdict.isProved] at e, fun e => absurd e h⟩

theorem gjaDecide_refuted_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    (gjaDecide t u).isRefuted = true ↔ ¬ Derivable TT.pres (gjEqJ t u) := by
  rw [gjaDecide_iff']
  unfold gjaDecide
  split
  · next h => exact ⟨fun e => by simp [GjVerdict.isRefuted] at e, fun e => absurd h e⟩
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- **Round 7's "unknown" means "not derivable".** -/
theorem gjaDecideV_unknown_not {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : (gjDecideV t u).isProved = false ∧ (gjDecideV t u).isRefuted = false) :
    ¬ Derivable TT.pres (gjEqJ t u) :=
  fun hd => (gjDecideV_unknown h).1 ((gjaDecide_iff' t u).1 hd)

/-- **`x : Bool ⊢ if x then true else false = x` is not derivable**: `TT.pres` has
no η-law for `Bool`. -/
theorem gjaEx_etaBool_not : ¬ Derivable TT.pres (gjEqJ gjEx_etaBoolL gjEx_etaBoolR) :=
  fun hd => gjEx_etaBool_unknown.1 ((gjaDecide_iff' _ _).1 hd)

/-- **`x : Bool, f : Bool ⇒ Bool ⊢ f (f (f x)) = f x` is not derivable**, though it
holds in the set model. -/
theorem gjaEx_f3_not : ¬ Derivable TT.pres (gjEqJ gjEx_f3L gjEx_f3R) :=
  fun hd => gjEx_f3_unknown.1 ((gjaDecide_iff' _ _).1 hd)

/-! ## The assistant -/

/-- **The assistant**: on a recognized equation of the fragment, the decision;
otherwise, the search. -/
def gjaAssist (pool : List Tm) (n k : Nat) (J : Judgement) : GjVerdict J :=
  match gjRecog J with
  | some ⟨⟨_, _, t, u⟩, hJ⟩ =>
    match gjaDecide t u with
    | .proved d hd => .proved d (by rw [← (show gjEqJ t u = J from hJ)]; exact hd)
    | .refuted hr => .refuted (by rw [← (show gjEqJ t u = J from hJ)]; exact hr)
    | .unknown => gjSearchV pool n k J
  | none => gjSearchV pool n k J

/-- Every answer of the assistant is correct. -/
theorem gjaAssist_correct (pool : List Tm) (n k : Nat) (J : Judgement) :
    (gjaAssist pool n k J).Correct :=
  GjVerdict.correct _

/-- **A recognized equation always gets a definite answer.** -/
theorem gjaAssist_decided (pool : List Tm) (n k : Nat) {J : Judgement} (h : (gjRecog J).isSome = true) :
    ((gjaAssist pool n k J).isProved || (gjaAssist pool n k J).isRefuted) = true := by
  unfold gjaAssist
  rcases hr : gjRecog J with _ | ⟨⟨Γ, A, t, u⟩, hJ⟩
  · rw [hr] at h; simp at h
  · dsimp only
    have hd := gjaDecide_decided t u
    rcases hv : gjaDecide t u with ⟨d, hdd⟩ | hrr | _
    · rfl
    · rfl
    · rw [hv] at hd; simp [GjVerdict.isProved, GjVerdict.isRefuted] at hd

/-- A derivable recognized equation is proved, whatever the budgets. -/
theorem gjaAssist_complete (pool : List Tm) (n k : Nat) {J : Judgement} (h : (gjRecog J).isSome = true)
    (hJ : Derivable TT.pres J) : (gjaAssist pool n k J).isProved = true := by
  have hc := gjaAssist_correct pool n k J
  have hd := gjaAssist_decided pool n k h
  cases hv : gjaAssist pool n k J with
  | proved _ _ => rfl
  | refuted hr => exact absurd hJ hr
  | unknown => rw [hv] at hd; simp [GjVerdict.isProved, GjVerdict.isRefuted] at hd

/-- The assistant refutes the η-law for `Bool`, which round 7's assistant left open. -/
theorem gjaEx_assist_etaBool :
    (gjaAssist [] 0 0 (gjEqJ gjEx_etaBoolL gjEx_etaBoolR)).isRefuted = true := by
  decide +kernel

end Gat
end TreeCalculus
