/-
# A reflective code-producing client and its intensional boundary

The client consumes an actual native paired quotation, reads its source AST,
installs the runtime transform's newly constructed pair, and executes that
returned code. `r15CodeClient_preserved` protects the numerical observation.
`r15CodeQuoted_distinguished` supplies an actual quoted-source equality
observer distinguishing the original and optimized programs.

Not proved here. The client does not preserve source-code equality, arbitrary
intensional observations, runtime budgets or external installation policies.
No full-language optimizer or external communication adapter is claimed.
-/
import TreeCalculus.IntRecTransform15Runtime

namespace TreeCalculus

open Tree
open Expr

/-- Paired representation, using exactly the existing source/executable layout. -/
noncomputable def r15CodeQuote (e : r15CodeNat) (δ : Nat → Tree) : Tree :=
  .fork (irs14TmCode (r15CodeSource e)) (irs14FullC δ (r15CodeSource e))

theorem r15CodeQuote_run (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (.box (r15CodeSource e))) γ (r15CodeQuote e δ) := by
  simpa only [r15CodeQuote, r15CodeSource_ast] using
    irs14Full_box δ (r15CodeSource e) γ

/-- Read the quoted AST, then run the single uniform transformer. -/
def r15CodeProduce : Tree := r15CodeThen r15CodeTransform fstT

theorem r15CodeProduce_exact (e : r15CodeNat) (δ : Nat → Tree) :
    Eval r15CodeProduce (r15CodeQuote e δ)
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e))) :=
  r15CodeThen_eval (fstT_eval _ _) (r15CodeTransform_exact e δ)

/-- Run the actual generated executable at the empty ordinary environment. -/
def r15CodeRunBody : Expr (Option Empty) :=
  .app (.app (.const sndT) (.var none)) (.const .leaf)

def r15CodeRun : Tree := lam ρ0 r15CodeRunBody

theorem r15CodeRun_exact (ast exe r : Tree) :
    Eval r15CodeRun (.fork ast exe) r ↔ Eval exe .leaf r := by
  constructor
  · intro h
    have he := lam_spec_conv h
    cases he with
    | app hf hx hr =>
      cases hf with
      | app hs hq hp =>
        cases hs; cases hq; cases hx
        cases hp.det (sndT_eval ast exe)
        exact hr
  · intro h
    exact lam_spec (Ev.app (Ev.app (.const _) (.var none) (sndT_eval ast exe))
      (.const _) h)

/-- The installed code comes from the transformer output, not the input's
old executable slot. The protected observation is the resulting Nat. -/
def r15CodeClient : Tree := r15CodeThen r15CodeRun r15CodeProduce

theorem r15CodeClient_exact (e : r15CodeNat) (δ : Nat → Tree) :
    Eval r15CodeClient (r15CodeQuote e δ) (num (r15CodeValue e)) :=
  r15CodeThen_eval (r15CodeProduce_exact e δ)
    ((r15CodeRun_exact _ _ _).mpr (r15CodeFolded_run e δ .leaf))

/-- A code-producing program: actual source quotation followed by optimization. -/
noncomputable def r15CodeReflectProduce (e : r15CodeNat) (δ : Nat → Tree) : Tree :=
  r15CodeThen r15CodeProduce (irs14FullC δ (.box (r15CodeSource e)))

theorem r15CodeReflectProduce_exact (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (r15CodeReflectProduce e δ) γ
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e))) :=
  r15CodeThen_eval (r15CodeQuote_run e δ γ) (r15CodeProduce_exact e δ)

/-- The complete reflective client quotes, transforms, installs and executes. -/
noncomputable def r15CodeReflect (e : r15CodeNat) (δ : Nat → Tree) : Tree :=
  r15CodeThen r15CodeClient (irs14FullC δ (.box (r15CodeSource e)))

theorem r15CodeReflect_run (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (r15CodeReflect e δ) γ (num (r15CodeValue e)) :=
  r15CodeThen_eval (r15CodeQuote_run e δ γ) (r15CodeClient_exact e δ)

/-- This concrete client's allowed observation is its final numerical result.
It is separate from `r15CodeObservation_preserved` for source contexts. -/
theorem r15CodeClient_preserved (e : r15CodeNat) (δ : Nat → Tree) (γ r : Tree) :
    Eval (r15CodeReflect e δ) γ r ↔ Eval (irs14FullC δ (r15CodeSource e)) γ r :=
  irs14FullKnown_exact (r15CodeReflect_run e δ γ) (r15CodeSource_run e δ γ) r

def r15CodeNonliteral : r15CodeNat → Prop
  | .lit _ => False
  | .succ _ | .pred _ => True

/-- A semantic simplification really changes the AST of every nonliteral input. -/
theorem r15CodeStructural_changed (e : r15CodeNat) (he : r15CodeNonliteral e) :
    r15CodeSource e ≠ r15CodeFolded e := by
  cases e <;> simp_all [r15CodeNonliteral, r15CodeSource, r15CodeFolded]

theorem r15CodeAst_changed (e : r15CodeNat) (he : r15CodeNonliteral e) :
    irs14TmCode (r15CodeSource e) ≠ irs14TmCode (r15CodeFolded e) :=
  fun h => r15CodeStructural_changed e he ((irs14TmCode_inj _ _).mp h)

/-- Equality with the original quoted source, at the source type Box Nat. -/
noncomputable def r15CodeQuotedObserver (e : r15CodeNat) :
    irs14FullCtx [] [] (.box .nat) [] [] .bool :=
  .appLeft (.appRight (irs14Has.eqc (A := .nat)) .hole)
    (.box (r15CodeSource_typed e [] []))

theorem r15CodeQuoted_original (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (irs14FullPlug (r15CodeQuotedObserver e)
      (.box (r15CodeSource e)))) γ tt := by
  apply (irs14FullEqCode_exact δ .nat (r15CodeSource e) (r15CodeSource e) γ tt
    (r15CodeSource_bound e 0) (r15CodeSource_bound e 0)).mpr
  split
  · exact irs14Full_tru δ γ
  · next hne => exact False.elim (hne rfl)

theorem r15CodeQuoted_folded (e : r15CodeNat) (he : r15CodeNonliteral e)
    (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (irs14FullPlug (r15CodeQuotedObserver e)
      (.box (r15CodeFolded e)))) γ ff := by
  apply (irs14FullEqCode_exact δ .nat (r15CodeFolded e) (r15CodeSource e) γ ff
    (by trivial) (r15CodeSource_bound e 0)).mpr
  split
  · next heq => exact False.elim (r15CodeStructural_changed e he heq.symm)
  · exact irs14Full_fls δ γ

/-- Execution equivalence does not permit identifying the transformed code
with the original in an intensional observer. This is an actual negative
observation theorem about the existing full-source model. -/
theorem r15CodeQuoted_distinguished (e : r15CodeNat) (he : r15CodeNonliteral e) :
    ¬ irs14FullObsEq irs14FullC [] [] (.box (r15CodeSource e))
      (.box (r15CodeFolded e)) (.box .nat) := by
  intro h
  have ht := (h .bool .bool (r15CodeQuotedObserver e) (fun _ => .leaf) .leaf tt).mp
    (r15CodeQuoted_original e (fun _ => .leaf) .leaf)
  exact (by decide : tt ≠ ff) (ht.det (r15CodeQuoted_folded e he (fun _ => .leaf) .leaf))

/-- More than one arithmetic operation; the runtime answer depends on payload 7. -/
def r15CodeExample : r15CodeNat := .pred (.succ (.succ (.lit 7)))

theorem r15CodeExample_source_typed : irs14Has [] [] (r15CodeSource r15CodeExample) .nat :=
  r15CodeSource_typed _ [] []

theorem r15CodeExample_produces (δ : Nat → Tree) (γ : Tree) :
    Eval (r15CodeReflectProduce r15CodeExample δ) γ
      (.fork (irs14TmCode (.numeral 8)) (irs14FullC δ (.numeral 8))) := by
  simpa only [r15CodeFolded, r15CodeExample, r15CodeValue] using
    r15CodeReflectProduce_exact r15CodeExample δ γ

theorem r15CodeExample_runs (δ : Nat → Tree) (γ : Tree) :
    Eval (r15CodeReflect r15CodeExample δ) γ (num 8) := by
  simpa only [r15CodeExample, r15CodeValue] using r15CodeReflect_run r15CodeExample δ γ

/-- Saturation at zero is part of the actual transformer and client behavior. -/
theorem r15CodeZero_runs (δ : Nat → Tree) (γ : Tree) :
    Eval (r15CodeReflect (.pred (.lit 0)) δ) γ (num 0) := by
  simpa only [r15CodeValue] using r15CodeReflect_run (.pred (.lit 0)) δ γ

theorem r15CodeExample_intensional :
    ¬ irs14FullObsEq irs14FullC [] [] (.box (r15CodeSource r15CodeExample))
      (.box (.numeral 8)) (.box .nat) := by
  simpa only [r15CodeFolded, r15CodeExample, r15CodeValue] using
    r15CodeQuoted_distinguished r15CodeExample (by trivial)

end TreeCalculus
