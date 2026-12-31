/-
# An open residual transformation in the declared CBN language

UNCOMPILED draft. The transformation traverses ordinary binders, applications,
products, conditionals and let-box. Unknown arguments remain syntax. Quotation
and fix bodies are retained literally. Its proof trace admits no congruence
under those two constructors. Ordinary and modal substitution act differently
on that trace, including their respective capture-avoiding binder lifts.

Not proved here. No arbitrary intensional signature, categorical model,
unrestricted quotation congruence, target-context full abstraction, runtime
syntax traversal or resource bound is inferred from this source theorem.
-/
import TreeCalculus.IntRecSourceFullEquations

namespace TreeCalculus

/-- Fold only a known literal. In particular this never runs an argument. -/
def irpApp : irs14Tm → irs14Tm → irs14Tm
  | .succ, .numeral n => .numeral (n + 1)
  | .pred, .numeral n => .numeral (n - 1)
  | f, a => .app f a

/-- A conservative ordinary transformation; the intensional barriers are literal. -/
def irpTransform : irs14Tm → irs14Tm
  | .lam A M => .lam A (irpTransform M)
  | .app M N => irpApp (irpTransform M) (irpTransform N)
  | .pair M N => .pair (irpTransform M) (irpTransform N)
  | .fst M => .fst (irpTransform M)
  | .snd M => .snd (irpTransform M)
  | .ite M N P => .ite (irpTransform M) (irpTransform N) (irpTransform P)
  | .letbox M N => .letbox (irpTransform M) (irpTransform N)
  | M => M

/-- An untyped syntactic trace, subsequently checked against actual typing.
There is deliberately no box/fix congruence constructor. -/
inductive irpResidual : irs14Tm → irs14Tm → Prop where
  | refl (M) : irpResidual M M
  | trans {M N P} : irpResidual M N → irpResidual N P → irpResidual M P
  | lam {A M N} : irpResidual M N → irpResidual (.lam A M) (.lam A N)
  | app {M M' N N'} : irpResidual M M' → irpResidual N N' →
      irpResidual (.app M N) (.app M' N')
  | pair {M M' N N'} : irpResidual M M' → irpResidual N N' →
      irpResidual (.pair M N) (.pair M' N')
  | fst {M N} : irpResidual M N → irpResidual (.fst M) (.fst N)
  | snd {M N} : irpResidual M N → irpResidual (.snd M) (.snd N)
  | ite {M M' N N' P P'} : irpResidual M M' → irpResidual N N' → irpResidual P P' →
      irpResidual (.ite M N P) (.ite M' N' P')
  | letbox {M M' N N'} : irpResidual M M' → irpResidual N N' →
      irpResidual (.letbox M N) (.letbox M' N')
  | natSucc (n) : irpResidual (.app .succ (.numeral n)) (.numeral (n + 1))
  | natPred (n) : irpResidual (.app .pred (.numeral n)) (.numeral (n - 1))

theorem irpApp_residual (M N : irs14Tm) : irpResidual (.app M N) (irpApp M N) := by
  cases M <;> cases N <;> first
    | exact .natSucc _
    | exact .natPred _
    | exact .refl _

theorem irpTransform_residual (M : irs14Tm) : irpResidual M (irpTransform M) := by
  induction M with
  | lam A M ih => exact .lam ih
  | app M N ih ih' => exact .trans (.app ih ih') (irpApp_residual _ _)
  | pair M N ih ih' => exact .pair ih ih'
  | fst M ih => exact .fst ih
  | snd M ih => exact .snd ih
  | ite M N P ih ih' ih'' => exact .ite ih ih' ih''
  | letbox M N ih ih' => exact .letbox ih ih'
  | mv _ | v _ | tru | fls | box _ _ | fix _ _ _ | eqc _ | numeral _ | succ | pred | iszero =>
      exact .refl _

theorem irpEq_lam {Δ Γ A B M N} (h : irs14FullEq Δ (A :: Γ) M N B) :
    irs14FullEq Δ Γ (.lam A M) (.lam A N) (.arr A B) := by
  simpa only [irs14FullPlug] using irs14FullEq.congr (.lam .hole) h

theorem irpEq_app {Δ Γ A B M M' N N'}
    (h : irs14FullEq Δ Γ M M' (.arr A B)) (h' : irs14FullEq Δ Γ N N' A) :
    irs14FullEq Δ Γ (.app M N) (.app M' N') B := by
  have e : irs14FullEq Δ Γ (.app M N) (.app M' N) B := by
    simpa only [irs14FullPlug] using
      irs14FullEq.congr (.appLeft .hole (irs14FullEq_typed h').1) h
  have e' : irs14FullEq Δ Γ (.app M' N) (.app M' N') B := by
    simpa only [irs14FullPlug] using
      irs14FullEq.congr (.appRight (irs14FullEq_typed h).2 .hole) h'
  exact .trans e e'

theorem irpEq_pair {Δ Γ A B M M' N N'}
    (h : irs14FullEq Δ Γ M M' A) (h' : irs14FullEq Δ Γ N N' B) :
    irs14FullEq Δ Γ (.pair M N) (.pair M' N') (.prod A B) := by
  have e : irs14FullEq Δ Γ (.pair M N) (.pair M' N) (.prod A B) := by
    simpa only [irs14FullPlug] using
      irs14FullEq.congr (.pairLeft .hole (irs14FullEq_typed h').1) h
  have e' : irs14FullEq Δ Γ (.pair M' N) (.pair M' N') (.prod A B) := by
    simpa only [irs14FullPlug] using
      irs14FullEq.congr (.pairRight (irs14FullEq_typed h).2 .hole) h'
  exact .trans e e'

theorem irpEq_ite {Δ Γ A M M' N N' P P'}
    (h : irs14FullEq Δ Γ M M' .bool) (h' : irs14FullEq Δ Γ N N' A)
    (h'' : irs14FullEq Δ Γ P P' A) :
    irs14FullEq Δ Γ (.ite M N P) (.ite M' N' P') A := by
  have e : irs14FullEq Δ Γ (.ite M N P) (.ite M' N P) A := by
    simpa only [irs14FullPlug] using irs14FullEq.congr
      (.iteCond .hole (irs14FullEq_typed h').1 (irs14FullEq_typed h'').1) h
  have e' : irs14FullEq Δ Γ (.ite M' N P) (.ite M' N' P) A := by
    simpa only [irs14FullPlug] using irs14FullEq.congr
      (.iteTrue (irs14FullEq_typed h).2 .hole (irs14FullEq_typed h'').1) h'
  have e'' : irs14FullEq Δ Γ (.ite M' N' P) (.ite M' N' P') A := by
    simpa only [irs14FullPlug] using irs14FullEq.congr
      (.iteFalse (irs14FullEq_typed h).2 (irs14FullEq_typed h').2 .hole) h''
  exact .trans e (.trans e' e'')

theorem irpEq_letbox {Δ Γ A B M M' N N'}
    (h : irs14FullEq Δ Γ M M' (.box A)) (h' : irs14FullEq (A :: Δ) Γ N N' B) :
    irs14FullEq Δ Γ (.letbox M N) (.letbox M' N') B := by
  have e : irs14FullEq Δ Γ (.letbox M N) (.letbox M' N) B := by
    simpa only [irs14FullPlug] using irs14FullEq.congr
      (.letboxArg .hole (irs14FullEq_typed h').1) h
  have e' : irs14FullEq Δ Γ (.letbox M' N) (.letbox M' N') B := by
    simpa only [irs14FullPlug] using irs14FullEq.congr
      (.letboxBody (irs14FullEq_typed h).2 .hole) h'
  exact .trans e e'

/-- A trace supplies a declared source equation, rather than assuming semantics. -/
theorem irpResidual_equation {M N : irs14Tm} (h : irpResidual M N) :
    ∀ {Δ Γ A}, irs14Has Δ Γ M A → irs14FullEq Δ Γ M N A := by
  induction h with
  | refl M => intro Δ Γ A ht; exact .refl ht
  | trans h h' ih ih' =>
      intro Δ Γ A ht
      exact .trans (ih ht) (ih' (irs14FullEq_typed (ih ht)).2)
  | lam h ih =>
      intro Δ Γ A ht
      cases ht with
      | lam hb => exact irpEq_lam (ih hb)
  | app h h' ih ih' =>
      intro Δ Γ A ht
      cases ht with
      | app hf ha => exact irpEq_app (ih hf) (ih' ha)
  | pair h h' ih ih' =>
      intro Δ Γ A ht
      cases ht with
      | pair hf ha => exact irpEq_pair (ih hf) (ih' ha)
  | fst h ih =>
      intro Δ Γ A ht
      cases ht with
      | fst hb => simpa only [irs14FullPlug] using irs14FullEq.congr (.fst .hole) (ih hb)
  | snd h ih =>
      intro Δ Γ A ht
      cases ht with
      | snd hb => simpa only [irs14FullPlug] using irs14FullEq.congr (.snd .hole) (ih hb)
  | ite h h' h'' ih ih' ih'' =>
      intro Δ Γ A ht
      cases ht with
      | ite hc ht hf => exact irpEq_ite (ih hc) (ih' ht) (ih'' hf)
  | letbox h h' ih ih' =>
      intro Δ Γ A ht
      cases ht with
      | letbox hc hb => exact irpEq_letbox (ih hc) (ih' hb)
  | natSucc n =>
      intro Δ Γ A ht
      cases ht with
      | app hf ha => cases hf; exact .natSucc n
  | natPred n =>
      intro Δ Γ A ht
      cases ht with
      | app hf ha => cases hf; exact .natPred n

theorem irpTransform_equation {Δ Γ M A} (h : irs14Has Δ Γ M A) :
    irs14FullEq Δ Γ M (irpTransform M) A :=
  irpResidual_equation (irpTransform_residual M) h

theorem irpTransform_typed {Δ Γ M A} (h : irs14Has Δ Γ M A) :
    irs14Has Δ Γ (irpTransform M) A := (irs14FullEq_typed (irpTransform_equation h)).2

/-- All declared typed closing observations, including divergence, are preserved. -/
theorem irpTransform_observation {Δ Γ M A} (h : irs14Has Δ Γ M A) :
    irs14FullObsEq irs14FullC Δ Γ M (irpTransform M) A :=
  irs14FullEq_sound (irpTransform_equation h)

theorem irpResidual_osubst {M N} (h : irpResidual M N) :
    ∀ σ, irpResidual (M.osubst σ) (N.osubst σ) := by
  induction h with
  | refl M => intro σ; exact .refl _
  | trans h h' ih ih' => intro σ; exact .trans (ih σ) (ih' σ)
  | lam h ih => intro σ; exact .lam (ih (irs14FullOUp σ))
  | app h h' ih ih' => intro σ; exact .app (ih σ) (ih' σ)
  | pair h h' ih ih' => intro σ; exact .pair (ih σ) (ih' σ)
  | fst h ih => intro σ; exact .fst (ih σ)
  | snd h ih => intro σ; exact .snd (ih σ)
  | ite h h' h'' ih ih' ih'' => intro σ; exact .ite (ih σ) (ih' σ) (ih'' σ)
  | letbox h h' ih ih' =>
      intro σ; exact .letbox (ih σ) (ih' (fun i => (σ i).mren Nat.succ))
  | natSucc n => intro σ; exact .natSucc n
  | natPred n => intro σ; exact .natPred n

theorem irpResidual_msubst {M N} (h : irpResidual M N) :
    ∀ τ, irpResidual (M.msubst τ) (N.msubst τ) := by
  induction h with
  | refl M => intro τ; exact .refl _
  | trans h h' ih ih' => intro τ; exact .trans (ih τ) (ih' τ)
  | lam h ih => intro τ; exact .lam (ih τ)
  | app h h' ih ih' => intro τ; exact .app (ih τ) (ih' τ)
  | pair h h' ih ih' => intro τ; exact .pair (ih τ) (ih' τ)
  | fst h ih => intro τ; exact .fst (ih τ)
  | snd h ih => intro τ; exact .snd (ih τ)
  | ite h h' h'' ih ih' ih'' => intro τ; exact .ite (ih τ) (ih' τ) (ih'' τ)
  | letbox h h' ih ih' => intro τ; exact .letbox (ih τ) (ih' (irs14FullMUp τ))
  | natSucc n => intro τ; exact .natSucc n
  | natPred n => intro τ; exact .natPred n

/-- Semantic square: before-substitution residuals need not be literal normal forms. -/
theorem irpTransform_osubst_square {Δ Γ Γ' M A} (h : irs14Has Δ Γ M A)
    (σ : Nat → irs14Tm)
    (hσ : ∀ i B, Γ[i]? = some B → irs14Has Δ Γ' (σ i) B) :
    irs14FullEq Δ Γ' ((irpTransform M).osubst σ) (irpTransform (M.osubst σ)) A := by
  have ht := irs14FullOsubst h σ hσ
  exact .trans (.symm (irpResidual_equation
    (irpResidual_osubst (irpTransform_residual M) σ) ht)) (irpTransform_equation ht)

/-- Modal assignments must be ordinary-closed; this is a distinct square. -/
theorem irpTransform_msubst_square {Δ Δ' Γ M A} (h : irs14Has Δ Γ M A)
    (τ : Nat → irs14Tm)
    (hτ : ∀ i B, Δ[i]? = some B → irs14Has Δ' [] (τ i) B) :
    irs14FullEq Δ' Γ ((irpTransform M).msubst τ) (irpTransform (M.msubst τ)) A := by
  have ht := irs14FullMsubst h τ hτ
  exact .trans (.symm (irpResidual_equation
    (irpResidual_msubst (irpTransform_residual M) τ) ht)) (irpTransform_equation ht)

theorem irpApp_oren (M N : irs14Tm) (ξ : Nat → Nat) :
    (irpApp M N).oren ξ = irpApp (M.oren ξ) (N.oren ξ) := by
  cases M <;> cases N <;> rfl

theorem irpApp_mren (M N : irs14Tm) (ξ : Nat → Nat) :
    (irpApp M N).mren ξ = irpApp (M.mren ξ) (N.mren ξ) := by
  cases M <;> cases N <;> rfl

theorem irpTransform_oren (M : irs14Tm) : ∀ ξ,
    irpTransform (M.oren ξ) = (irpTransform M).oren ξ := by
  induction M <;> intro ξ <;>
    simp_all only [irs14Tm.oren, irpTransform, irpApp_oren]

theorem irpTransform_mren (M : irs14Tm) : ∀ ξ,
    irpTransform (M.mren ξ) = (irpTransform M).mren ξ := by
  induction M <;> intro ξ <;>
    simp_all only [irs14Tm.mren, irpTransform, irpApp_mren]

theorem irpTransform_box (M) : irpTransform (.box M) = .box M := rfl
theorem irpTransform_fix (A M) : irpTransform (.fix A M) = .fix A M := rfl

/-- The failed literal law already has a genuinely free ordinary variable. -/
theorem irpTransform_literal_square_false :
    (irpTransform (.app .succ (.v 0))).osubst (irs14FullOInst (.numeral 0)) ≠
      irpTransform ((irs14Tm.app .succ (.v 0)).osubst (irs14FullOInst (.numeral 0))) := by
  decide

/-- Two binders, each bound variable and the shifted free variable occur. -/
def irpOpenFamily (n : Nat) : irs14Tm :=
  .lam .nat (.lam .nat
    (.pair (.v 0) (.pair (.v 1)
      (.pair (.v 2) (.app .succ (.app .pred (.numeral (n + 1))))))))

theorem irpOpenFamily_typed (n : Nat) :
    irs14Has [] [.nat] (irpOpenFamily n)
      (.arr .nat (.arr .nat (.prod .nat (.prod .nat (.prod .nat .nat))))) :=
  .lam (.lam (.pair (.v rfl) (.pair (.v rfl)
    (.pair (.v rfl) (.app .succ (.app .pred (.numeral _)))))))

/-- Substituting an open variable shifts it past both binders: no capture. -/
theorem irpOpenFamily_capture (n : Nat) :
    (irpTransform (irpOpenFamily n)).osubst (irs14FullOInst (.v 3)) =
      .lam .nat (.lam .nat (.pair (.v 0) (.pair (.v 1)
        (.pair (.v 5) (.numeral ((n + 1 - 1) + 1)))))) := rfl

/-- Ordinary substitution at let-box shifts modal variables of its argument. -/
theorem irpMixedBinder_capture :
    (irs14Tm.letbox (.box (.numeral 2)) (.lam .nat (.v 1))).osubst
      (irs14FullOInst (.mv 0)) =
    .letbox (.box (.numeral 2)) (.lam .nat (.mv 1)) := rfl

/-- Modal substitution retains the newly bound modal variable and shifts an
outer substituted modal variable independently of ordinary lambda depth. -/
theorem irpModalBinder_capture :
    (irs14Tm.letbox (.box (.mv 0)) (.lam .nat (.pair (.mv 0) (.mv 1)))).msubst
      (irs14FullMInst (.mv 3)) =
    .letbox (.box (.mv 3)) (.lam .nat (.pair (.mv 0) (.mv 4))) := rfl

end TreeCalculus
