/-
# Permitted-context composition and concrete CBN code observations

**`irs14ObsEq_context`** proves compatibility of the transitive observation
relation with every permitted typed context. **`irs14CbnBooleans_distinct`**
separates true and false through actual CBN tree runs.
**`irs14CbnBeta_quoted_distinct`** gives a typed unrestricted-beta equation
whose two quotations are distinguished by the direct compiler's code
primitive in an explicitly permitted Boolean closing context. Thus allowing
a hole under box would invalidate this source theory.

Not proved here. The beta derivation displayed here belongs to the declared
source equation syntax; the general CBN equation-soundness theorem remains
unproved. These observations use the direct compiled-code signature, not
the separate injective-AST signature.
-/
import TreeCalculus.IntRecSourceContext

namespace TreeCalculus

open Tree

/-- Semantic composition preserves the exact typed context grammar. -/
noncomputable def irs14Ctx_comp {Δ Γ D G E H : List IrcTy} {A B C : IrcTy}
    (K : irs14Ctx D G B E H C) (L : irs14Ctx Δ Γ A D G B) : irs14Ctx Δ Γ A E H C := by
  induction K with
  | hole => exact L
  | lam K ih => exact .lam ih
  | appLeft K hN ih => exact .appLeft ih hN
  | appRight hN K ih => exact .appRight hN ih
  | pairLeft K hN ih => exact .pairLeft ih hN
  | pairRight hN K ih => exact .pairRight hN ih
  | fst K ih => exact .fst ih
  | snd K ih => exact .snd ih
  | iteCond K hN hP ih => exact .iteCond ih hN hP
  | iteTrue hN K hP ih => exact .iteTrue hN ih hP
  | iteFalse hN hP K ih => exact .iteFalse hN hP ih
  | letboxArg K hN ih => exact .letboxArg ih hN
  | letboxBody hN K ih => exact .letboxBody hN ih

/-- Plugging a composition is literal nested plugging. -/
theorem irs14Plug_comp {Δ Γ D G E H : List IrcTy} {A B C : IrcTy}
    (K : irs14Ctx D G B E H C) (L : irs14Ctx Δ Γ A D G B) (M : IrcTm) :
    irs14Plug (irs14Ctx_comp K L) M = irs14Plug K (irs14Plug L M) := by
  induction K <;> simp_all [irs14Ctx_comp, irs14Plug]

/-- **Observation is compatible with every permitted typed context.** -/
theorem irs14ObsEq_context {C : (Nat → Tree) → IrcTm → Tree}
    {Δ Γ D G : List IrcTy} {A B : IrcTy} {M N : IrcTm}
    (h : irs14ObsEq C Δ Γ M N A) (L : irs14Ctx Δ Γ A D G B) :
    irs14ObsEq C D G (irs14Plug L M) (irs14Plug L N) B := by
  intro K δ γ r
  simpa only [irs14Plug_comp] using h (irs14Ctx_comp K L) δ γ r

/-- True and false remain observably distinct in the direct CBN interpretation. -/
theorem irs14CbnBooleans_distinct : ¬ irs14ObsEq irs14CbnC [] [] .tru .fls .bool := by
  intro h
  have he := (h .hole (fun _ => .leaf) .leaf tt).mp (irs14Cbn_tru _ _)
  have hf := he.det (irs14Cbn_fls _ _)
  exact (by decide : tt ≠ ff) hf

/-- A beta redex of function type, whose compiled code retains the application. -/
def irs14CbnBetaL : IrcTm :=
  .app (.lam (.arr .bool .bool) (.v 0)) (.lam .bool (.v 0))

def irs14CbnBetaR : IrcTm := .lam .bool (.v 0)

theorem irs14CbnBeta_typed :
    IrcHas [] [] irs14CbnBetaL (.arr .bool .bool) ∧
    IrcHas [] [] irs14CbnBetaR (.arr .bool .bool) :=
  ⟨.app (.lam (.v rfl)) (.lam (.v rfl)), .lam (.v rfl)⟩

/-- A genuine unrestricted-beta derivation, before any soundness claim. -/
theorem irs14CbnBeta_equation : irs14CbnEq [] [] irs14CbnBetaL irs14CbnBetaR (.arr .bool .bool) := by
  exact irs14CbnEq.beta (.v rfl) (.lam (.v rfl))

/-- The new direct compiler preserves a literal distinction between beta-related codes. -/
theorem irs14CbnBeta_code_ne (δ : Nat → Tree) :
    irs14CbnC δ irs14CbnBetaL ≠ irs14CbnC δ irs14CbnBetaR := by
  intro he
  simp only [irs14CbnBetaL, irs14CbnBetaR, irs14CbnC, irs14CbnTmpl,
    ircS, ircK, ircLamT, irs14ThunkT, IrcT.plug, Tree.fork.injEq] at he
  exact Tree.noConfusion he.2

/-- The allowed application-only code-observing closing context. -/
noncomputable def irs14CbnCodeObserver :
    irs14Ctx [] [] (.box (.arr .bool .bool)) [] [] .bool :=
  .appLeft (.appRight (IrcHas.eqc (A := .arr .bool .bool)) .hole)
    (.box irs14CbnBeta_typed.1)

/-- **Beta-related source functions remain distinguishable when quoted.**
The observing context itself contains no hole under box or fix. -/
theorem irs14CbnBeta_quoted_distinct :
    ¬ irs14ObsEq irs14CbnC [] [] (.box irs14CbnBetaL) (.box irs14CbnBetaR)
      (.box (.arr .bool .bool)) := by
  intro h
  have he := (h irs14CbnCodeObserver (fun _ => .leaf) .leaf tt).mp
    (by simpa only [irs14CbnCodeObserver, irs14Plug, ite_eq_left rfl, ite_true] using
      irs14CbnEqCode (fun _ => .leaf) (.arr .bool .bool) irs14CbnBetaL irs14CbnBetaL .leaf)
  have hf : Eval (irs14CbnC (fun _ => .leaf)
      (irs14Plug irs14CbnCodeObserver (.box irs14CbnBetaR))) .leaf ff := by
    have hne := (irs14CbnBeta_code_ne (fun _ => .leaf)).symm
    simpa only [irs14CbnCodeObserver, irs14Plug, ite_eq_right hne] using
      irs14CbnEqCode (fun _ => .leaf) (.arr .bool .bool) irs14CbnBetaR irs14CbnBetaL .leaf
  exact (by decide : tt ≠ ff) (he.det hf)

end TreeCalculus
