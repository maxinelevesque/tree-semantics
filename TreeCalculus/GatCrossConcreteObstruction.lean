/-
# The typed representation and full-price cross-cycle obstructions

**`gh14Typed_output_bound`** bounds every accepted typed conclusion by
its certificate's weighted cost. **`gh14Typed_no_self`** excludes a finite
formula literally containing its two indexed boxes. **`gh14Unary_cycle`**
excludes the pair of full-price transfer inequalities. The positive
concrete development uses actual self-application on tree codes and
binary numeral descriptions; it does not identify those prices with
this typed unary metric.

Not proved here. These obstructions are specific to literal finite typed
syntax and the stated inequalities. They do not preclude heterogeneous
cooperation, established separately for the new concrete searches.
-/
import TreeCalculus.GatBudgetKnowCrossExamples

namespace TreeCalculus
namespace Gat

theorem gh14Typed_output_bound (A : Bool→Nat→Bool) (p : gbxCert) :
    ∀ i φ, gbxCheck A i p=some φ → gbxSize φ≤gbxCost p := by
  induction p with
  | base n =>
    intro i φ h
    by_cases ha : A i n=true
    · simp only [gbxCheck,ha,ite_true,Option.some.injEq] at h
      subst φ
      simp only [gbxSize,gbxCost]
      omega
    · simp [gbxCheck,ha] at h
  | ak α β =>
    intro i φ h
    cases h
    simp only [gbxCost]
    omega
  | ass α β γ =>
    intro i φ h
    cases h
    simp only [gbxCost]
    omega
  | mp p q ip iq =>
    intro i φ h
    cases hp : gbxCheck A i p with
    | none => simp [gbxCheck,hp] at h
    | some α =>
      cases α <;> try simp [gbxCheck,hp] at h
      case imp α β =>
        cases hq : gbxCheck A i q with
        | none => simp [hq] at h
        | some γ =>
          by_cases he : α=γ
          · subst γ
            simp only [hq,ite_true,Option.some.injEq] at h
            subst φ
            have hs := ip i _ hp
            simp only [gbxSize,gbxCost] at hs ⊢
            omega
          · simp [hq,he] at h
  | pair p q ip iq =>
    intro i φ h
    cases hp : gbxCheck A i p with
    | none => simp [gbxCheck,hp] at h
    | some α =>
      cases hq : gbxCheck A i q with
      | none => simp [gbxCheck,hp,hq] at h
      | some β =>
        simp only [gbxCheck,hp,hq,Option.some.injEq] at h
        subst φ
        have ha := ip i _ hp
        have hb := iq i _ hq
        simp only [gbxSize,gbxCost]
        omega
  | left p ip =>
    intro i φ h
    cases hp : gbxCheck A i p with
    | none => simp [gbxCheck,hp] at h
    | some α =>
      cases α <;> try simp [gbxCheck,hp] at h
      case cnj α β =>
        subst φ
        have hs := ip i _ hp
        simp only [gbxSize,gbxCost] at hs ⊢
        omega
  | right p ip =>
    intro i φ h
    cases hp : gbxCheck A i p with
    | none => simp [gbxCheck,hp] at h
    | some α =>
      cases α <;> try simp [gbxCheck,hp] at h
      case cnj α β =>
        subst φ
        have hs := ip i _ hp
        simp only [gbxSize,gbxCost] at hs ⊢
        omega
  | quote j k p ip =>
    intro i φ h
    cases hp : gbxCheck A j p with
    | none => simp [gbxCheck,hp] at h
    | some α =>
      by_cases hk : gbxCost p≤k
      · simp only [gbxCheck,hp,hk,ite_true,Option.some.injEq] at h
        subst φ
        have hs := ip j _ hp
        simp only [gbxSize,gbxCost]
        omega
      · simp [gbxCheck,hp,hk] at h
  | refl j k α =>
    intro i φ h
    cases h
    simp only [gbxCost,gbxSize]
    omega

/-- Literal syntax cannot contain itself as a proper boxed child. -/
theorem gh14Typed_no_box_self (i : Bool) (k : Nat) (φ : gbxFm) : φ≠.box i k φ := by
  intro h
  have hs := congrArg gbxSize h
  simp only [gbxSize] at hs
  omega

theorem gh14Typed_no_self (k l : Nat) (φ : gbxFm) :
    φ≠.cnj (.box false k φ) (.box true l φ) := by
  intro h
  have hs := congrArg gbxSize h
  simp only [gbxSize] at hs
  omega

/-- Positive additive prices make the two full-price transfer conditions incompatible. -/
theorem gh14Unary_cycle (k l c d : Nat) (hc : 0<c) (hd : 0<d) :
    ¬(3*l+c≤k ∧ 3*k+d≤l) := by
  omega

theorem gh14Unary_transfer_cycle (k l : Nat) (φ ψ : gbxFm) :
    ¬(3*l+2*gbxSize φ+5≤k ∧ 3*k+2*gbxSize ψ+5≤l) :=
  gh14Unary_cycle k l (2*gbxSize φ+5) (2*gbxSize ψ+5) (by omega) (by omega)

end Gat
end TreeCalculus
