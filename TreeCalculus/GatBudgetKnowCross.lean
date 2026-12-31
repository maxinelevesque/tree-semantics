/-
# Priced reflection between genuinely different indexed schemes

This is a typed certificate calculus, rather than an extension of the tree
checker. A box carries its agent index literally. Each agent has its own
decidable atomic axiom scheme `A i`; certificates may quote a checked proof
of another agent, and every agent has reflection for every indexed box.
Reflection at grade `k` costs `k + 2 * gbxSize φ + 3`. This pays for the
numerical value of the grade, as a unary witness would, rather than merely
its binary length. Quotation includes the foreign certificate and checks it
under the foreign scheme; it is not an oracle for another agent's theorems.

**`gbxSound`** says `gbxPrv A i k φ → gbxTrue A V φ`, provided only the
atomic axioms are true under `V`. Its proof simultaneously covers all agents
by strong induction on certificate cost. A reflected proof has cost at most
`k`, strictly less than the reflecting certificate: no scheme's soundness
is assumed to establish another's. **`gbxTransfer`** turns an actual proof
under agent `j` at budget `k` into an object derivation under agent `i` at
budget `3*k + 2*gbxSize φ + 5`. **`gbxRefl`** supplies the object reflection
derivation at its exact price. `gbxCheck` and `gbxCost` are executable Lean
functions; bounded provability means acceptance by that very checker.

This is the priced primitive-reflection pattern of `GatBoundConSys`, now
with typed indexed boxes. Effort in the modality follows Artemov–Kuznets
(APAL 2014 [F, §§3–5 in survey §E]), with an explicitly stipulated weighted syntax
cost. This module does not claim their proof-complexity tests or a priority
result. Literature read levels follow the round-12 survey.

Not proved here. No compilation of this checker or its search to a tree,
equivalence to `gpwPrv`, diagonal/Henkin sentence, heterogeneous FairBot
cooperation, or answer to Critch–Dennis–Russell (2022 [F]) Open Problem 7 is
provided. The reflection price is a definition of this new calculus, not a
derived reflection principle of the old tree checker. Costs are weighted
certificate syntax, not a theorem equating cost with tree-node count.
-/
import TreeCalculus.GatBoundConSys

namespace TreeCalculus
namespace Gat

/-- A box names the actual Bool-indexed scheme whose checker it invokes. -/
inductive gbxFm where
  | atom : Nat → gbxFm
  | bot : gbxFm
  | imp : gbxFm → gbxFm → gbxFm
  | cnj : gbxFm → gbxFm → gbxFm
  | box : Bool → Nat → gbxFm → gbxFm
  deriving DecidableEq, Repr

/-- Unary grades and atomic indices are charged at their numerical values. -/
def gbxSize : gbxFm → Nat
  | .atom n => n + 1
  | .bot => 1
  | .imp φ ψ => gbxSize φ + gbxSize ψ + 1
  | .cnj φ ψ => gbxSize φ + gbxSize ψ + 1
  | .box _ k φ => k + gbxSize φ + 1

/-- Certificates contain every quoted foreign proof as a proper subtree. -/
inductive gbxCert where
  | base : Nat → gbxCert
  | ak : gbxFm → gbxFm → gbxCert
  | ass : gbxFm → gbxFm → gbxFm → gbxCert
  | mp : gbxCert → gbxCert → gbxCert
  | pair : gbxCert → gbxCert → gbxCert
  | left : gbxCert → gbxCert
  | right : gbxCert → gbxCert
  | quote : Bool → Nat → gbxCert → gbxCert
  | refl : Bool → Nat → gbxFm → gbxCert
  deriving Repr

/-- The exact cost charged by the checker, including reflection's grade. -/
def gbxCost : gbxCert → Nat
  | .base n => n + 2
  | .ak φ ψ => gbxSize (.imp φ (.imp ψ φ)) + 1
  | .ass φ ψ χ => gbxSize (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) + 1
  | .mp p q => gbxCost p + gbxCost q + 1
  | .pair p q => gbxCost p + gbxCost q + 1
  | .left p => gbxCost p + 1
  | .right p => gbxCost p + 1
  | .quote _ k p => gbxCost p + k + 1
  | .refl _ k φ => k + 2 * gbxSize φ + 3

/-- The same executable checker is parameterized by the actual axiom scheme. -/
def gbxCheck (A : Bool → Nat → Bool) : Bool → gbxCert → Option gbxFm
  | i, .base n => if A i n then some (.atom n) else none
  | _, .ak φ ψ => some (.imp φ (.imp ψ φ))
  | _, .ass φ ψ χ => some (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | i, .mp p q =>
    match gbxCheck A i p, gbxCheck A i q with
    | some (.imp φ ψ), some φ' => if φ = φ' then some ψ else none
    | _, _ => none
  | i, .pair p q =>
    match gbxCheck A i p, gbxCheck A i q with
    | some φ, some ψ => some (.cnj φ ψ)
    | _, _ => none
  | i, .left p =>
    match gbxCheck A i p with
    | some (.cnj φ _) => some φ
    | _ => none
  | i, .right p =>
    match gbxCheck A i p with
    | some (.cnj _ ψ) => some ψ
    | _ => none
  | _, .quote j k p =>
    match gbxCheck A j p with
    | some φ => if gbxCost p ≤ k then some (.box j k φ) else none
    | none => none
  | _, .refl j k φ => some (.imp (.box j k φ) φ)

/-- An object-system bounded derivation: a literal accepted certificate. -/
def gbxPrv (A : Bool → Nat → Bool) (i : Bool) (k : Nat) (φ : gbxFm) : Prop :=
  ∃ p, gbxCheck A i p = some φ ∧ gbxCost p ≤ k

/-- Boxes mean acceptance by their named scheme, rather than by the reader. -/
def gbxTrue (A : Bool → Nat → Bool) (V : Nat → Prop) : gbxFm → Prop
  | .atom n => V n
  | .bot => False
  | .imp φ ψ => gbxTrue A V φ → gbxTrue A V ψ
  | .cnj φ ψ => gbxTrue A V φ ∧ gbxTrue A V ψ
  | .box j k φ => gbxPrv A j k φ

/-- **Simultaneous soundness below a cost**, including cross-reflection. -/
theorem gbxSound_lt (A : Bool → Nat → Bool) (V : Nat → Prop)
    (hA : ∀ i n, A i n = true → V n) (N : Nat) :
    ∀ i p φ, gbxCheck A i p = some φ → gbxCost p ≤ N → gbxTrue A V φ := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro i p φ hp hc
    cases p with
    | base n =>
      by_cases ha : A i n = true
      · simp only [gbxCheck, ha, ↓reduceIte, Option.some.injEq] at hp
        subst φ
        exact hA i n ha
      · simp [gbxCheck, ha] at hp
    | ak α β =>
      simp only [gbxCheck, Option.some.injEq] at hp
      subst φ
      exact fun h _ => h
    | ass α β γ =>
      simp only [gbxCheck, Option.some.injEq] at hp
      subst φ
      exact fun h1 h2 h3 => h1 h3 (h2 h3)
    | mp p q =>
      cases he : gbxCheck A i p with
      | none => simp [gbxCheck, he] at hp
      | some α =>
        cases α <;> try simp [gbxCheck, he] at hp
        case imp α β =>
          cases hf : gbxCheck A i q with
          | none => simp [hf] at hp
          | some γ =>
            by_cases hh : α = γ
            · subst γ
              simp only [hf, ↓reduceIte, Option.some.injEq] at hp
              subst φ
              exact (ih (gbxCost p) (by simp only [gbxCost] at hc; omega) i p _ he
                (Nat.le_refl _))
                (ih (gbxCost q) (by simp only [gbxCost] at hc; omega) i q _ hf
                  (Nat.le_refl _))
            · simp [hf, hh] at hp
    | pair p q =>
      cases he : gbxCheck A i p with
      | none => simp [gbxCheck, he] at hp
      | some α =>
        cases hf : gbxCheck A i q with
        | none => simp [gbxCheck, he, hf] at hp
        | some β =>
          simp only [gbxCheck, he, hf, Option.some.injEq] at hp
          subst φ
          exact ⟨ih (gbxCost p) (by simp only [gbxCost] at hc; omega) i p _ he
            (Nat.le_refl _), ih (gbxCost q) (by simp only [gbxCost] at hc; omega) i q _ hf
              (Nat.le_refl _)⟩
    | left p =>
      cases he : gbxCheck A i p with
      | none => simp [gbxCheck, he] at hp
      | some α =>
        cases α <;> try simp [gbxCheck, he] at hp
        case cnj α β =>
          subst φ
          exact (ih (gbxCost p) (by simp only [gbxCost] at hc; omega) i p _ he
            (Nat.le_refl _)).1
    | right p =>
      cases he : gbxCheck A i p with
      | none => simp [gbxCheck, he] at hp
      | some α =>
        cases α <;> try simp [gbxCheck, he] at hp
        case cnj α β =>
          subst φ
          exact (ih (gbxCost p) (by simp only [gbxCost] at hc; omega) i p _ he
            (Nat.le_refl _)).2
    | quote j k p =>
      cases he : gbxCheck A j p with
      | none => simp [gbxCheck, he] at hp
      | some α =>
        by_cases hk : gbxCost p ≤ k
        · simp only [gbxCheck, he, hk, ↓reduceIte, Option.some.injEq] at hp
          subst φ
          exact ⟨p, he, hk⟩
        · simp [gbxCheck, he, hk] at hp
    | refl j k α =>
      simp only [gbxCheck, Option.some.injEq] at hp
      subst φ
      rintro ⟨q, hq, hk⟩
      exact ih k (by simp only [gbxCost] at hc; omega) j q α hq hk

/-- **Soundness of all schemes**, with no soundness premise for any scheme. -/
theorem gbxSound {A : Bool → Nat → Bool} {V : Nat → Prop}
    (hA : ∀ i n, A i n = true → V n) {i : Bool} {k : Nat} {φ : gbxFm} :
    gbxPrv A i k φ → gbxTrue A V φ
  | ⟨p, hp, hc⟩ => gbxSound_lt A V hA k i p φ hp hc

theorem gbxPrv_mono {A : Bool → Nat → Bool} {i : Bool} {k l : Nat} {φ : gbxFm}
    (h : k ≤ l) : gbxPrv A i k φ → gbxPrv A i l φ
  | ⟨p, hp, hc⟩ => ⟨p, hp, Nat.le_trans hc h⟩

/-- **Object reflection** names the reflected agent and pays its grade. -/
theorem gbxRefl (A : Bool → Nat → Bool) (i j : Bool) (k : Nat) (φ : gbxFm) :
    gbxPrv A i (k + 2 * gbxSize φ + 3) (.imp (.box j k φ) φ) :=
  ⟨.refl j k φ, rfl, Nat.le_refl _⟩

/-- Quotation checks the enclosed proof with `j`'s actual axiom scheme. -/
theorem gbxQuote {A : Bool → Nat → Bool} (i : Bool) {j : Bool} {k : Nat} {φ : gbxFm} :
    gbxPrv A j k φ → gbxPrv A i (2 * k + 1) (.box j k φ) := by
  rintro ⟨p, hp, hc⟩
  exact ⟨.quote j k p, by simp [gbxCheck, hp, hc], by simp only [gbxCost]; omega⟩

theorem gbxMP {A : Bool → Nat → Bool} {i : Bool} {a b : Nat} {φ ψ : gbxFm} :
    gbxPrv A i a (.imp φ ψ) → gbxPrv A i b φ → gbxPrv A i (a + b + 1) ψ := by
  rintro ⟨p, hp, hc⟩ ⟨q, hq, hd⟩
  exact ⟨.mp p q, by simp [gbxCheck, hp, hq], by simp only [gbxCost]; omega⟩

/-- **Cross-scheme transfer with an actual object certificate and explicit price.** -/
theorem gbxTransfer {A : Bool → Nat → Bool} (i : Bool) {j : Bool} {k : Nat} {φ : gbxFm}
    (h : gbxPrv A j k φ) : gbxPrv A i (3 * k + 2 * gbxSize φ + 5) φ := by
  exact gbxPrv_mono (by omega) (gbxMP (gbxRefl A i j k φ) (gbxQuote i h))

end Gat
end TreeCalculus
