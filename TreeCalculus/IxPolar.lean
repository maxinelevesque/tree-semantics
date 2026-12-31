/-
# Port polarity and polarity-preserving socket composition

`Assignment` gives principal and auxiliary polarities, with `true` a source
and `false` a sink. `netColor` includes a supplied free-interface polarity.
**`Invariant`** says that every wire connects opposite colors. `RuleChecked`
and `TableChecked` have finite decision procedures with soundness theorems;
**`TableChecked.principal`** recovers W1's kind-level `Ix.Polarized`.

The RHS boundary color is the opposite of the removed auxiliary's color:
it is the end seen from inside the replacement. Thus each eliminated
old-auxiliary/boundary join itself connects opposite colors.
**`compose_opposite`** proves polarity preservation through arbitrary finite
socket surgery, including chains and closed scalar loops.

Not proved here. Net-step preservation is in `IxPolarPreserve`. Polarity
does not exclude vicious circles, imply termination, or supply a simulation
of the textual nets in `Nets.lean`.
-/
import TreeCalculus.IxTable

namespace TreeCalculus.Ix.Polar

/-- Port-level polarity; true means source, false means sink. Auxiliary
indices outside the arity are immaterial for well-formed nets and rules. -/
structure Assignment (S : Signature) where
  principal : S.Kind → Bool
  auxiliary : S.Kind → Nat → Bool

/-- The color at a principal-plus-auxiliary slot. -/
def Assignment.slot {S : Signature} (P : Assignment S) (α : S.Kind) : Nat → Bool
  | 0 => P.principal α
  | i + 1 => P.auxiliary α i

/-- Color of a net port, including its free-interface color. The default at
absent agents is arbitrary and unused on well-formed wiring. -/
def netColor {S : Signature} (P : Assignment S) (ι : Nat → Bool) (N : Net S) : Port → Bool
  | .principal n => ((N.agents n).map P.principal).getD false
  | .auxiliary n i => ((N.agents n).map (fun α => P.auxiliary α i)).getD false
  | .free i => ι i

/-- Every present wire has opposite-colored ends. -/
def Opposite {A : Type} (c : A → Bool) (w : Wire A) : Prop :=
  ∀ p q, w p = some q → c p ≠ c q

/-- The polarized net invariant with a fixed interface assignment. -/
def Invariant {S : Signature} (P : Assignment S) (ι : Nat → Bool) (N : Net S) : Prop :=
  Opposite (netColor P ι N) N.wire

/-- The old auxiliary color indexed by the rule's left-then-right interface. -/
def auxiliaryColor {S : Signature} (P : Assignment S) (r : Rule S) (i : Nat) : Bool :=
  if i < S.arity r.left then P.auxiliary r.left i
  else P.auxiliary r.right (i - S.arity r.left)

/-- Boundary colors face inward: they are the complements of the old
auxiliary colors, rather than copies of those colors. -/
def rhsColor {S : Signature} (P : Assignment S) (r : Rule S) : RPort → Bool
  | .cell k j => ((r.rhs.kinds[k]?).map (fun α => P.slot α j)).getD false
  | .boundary i => !(auxiliaryColor P r i)

/-- Finite principal and link polarity check, independent of linear coverage.
Use `Rule.WellFormed` as well when applying net preservation. -/
def RuleChecked {S : Signature} (P : Assignment S) (r : Rule S) : Prop :=
  P.principal r.left ≠ P.principal r.right ∧
  ∀ e ∈ r.rhs.links, rhsColor P r e.1 ≠ rhsColor P r e.2

instance {S : Signature} (P : Assignment S) (r : Rule S) : Decidable (RuleChecked P r) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ r.rhs.links, _))

/-- Every rule has opposite principals and opposite RHS links. -/
def TableChecked {S : Signature} (P : Assignment S) (T : Table S) : Prop :=
  ∀ r ∈ T, RuleChecked P r

instance {S : Signature} (P : Assignment S) (T : Table S) : Decidable (TableChecked P T) :=
  inferInstanceAs (Decidable (∀ r ∈ T, RuleChecked P r))

def ruleCheck {S : Signature} (P : Assignment S) (r : Rule S) : Bool := decide (RuleChecked P r)
def tableCheck {S : Signature} (P : Assignment S) (T : Table S) : Bool := decide (TableChecked P T)

/-- Soundness of the executable rule checker. -/
theorem ruleCheck_sound {S : Signature} {P : Assignment S} {r : Rule S}
    (h : ruleCheck P r = true) : RuleChecked P r := of_decide_eq_true h

/-- Soundness of the executable table checker. -/
theorem tableCheck_sound {S : Signature} {P : Assignment S} {T : Table S}
    (h : tableCheck P T = true) : TableChecked P T := of_decide_eq_true h

/-- Port polarization implies W1's principal-kind polarization. -/
theorem TableChecked.principal {S : Signature} {P : Assignment S} {T : Table S}
    (h : TableChecked P T) : Ix.Polarized T P.principal := fun r hr => (h r hr).1

/-- A checked undirected link list has opposite-colored lookup edges. -/
theorem wireOf_opposite {A : Type} [DecidableEq A] (c : A → Bool)
    (es : List (A × A)) (h : ∀ e ∈ es, c e.1 ≠ c e.2) : Opposite c (wireOf es) := by
  induction es with
  | nil => intro p q hpq; cases hpq
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    have hxy := h (x, y) (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    intro p q hpq
    by_cases hpx : p = x
    · subst p
      have eq : y = q := by simpa [wireOf] using hpq
      subst q
      exact hxy
    by_cases hpy : p = y
    · subst p
      have eq : x = q := by simpa [wireOf, hpx] using hpq
      subst q
      exact Ne.symm hxy
    exact ht p q (by simpa [wireOf, hpx, hpy] using hpq)

/-- A rule check supplies semantic polarity of the RHS wire store. -/
theorem RuleChecked.wiring {S : Signature} {P : Assignment S} {r : Rule S}
    (h : RuleChecked P r) : Opposite (rhsColor P r) (wireOf r.rhs.links) :=
  wireOf_opposite _ _ h.2

private theorem bool_chain {a b c d : Bool} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    a ≠ d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Eliminating opposite-colored sockets preserves every remaining wire's
polarity. No involution or coverage assumption is needed for this fact. -/
theorem glue_opposite {A : Type} [DecidableEq A] {c : A → Bool} {w : Wire A}
    (h : Opposite c w) (x y : A) (hxy : c x ≠ c y) :
    Opposite c (Wire.glue w x y).1 := by
  by_cases he : x = y
  · simpa [Wire.glue, he] using h
  cases hx : w x with
  | none => simpa [Wire.glue, he, hx] using h
  | some p =>
    cases hy : w y with
    | none => simpa [Wire.glue, he, hx, hy] using h
    | some q =>
      have hpq : c p ≠ c q := bool_chain (Ne.symm (h x p hx)) hxy (h y q hy)
      by_cases hpy : p = y
      · intro z t hzt
        by_cases hz : z = x ∨ z = y
        · simp [Wire.glue, he, hx, hy, hpy, hz] at hzt
        · exact h z t (by simpa [Wire.glue, he, hx, hy, hpy, hz] using hzt)
      · intro z t hzt
        by_cases hz : z = x ∨ z = y
        · simp [Wire.glue, he, hx, hy, hpy, hz] at hzt
        by_cases hzp : z = p
        · subst z
          have hpx : p ≠ x := (not_or.mp hz).1
          have et : q = t := by simpa [Wire.glue, he, hx, hy, hpy, hz, hpx] using hzt
          subst t
          exact hpq
        by_cases hzq : z = q
        · subst z
          have hqx : q ≠ x := (not_or.mp hz).1
          have hqy : q ≠ y := (not_or.mp hz).2
          have et : p = t := by simpa [Wire.glue, he, hx, hy, hpy, hz, hzp, hqx, hqy] using hzt
          subst t
          exact Ne.symm hpq
        exact h z t (by simpa [Wire.glue, he, hx, hy, hpy, hz, hzp, hzq] using hzt)

/-- Finite socket composition preserves polarity through arbitrarily long
alternating paths; scalar loops require no endpoint polarity. -/
theorem compose_opposite {A : Type} [DecidableEq A] {c : A → Bool} {w : Wire A}
    (h : Opposite c w) (js : List (A × A)) (hj : ∀ e ∈ js, c e.1 ≠ c e.2) :
    Opposite c (Wire.compose w js).1 := by
  induction js generalizing w with
  | nil => exact h
  | cons e es ih =>
    exact ih (glue_opposite h e.1 e.2 (hj e (by simp)))
      (fun e he => hj e (by simp [he]))

end TreeCalculus.Ix.Polar
