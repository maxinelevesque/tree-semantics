/-
# Positive recursive calls of the actual numeric checker

The fixed code guards are held equal while recursive leaves vary. Conjunction
is monotone in both operands; conditionals are used only with an identical
guard on both sides. Negated guards therefore cause no negative recursive use.

* **`gsa14StepPositive`**: replacing the recursive checker by one accepting
  every previously accepted input preserves acceptance of the whole step.
* **`gsa14FuelPositive`**: the actual numeric checker accepts monotonically
  in its fuel, on every numeric presentation/problem input.

Not proved here. A uniform internal proof term of Boolean absorption. These
are Lean theorems about the numeric checker, used as branch analysis; they
are not a substitute for an internal `giPres` monotonicity term.
-/
import TreeCalculus.GatSelfKernelCode

namespace TreeCalculus
namespace Gat

/-- Boolean acceptance implication. -/
def gsa14BoolLe (a b : Bool) : Prop := a = true → b = true

theorem gsa14AndPositive {a b a' b' : Bool} (ha : gsa14BoolLe a a') (hb : gsa14BoolLe b b') :
    gsa14BoolLe (cond a b false) (cond a' b' false) := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [gsa14BoolLe]

theorem gsa14ItePositive {q a b a' b' : Bool} (ha : gsa14BoolLe a a') (hb : gsa14BoolLe b b') :
    gsa14BoolLe (cond q a b) (cond q a' b') := by
  cases q
  · exact hb
  · exact ha

/-- Protected operation heads keep the positivity proof search structural. -/
@[irreducible] def gsa14PosAnd (a b : Bool) : Bool := cond a b false
@[irreducible] def gsa14PosIf (q a b : Bool) : Bool := cond q a b

theorem gsa14PosAndDef (a b : Bool) : gsa14PosAnd a b = cond a b false := by
  unfold gsa14PosAnd
  rfl

theorem gsa14PosIfDef (q a b : Bool) : gsa14PosIf q a b = cond q a b := by
  unfold gsa14PosIf
  rfl

theorem gsa14PosAndMono {a b a' b' : Bool} (ha : gsa14BoolLe a a') (hb : gsa14BoolLe b b') :
    gsa14BoolLe (gsa14PosAnd a b) (gsa14PosAnd a' b') := by
  simpa only [gsa14PosAndDef] using gsa14AndPositive ha hb

theorem gsa14PosIfMono {q a b a' b' : Bool} (ha : gsa14BoolLe a a') (hb : gsa14BoolLe b b') :
    gsa14BoolLe (gsa14PosIf q a b) (gsa14PosIf q a' b') := by
  simpa only [gsa14PosIfDef] using (gsa14ItePositive (q := q) ha hb)

set_option maxHeartbeats 400000 in
/-- Every recursive occurrence of all twenty-one actual branches is positive. -/
theorem gsa14StepPositive (p x : Nat) (r r' : Nat → Bool)
    (hr : ∀ a, gsa14BoolLe (r a) (r' a)) :
    gsa14BoolLe (gskStepG gskNice p r x) (gskStepG gskNice p r' x) := by
  simp only [gskStepG, gskStepA, gskDispatch, gskB0, gskB1, gskB2, gskB3,
    gskB4, gskB5, gskB6, gskB7, gskB8, gskB9, gskB10, gskB11, gskB12,
    gskB13, gskB14, gskB15, gskB16, gskB17, gskB18, gskB19, gskB20,
    gskAnd, gskNand, gskAlgOf]
  simp only [← gsa14PosAndDef]
  simp only [← gsa14PosIfDef]
  -- These two operation heads are irreducible: each application removes the
  -- outer constructor of the goal. In particular, neither rule can match an
  -- atomic recursive leaf by reducing a conditional with an inferred guard.
  repeat' (first
    | exact fun h => h
    | exact hr _
    | apply gsa14PosIfMono
    | apply gsa14PosAndMono)

/-- Fuel monotonicity for the numeric checker, including malformed codes. -/
theorem gsa14FuelPositive (p : Nat) : ∀ n x : Nat,
    gsa14BoolLe (gskChkG gskNice p n x) (gskChkG gskNice p (n + 1) x)
  | 0, x => by intro h; cases h
  | n + 1, x => gsa14StepPositive p x (gskChkG gskNice p n) (gskChkG gskNice p (n + 1))
      (gsa14FuelPositive p n)

end Gat
end TreeCalculus
