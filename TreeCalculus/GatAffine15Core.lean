/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# The instance-specific affine Boolean obstruction

A graph is the one-dimensional complex with vertices `Fin n`, edges `Fin m`,
and no two-cells. Its incidence is xor of endpoint values. The quotient below
is the orbit quotient of edge offsets by *vertex* gauges; the obstruction is
the class of the particular input offset, not nontriviality of the quotient.

Not proved here. No comparison with a different contextuality cohomology,
Mathlib linear cokernels, external categorical models, game equilibrium, or operational
tree-program resource theorem is asserted. See the separate executable search,
walk reconstruction, examples and actual-network interpretation files.
-/
import Std

namespace TreeCalculus
namespace Gat

/-- Finite directed multigraphs, including loops and parallel edges. -/
structure r15AffineGraph (n m : Nat) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

abbrev r15AffineAssignment (n : Nat) := Fin n → Bool
abbrev r15AffineOffset (m : Nat) := Fin m → Bool

def r15AffineXor (a b : Bool) : Bool := Bool.xor a b

@[simp] theorem r15AffineXor_false (a : Bool) : r15AffineXor a false = a := by
  cases a <;> rfl

@[simp] theorem r15AffineXor_false_left (a : Bool) : r15AffineXor false a = a := by
  cases a <;> rfl

@[simp] theorem r15AffineXor_self (a : Bool) : r15AffineXor a a = false := by
  cases a <;> rfl

theorem r15AffineXor_comm (a b : Bool) : r15AffineXor a b = r15AffineXor b a := by
  cases a <;> cases b <;> rfl

theorem r15AffineXor_assoc (a b c : Bool) :
    r15AffineXor (r15AffineXor a b) c = r15AffineXor a (r15AffineXor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem r15AffineXor_eq_false (a b : Bool) : r15AffineXor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem r15AffineXor_cancel (a b : Bool) : r15AffineXor (r15AffineXor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem r15AffineXor_solve (a b c : Bool) :
    r15AffineXor a b = c ↔ b = r15AffineXor a c := by
  cases a <;> cases b <;> cases c <;> decide

def r15AffineAdd {k : Nat} (a b : Fin k → Bool) : Fin k → Bool :=
  fun i => r15AffineXor (a i) (b i)

def r15AffineZero (k : Nat) : Fin k → Bool := fun _ => false

def r15AffineIncidence {n m : Nat} (G : r15AffineGraph n m)
    (x : r15AffineAssignment n) : r15AffineOffset m :=
  fun e => r15AffineXor (x (G.src e)) (x (G.dst e))

/-- The independently specified edge constraints. -/
def r15AffineCompatible {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) : Prop :=
  ∀ e, r15AffineXor (x (G.src e)) (x (G.dst e)) = b e

theorem r15AffineCompatible_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) :
    r15AffineCompatible G b x ↔ r15AffineIncidence G x = b :=
  ⟨fun h => funext h, fun h e => congrFun h e⟩

theorem r15AffineIncidence_zero {n m : Nat} (G : r15AffineGraph n m) :
    r15AffineIncidence G (r15AffineZero n) = r15AffineZero m := by
  funext e
  rfl

theorem r15AffineIncidence_add {n m : Nat} (G : r15AffineGraph n m)
    (a x : r15AffineAssignment n) :
    r15AffineIncidence G (r15AffineAdd a x) =
      r15AffineAdd (r15AffineIncidence G a) (r15AffineIncidence G x) := by
  funext e
  simp only [r15AffineIncidence, r15AffineAdd]
  cases a (G.src e) <;> cases a (G.dst e) <;>
    cases x (G.src e) <;> cases x (G.dst e) <;> rfl

/-- Coordinate change `x ↦ x+a` changes `b` to `b+d a`. -/
def r15AffineGauge {n m : Nat} (G : r15AffineGraph n m)
    (a : r15AffineAssignment n) (b : r15AffineOffset m) : r15AffineOffset m :=
  r15AffineAdd b (r15AffineIncidence G a)

theorem r15AffineGauge_zero {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) : r15AffineGauge G (r15AffineZero n) b = b := by
  funext e
  simp [r15AffineGauge, r15AffineAdd, r15AffineIncidence, r15AffineZero]

theorem r15AffineGauge_twice {n m : Nat} (G : r15AffineGraph n m)
    (a : r15AffineAssignment n) (b : r15AffineOffset m) :
    r15AffineGauge G a (r15AffineGauge G a b) = b := by
  funext e
  exact r15AffineXor_cancel _ _

theorem r15AffineGauge_comp {n m : Nat} (G : r15AffineGraph n m)
    (a c : r15AffineAssignment n) (b : r15AffineOffset m) :
    r15AffineGauge G c (r15AffineGauge G a b) =
      r15AffineGauge G (r15AffineAdd a c) b := by
  unfold r15AffineGauge
  rw [r15AffineIncidence_add]
  funext e
  exact r15AffineXor_assoc _ _ _

def r15AffineGaugeRel {n m : Nat} (G : r15AffineGraph n m)
    (b c : r15AffineOffset m) : Prop := ∃ a, r15AffineGauge G a b = c

def r15AffineGaugeSetoid {n m : Nat} (G : r15AffineGraph n m) :
    Setoid (r15AffineOffset m) where
  r := r15AffineGaugeRel G
  iseqv := {
    refl := fun b => ⟨r15AffineZero n, r15AffineGauge_zero G b⟩
    symm := by
      rintro b c ⟨a, rfl⟩
      exact ⟨a, r15AffineGauge_twice G a b⟩
    trans := by
      rintro b c d ⟨a, rfl⟩ ⟨x, rfl⟩
      exact ⟨r15AffineAdd a x, (r15AffineGauge_comp G a x b).symm⟩ }

def r15AffineObstructionSpace {n m : Nat} (G : r15AffineGraph n m) :=
  Quotient (r15AffineGaugeSetoid G)

def r15AffineClass {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) : r15AffineObstructionSpace G :=
  Quotient.mk (r15AffineGaugeSetoid G) b

theorem r15AffineClass_gauge {n m : Nat} (G : r15AffineGraph n m)
    (a : r15AffineAssignment n) (b : r15AffineOffset m) :
    r15AffineClass G (r15AffineGauge G a b) = r15AffineClass G b := by
  apply Quotient.sound
  exact ⟨a, r15AffineGauge_twice G a b⟩

/-- Exactness concerns this input `b`, not whether the ambient space is trivial. -/
theorem r15AffineClass_zero_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔
      ∃ x, r15AffineCompatible G b x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Quotient.exact h
    refine ⟨x, fun e => ?_⟩
    have he := congrFun hx e
    change r15AffineXor (b e) (r15AffineIncidence G x e) = false at he
    exact ((r15AffineXor_eq_false _ _).1 he).symm
  · rintro ⟨x, hx⟩
    apply Quotient.sound
    refine ⟨x, funext fun e => ?_⟩
    change r15AffineXor (b e) (r15AffineIncidence G x e) = false
    rw [← (r15AffineCompatible_iff G b x).1 hx]
    exact r15AffineXor_self _

/-- Equality of two specified classes is solvability for their difference. -/
theorem r15AffineClass_eq_iff {n m : Nat} (G : r15AffineGraph n m)
    (b c : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G c ↔
      ∃ x, r15AffineCompatible G (r15AffineAdd b c) x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Quotient.exact h
    refine ⟨x, fun e => ?_⟩
    exact (r15AffineXor_solve _ _ _).1 (congrFun hx e)
  · rintro ⟨x, hx⟩
    apply Quotient.sound
    refine ⟨x, funext fun e => ?_⟩
    exact (r15AffineXor_solve _ _ _).2 (hx e)

/-- Gauge change transports an actual witness, rather than just existence. -/
theorem r15AffineCompatible_gauge {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (a x : r15AffineAssignment n) :
    r15AffineCompatible G (r15AffineGauge G a b) (r15AffineAdd x a) ↔
      r15AffineCompatible G b x := by
  simp only [r15AffineCompatible_iff, r15AffineIncidence_add, r15AffineGauge]
  constructor
  · intro h
    funext e
    have he := congrFun h e
    change r15AffineXor (r15AffineIncidence G x e) (r15AffineIncidence G a e) =
      r15AffineXor (b e) (r15AffineIncidence G a e) at he
    have hh := congrArg (fun z => r15AffineXor z (r15AffineIncidence G a e)) he
    simpa only [r15AffineXor_cancel] using hh
  · intro h
    rw [h]

/-- Each edge relation has both projections surjective, independently of loops
in the graph. A loop's two endpoint occurrences need not extend to one value. -/
theorem r15AffineLocalFibers (offset bit : Bool) :
    (∃ t, r15AffineXor bit t = offset) ∧
      (∃ s, r15AffineXor s bit = offset) := by
  refine ⟨⟨r15AffineXor bit offset, ?_⟩, ⟨r15AffineXor offset bit, ?_⟩⟩
  · cases bit <;> cases offset <;> rfl
  · exact r15AffineXor_cancel _ _

end Gat
end TreeCalculus
