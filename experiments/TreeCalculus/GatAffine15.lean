/-
# Instance-specific affine obstruction for finite Boolean networks

This file defines a finite directed graph presentation of affine Boolean edge
constraints.  Its obstruction is the class of the *given offset cochain* in
the quotient by vertex coboundaries.  It is not the claim that an ambient
degree-one cohomology group is nontrivial.

Not proved here: a spanning-tree reconstruction algorithm with a traversal
cost bound for arbitrary graphs; a cokernel construction in the Mathlib
adapter; an interpretation of the executable network extraction in the
separate GatNetwork15Extraction file; or any external communication correspondence.
-/
import Mathlib.Data.Fintype.Basic

namespace TreeCalculus
namespace Gat

namespace r15Affine

/-- A finite directed graph; parallel edges and loops are allowed. -/
structure Graph where
  V : Type
  E : Type
  [vertexFinite : Fintype V]
  [edgeFinite : Fintype E]
  [vertexDecidableEq : DecidableEq V]
  [edgeDecidableEq : DecidableEq E]
  src : E → V
  dst : E → V

attribute [instance] Graph.vertexFinite Graph.edgeFinite
attribute [instance] Graph.vertexDecidableEq Graph.edgeDecidableEq

/-- XOR of Boolean values, written so its involutive cancellation is explicit. -/
def bxor (a b : Bool) : Bool := a != b

theorem bxor_self (a : Bool) : bxor a a = false := by cases a <;> rfl

theorem bxor_false_right (a : Bool) : bxor a false = a := by cases a <;> rfl

theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bxor_cancel_left (a b : Bool) : bxor a (bxor a b) = b := by
  cases a <;> cases b <;> rfl

theorem bxor_cancel_right (a b : Bool) : bxor (bxor a b) b = a := by
  cases a <;> cases b <;> rfl

variable (G : Graph)

/-- The incidence coboundary, with one bit at each directed edge. -/
def coboundary (x : G.V → Bool) : G.E → Bool :=
  fun e => bxor (x (G.src e)) (x (G.dst e))

/-- Edge offsets accepted by a global assignment. -/
def compatible (b : G.E → Bool) (x : G.V → Bool) : Prop :=
  coboundary G x = b

/-- Gauge transformations act on offsets by adding a vertex coboundary. -/
def gauge (b : G.E → Bool) (a : G.V → Bool) : G.E → Bool :=
  fun e => bxor (b e) (coboundary G a e)

/-- Two cochains are equivalent when a vertex coordinate change relates them. -/
def GaugeEq (b c : G.E → Bool) : Prop := ∃ a, gauge G b a = c

/-- The affine obstruction class is the actual orbit of the specified offset. -/
def Obstruction (b : G.E → Bool) : Set (G.E → Bool) :=
  {c | GaugeEq G b c}

/-- Zero class is exactly membership of `b` in the image of the incidence map. -/
theorem zeroClass_iff_compatible (b : G.E → Bool) :
    GaugeEq G (fun _ => false) b ↔ ∃ x, compatible G b x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    exact ha
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    exact hx

/-- A global solution is a zero class of its *instance's* offset. -/
theorem obstruction_zero_iff (b : G.E → Bool) :
    GaugeEq G (fun _ => false) b ↔ ∃ x, compatible G b x :=
  zeroClass_iff_compatible G b

/-- Gauge change preserves the obstruction class by transitivity of XOR. -/
theorem gauge_preserves_class (b a : G.E → Bool) (v : G.V → Bool) :
    GaugeEq G b (gauge G b v) := ⟨v, rfl⟩

/-- Compatibility is equivariant under changing both coordinates and offsets. -/
theorem gauge_compatibility (b : G.E → Bool) (a x : G.V → Bool) :
    compatible G b x ↔ compatible G (gauge G b a) (fun v => bxor (x v) (a v)) := by
  constructor
  · intro h
    funext e
    have he := congrFun h e
    simp [compatible, coboundary, gauge, bxor_assoc, he,
      bxor_cancel_right]
  · intro h
    funext e
    have he := congrFun h e
    have hc := congrFun (show (fun e => bxor (bxor (x (G.src e)) (a (G.src e)))
        (bxor (x (G.dst e)) (a (G.dst e)))) = gauge G b a from h) e
    simp [gauge, coboundary, bxor_assoc] at hc
    simpa [compatible, coboundary, hc, bxor_assoc, bxor_cancel_right] using he

end r15Affine

/-! ## A concrete hollow triangle -/

private def triangle : r15Affine.Graph where
  V := Fin 3
  E := Fin 3
  src := fun e => e
  dst := fun e => ⟨(e.val + 1) % 3, by omega⟩

private def triOffsetOdd : triangle.E → Bool := fun _ => true
private def triOffsetEven : triangle.E → Bool := fun _ => false

theorem r15Affine_triangle_odd_obstructed :
    ¬ ∃ x, r15Affine.compatible triangle triOffsetOdd x := by
  rintro ⟨x, hx⟩
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp [r15Affine.compatible, r15Affine.coboundary, triOffsetOdd,
    r15Affine.bxor] at h0 h1 h2
  omega

theorem r15Affine_triangle_even_witness :
    r15Affine.compatible triangle triOffsetEven (fun _ => false) := by
  funext e
  simp [r15Affine.compatible, r15Affine.coboundary, triOffsetEven,
    r15Affine.bxor]

theorem r15Affine_triangle_all_local_fibers_nonempty (e : triangle.E) (u : Bool) :
    ∃ v, r15Affine.bxor u v = triOffsetOdd e := by
  cases u <;> exact ⟨!u, by cases u <;> rfl⟩

theorem r15Affine_triangle_repair_one_edge :
    r15Affine.compatible triangle (fun e => if e = 0 then false else true)
      (fun v => decide (v.val = 1)) := by
  funext e
  fin_cases e <;> simp [r15Affine.compatible, r15Affine.coboundary,
    r15Affine.bxor]

theorem r15Affine_triangle_gauge_preserves_odd (a : triangle.V → Bool) :
    ¬ ∃ x, r15Affine.compatible triangle (r15Affine.gauge triangle triOffsetOdd a) x := by
  intro h
  obtain ⟨x, hx⟩ := h
  have hback : r15Affine.compatible triangle triOffsetOdd
      (fun v => r15Affine.bxor (x v) (a v)) := by
    funext e
    have he := congrFun hx e
    simp [r15Affine.compatible, r15Affine.coboundary, r15Affine.gauge,
      r15Affine.bxor_assoc] at he ⊢
    exact he
  exact r15Affine_triangle_odd_obstructed ⟨_, hback⟩

/-! ## A direct interpretation of the extracted three-context fixture -/

/-- The extraction's AB, BC, CA task viewed as an affine triangle instance. -/
def r15Affine_extractedProfile (x : Bool × Bool × Bool) : triangle.V → Bool :=
  fun v => if v.val = 0 then x.1 else if v.val = 1 then x.2.1 else x.2.2

/-- The independently specified extraction task is exactly triangle compatibility
with an odd closing edge. -/
theorem r15Affine_extraction_task_iff (x : Bool × Bool × Bool) :
    (x.1 = x.2.1 ∧ x.2.1 = x.2.2 ∧ x.2.2 ≠ x.1) ↔
      r15Affine.compatible triangle triOffsetOdd (r15Affine_extractedProfile x) := by
  constructor
  · rintro ⟨hab, hbc, hca⟩
    funext e
    fin_cases e <;>
      simp [r15Affine.compatible, r15Affine.coboundary, triOffsetOdd,
        r15Affine_extractedProfile, r15Affine.bxor, hab, hbc, hca]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [r15Affine.compatible, r15Affine.coboundary, triOffsetOdd,
      r15Affine_extractedProfile, r15Affine.bxor] at h0 h1 h2
    exact ⟨by cases x <;> simpa using h0, by cases x <;> simpa using h1,
      by cases x <;> simpa using h2⟩

end Gat
end TreeCalculus
