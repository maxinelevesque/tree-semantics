/-
N2 Mathlib bridge. The final driver theorem uses the native size bound.

# The native gauge quotient is the F₂ linear cokernel of the incidence map

The complex is `C⁰ = F₂^V`, `C¹ = F₂^E`, `C² = 0`; the only coboundary is the
explicit incidence map `d x e = x(src e) + x(dst e)` built here as a
`LinearMap`. The native obstruction space (offsets modulo vertex gauges,
defined in `GatAffine15Core` without linear algebra) is compared with the
actual quotient module `F₂^E ⧸ range d` by an explicitly constructed map that
sends the native class of each particular offset `b` to the linear class of
`b` read in F₂. It is proved well defined, injective and surjective. The
particular-class transport is definitional, and zero linear class is
equivalent to the existence of a compatible Boolean assignment.

Since `C² = 0`, every 1-cochain is a cocycle (`r15APCocycles_top`). No further
cohomology identification, Isbell or contextuality comparison is asserted.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import TreeCalculus.GatAffine15Network
import TreeCalculus.GatAffinePushDriveSize

namespace TreeCalculus
namespace Gat

/-! ## Booleans as F₂ -/

def r15APToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

def r15APOfF2 (z : ZMod 2) : Bool := decide (z = 1)

theorem r15APToF2_xor (a c : Bool) :
    r15APToF2 (r15AffineXor a c) = r15APToF2 a + r15APToF2 c := by
  cases a <;> cases c <;> rfl

theorem r15APToF2_inj (a c : Bool) : r15APToF2 a = r15APToF2 c ↔ a = c := by
  cases a <;> cases c <;> decide

theorem r15APToF2_ofF2 (z : ZMod 2) : r15APToF2 (r15APOfF2 z) = z := by
  fin_cases z <;> rfl

theorem r15APF2_sub (u w : ZMod 2) : u - w = u + w := by
  fin_cases u <;> fin_cases w <;> rfl

/-! ## The explicit incidence map and its cokernel -/

/-- `d : F₂^V → F₂^E`, `d x e = x (src e) + x (dst e)`. -/
def r15APIncidenceF2 {n m : Nat} (G : r15AffineGraph n m) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := fun x e => x (G.src e) + x (G.dst e)
  map_add' := by
    intro x y
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- With `C² = 0` the next coboundary is zero, so every 1-cochain is a cocycle. -/
def r15APDelta1 (m : Nat) : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin 0 → ZMod 2) := 0

theorem r15APCocycles_top (m : Nat) : LinearMap.ker (r15APDelta1 m) = ⊤ :=
  LinearMap.ker_zero

abbrev r15APCoker {n m : Nat} (G : r15AffineGraph n m) :=
  (Fin m → ZMod 2) ⧸ LinearMap.range (r15APIncidenceF2 G)

def r15APOffsetF2 {m : Nat} (b : r15AffineOffset m) : Fin m → ZMod 2 :=
  fun e => r15APToF2 (b e)

/-- The linear class of a particular Boolean offset. -/
def r15APLinClass {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) : r15APCoker G :=
  Submodule.Quotient.mk (r15APOffsetF2 b)

theorem r15APIncidenceF2_apply {n m : Nat} (G : r15AffineGraph n m) (x : Fin n → ZMod 2)
    (e : Fin m) : r15APIncidenceF2 G x e = x (G.src e) + x (G.dst e) := rfl

/-- The F₂ coboundary is exactly the native incidence read in F₂. -/
theorem r15APMemRange_iff {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APOffsetF2 b ∈ LinearMap.range (r15APIncidenceF2 G) ↔ ∃ x, r15AffineCompatible G b x := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun v => r15APOfF2 (y v), fun e => ?_⟩
    have he := congrFun hy e
    rw [r15APIncidenceF2_apply] at he
    rw [← r15APToF2_inj, r15APToF2_xor]
    simp only [r15APToF2_ofF2]
    exact he
  · rintro ⟨x, hx⟩
    refine ⟨fun v => r15APToF2 (x v), ?_⟩
    funext e
    show r15APToF2 (x (G.src e)) + r15APToF2 (x (G.dst e)) = r15APToF2 (b e)
    rw [← r15APToF2_xor]
    exact congrArg r15APToF2 (hx e)

/-- Particular-instance exactness on the linear side. -/
theorem r15APLinClass_zero_iff {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APLinClass G b = 0 ↔ ∃ x, r15AffineCompatible G b x := by
  unfold r15APLinClass
  rw [Submodule.Quotient.mk_eq_zero]
  exact r15APMemRange_iff G b

theorem r15APOffsetF2_gauge {n m : Nat} (G : r15AffineGraph n m) (a : r15AffineAssignment n)
    (b : r15AffineOffset m) :
    r15APOffsetF2 (r15AffineGauge G a b) =
      r15APOffsetF2 b + r15APIncidenceF2 G (fun v => r15APToF2 (a v)) := by
  funext e
  show r15APToF2 (r15AffineXor (b e) (r15AffineXor (a (G.src e)) (a (G.dst e)))) =
    r15APToF2 (b e) + (r15APToF2 (a (G.src e)) + r15APToF2 (a (G.dst e)))
  rw [r15APToF2_xor, r15APToF2_xor]

theorem r15APOffsetF2_add {m : Nat} (b c : r15AffineOffset m) :
    r15APOffsetF2 b - r15APOffsetF2 c = r15APOffsetF2 (r15AffineAdd b c) := by
  funext e
  show r15APToF2 (b e) - r15APToF2 (c e) = r15APToF2 (r15AffineXor (b e) (c e))
  rw [r15APToF2_xor, r15APF2_sub]

/-! ## The comparison map -/

/-- Native class ↦ linear class of the same offset; independent of the gauge. -/
def r15APToLinear {n m : Nat} (G : r15AffineGraph n m) :
    r15AffineObstructionSpace G → r15APCoker G :=
  Quotient.lift (fun b => r15APLinClass G b) (by
    intro b c hbc
    obtain ⟨a, rfl⟩ := hbc
    show r15APLinClass G b = r15APLinClass G (r15AffineGauge G a b)
    unfold r15APLinClass
    rw [r15APOffsetF2_gauge]
    apply (Submodule.Quotient.eq _).2
    exact LinearMap.mem_range.2 ⟨-(fun v => r15APToF2 (a v)), by
      rw [map_neg, sub_add_cancel_left]⟩)

/-- The particular class is transported, by definition. -/
theorem r15APToLinear_class {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APToLinear G (r15AffineClass G b) = r15APLinClass G b := rfl

theorem r15APToLinear_injective {n m : Nat} (G : r15AffineGraph n m) :
    Function.Injective (r15APToLinear G) := by
  intro p q h
  obtain ⟨b, rfl⟩ := Quotient.exists_rep p
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  have h' : r15APLinClass G b = r15APLinClass G c := h
  unfold r15APLinClass at h'
  have hm := (Submodule.Quotient.eq _).1 h'
  rw [r15APOffsetF2_add] at hm
  exact (r15AffineClass_eq_iff G b c).2 ((r15APMemRange_iff G (r15AffineAdd b c)).1 hm)

theorem r15APToLinear_surjective {n m : Nat} (G : r15AffineGraph n m) :
    Function.Surjective (r15APToLinear G) := by
  intro z
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (r15APIncidenceF2 G)) z
  refine ⟨r15AffineClass G (fun e => r15APOfF2 (v e)), ?_⟩
  show Submodule.Quotient.mk (r15APOffsetF2 (fun e => r15APOfF2 (v e))) = Submodule.Quotient.mk v
  congr 1
  funext e
  exact r15APToF2_ofF2 (v e)

/-- The native obstruction space and the linear cokernel are equivalent, by
the explicit class-transporting map. -/
noncomputable def r15APNativeEquivLinear {n m : Nat} (G : r15AffineGraph n m) :
    r15AffineObstructionSpace G ≃ r15APCoker G :=
  Equiv.ofBijective (r15APToLinear G) ⟨r15APToLinear_injective G, r15APToLinear_surjective G⟩

theorem r15APNative_zero_iff_linear {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔ r15APLinClass G b = 0 := by
  rw [r15AffineClass_zero_iff, r15APLinClass_zero_iff]

/-! ## Same-data instances -/

theorem r15APTriangle_linear :
    r15APLinClass r15AffineTriangle r15AffineOdd ≠ 0 ∧
      r15APLinClass r15AffineTriangle r15AffineEven = 0 := by
  refine ⟨fun h => r15AffineOdd_no_global ((r15APLinClass_zero_iff _ _).1 h), ?_⟩
  exact (r15APLinClass_zero_iff _ _).2 ⟨_, r15AffineEven_witness false⟩

/-- On the accepted three-agent network: the linear class of the actual
extraction's offset vanishes exactly when an extracted profile exists. -/
theorem r15APNetwork_linear (lastFlip : Bool) :
    r15APLinClass r15AffineTriangle (r15AffineNetworkOffset lastFlip) = 0 ↔
      ∃ x, r15NetExtract lastFlip x := by
  rw [r15APLinClass_zero_iff]
  exact (r15AffineNetworkExists_iff lastFlip).symm

/-- The tag on this bounded execution detects the zero class in the cokernel.
The allowance still controls the payload of the returned tree. -/
theorem r15APLinear_driver {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ r steps, Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b)) r steps ∧
      steps ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) ∧
      r = r15APDriveOut G b F ∧
      ((∃ y, r = .fork .leaf y) ↔ r15APLinClass G b = 0) := by
  obtain ⟨r, steps, h, hb, _, hr, hc⟩ := r15APCDrive_size G b F
  exact ⟨r, steps, h, hb, hr, hc.trans (r15APNative_zero_iff_linear G b)⟩

end Gat
end TreeCalculus
