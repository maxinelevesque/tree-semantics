/-
# A genuine quantum root arm satisfying the rot restriction

**`qto14RotRoot_basis`** is the actual source rot-root basis equation on
`(b_i,(v,w))`, uniformly in both remaining trees. **`qto14RotRoot_biDefinite`**
proves both basis projection identities for that quantum program. Its needed
range-transport condition is discharged by the tree gate's actual support,
rather than assumed of the target composite.

Not proved here. This concrete shape-preserving root example does not remove
the range-transport restriction for arbitrary quantum rot arms.
-/
import TreeCalculusMathlib.QTreeOperatorsRotClosure
import TreeCalculusMathlib.QTreeOperatorsGates

namespace TreeCalculus
namespace Gat

open Tree

theorem qto14RotImage_iff (y : Tree) :
    qto14RotImage y ↔ ∃ w u v, y = .fork w (.fork u v) := by
  constructor
  · rintro ⟨x, hx⟩
    have hf := (qto14RotPartial.inverse x y).mpr hx
    rcases (qto14RotPartial_forward_iff x y).mp hf with ⟨u, v, w, rfl, rfl⟩
    exact ⟨w, u, v, rfl⟩
  · rintro ⟨w, u, v, rfl⟩
    exact ⟨.fork u (.fork v w), rfl⟩

theorem qto14Second_gate_basis (M : Matrix Bool Bool ℂ) (r v : Tree) (i : Bool) :
    qto14Action (qto14Second (qto14Gate M)) (Finsupp.single (.fork r (qto14Port i v)) 1) =
      M false i • Finsupp.single (.fork r (qto14Port false v)) 1 +
      M true i • Finsupp.single (.fork r (qto14Port true v)) 1 := by
  have hc : (qto14Gate M).column (qto14Port i v) =
      M false i • Finsupp.single (qto14Port false v) 1 +
      M true i • Finsupp.single (qto14Port true v) 1 := by
    simpa using qto14Gate_basis M i v
  rw [qto14Second_basis, hc]
  simp [Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

theorem qto14Second_gate_zero (M : Matrix Bool Bool ℂ) (r y : Tree)
    (hy : qto14Unport y = none) :
    qto14Action (qto14Second (qto14Gate M)) (Finsupp.single (.fork r y) 1) = 0 := by
  have hc : (qto14Gate M).column y = 0 := by simpa using qto14Gate_zero hy M
  rw [qto14Second_basis, hc]
  simp

theorem qto14Second_gate_domain_support (M : Matrix Bool Bool ℂ) :
    qto14Comp (qto14Second (qto14Gate M)) (qto14Projection (qto14SecondSet qto14Q)) =
      qto14Second (qto14Gate M) := by
  classical
  apply qto14Basis_ext
  intro x
  rw [qto14Action_comp, LinearMap.comp_apply]
  cases x with
  | leaf => simp [qto14SecondSet, qto14Second]
  | stem x => simp [qto14SecondSet, qto14Second]
  | fork r y =>
    cases hy : qto14Unport y with
    | none => simp [qto14SecondSet, qto14Q, hy, qto14Second_gate_zero M r y hy]
    | some t =>
      rcases t with ⟨i, v⟩
      have hq : qto14Q y := ⟨i, v, hy⟩
      simp [qto14SecondSet, hq]

theorem qto14Second_gate_range_support (M : Matrix Bool Bool ℂ) :
    qto14Comp (qto14Projection qto14RotImage) (qto14Second (qto14Gate M)) =
      qto14Second (qto14Gate M) := by
  classical
  apply qto14Basis_ext
  intro x
  rw [qto14Action_comp, LinearMap.comp_apply]
  cases x with
  | leaf => simp [qto14Second]
  | stem x => simp [qto14Second]
  | fork r y =>
    cases hy : qto14Unport y with
    | none => simp [qto14Second_gate_zero M r y hy]
    | some t =>
      rcases t with ⟨i, v⟩
      have he := qto14Unport_sound hy
      subst y
      have h0 : qto14RotImage (.fork r (qto14Port false v)) :=
        (qto14RotImage_iff _).mpr ⟨r, qto14Bit false, v, rfl⟩
      have h1 : qto14RotImage (.fork r (qto14Port true v)) :=
        (qto14RotImage_iff _).mpr ⟨r, qto14Bit true, v, rfl⟩
      simp only [qto14Second_gate_basis, map_add, map_smul,
        qto14Projection_basis, if_pos h0, if_pos h1]

def qto14RotRootProg : qto14Prog := qto14RotProg qto14RootProg

/-- **Actual source rot-root acts on the original first bit and retains both rest trees.** -/
theorem qto14RotRoot_basis (i : Bool) (v w : Tree) :
    qto14Action (qto14Denote qto14RotRootProg)
      (Finsupp.single (.fork (qto14Bit i) (.fork v w)) 1) =
      qto14V false i • Finsupp.single (.fork w (qto14Port false v)) 1 +
      qto14V true i • Finsupp.single (.fork w (qto14Port true v)) 1 := by
  change qto14Action (qto14Comp (qto14Second qto14Root)
    (qto14PartialKernel qto14RotPartial)) _ = _
  rw [qto14Action_comp, LinearMap.comp_apply]
  simp only [qto14Action_single, qto14PartialKernel, qto14PartialColumn,
    qto14RotPartial_forward, one_smul]
  simpa only [qto14Action_single, one_smul, qto14Root, qto14Port] using
    qto14Second_gate_basis qto14V w v i

/-- **The quantum example discharges the range transport by actual finite basis support.** -/
theorem qto14RotRoot_biDefinite :
    qto14BiDefinite (qto14Denote qto14RotRootProg)
      (qto14RotDomain qto14Q) (qto14SecondSet qto14Q) := by
  apply qto14Rot_biDefinite qto14Root_biDefinite (fun _ h => h)
  have he : qto14Dagger (qto14Second qto14Root) =
      qto14Second (qto14Gate qto14V.conjTranspose) := by
    rw [qto14Second_dagger, qto14Root, qto14Gate_dagger]
  rw [he]
  calc
    _ = qto14Action (qto14Second (qto14Gate qto14V.conjTranspose)) := by
      change (qto14Action (qto14Projection qto14RotImage)).comp
        (qto14Action (qto14Second (qto14Gate qto14V.conjTranspose))) = _
      rw [← qto14Action_comp, qto14Second_gate_range_support]
    _ = _ := by
      symm
      change (qto14Action (qto14Second (qto14Gate qto14V.conjTranspose))).comp
        (qto14Action (qto14Projection (qto14SecondSet qto14Q))) = _
      rw [← qto14Action_comp, qto14Second_gate_domain_support]

end Gat
end TreeCalculus
