/-
# The exact zero-port filter counterexample from the design note

**`qto14ZeroFilter_projection`** identifies the actual classical
`pop(bit0);push(bit0)` filter with identity on zero-bit ports only.
**`qto14ZeroRoot_denote`** connects that filter followed by root to its
actual source program. **`qto14ZeroRoot_definite`** gives its zero-port
initial projection; **`qto14ZeroRoot_reverse_not_definite`** refutes every
basis initial projection for the reversal. The explicit 2 by 2 Gram laws
are proved with the stipulated root convention and transported by the
actual tree gate bridge.

Not proved here. The zero-port filter is distinguished from the allocation
embedding used by the separate preparation counterexample.
-/
import TreeCalculusMathlib.QTreeOperatorsCounterexamples

namespace TreeCalculus
namespace Gat

open Tree

def qto14ZeroPort (x : Tree) : Prop :=
  ∃ r, (qto14PushPartial (qto14Bit false)).backward x = some r

theorem qto14ZeroPort_iff (x : Tree) : qto14ZeroPort x ↔ ∃ r, x = qto14Port false r := by
  constructor
  · rintro ⟨r, hr⟩
    have hf := (qto14PushPartial (qto14Bit false)).inverse r x |>.mpr hr
    exact ⟨r, (Option.some.inj hf).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp [qto14PushPartial, qto14Port]⟩

noncomputable def qto14ZeroFilter : qto14Op := qto14Comp qto14Prep (qto14Dagger qto14Prep)

/-- The filter is identity on zero-bit ports only, rather than zero-bit allocation. -/
theorem qto14ZeroFilter_projection : qto14ZeroFilter = qto14Projection qto14ZeroPort := by
  apply qto14Action_injective
  rw [qto14ZeroFilter, qto14Action_comp]
  exact (qto14Partial_biDefinite (qto14PushPartial (qto14Bit false))).2

def qto14ZeroFilterProg : qto14Prog :=
  qto14SeqProg (qto14SyntaxReverse (qto14PushProg (qto14Bit false)))
    (qto14PushProg (qto14Bit false))

theorem qto14ZeroFilter_classical : qto14Classical qto14ZeroFilterProg := by
  simp [qto14ZeroFilterProg, qto14SeqProg, qto14SyntaxReverse, qto14PushProg,
    qto14Classical, qto14ClassicalBody]

theorem qto14ZeroFilter_denote : qto14Denote qto14ZeroFilterProg = qto14ZeroFilter := rfl

def qto14ZeroRootProg : qto14Prog := qto14SeqProg qto14ZeroFilterProg qto14RootProg

noncomputable def qto14ZeroRoot : qto14Op :=
  qto14Comp qto14PrepRoot (qto14Dagger qto14Prep)

theorem qto14ZeroRoot_denote : qto14Denote qto14ZeroRootProg = qto14ZeroRoot := by
  change qto14Comp qto14Root (qto14Comp qto14Prep (qto14Dagger qto14Prep)) =
    qto14Comp (qto14Comp qto14Root qto14Prep) (qto14Dagger qto14Prep)
  exact (qto14Comp_assoc _ _ _).symm

def qto14ZeroMatrix : Matrix Bool Bool ℂ := fun j i => if j = false ∧ i = false then 1 else 0

noncomputable def qto14ZeroRangeMatrix : Matrix Bool Bool ℂ :=
  fun j i => if j = i then 1 / 2 else if j then Complex.I / 2 else -Complex.I / 2

/-- The original b;root initial Gram is exactly diag(1,0). -/
theorem qto14ZeroMatrix_initial_gram :
    (qto14V * qto14ZeroMatrix).conjTranspose * (qto14V * qto14ZeroMatrix) = qto14ZeroMatrix := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      qto14V, qto14ZeroMatrix, qto14A, qto14B, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.star_def]

/-- Its range Gram is the non-basis projection 1/2 [[1,-i],[i,1]]. -/
theorem qto14ZeroMatrix_range_gram :
    (qto14V * qto14ZeroMatrix) * (qto14V * qto14ZeroMatrix).conjTranspose = qto14ZeroRangeMatrix := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      qto14V, qto14ZeroMatrix, qto14ZeroRangeMatrix, qto14A, qto14B,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def]

theorem qto14Gate_zeroMatrix : qto14Gate qto14ZeroMatrix = qto14Projection qto14ZeroPort := by
  classical
  apply qto14Basis_ext
  intro x
  cases hx : qto14Unport x with
  | none =>
    have hn : ¬ qto14ZeroPort x := by
      intro h
      rcases (qto14ZeroPort_iff x).mp h with ⟨r, rfl⟩
      simpa using hx
    simp [qto14Gate_zero hx, hn]
  | some t =>
    rcases t with ⟨i, r⟩
    have he := qto14Unport_sound hx
    subst x
    rw [qto14Gate_basis]
    cases i <;> simp [qto14ZeroMatrix, qto14ZeroPort,
      qto14PushPartial, qto14Port, qto14Bit]

theorem qto14ZeroRoot_gate : qto14ZeroRoot = qto14Gate (qto14V * qto14ZeroMatrix) := by
  change qto14Comp (qto14Comp qto14Root qto14Prep) (qto14Dagger qto14Prep) = _
  rw [qto14Comp_assoc]
  change qto14Comp qto14Root qto14ZeroFilter = _
  rw [qto14ZeroFilter_projection, ← qto14Gate_zeroMatrix, qto14Root, qto14Gate_comp]

/-- **The exact original source b;root is definite on the zero-port basis subset.** -/
theorem qto14ZeroRoot_definite : qto14Definite qto14ZeroRoot qto14ZeroPort := by
  rw [qto14ZeroRoot_gate]
  change qto14Action (qto14Dagger (qto14Gate (qto14V * qto14ZeroMatrix))) *
    qto14Action (qto14Gate (qto14V * qto14ZeroMatrix)) = _
  rw [qto14Gate_dagger]
  change (qto14Action (qto14Gate (qto14V * qto14ZeroMatrix).conjTranspose)).comp
    (qto14Action (qto14Gate (qto14V * qto14ZeroMatrix))) = _
  rw [← qto14Action_comp, qto14Gate_comp, qto14ZeroMatrix_initial_gram, qto14Gate_zeroMatrix]

/-- **Its reversal fails definiteness on every displayed basis subset.** -/
theorem qto14ZeroRoot_reverse_not_definite : ¬ ∃ D, qto14Definite (qto14Dagger qto14ZeroRoot) D := by
  classical
  rintro ⟨D, hD⟩
  change qto14Action qto14ZeroRoot * qto14Action (qto14Dagger qto14ZeroRoot) = _ at hD
  rw [qto14ZeroRoot_gate, qto14Gate_dagger] at hD
  change (qto14Action (qto14Gate (qto14V * qto14ZeroMatrix))).comp
    (qto14Action (qto14Gate (qto14V * qto14ZeroMatrix).conjTranspose)) = _ at hD
  rw [← qto14Action_comp, qto14Gate_comp, qto14ZeroMatrix_range_gram] at hD
  have hv := LinearMap.congr_fun hD (Finsupp.single (qto14Port false .leaf) 1)
  rw [qto14Gate_basis, qto14Projection_basis] at hv
  by_cases hd : D (qto14Port false .leaf)
  · rw [if_pos hd] at hv
    have hc := congrArg (fun v : qto14Vec Tree => (v (qto14Port true .leaf)).im) hv
    norm_num [qto14ZeroRangeMatrix, qto14Port, qto14Bit, Complex.div_im] at hc
  · rw [if_neg hd] at hv
    have hc := congrArg (fun v : qto14Vec Tree => (v (qto14Port true .leaf)).im) hv
    norm_num [qto14ZeroRangeMatrix, qto14Port, qto14Bit, Complex.div_im] at hc

end Gat
end TreeCalculus
