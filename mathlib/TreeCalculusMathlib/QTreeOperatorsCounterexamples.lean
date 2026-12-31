/-
# Actual tree counterexamples to unconditional quantum closure

**`qto14TriRoot_eq`** identifies root in both qubit shape arms with the
actual port contraction `a P_Q`; **`qto14TriRoot_gram`** proves its Gram
operator is exactly `(1/2) P_Q`. **`qto14TriRoot_not_definite`** rejects any
basis projection as its Gram operator.
**`qto14PrepRoot_definite`** proves one-sided definiteness of preparation
followed by root, while **`qto14PrepRoot_reverse_not_definite`** proves the
reversal is not definite on any basis subset. Both examples are denotations
of explicit loop-free signed source programs.

Not proved here. One-sided definiteness is deliberately distinguished from
bi-definiteness; the latter does have reversal closure. No unconditional
tri/rot or partial-isometry theorem is inferred from individual arms.
-/
import TreeCalculusMathlib.QTreeOperatorsGates

namespace TreeCalculus
namespace Gat

open Tree

theorem qto14Dagger_scale {α β : Type} (z : ℂ) (K : qto14Kernel α β) :
    qto14Dagger (qto14Scale z K) = qto14Scale (star z) (qto14Dagger K) := by
  apply qto14Kernel_ext
  intro x
  rfl

@[simp] theorem qto14Shape_port_false (r : Tree) : qto14Shape (qto14Port false r) = some 2 := rfl

@[simp] theorem qto14Shape_port_true (r : Tree) : qto14Shape (qto14Port true r) = some 1 := rfl

noncomputable def qto14TriRoot : qto14Op := qto14Tri qto14Root qto14Root qto14Root

def qto14TriRootProg : qto14Prog := qto14TriProg qto14RootProg qto14RootProg qto14RootProg

/-- The exit projections remove the root's cross-shape amplitudes. -/
theorem qto14TriRoot_port (i : Bool) (r : Tree) :
    qto14Action qto14TriRoot (Finsupp.single (qto14Port i r) 1) =
      qto14A • Finsupp.single (qto14Port i r) 1 := by
  cases i <;>
    simp [-qto14Action_single, qto14TriRoot, qto14Tri, qto14Guard, qto14ShapeProjection,
      qto14Action_add, qto14Action_comp, LinearMap.comp_apply, qto14Root,
      qto14Gate_basis, qto14V, map_add, map_smul]

/-- **The guarded two-arm operator is a strict contraction on the tree qubit domain.** -/
theorem qto14TriRoot_eq : qto14TriRoot = qto14Scale qto14A (qto14Projection qto14Q) := by
  classical
  apply qto14Basis_ext
  intro x
  cases hx : qto14Unport x with
  | none =>
    have hz := qto14Gate_zero hx qto14V
    by_cases h0 : qto14Shape x = some 0 <;>
      by_cases h1 : qto14Shape x = some 1 <;>
      by_cases h2 : qto14Shape x = some 2 <;>
      simp [-qto14Action_single, qto14TriRoot, qto14Tri, qto14Guard, qto14ShapeProjection,
      qto14Action_add, qto14Action_comp, LinearMap.comp_apply,
      qto14Projection_basis, qto14Root, hz, qto14Action_scale, qto14Q, hx, h0, h1, h2]
  | some t =>
    rcases t with ⟨i, r⟩
    have hq : qto14Q x := ⟨i, r, hx⟩
    have he := qto14Unport_sound hx
    subst x
    rw [qto14TriRoot_port, qto14Action_scale, LinearMap.smul_apply,
      qto14Projection_basis, if_pos hq]

theorem qto14A_norm_half : star qto14A * qto14A = (1 / 2 : ℂ) := by
  apply Complex.ext <;>
    norm_num [qto14A, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def]

/-- **The actual guarded tree denotation has Gram operator one half the port projection.** -/
theorem qto14TriRoot_gram :
    qto14Action (qto14Dagger qto14TriRoot) * qto14Action qto14TriRoot =
      (1 / 2 : ℂ) • qto14Action (qto14Projection qto14Q) := by
  rw [qto14TriRoot_eq, qto14Dagger_scale, qto14Projection_dagger,
    qto14Action_scale, qto14Action_scale]
  rw [smul_mul_smul, qto14A_norm_half, qto14Projection_inter]
  have hp : (fun x => qto14Q x ∧ qto14Q x) = qto14Q := by
    funext x
    exact and_self (qto14Q x)
  rw [hp]

/-- The matching two-dimensional Gram matrix, linked above to actual tree arms. -/
theorem qto14TriRoot_matrix_gram :
    (qto14A • (1 : Matrix Bool Bool ℂ)).conjTranspose * (qto14A • 1) =
      (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Matrix.one_apply, qto14A, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def]

theorem qto14TriRoot_not_definite : ¬ ∃ D, qto14Definite qto14TriRoot D := by
  rintro ⟨D, hD⟩
  change qto14Action (qto14Dagger qto14TriRoot) * qto14Action qto14TriRoot = _ at hD
  rw [qto14TriRoot_gram] at hD
  have hx := LinearMap.congr_fun hD (Finsupp.single (qto14Port false .leaf) 1)
  have hq : qto14Q (qto14Port false .leaf) := ⟨false, .leaf, qto14Unport_port _ _⟩
  have hc := congrArg (fun v : qto14Vec Tree => v (qto14Port false .leaf)) hx
  classical
  by_cases hd : D (qto14Port false .leaf) <;> simp [hq, hd] at hc

/-- Preparation of the old bit-zero port is an actual classical push. -/
noncomputable def qto14Prep : qto14Op := qto14PartialKernel (qto14PushPartial (qto14Bit false))

noncomputable def qto14PrepRoot : qto14Op := qto14Comp qto14Root qto14Prep

def qto14PrepRootProg : qto14Prog := qto14SeqProg (qto14PushProg (qto14Bit false)) qto14RootProg

theorem qto14Prep_basis (r : Tree) :
    qto14Action qto14Prep (Finsupp.single r 1) = Finsupp.single (qto14Port false r) 1 := by
  simp [qto14Prep, qto14PartialKernel, qto14PartialColumn, qto14PushPartial, qto14Port]

theorem qto14Prep_dagger_port (i : Bool) (r : Tree) :
    qto14Action (qto14Dagger qto14Prep) (Finsupp.single (qto14Port i r) 1) =
      if i then 0 else Finsupp.single r 1 := by
  cases i <;> simp [qto14Prep, qto14Dagger, qto14PartialKernel, qto14PartialColumn,
    qto14PushPartial, qto14Port, qto14Bit]

theorem qto14PrepRoot_basis (r : Tree) :
    qto14Action qto14PrepRoot (Finsupp.single r 1) =
      qto14A • Finsupp.single (qto14Port false r) 1 +
      qto14B • Finsupp.single (qto14Port true r) 1 := by
  rw [qto14PrepRoot, qto14Action_comp, LinearMap.comp_apply,
    qto14Prep_basis, qto14Root, qto14Gate_basis]
  rfl

theorem qto14PrepRoot_dagger_false (r : Tree) :
    qto14Action (qto14Dagger qto14PrepRoot) (Finsupp.single (qto14Port false r) 1) =
      qto14B • Finsupp.single r 1 := by
  rw [qto14PrepRoot, qto14Dagger_comp, qto14Action_comp, LinearMap.comp_apply,
    qto14Root, qto14Gate_dagger, qto14Gate_basis]
  simp only [map_add, map_smul, qto14Prep_dagger_port]
  simp [Matrix.conjTranspose_apply, qto14V]

theorem qto14PrepRoot_dagger_true (r : Tree) :
    qto14Action (qto14Dagger qto14PrepRoot) (Finsupp.single (qto14Port true r) 1) =
      qto14A • Finsupp.single r 1 := by
  rw [qto14PrepRoot, qto14Dagger_comp, qto14Action_comp, LinearMap.comp_apply,
    qto14Root, qto14Gate_dagger, qto14Gate_basis]
  simp only [map_add, map_smul, qto14Prep_dagger_port]
  simp [Matrix.conjTranspose_apply, qto14V]

/-- **Preparation followed by root is one-sided definite on every input tree.** -/
theorem qto14PrepRoot_definite : qto14Definite qto14PrepRoot (fun _ => True) := by
  apply Finsupp.lhom_ext
  intro r z
  have hz : Finsupp.single r z = z • (Finsupp.single r 1 : qto14Vec Tree) := by simp
  rw [hz, map_smul, map_smul]
  congr 1
  simp only [Module.End.mul_apply, qto14PrepRoot_basis, map_add, map_smul,
    qto14PrepRoot_dagger_false, qto14PrepRoot_dagger_true]
  calc
    _ = (qto14A * qto14B + qto14B * qto14A) •
        (Finsupp.single r 1 : qto14Vec Tree) := by
      rw [smul_smul, smul_smul, ← add_smul]
    _ = _ := by simp

theorem qto14B_sq_ne_zero : qto14B * qto14B ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [qto14B, Complex.mul_im, Complex.div_re, Complex.div_im] at hi

/-- **Its reversal's Gram matrix has a nonzero off-diagonal tree entry.** -/
theorem qto14PrepRoot_reverse_not_definite : ¬ ∃ D, qto14Definite (qto14Dagger qto14PrepRoot) D := by
  rintro ⟨D, hD⟩
  change qto14Action (qto14Dagger (qto14Dagger qto14PrepRoot)) *
    qto14Action (qto14Dagger qto14PrepRoot) = _ at hD
  rw [qto14Dagger_involutive] at hD
  have hx := LinearMap.congr_fun hD (Finsupp.single (qto14Port false .leaf) 1)
  have hc := congrArg (fun v : qto14Vec Tree => v (qto14Port true .leaf)) hx
  have hne : qto14Port false .leaf ≠ qto14Port true .leaf := by decide
  have hB : qto14B ≠ 0 := by
    intro hb
    exact qto14B_sq_ne_zero (by rw [hb, mul_zero])
  classical
  simp only [Module.End.mul_apply, qto14PrepRoot_dagger_false, map_smul, qto14PrepRoot_basis,
    qto14Projection_basis] at hc
  by_cases hd : D (qto14Port false .leaf) <;>
    simp [hd, Finsupp.single_apply, hne, Ne.symm hne, hB] at hc

/-- Both counterexamples are actual denotations of the displayed source syntax. -/
theorem qto14Counterexample_denotations :
    qto14Denote qto14TriRootProg = qto14TriRoot ∧
      qto14Denote qto14PrepRootProg = qto14PrepRoot := ⟨rfl, rfl⟩

end Gat
end TreeCalculus
