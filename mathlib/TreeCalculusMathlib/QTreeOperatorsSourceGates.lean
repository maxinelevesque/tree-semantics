/-
# Source-controlled phase and exact gate relations on tree ports

**`qto14SProg_basis`** implements the stipulated `S = diag(1,i)` by actual
loop-free source tri with two global phase steps in its stem arm.
**`qto14Source_euler`** transports `VSV = omega² SVS` to actual source
denotations on arbitrary-rest tree ports. **`qto14Source_phase_eight`**
proves that eight explicit source phase steps act as identity on every tree.
**`qto14SProg_biDefinite`** gives a nontrivial shape-preserving quantum tri
instance with both basis projection identities.

Not proved here. The source controlled phase acts on all permitted fork
shapes; only its qubit-port restriction is identified with the 2 by 2 matrix.
No common machine completion time for its unpadded tri arms is asserted.
No denotation for eval or loops is included.
-/
import TreeCalculusMathlib.QTreeOperatorsDilationPrimitives
import TreeCalculusMathlib.QTreeOperatorsClosure

namespace TreeCalculus
namespace Gat

open Tree RevTC

@[simp] theorem qto14Denote_seq (a b : qto14Prog) :
    qto14Denote (qto14SeqProg a b) = qto14Comp (qto14Denote b) (qto14Denote a) := rfl

theorem qto14Phase_code :
    qto14Code qto14PhaseProg = .fork (.stem (.stem .leaf)) (.stem .leaf) ∧
      qto14Code (qto14SyntaxReverse qto14PhaseProg) =
        .fork (.stem (.stem (.stem .leaf))) (.stem .leaf) := ⟨rfl, rfl⟩

theorem qto14Source_inverse_phase_basis (x : Tree) :
    qto14Action (qto14Denote (qto14SyntaxReverse qto14PhaseProg)) (Finsupp.single x 1) =
      star qto14Omega • Finsupp.single x 1 := by
  rw [qto14Denote_reverse, qto14Denote_phase, qto14Phase_dagger,
    qto14Action_scale, qto14Identity_action]
  simp

def qto14IdProg : qto14Prog := qto14SeqProg qto14StemProg (qto14SyntaxReverse qto14StemProg)

theorem qto14IdProg_classical : qto14Classical qto14IdProg := by
  simp [qto14IdProg, qto14SeqProg, qto14StemProg, qto14SyntaxReverse,
    qto14Classical, qto14ClassicalBody]

theorem qto14IdProg_denote : qto14Denote qto14IdProg = qto14Identity Tree := by
  apply qto14Basis_ext
  intro x
  have hr : RtcRun (qto14Code qto14IdProg) x x := by
    change RtcRun rtcId x x
    exact rtcRun_id_iff.mpr rfl
  simpa using qto14Classical_basis qto14IdProg qto14IdProg_classical hr

def qto14TwoPhaseProg : qto14Prog := qto14SeqProg qto14PhaseProg qto14PhaseProg

def qto14SProg : qto14Prog := qto14TriProg qto14IdProg qto14TwoPhaseProg qto14IdProg

/-- **A concrete quantum source tri implements S on the original arbitrary-rest bit ports.** -/
theorem qto14SProg_basis (i : Bool) (r : Tree) :
    qto14Action (qto14Denote qto14SProg) (Finsupp.single (qto14Port i r) 1) =
      qto14S false i • Finsupp.single (qto14Port false r) 1 +
      qto14S true i • Finsupp.single (qto14Port true r) 1 := by
  change qto14Action (qto14Tri (qto14Denote qto14IdProg)
    (qto14Comp qto14Phase qto14Phase) (qto14Denote qto14IdProg)) _ = _
  rw [qto14IdProg_denote]
  cases i <;>
    simp [qto14Tri, qto14Guard, qto14ShapeProjection, qto14Action_add,
      qto14Action_comp, LinearMap.comp_apply, qto14Identity_action,
      qto14Phase, qto14Action_scale, qto14Shape, qto14Port, qto14Bit,
      qto14S, smul_smul, ← pow_two, qto14Omega_square]

def qto14EulerLeftProg : qto14Prog :=
  qto14SeqProg qto14RootProg (qto14SeqProg qto14SProg qto14RootProg)

def qto14EulerRightProg : qto14Prog :=
  qto14SeqProg qto14SProg (qto14SeqProg qto14RootProg qto14SProg)

/-- **The specified Euler equation is an actual source-program tree-basis equation.** -/
theorem qto14Source_euler (i : Bool) (r : Tree) :
    qto14Action (qto14Denote qto14EulerLeftProg) (Finsupp.single (qto14Port i r) 1) =
      qto14Omega ^ 2 • qto14Action (qto14Denote qto14EulerRightProg)
        (Finsupp.single (qto14Port i r) 1) := by
  have h := congrArg (fun K : qto14Op => qto14Action K (Finsupp.single (qto14Port i r) 1))
    qto14Tree_V_S_V
  simp only [qto14EulerLeftProg, qto14EulerRightProg, qto14Denote_seq,
    qto14Denote_root, qto14Action_comp, LinearMap.comp_apply]
  simpa only [qto14Action_comp, LinearMap.comp_apply, qto14Action_scale,
    LinearMap.smul_apply, qto14Root, qto14Gate_basis, qto14SProg_basis, map_add, map_smul] using h

/-- The scalar on the Euler right side is itself two explicit source phase steps. -/
theorem qto14Source_euler_programs (i : Bool) (r : Tree) :
    qto14Action (qto14Denote qto14EulerLeftProg) (Finsupp.single (qto14Port i r) 1) =
      qto14Action (qto14Denote (qto14SeqProg qto14EulerRightProg qto14TwoPhaseProg))
        (Finsupp.single (qto14Port i r) 1) := by
  calc
    _ = qto14Omega ^ 2 • qto14Action (qto14Denote qto14EulerRightProg)
        (Finsupp.single (qto14Port i r) 1) := qto14Source_euler i r
    _ = _ := by
      simp [qto14Denote_seq, qto14TwoPhaseProg, qto14Action_comp, qto14Phase,
        qto14Action_scale, qto14Identity_action, smul_smul, pow_two]

def qto14PhasePowerProg : Nat → qto14Prog
  | 0 => qto14IdProg
  | n + 1 => qto14SeqProg (qto14PhasePowerProg n) qto14PhaseProg

theorem qto14Source_phase_power (n : Nat) (x : Tree) :
    qto14Action (qto14Denote (qto14PhasePowerProg n)) (Finsupp.single x 1) =
      qto14Omega ^ n • Finsupp.single x 1 := by
  induction n with
  | zero => simp [qto14PhasePowerProg, qto14IdProg_denote]
  | succ n ih =>
    simp only [qto14PhasePowerProg, qto14Denote_seq, qto14Denote_phase,
      qto14Action_comp, LinearMap.comp_apply]
    rw [ih]
    simp [qto14Phase, qto14Action_scale, qto14Identity_action, smul_smul, pow_succ, mul_comm]

/-- Eight source phase steps are identity on every tree basis state. -/
theorem qto14Source_phase_eight (x : Tree) :
    qto14Action (qto14Denote (qto14PhasePowerProg 8)) (Finsupp.single x 1) =
      Finsupp.single x 1 := by
  rw [qto14Source_phase_power, qto14Omega_eight, one_smul]

theorem qto14Identity_biDefinite :
    qto14BiDefinite (qto14Identity Tree) (fun _ => True) (fun _ => True) := by
  simp [qto14BiDefinite, qto14Definite]

theorem qto14TwoPhase_biDefinite :
    qto14BiDefinite (qto14Comp qto14Phase qto14Phase) (fun _ => True) (fun _ => True) := by
  apply qto14BiDefinite_seq qto14Phase_biDefinite qto14Phase_biDefinite
    (D' := fun _ => True) (F' := fun _ => True) (fun _ h => h) (fun _ h => h) <;> simp

theorem qto14Identity_commutes (i : Fin 3) :
    qto14Comp (qto14ShapeProjection i) (qto14Identity Tree) =
      qto14Comp (qto14Identity Tree) (qto14ShapeProjection i) := by
  apply qto14Action_injective
  simp only [qto14Action_comp, qto14Identity_action]
  change qto14Action (qto14ShapeProjection i) * 1 =
    1 * qto14Action (qto14ShapeProjection i)
  rw [mul_one, one_mul]

theorem qto14TwoPhase_commutes (i : Fin 3) :
    qto14Comp (qto14ShapeProjection i) (qto14Comp qto14Phase qto14Phase) =
      qto14Comp (qto14Comp qto14Phase qto14Phase) (qto14ShapeProjection i) := by
  apply qto14Action_injective
  ext v
  simp [qto14Action_comp, qto14Phase, qto14Action_scale, map_smul, mul_assoc]

/-- A genuine shape-preserving quantum tri satisfies both projection laws. -/
theorem qto14SProg_biDefinite :
    qto14BiDefinite (qto14Denote qto14SProg)
      (fun x => qto14Shape x = some 0 ∨ qto14Shape x = some 1 ∨ qto14Shape x = some 2)
      (fun x => qto14Shape x = some 0 ∨ qto14Shape x = some 1 ∨ qto14Shape x = some 2) := by
  change qto14BiDefinite (qto14Tri (qto14Denote qto14IdProg)
    (qto14Comp qto14Phase qto14Phase) (qto14Denote qto14IdProg)) _ _
  rw [qto14IdProg_denote]
  simpa using qto14Tri_biDefinite qto14Identity_biDefinite qto14TwoPhase_biDefinite
    qto14Identity_biDefinite (qto14Identity_commutes 0) (qto14TwoPhase_commutes 1)
    (qto14Identity_commutes 2)

end Gat
end TreeCalculus
