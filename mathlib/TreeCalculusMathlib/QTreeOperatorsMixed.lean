/-
# Mixed classical and shape-preserving quantum tri arms

**`qto14Tri_guarded_biDefinite`** assembles three already bi-definite
guarded arms using their actual shape orthogonality. **`qto14GuardClassical_biDefinite`**
restricts any classical source arm by both its entry and exit shape tests;
the arm itself need not preserve shape. **`qto14MixedTri_biDefinite`** allows
each source arm independently to be classical or to be bi-definite and
commute with its shape projector. **`qto14MixedExample_biDefinite`** combines
a classical swap with two genuine quantum phase arms, with successful
classical and quantum basis examples.

Not proved here. These are sufficient closure rules, not necessary-and-
sufficient characterizations. No unconditional tri closure or commutation
of an arbitrary classical arm with a shape projector is asserted.
-/
import TreeCalculusMathlib.QTreeOperatorsSourceFlip
import TreeCalculusMathlib.QTreeOperatorsDilationTri

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

/-- The single allowed entry/exit class, retaining the original tree value. -/
def qto14OneShape (i : Fin 3) (x : Tree) : Option Unit :=
  if qto14Shape x = some i then some () else none

/-- Restrict a genuine partial basis bijection by both shape tests. -/
def qto14GuardPartial (i : Fin 3) (f : qto14Partial Tree Tree) :
    qto14Partial Tree Tree :=
  qto14DispatchPartial (qto14OneShape i) (qto14OneShape i) (fun _ => f)

theorem qto14GuardPartial_forward (i : Fin 3) (f : qto14Partial Tree Tree) (x y : Tree) :
    (qto14GuardPartial i f).forward x = some y ↔
      qto14Shape x = some i ∧ f.forward x = some y ∧ qto14Shape y = some i := by
  rw [qto14GuardPartial, qto14Dispatch_forward_iff]
  by_cases hx : qto14Shape x = some i <;>
    by_cases hy : qto14Shape y = some i <;>
    simp [qto14OneShape, hx, hy, and_comm]

theorem qto14GuardPartial_backward (i : Fin 3) (f : qto14Partial Tree Tree) (x y : Tree) :
    (qto14GuardPartial i f).backward y = some x ↔
      qto14Shape y = some i ∧ f.backward y = some x ∧ qto14Shape x = some i := by
  rw [← (qto14GuardPartial i f).inverse x y, qto14GuardPartial_forward,
    f.inverse x y]
  constructor
  · rintro ⟨hx, hf, hy⟩
    exact ⟨hy, hf, hx⟩
  · rintro ⟨hy, hf, hx⟩
    exact ⟨hx, hf, hy⟩

/-- The raw guard is exactly this partial restriction, including failed exits. -/
theorem qto14GuardPartial_kernel (i : Fin 3) (f : qto14Partial Tree Tree) :
    qto14PartialKernel (qto14GuardPartial i f) = qto14Guard i (qto14PartialKernel f) := by
  classical
  apply qto14Kernel_ext
  intro x
  by_cases hx : qto14Shape x = some i
  · cases hf : f.forward x with
    | none =>
      simp [qto14PartialKernel, qto14PartialColumn, qto14GuardPartial,
        qto14DispatchPartial, qto14OneShape, qto14Guard, qto14Comp,
        qto14ShapeProjection, hx, hf]
    | some y =>
      by_cases hy : qto14Shape y = some i <;>
        simp [qto14PartialKernel, qto14PartialColumn, qto14GuardPartial,
          qto14DispatchPartial, qto14OneShape, qto14Guard, qto14Comp,
          qto14ShapeProjection, hx, hf, hy]
  · simp [qto14PartialKernel, qto14PartialColumn, qto14GuardPartial,
      qto14DispatchPartial, qto14OneShape, qto14Guard, qto14Comp,
      qto14ShapeProjection, hx]

def qto14GuardDomain (i : Fin 3) (f : qto14Partial Tree Tree) (x : Tree) : Prop :=
  ∃ y, f.forward x = some y ∧ qto14Shape y = some i

def qto14GuardRange (i : Fin 3) (f : qto14Partial Tree Tree) (y : Tree) : Prop :=
  ∃ x, f.backward y = some x ∧ qto14Shape x = some i

/-- Both displayed basis subsets keep the entry and exit tests. -/
theorem qto14GuardPartial_biDefinite (i : Fin 3) (f : qto14Partial Tree Tree) :
    qto14BiDefinite (qto14Guard i (qto14PartialKernel f))
      (fun x => qto14Shape x = some i ∧ qto14GuardDomain i f x)
      (fun y => qto14Shape y = some i ∧ qto14GuardRange i f y) := by
  have h := qto14Partial_biDefinite (qto14GuardPartial i f)
  have hd : (fun x => ∃ y, (qto14GuardPartial i f).forward x = some y) =
      (fun x => qto14Shape x = some i ∧ qto14GuardDomain i f x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      rcases (qto14GuardPartial_forward i f x y).mp hy with ⟨hx, hf, hout⟩
      exact ⟨hx, y, hf, hout⟩
    · rintro ⟨hx, y, hf, hout⟩
      exact ⟨y, (qto14GuardPartial_forward i f x y).mpr ⟨hx, hf, hout⟩⟩
  have hr : (fun y => ∃ x, (qto14GuardPartial i f).backward y = some x) =
      (fun y => qto14Shape y = some i ∧ qto14GuardRange i f y) := by
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx⟩
      rcases (qto14GuardPartial_backward i f x y).mp hx with ⟨hy, hf, hin⟩
      exact ⟨hy, x, hf, hin⟩
    · rintro ⟨hy, x, hf, hin⟩
      exact ⟨x, (qto14GuardPartial_backward i f x y).mpr ⟨hy, hf, hin⟩⟩
  rw [qto14GuardPartial_kernel, hd, hr] at h
  exact h

/-- **Classical arms need not commute: their guard is an actual partial bijection.** -/
theorem qto14GuardClassical_biDefinite (i : Fin 3) (p : qto14Prog)
    (hp : qto14Classical p) :
    qto14BiDefinite (qto14Guard i (qto14Denote p))
      (fun x => qto14Shape x = some i ∧
        qto14GuardDomain i (qto14ClassicalPartial p) x)
      (fun y => qto14Shape y = some i ∧
        qto14GuardRange i (qto14ClassicalPartial p) y) := by
  rw [qto14Classical_denote p hp]
  exact qto14GuardPartial_biDefinite i (qto14ClassicalPartial p)

/-- **Any three bi-definite guarded arms assemble by actual cross-term orthogonality.** -/
theorem qto14Tri_guarded_biDefinite {A B C : qto14Op}
    {DA RA DB RB DC RC : Tree → Prop}
    (ha : qto14BiDefinite (qto14Guard 0 A)
      (fun x => qto14Shape x = some 0 ∧ DA x) (fun x => qto14Shape x = some 0 ∧ RA x))
    (hb : qto14BiDefinite (qto14Guard 1 B)
      (fun x => qto14Shape x = some 1 ∧ DB x) (fun x => qto14Shape x = some 1 ∧ RB x))
    (hc : qto14BiDefinite (qto14Guard 2 C)
      (fun x => qto14Shape x = some 2 ∧ DC x) (fun x => qto14Shape x = some 2 ∧ RC x)) :
    qto14BiDefinite (qto14Tri A B C)
      (fun x => (qto14Shape x = some 0 ∧ DA x) ∨
        (qto14Shape x = some 1 ∧ DB x) ∨ (qto14Shape x = some 2 ∧ DC x))
      (fun x => (qto14Shape x = some 0 ∧ RA x) ∨
        (qto14Shape x = some 1 ∧ RB x) ∨ (qto14Shape x = some 2 ∧ RC x)) := by
  simp only [qto14BiDefinite, qto14Definite] at ha hb hc
  have hs (D E F : Tree → Prop) :
      qto14Action (qto14Projection (fun x => qto14Shape x = some 0 ∧ D x)) +
        (qto14Action (qto14Projection (fun x => qto14Shape x = some 1 ∧ E x)) +
          qto14Action (qto14Projection (fun x => qto14Shape x = some 2 ∧ F x))) =
      qto14Action (qto14Projection (fun x => (qto14Shape x = some 0 ∧ D x) ∨
        (qto14Shape x = some 1 ∧ E x) ∨ (qto14Shape x = some 2 ∧ F x))) := by
    apply qto14Projection_union3 <;>
      intro x h <;> have he := h.1.1.symm.trans h.2.1 <;> cases he
  constructor
  · change qto14Action (qto14Dagger (qto14Tri A B C)) * qto14Action (qto14Tri A B C) = _
    simp only [qto14Tri, qto14Dagger_add, qto14Action_add, add_mul, mul_add]
    rw [qto14Guard_cross 0 1 (by decide), qto14Guard_cross 0 2 (by decide),
      qto14Guard_cross 1 0 (by decide), qto14Guard_cross 1 2 (by decide),
      qto14Guard_cross 2 0 (by decide), qto14Guard_cross 2 1 (by decide)]
    rw [ha.1, hb.1, hc.1]
    simpa using hs DA DB DC
  · simp only [qto14Tri, qto14Dagger_add, qto14Action_add, add_mul, mul_add]
    rw [qto14Guard_cross_range 0 1 (by decide), qto14Guard_cross_range 0 2 (by decide),
      qto14Guard_cross_range 1 0 (by decide), qto14Guard_cross_range 1 2 (by decide),
      qto14Guard_cross_range 2 0 (by decide), qto14Guard_cross_range 2 1 (by decide)]
    rw [ha.2, hb.2, hc.2]
    simpa using hs RA RB RC

/-- Classical branches use both actual shape tests; commuting branches use their witness domain. -/
noncomputable def qto14MixedDomain (i : Fin 3) (p : qto14Prog) (D : Tree → Prop) : Tree → Prop := by
  classical
  exact if qto14Classical p then qto14GuardDomain i (qto14ClassicalPartial p) else D

noncomputable def qto14MixedRange (i : Fin 3) (p : qto14Prog) (R : Tree → Prop) : Tree → Prop := by
  classical
  exact if qto14Classical p then qto14GuardRange i (qto14ClassicalPartial p) else R

def qto14MixedArm (i : Fin 3) (p : qto14Prog) (D R : Tree → Prop) : Prop :=
  qto14Classical p ∨ (qto14BiDefinite (qto14Denote p) D R ∧
    qto14Comp (qto14ShapeProjection i) (qto14Denote p) =
      qto14Comp (qto14Denote p) (qto14ShapeProjection i))

theorem qto14MixedArm_guard (i : Fin 3) (p : qto14Prog) (D R : Tree → Prop)
    (h : qto14MixedArm i p D R) :
    qto14BiDefinite (qto14Guard i (qto14Denote p))
      (fun x => qto14Shape x = some i ∧ qto14MixedDomain i p D x)
      (fun x => qto14Shape x = some i ∧ qto14MixedRange i p R x) := by
  classical
  by_cases hp : qto14Classical p
  · simpa [qto14MixedDomain, qto14MixedRange, hp] using
      qto14GuardClassical_biDefinite i p hp
  · rcases h with h | ⟨hbi, hcomm⟩
    · exact False.elim (hp h)
    · simpa [qto14MixedDomain, qto14MixedRange, hp] using qto14Guard_biDefinite i hbi hcomm

/-- **Each arm independently chooses a classical or commuting quantum sufficient rule.** -/
theorem qto14MixedTri_biDefinite (a b c : qto14Prog) (DA RA DB RB DC RC : Tree → Prop)
    (ha : qto14MixedArm 0 a DA RA) (hb : qto14MixedArm 1 b DB RB)
    (hc : qto14MixedArm 2 c DC RC) :
    qto14BiDefinite (qto14Denote (qto14TriProg a b c))
      (fun x => (qto14Shape x = some 0 ∧ qto14MixedDomain 0 a DA x) ∨
        (qto14Shape x = some 1 ∧ qto14MixedDomain 1 b DB x) ∨
        (qto14Shape x = some 2 ∧ qto14MixedDomain 2 c DC x))
      (fun x => (qto14Shape x = some 0 ∧ qto14MixedRange 0 a RA x) ∨
        (qto14Shape x = some 1 ∧ qto14MixedRange 1 b RB x) ∨
        (qto14Shape x = some 2 ∧ qto14MixedRange 2 c RC x)) := by
  exact qto14Tri_guarded_biDefinite
    (qto14MixedArm_guard 0 a DA RA ha) (qto14MixedArm_guard 1 b DB RB hb)
    (qto14MixedArm_guard 2 c DC RC hc)

theorem qto14MixedSwap_classical : qto14Classical qto14SwapProg := by
  simp [qto14SwapProg, qto14FlipOnProg, qto14PopProg, qto14IdProg,
    qto14SeqProg, qto14PushProg, qto14RotProg, qto14StemProg,
    qto14SyntaxReverse, qto14Classical, qto14ClassicalBody]

theorem qto14MixedSwap_forward (r s : Tree) :
    (qto14ClassicalPartial qto14SwapProg).forward (.fork r s) = some (.fork s r) := by
  rfl

/-- The example's classical arm really fails the alternative commutation premise. -/
theorem qto14MixedSwap_not_commuting :
    qto14Comp (qto14ShapeProjection 0) (qto14Denote qto14SwapProg) ≠
      qto14Comp (qto14Denote qto14SwapProg) (qto14ShapeProjection 0) := by
  classical
  intro h
  have hr := (qto14Classical_run qto14SwapProg qto14MixedSwap_classical _ _).mpr
    (qto14MixedSwap_forward .leaf (.stem .leaf))
  have hs := qto14Classical_basis qto14SwapProg qto14MixedSwap_classical hr
  have he := congrArg (fun K : qto14Op => qto14Action K
    (Finsupp.single (.fork .leaf (.stem .leaf)) 1)) h
  simp only [qto14Action_comp, LinearMap.comp_apply, qto14ShapeProjection] at he
  rw [hs] at he
  simp only [qto14Projection_basis] at he
  simp [-qto14Action_single, qto14Shape, hs] at he
  have hz := congrArg (fun v : Tree →₀ ℂ => v (.fork (.stem .leaf) .leaf)) he
  simp at hz

theorem qto14Phase_commutes (i : Fin 3) :
    qto14Comp (qto14ShapeProjection i) qto14Phase =
      qto14Comp qto14Phase (qto14ShapeProjection i) := by
  apply qto14Action_injective
  ext x
  simp [qto14Action_comp, qto14Phase, qto14Action_scale]

def qto14MixedExample : qto14Prog :=
  qto14TriProg qto14SwapProg qto14PhaseProg qto14PhaseProg

/-- A classical arm with arbitrary global shape behavior can mix with quantum arms. -/
theorem qto14MixedExample_biDefinite :
    ∃ D R, qto14BiDefinite (qto14Denote qto14MixedExample) D R := by
  refine ⟨_, _, qto14MixedTri_biDefinite qto14SwapProg qto14PhaseProg qto14PhaseProg
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ => True) (fun _ => True) (.inl qto14MixedSwap_classical) ?_ ?_⟩
  · exact .inr ⟨qto14Phase_biDefinite, qto14Phase_commutes 1⟩
  · exact .inr ⟨qto14Phase_biDefinite, qto14Phase_commutes 2⟩

/-- The classical guarded sector is inhabited, rather than discarded as empty. -/
theorem qto14MixedExample_classical_basis :
    qto14Action (qto14Denote qto14MixedExample) (Finsupp.single (.fork .leaf .leaf) 1) =
      Finsupp.single (.fork .leaf .leaf) 1 := by
  have hr := (qto14Classical_run qto14SwapProg qto14MixedSwap_classical _ _).mpr
    (qto14MixedSwap_forward .leaf .leaf)
  have hs := qto14Classical_basis qto14SwapProg qto14MixedSwap_classical hr
  have hcol : (qto14Denote qto14SwapProg).column (.fork .leaf .leaf) =
      Finsupp.single (.fork .leaf .leaf) 1 := by simpa using hs
  change qto14Action (qto14Tri (qto14Denote qto14SwapProg) qto14Phase qto14Phase) _ = _
  rw [qto14Action_single, one_smul, qto14Tri_column]
  simp [qto14Shape, qto14Three, hcol, qto14ShapeProjection]

/-- A quantum sector of that same source program carries the actual omega amplitude. -/
theorem qto14MixedExample_quantum_basis (r : Tree) :
    qto14Action (qto14Denote qto14MixedExample) (Finsupp.single (qto14Port true r) 1) =
      qto14Omega • Finsupp.single (qto14Port true r) 1 := by
  change qto14Action (qto14Tri (qto14Denote qto14SwapProg) qto14Phase qto14Phase) _ = _
  rw [qto14Action_single, one_smul, qto14Tri_column]
  simp [qto14Shape, qto14Port, qto14Bit, qto14Three, qto14Phase,
    qto14Scale, qto14Identity, qto14IdentityPartial, qto14Partial_equiv,
    qto14PartialKernel, qto14PartialColumn, qto14ShapeProjection]

end Gat
end TreeCalculus
