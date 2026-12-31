/-
# Classical source execution through the actual tree kernel

**`qto14Classical_denote`** identifies every classical signed program's
quantum denotation with the finite kernel of its exact partial interpreter.
**`qto14Classical_basis`** transports a successful `RtcRun` of its actual
tree code to the corresponding basis vector. **`qto14Classical_biDefinite`**
gives both domain and image projection identities for all classical syntax,
including guarded tri and shape-restricted rot.

Not proved here. These unrestricted classical closure results do not assert
unrestricted bi-definite closure for quantum tri or quantum rot.
-/
import TreeCalculusMathlib.QTreeOperatorsClassical

namespace TreeCalculus
namespace Gat

open Tree RevTC

@[simp] theorem qto14PartialKernel_reverse {α β : Type} (f : qto14Partial α β) :
    qto14PartialKernel (qto14Partial_reverse f) = qto14Dagger (qto14PartialKernel f) := by
  apply qto14Kernel_ext
  intro x
  rfl

theorem qto14PartialKernel_comp {α β γ : Type} (g : qto14Partial β γ) (f : qto14Partial α β) :
    qto14PartialKernel (qto14Partial_comp g f) =
      qto14Comp (qto14PartialKernel g) (qto14PartialKernel f) := by
  apply qto14Kernel_ext
  intro x
  cases hx : f.forward x <;>
    simp [qto14Partial_comp, qto14PartialKernel, qto14PartialColumn, qto14Comp, hx]

theorem qto14PartialKernel_second (f : qto14Partial Tree Tree) :
    qto14PartialKernel (qto14SecondPartial f) = qto14Second (qto14PartialKernel f) := by
  apply qto14Kernel_ext
  intro x
  cases x with
  | leaf => rfl
  | stem _ => rfl
  | fork r z =>
    cases hz : f.forward z <;>
      simp [qto14PartialKernel, qto14PartialColumn, qto14SecondPartial, qto14Second, hz]

/-- The raw tri column keeps the selected arm's exit projection. -/
theorem qto14Tri_partial_column (a b c : qto14Partial Tree Tree) (x : Tree) :
    (qto14Tri (qto14PartialKernel a) (qto14PartialKernel b) (qto14PartialKernel c)).column x =
      match qto14Shape x with
      | none => 0
      | some i => match (qto14Three a b c i).forward x with
        | none => 0
        | some y => if qto14Shape y = some i then Finsupp.single y 1 else 0 := by
  classical
  cases hx : qto14Shape x with
  | none =>
    simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection, hx]
  | some i =>
    fin_cases i
    · cases ha : a.forward x <;>
        simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection,
          qto14Three, qto14PartialKernel, qto14PartialColumn, hx, ha]
    · cases hb : b.forward x <;>
        simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection,
          qto14Three, qto14PartialKernel, qto14PartialColumn, hx, hb]
    · cases hc : c.forward x <;>
        simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection,
          qto14Three, qto14PartialKernel, qto14PartialColumn, hx, hc]

theorem qto14PartialKernel_tri (a b c : qto14Partial Tree Tree) :
    qto14PartialKernel (qto14DispatchPartial qto14Shape qto14Shape (qto14Three a b c)) =
      qto14Tri (qto14PartialKernel a) (qto14PartialKernel b) (qto14PartialKernel c) := by
  apply qto14Kernel_ext
  intro x
  rw [qto14Tri_partial_column]
  cases hx : qto14Shape x with
  | none => simp [qto14PartialKernel, qto14PartialColumn, qto14DispatchPartial, hx]
  | some i =>
    cases hf : (qto14Three a b c i).forward x with
    | none => simp [qto14PartialKernel, qto14PartialColumn, qto14DispatchPartial, hx, hf]
    | some y =>
      by_cases hy : qto14Shape y = some i <;>
        simp [qto14PartialKernel, qto14PartialColumn, qto14DispatchPartial, hx, hf, hy]

mutual
/-- **Every classical signed source program denotes its actual partial basis bijection.** -/
theorem qto14Classical_denote (p : qto14Prog) (h : qto14Classical p) :
    qto14Denote p = qto14PartialKernel (qto14ClassicalPartial p) := by
  cases p with
  | mk b body =>
    cases b
    · change qto14BodyDenote body = qto14PartialKernel (qto14ClassicalBodyPartial body)
      exact qto14ClassicalBody_denote body h
    · change qto14Dagger (qto14BodyDenote body) =
        qto14PartialKernel (qto14Partial_reverse (qto14ClassicalBodyPartial body))
      rw [qto14ClassicalBody_denote body h, qto14PartialKernel_reverse]
theorem qto14ClassicalBody_denote (body : qto14Body) (h : qto14ClassicalBody body) :
    qto14BodyDenote body = qto14PartialKernel (qto14ClassicalBodyPartial body) := by
  cases body with
  | stem => rfl
  | push _ => rfl
  | seq a b =>
    simp only [qto14BodyDenote, qto14ClassicalBodyPartial, qto14PartialKernel_comp]
    rw [qto14Classical_denote a h.1, qto14Classical_denote b h.2]
  | tri a b c =>
    simp only [qto14BodyDenote, qto14ClassicalBodyPartial, qto14PartialKernel_tri]
    rw [qto14Classical_denote a h.1, qto14Classical_denote b h.2.1,
      qto14Classical_denote c h.2.2]
  | rot a =>
    simp only [qto14BodyDenote, qto14ClassicalBodyPartial, qto14Rot,
      qto14PartialKernel_comp, qto14PartialKernel_second]
    rw [qto14Classical_denote a h]
  | root => exact False.elim h
  | phase => exact False.elim h
end

/-- **Successful existing reversible runs are actual tree-basis denotation equations.** -/
theorem qto14Classical_basis (p : qto14Prog) (hp : qto14Classical p) {x y : Tree}
    (h : RtcRun (qto14Code p) x y) :
    qto14Action (qto14Denote p) (Finsupp.single x 1) = Finsupp.single y 1 := by
  have hf := (qto14Classical_run p hp x y).mp h
  rw [qto14Classical_denote p hp]
  simp [qto14PartialKernel, qto14PartialColumn, hf]

/-- Failed classical source inputs are annihilated, rather than completed by identity. -/
theorem qto14Classical_failure (p : qto14Prog) (hp : qto14Classical p) (x : Tree)
    (h : ¬ ∃ y, RtcRun (qto14Code p) x y) :
    qto14Action (qto14Denote p) (Finsupp.single x 1) = 0 := by
  have hf : (qto14ClassicalPartial p).forward x = none := by
    cases he : (qto14ClassicalPartial p).forward x with
    | none => rfl
    | some y => exact False.elim (h ⟨y, (qto14Classical_run p hp x y).mpr he⟩)
  rw [qto14Classical_denote p hp]
  simp [qto14PartialKernel, qto14PartialColumn, hf]

/-- Classical tri and rot inherit both basis projection laws from their actual inverse. -/
theorem qto14Classical_biDefinite (p : qto14Prog) (hp : qto14Classical p) :
    qto14BiDefinite (qto14Denote p)
      (fun x => ∃ y, (qto14ClassicalPartial p).forward x = some y)
      (fun y => ∃ x, (qto14ClassicalPartial p).backward y = some x) := by
  rw [qto14Classical_denote p hp]
  exact qto14Partial_biDefinite _

end Gat
end TreeCalculus
