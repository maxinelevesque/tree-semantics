/-
Arity-sensitive continuation: shared unary and private binary operations.
Transport acts on both binary inputs as well as the output. Terms may use
any finite variable context; preservation covers genuine binary equations.
This is a native typed extension, not a claim of dependent GAT descent.

UNCOMPILED. The actual GAT embedding in this burst remains the unary fragment.
Not proved here: arbitrary dependent fibers, topoi or resource bounds.
-/
import TreeCalculus.GatDescent15Migration

namespace TreeCalculus.Gat

universe u v w a b

structure r15DescBinaryAlg (O : Type u) (B : Type v) (X : Type w) where
  unary : r15DescAlg O X
  binary : B → X → X → X

structure r15DescBinaryIso {O : Type u} {B : Type v} {X : Type w} {Y : Type a}
    (A : r15DescBinaryAlg O B X) (C : r15DescBinaryAlg O B Y) where
  unaryIso : r15DescIso A.unary C.unary
  map_binary : ∀ o x y, unaryIso.toFun (A.binary o x y) =
    C.binary o (unaryIso.toFun x) (unaryIso.toFun y)

def r15DescBinaryGlue {O : Type u} {L : Type v} {R : Type a} {X : Type w} {Y : Type b}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary) : r15DescBinaryAlg O (Sum L R) X where
  unary := A.unary
  binary
    | .inl l => A.binary l
    | .inr r => fun x y => e.invFun (B.binary r (e.toFun x) (e.toFun y))

def r15DescBinaryRestrict {O : Type u} {L : Type v} {R : Type a} {X : Type w}
    (f : L → R) (A : r15DescBinaryAlg O R X) : r15DescBinaryAlg O L X :=
  ⟨A.unary, fun l => A.binary (f l)⟩

/-- Right chart recovery transports both arguments; a unary-only transport
would not prove this operation-preservation law. -/
def r15DescBinaryGlue_right {O : Type u} {L : Type v} {R : Type a} {X : Type w} {Y : Type b}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary) :
    r15DescBinaryIso (r15DescBinaryRestrict Sum.inr (r15DescBinaryGlue A B e)) B where
  unaryIso := e
  map_binary := by intro r x y; exact e.right_inv _

theorem r15DescBinaryGlue_left {O : Type u} {L : Type v} {R : Type a} {X : Type w} {Y : Type b}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary) :
    r15DescBinaryRestrict Sum.inl (r15DescBinaryGlue A B e) = A := by
  cases A
  rfl

inductive r15DescBinaryTerm (O : Type u) (B : Type v) (n : Nat) where
  | var : Fin n → r15DescBinaryTerm O B n
  | unary : O → r15DescBinaryTerm O B n → r15DescBinaryTerm O B n
  | binary : B → r15DescBinaryTerm O B n → r15DescBinaryTerm O B n → r15DescBinaryTerm O B n

def r15DescBinaryEval {O : Type u} {B : Type v} {X : Type w} {n : Nat}
    (A : r15DescBinaryAlg O B X) (ρ : Fin n → X) : r15DescBinaryTerm O B n → X
  | .var i => ρ i
  | .unary o t => A.unary.op o (r15DescBinaryEval A ρ t)
  | .binary o s t => A.binary o (r15DescBinaryEval A ρ s) (r15DescBinaryEval A ρ t)

theorem r15DescBinaryIso_eval {O : Type u} {B : Type v} {X : Type w} {Y : Type a} {n : Nat}
    {A : r15DescBinaryAlg O B X} {C : r15DescBinaryAlg O B Y} (e : r15DescBinaryIso A C)
    (ρ : Fin n → X) (t : r15DescBinaryTerm O B n) :
    e.unaryIso.toFun (r15DescBinaryEval A ρ t) =
      r15DescBinaryEval C (fun i => e.unaryIso.toFun (ρ i)) t := by
  induction t with
  | var i => rfl
  | unary o t ih => simp only [r15DescBinaryEval, e.unaryIso.map_op, ih]
  | binary o s t ihs iht => simp only [r15DescBinaryEval, e.map_binary, ihs, iht]

def r15DescBinaryHolds {O : Type u} {B : Type v} {X : Type w} {n : Nat}
    (A : r15DescBinaryAlg O B X) (E : List (r15DescBinaryTerm O B n × r15DescBinaryTerm O B n)) : Prop :=
  ∀ q ∈ E, ∀ ρ, r15DescBinaryEval A ρ q.1 = r15DescBinaryEval A ρ q.2

theorem r15DescBinaryIso_equations {O : Type u} {B : Type v} {X : Type w} {Y : Type a} {n : Nat}
    {A : r15DescBinaryAlg O B X} {C : r15DescBinaryAlg O B Y} (e : r15DescBinaryIso A C)
    (E : List (r15DescBinaryTerm O B n × r15DescBinaryTerm O B n))
    (h : r15DescBinaryHolds A E) : r15DescBinaryHolds C E := by
  intro q hq ρ
  have hρ : (fun i => e.unaryIso.toFun (e.unaryIso.invFun (ρ i))) = ρ :=
    funext (fun i => e.unaryIso.right_inv (ρ i))
  have hx := congrArg e.unaryIso.toFun (h q hq (fun i => e.unaryIso.invFun (ρ i)))
  simpa only [r15DescBinaryIso_eval, hρ] using hx

/-- Reflection of equations along the constructed right descent map. -/
theorem r15DescBinaryGlue_equations {O : Type u} {L : Type v} {R : Type a}
    {X : Type w} {Y : Type b} {n : Nat}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary)
    (E : List (r15DescBinaryTerm O R n × r15DescBinaryTerm O R n))
    (h : r15DescBinaryHolds B E) :
    r15DescBinaryHolds (r15DescBinaryRestrict Sum.inr (r15DescBinaryGlue A B e)) E := by
  intro q hq ρ
  apply r15DescIso_injective e
  change (r15DescBinaryGlue_right A B e).unaryIso.toFun
      (r15DescBinaryEval (r15DescBinaryRestrict Sum.inr (r15DescBinaryGlue A B e)) ρ q.1) =
    (r15DescBinaryGlue_right A B e).unaryIso.toFun
      (r15DescBinaryEval (r15DescBinaryRestrict Sum.inr (r15DescBinaryGlue A B e)) ρ q.2)
  rw [r15DescBinaryIso_eval (r15DescBinaryGlue_right A B e),
    r15DescBinaryIso_eval (r15DescBinaryGlue_right A B e)]
  exact h q hq (fun i => e.toFun (ρ i))

theorem r15DescBinaryGlue_left_equations {O : Type u} {L : Type v} {R : Type a}
    {X : Type w} {Y : Type b} {n : Nat}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary)
    (E : List (r15DescBinaryTerm O L n × r15DescBinaryTerm O L n))
    (h : r15DescBinaryHolds A E) :
    r15DescBinaryHolds (r15DescBinaryRestrict Sum.inl (r15DescBinaryGlue A B e)) E := by
  rw [r15DescBinaryGlue_left]
  exact h

/-- Any other compatible realization has a constructed isomorphism to the
binary glue, preserving shared unary and both families of binary operations. -/
def r15DescBinaryGlue_uniqueIso {O : Type u} {L : Type v} {R : Type a}
    {X : Type w} {Y : Type b} {Z : Type _}
    (A : r15DescBinaryAlg O L X) (B : r15DescBinaryAlg O R Y)
    (e : r15DescIso A.unary B.unary) (C : r15DescBinaryAlg O (Sum L R) Z)
    (l : r15DescBinaryIso (r15DescBinaryRestrict Sum.inl C) A)
    (r : r15DescBinaryIso (r15DescBinaryRestrict Sum.inr C) B)
    (comm : ∀ z, e.toFun (l.unaryIso.toFun z) = r.unaryIso.toFun z) :
    r15DescBinaryIso C (r15DescBinaryGlue A B e) where
  unaryIso := l.unaryIso
  map_binary := by
    intro o x y
    cases o with
    | inl o => exact l.map_binary o x y
    | inr o =>
      apply r15DescIso_injective e
      change e.toFun (l.unaryIso.toFun (C.binary (.inr o) x y)) =
        e.toFun (e.invFun (B.binary o (e.toFun (l.unaryIso.toFun x))
          (e.toFun (l.unaryIso.toFun y))))
      simp only [e.right_inv, comm]
      exact r.map_binary o x y

end TreeCalculus.Gat
