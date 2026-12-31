/-
# Signed loop-free quantum tree syntax and extended program reversal

**`qto14Rev_involutive`** proves that extended tree reversal swaps both
classical Delta/Delta2 markers and quantum Delta3/Delta4 markers.
**`qto14Code_reverse`** identifies signed syntax reversal with that actual
tree operation. **`qto14Syntax_reverse_involutive`** reverses signed syntax
twice. The syntax contains classical stem/push, seq, tri, rot, root and phase;
it deliberately has no eval or loop constructor.

Not proved here. This syntax/reversal interface does not itself supply the
operator denotation, classical-run agreement, or bi-definite closure laws.
-/
import TreeCalculusMathlib.QTreeOperatorsPorts

namespace TreeCalculus
namespace Gat

open Tree

def qto14Marker (quantum reverse : Bool) : Tree :=
  if quantum then if reverse then .stem (.stem (.stem .leaf)) else .stem (.stem .leaf)
  else if reverse then .stem .leaf else .leaf

def qto14SwapMarker (m : Tree) : Tree :=
  if m = qto14Marker false false then qto14Marker false true
  else if m = qto14Marker false true then qto14Marker false false
  else if m = qto14Marker true false then qto14Marker true true
  else if m = qto14Marker true true then qto14Marker true false else m

@[simp] theorem qto14SwapMarker_marker (q b : Bool) :
    qto14SwapMarker (qto14Marker q b) = qto14Marker q (!b) := by
  cases q <;> cases b <;> simp [qto14SwapMarker, qto14Marker]

@[simp] theorem qto14SwapMarker_involutive (m : Tree) :
    qto14SwapMarker (qto14SwapMarker m) = m := by
  by_cases h0 : m = qto14Marker false false
  · subst m; simp
  by_cases h1 : m = qto14Marker false true
  · subst m; simp
  by_cases h2 : m = qto14Marker true false
  · subst m; simp
  by_cases h3 : m = qto14Marker true true
  · subst m; simp
  simp [qto14SwapMarker, h0, h1, h2, h3]

/-- Unlike rtcRev, this also swaps the quantum polarity markers. -/
def qto14Rev : Tree → Tree
  | .fork m q => .fork (qto14SwapMarker m) q
  | x => x

@[simp] theorem qto14Rev_involutive (p : Tree) : qto14Rev (qto14Rev p) = p := by
  cases p <;> simp [qto14Rev]

mutual
/-- Signed syntax; `true` runs the adjoint of the displayed body. -/
inductive qto14Prog where
  | mk : Bool → qto14Body → qto14Prog
/-- The finite/eval-free body grammar, with ordinary classical composition forms. -/
inductive qto14Body where
  | stem
  | push : Tree → qto14Body
  | seq : qto14Prog → qto14Prog → qto14Body
  | tri : qto14Prog → qto14Prog → qto14Prog → qto14Body
  | rot : qto14Prog → qto14Body
  | root
  | phase
end

def qto14IsQuantumBody : qto14Body → Bool
  | .root | .phase => true
  | _ => false

mutual
/-- Actual program tree, retaining all signed subprograms. -/
def qto14Code : qto14Prog → Tree
  | .mk b body => .fork (qto14Marker (qto14IsQuantumBody body) b) (qto14BodyCode body)
def qto14BodyCode : qto14Body → Tree
  | .stem => .leaf
  | .push u => .stem u
  | .rot a => .fork .leaf (qto14Code a)
  | .seq a b => .fork (.stem (qto14Code a)) (qto14Code b)
  | .tri a b c => .fork (.fork (qto14Code a) (qto14Code b)) (qto14Code c)
  | .root => .leaf
  | .phase => .stem .leaf
end

def qto14SyntaxReverse : qto14Prog → qto14Prog
  | .mk b body => .mk (!b) body

@[simp] theorem qto14Syntax_reverse_involutive (p : qto14Prog) :
    qto14SyntaxReverse (qto14SyntaxReverse p) = p := by cases p with | mk b body => simp [qto14SyntaxReverse]

/-- **The signed syntax uses precisely extended reversal on actual tree codes.** -/
theorem qto14Code_reverse (p : qto14Prog) :
    qto14Code (qto14SyntaxReverse p) = qto14Rev (qto14Code p) := by
  cases p with
  | mk b body => simp [qto14SyntaxReverse, qto14Code, qto14Rev]

mutual
def qto14Classical : qto14Prog → Prop
  | .mk _ body => qto14ClassicalBody body
def qto14ClassicalBody : qto14Body → Prop
  | .stem | .push _ => True
  | .seq a b => qto14Classical a ∧ qto14Classical b
  | .tri a b c => qto14Classical a ∧ qto14Classical b ∧ qto14Classical c
  | .rot a => qto14Classical a
  | .root | .phase => False
end

def qto14RootProg : qto14Prog := .mk false .root

def qto14PhaseProg : qto14Prog := .mk false .phase

def qto14StemProg : qto14Prog := .mk false .stem

def qto14PushProg (u : Tree) : qto14Prog := .mk false (.push u)

def qto14SeqProg (a b : qto14Prog) : qto14Prog := .mk false (.seq a b)

def qto14TriProg (a b c : qto14Prog) : qto14Prog := .mk false (.tri a b c)

def qto14RotProg (a : qto14Prog) : qto14Prog := .mk false (.rot a)

/-- The actual quantum root code uses Delta3; its reversal uses Delta4. -/
theorem qto14Root_code :
    qto14Code qto14RootProg = .fork (.stem (.stem .leaf)) .leaf ∧
    qto14Code (qto14SyntaxReverse qto14RootProg) = .fork (.stem (.stem (.stem .leaf))) .leaf :=
  ⟨rfl, rfl⟩

end Gat
end TreeCalculus
