/-
# Static lowering to signed-root/sign gates with explicit controls

Multiplexers are expanded into two serial lists of controlled instructions.
Identity padding disappears from this static circuit; all controls remain
explicit. The cost reports gates and control occurrences separately.

Not proved here. A controlled root is a declared exact logical primitive.
Decomposition of arbitrarily controlled roots into bounded-arity hardware
gates, strand decode/encode, routing and physical gate costs are not supplied.
The semantic and actual-tree commuting equations are in CircuitDenote.
-/
import TreeCalculus.QTreeSyncPushResources

namespace TreeCalculus
namespace Gat

inductive qspAtom : Nat → Type where
  | sign {n : Nat} : qspAtom n
  | root {n : Nat} : Bool → qspAtom (n + 1)
  | ctrl {n : Nat} : Bool → qspAtom n → qspAtom (n + 1)
  deriving Repr

def qspLower {n : Nat} : qspGate n → List (qspAtom n)
  | .idle => []
  | .sign b => if b then [.sign] else []
  | .root b => [.root b]
  | .mux a b => (qspLower a).map (.ctrl false) ++ (qspLower b).map (.ctrl true)

def qspCircuit {n : Nat} (p : qspSource n) : List (qspAtom n) :=
  (qspCompile p).flatMap qspLower

def qspControls {n : Nat} : qspAtom n → Nat
  | .sign | .root _ => 0
  | .ctrl _ a => qspControls a + 1

def qspControlCost {n : Nat} (as : List (qspAtom n)) : Nat := (as.map qspControls).sum

theorem qspControls_bound {n : Nat} (a : qspAtom n) : qspControls a ≤ n := by
  induction a with
  | sign => simp [qspControls]
  | root b => simp [qspControls]
  | ctrl b a ih => simp only [qspControls]; omega

theorem qspLower_bound {n : Nat} (g : qspGate n) : (qspLower g).length ≤ 2 ^ n := by
  induction g with
  | idle => simp [qspLower]
  | @sign n b =>
    have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
    cases b <;> simp [qspLower] <;> omega
  | @root n b =>
    have h : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide)
    simp [qspLower] <;> omega
  | mux a b iha ihb =>
    simp only [qspLower, List.length_append, List.length_map, Nat.pow_succ]
    omega

theorem qspLowerList_bound {n : Nat} (gs : List (qspGate n)) :
    (gs.flatMap qspLower).length ≤ gs.length * 2 ^ n := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := qspLower_bound g
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem qspControlCost_bound {n : Nat} (as : List (qspAtom n)) :
    qspControlCost as ≤ n * as.length := by
  induction as with
  | nil => simp [qspControlCost]
  | cons a as ih =>
    have ha := qspControls_bound a
    simp only [qspControlCost, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem qspCircuit_bounds {n : Nat} (p : qspSource n) :
    (qspCircuit p).length ≤ qspTime p * 2 ^ n ∧
      qspControlCost (qspCircuit p) ≤ n * (qspTime p * 2 ^ n) := by
  have hg : (qspCircuit p).length ≤ qspTime p * 2 ^ n := by
    simpa only [qspCircuit, qspCompile_length] using qspLowerList_bound (qspCompile p)
  exact ⟨hg, Nat.le_trans (qspControlCost_bound _) (Nat.mul_le_mul_left n hg)⟩

theorem qspExample_circuit : qspCircuit qspExample =
    [.root false, .ctrl true (.root false), .ctrl true (.ctrl true .sign),
      .ctrl true (.root true), .root true] := by
  simp [qspCircuit, qspCompile, qspExample, qspData, qspPad, qspLower]

theorem qspExample_circuit_cost :
    (qspCircuit qspExample).length = 5 ∧ qspControlCost (qspCircuit qspExample) = 4 := by
  rw [qspExample_circuit]
  simp [qspControlCost, qspControls]

end Gat
end TreeCalculus
