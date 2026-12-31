/-
# A compiled two-way reversal machine on every binary word

The finite machine transfers the input stack onto the left stack, then moves
one cell back to the right and returns it before halting. Its independent
output is word reversal; both transfer directions are reachable on nonempty
inputs. **`rpc14MachineReverse_compiled`** joins that independent result to the
actual compiled tree and its extracted polynomial `EvalC` bound.
**`rpc14MachineReverse_not_hom`** separates this example from the previous word
homomorphism compiler.

Not proved here. No optimal degree or constant is claimed for the deliberately
conservative checker-generated polynomial bound.
-/
import TreeCalculus.ReflPolyMachineCorrect

namespace TreeCalculus
namespace Tree

def rpc14MachineRow9 (f : Option Bool → Option Bool → Option Rpc14WordMachineInstr) :
    List (Option Rpc14WordMachineInstr) :=
  [f none none, f none (some false), f none (some true),
   f (some false) none, f (some false) (some false), f (some false) (some true),
   f (some true) none, f (some true) (some false), f (some true) (some true)]

theorem rpc14MachineRow9_lookup
    (f : Option Bool → Option Bool → Option Rpc14WordMachineInstr) (l r : Option Bool) :
    (rpc14MachineRow9 f)[3 * rpc14MachineTag l + rpc14MachineTag r]?.join = f l r := by
  cases l with
  | none => cases r with
    | none => rfl
    | some b => cases b <;> rfl
  | some a => cases a <;> cases r with
    | none => rfl
    | some b => cases b <;> rfl

def rpc14MachineReverseScan (_ : Option Bool) : Option Bool → Option Rpc14WordMachineInstr
  | none => some ⟨1, false, [], false, []⟩
  | some b => some ⟨0, false, [b], true, []⟩

def rpc14MachineReverseLeft : Option Bool → Option Bool → Option Rpc14WordMachineInstr
  | none, _ => none
  | some b, _ => some ⟨2, true, [], false, [b]⟩

def rpc14MachineReverseRight (_ : Option Bool) : Option Bool → Option Rpc14WordMachineInstr
  | none => none
  | some b => some ⟨3, false, [b], true, []⟩

def rpc14MachineReverse : Rpc14WordMachine :=
  ⟨[rpc14MachineRow9 rpc14MachineReverseScan, rpc14MachineRow9 rpc14MachineReverseLeft,
    rpc14MachineRow9 rpc14MachineReverseRight], 0, true⟩

@[simp] theorem rpc14MachineReverse_lookup0 (l r : Option Bool) :
    rpc14MachineLookup rpc14MachineReverse 0 l r = rpc14MachineReverseScan l r :=
  rpc14MachineRow9_lookup _ l r

@[simp] theorem rpc14MachineReverse_lookup1 (l r : Option Bool) :
    rpc14MachineLookup rpc14MachineReverse 1 l r = rpc14MachineReverseLeft l r :=
  rpc14MachineRow9_lookup _ l r

@[simp] theorem rpc14MachineReverse_lookup2 (l r : Option Bool) :
    rpc14MachineLookup rpc14MachineReverse 2 l r = rpc14MachineReverseRight l r :=
  rpc14MachineRow9_lookup _ l r

@[simp] theorem rpc14MachineReverse_lookup3 (l r : Option Bool) :
    rpc14MachineLookup rpc14MachineReverse 3 l r = none := rfl

theorem rpc14MachineReverse_step (b : Bool) (l r : List Bool) :
    rpc14MachineStep rpc14MachineReverse ⟨1, l, b :: r⟩ = ⟨1, b :: l, r⟩ := by
  simp [rpc14MachineStep, rpc14MachineReverseScan, rpc14MachineAct, rpc14MachineStack]

theorem rpc14MachineReverse_scan (w : List Bool) : ∀ l,
    rpc14MachineIter rpc14MachineReverse w.length ⟨1, l, w⟩ = ⟨1, w.reverse ++ l, []⟩ := by
  induction w with
  | nil => intro l; rfl
  | cons b w ih =>
    intro l
    rw [List.length_cons, rpc14MachineIter_succ_left, rpc14MachineReverse_step, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem rpc14MachineReverse_bounce (l : List Bool) :
    rpc14MachineIter rpc14MachineReverse 3 ⟨2, l, []⟩ = ⟨0, l, []⟩ := by
  cases l with
  | nil =>
    simp [rpc14MachineIter, rpc14MachineStep, rpc14MachineReverseLeft]
  | cons b l =>
    simp [rpc14MachineIter, rpc14MachineStep, rpc14MachineReverseLeft,
      rpc14MachineReverseRight, rpc14MachineAct, rpc14MachineStack]

theorem rpc14MachineReverse_finish (w : List Bool) :
    rpc14MachineIter rpc14MachineReverse (w.length+4) (rpc14MachineInit rpc14MachineReverse w) =
      ⟨0, w.reverse, []⟩ := by
  rw [rpc14MachineIter_add]
  have hs := rpc14MachineReverse_scan w []
  simp only [List.append_nil] at hs
  change rpc14MachineIter rpc14MachineReverse 4
    (rpc14MachineIter rpc14MachineReverse w.length ⟨1, [], w⟩) = _
  rw [hs, rpc14MachineIter_succ_left]
  have he : rpc14MachineStep rpc14MachineReverse ⟨1, w.reverse, []⟩ = ⟨2, w.reverse, []⟩ := by
    simp [rpc14MachineStep, rpc14MachineReverseScan, rpc14MachineAct, rpc14MachineStack]
  rw [he]
  exact rpc14MachineReverse_bounce _

theorem rpc14MachineReverse_halts : rpc14MachineHalts rpc14MachineReverse 4 1 := by
  intro w
  refine ⟨w.length+4, ?_, ?_⟩
  · simp only [rpc14MachineClock, Nat.pow_one]
    omega
  · rw [rpc14MachineReverse_finish]

theorem rpc14MachineReverse_eval (w : List Bool) :
    rpc14MachineWordEval rpc14MachineReverse w w.reverse := by
  refine ⟨w.length+4, ?_, ?_⟩ <;> rw [rpc14MachineReverse_finish]
  · rfl

theorem rpc14MachineReverse_compiled (w : List Bool) :
    ∃ m, EvalC (rpc14MachineTree rpc14MachineReverse 4 1) (fork (rpcEncode w leaf) leaf)
      (rpcEncode w.reverse leaf) m ∧
      m ≤ rpc14MachineCostCoef rpc14MachineReverse 4 1 *
        (2*w.length+2) ^ rpc14MachineCostDegree rpc14MachineReverse 4 1 + 18 :=
  rpc14MachineClocked_spec _ _ _ rpc14MachineReverse_halts w w.reverse (rpc14MachineReverse_eval w)

/-- The return trip is a left-to-right transfer, followed by right-to-left.
The state at its start is reached after scanning every nonempty singleton. -/
theorem rpc14MachineReverse_two_way (b : Bool) :
    rpc14MachineIter rpc14MachineReverse 2 (rpc14MachineInit rpc14MachineReverse [b]) = ⟨2, [b], []⟩ ∧
    rpc14MachineStep rpc14MachineReverse ⟨2, [b], []⟩ = ⟨3, [], [b]⟩ ∧
    rpc14MachineStep rpc14MachineReverse ⟨3, [], [b]⟩ = ⟨4, [b], []⟩ := by
  cases b <;> simp [rpc14MachineIter, rpc14MachineInit, rpc14MachineReverse, rpc14MachineStep,
    rpc14MachineLookup, rpc14MachineRow9, rpc14MachineTag, rpc14MachineReverseScan,
    rpc14MachineReverseLeft, rpc14MachineReverseRight, rpc14MachineAct, rpc14MachineStack]

theorem rpc14MachineReverse_not_hom :
    ¬ ∃ a b : List Bool, ∀ w : List Bool, w.reverse = rpcMap a b w := by
  rintro ⟨a, b, h⟩
  have ha := h [false]
  have hb := h [true]
  simp [rpcMap] at ha hb
  subst a
  subst b
  have hc := h [false, true]
  simp [rpcMap] at hc

end Tree
end TreeCalculus
