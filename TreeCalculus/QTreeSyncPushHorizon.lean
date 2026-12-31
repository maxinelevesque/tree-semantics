/-
# Canonical binary-register bounds and the finite-clock horizon

The evolving clock/data register injects into the existing canonical bounded
tree strand encoding. The finite clock returns to zero after T+1 steps.
For T>0 a terminal-clock observation therefore falls from true to false;
finite cyclic completion cannot establish monotone unbounded termination.

Not proved here. The binary encoding theorem does not synthesize decode,
gates or malformed-bitstring behavior. General quantum-controlled eval,
infinite non-reentering completion, limit/path-sum agreement and categorical
realizability all need separate constructions and are not corollaries.
-/
import TreeCalculus.QTreeSyncPushResources

namespace TreeCalculus
namespace Gat

def qspRegisterStrand {n : Nat} (p : qspSource n) (s : qspRegister p) :
    Fin (2 * (qspTime p + 4 * n + 3)) → Bool :=
  qtcEnc (qspTime p + 4 * n + 3) ⟨qspRegisterCode p s, qspRegister_bound p s⟩

theorem qspRegisterStrand_injective {n : Nat} (p : qspSource n) {s t : qspRegister p}
    (h : qspRegisterStrand p s = qspRegisterStrand p t) : s = t := by
  have he := qtcEnc_injective (qspTime p + 4 * n + 3)
    ⟨qspRegisterCode p s, qspRegister_bound p s⟩
    ⟨qspRegisterCode p t, qspRegister_bound p t⟩ h
  exact qspRegisterCode_injective p (congrArg Subtype.val he)

theorem qspClock_wrap (T : Nat) :
    qtm14Iter (qtc15Next T) (T + 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [qtm14Iter, qtc15Clock_run T T (Nat.le_refl _)]
  simp [qtc15Next]

def qspTerminalClock (T : Nat) (j : Fin (T + 1)) : Bool := decide (j.val = T)

theorem qspTerminalClock_not_monotone (T : Nat) (hT : 0 < T) :
    qspTerminalClock T (qtm14Iter (qtc15Next T) T ⟨0, by omega⟩) = true ∧
      qspTerminalClock T (qtm14Iter (qtc15Next T) (T + 1) ⟨0, by omega⟩) = false := by
  rw [qtc15Clock_run T T (Nat.le_refl _), qspClock_wrap]
  simp [qspTerminalClock, Nat.ne_of_lt hT]

end Gat
end TreeCalculus
