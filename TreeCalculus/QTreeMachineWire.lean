/-
# Quantum wire ports disjoint from every classical transition

**qtm14GateAt** recognizes the actual positive root/phase program codes,
with the root's two allowed tree ports. **qtm14WireNext**, **qtm14WirePrev**
are executable gate wires before rotation. **qtm14Wire_inverse** proves
both inverse laws, and **qtm14Wire_disjoint** proves their source/target
ports are missing classical transitions.

Not proved here. A wire preserves the value until the controlled quantum
rotation is applied. It is not the root or phase denotation itself, nor a
finite unitary matrix or synchronized machine correctness theorem.
-/
import TreeCalculus.QTreeMachineInverse

namespace TreeCalculus
namespace Gat

open Tree

def qtm14Root : Tree := .fork (.stem (.stem .leaf)) .leaf

def qtm14Phase : Tree := .fork (.stem (.stem .leaf)) (.stem .leaf)

def qtm14RootValue (b : Bool) (r : Tree) : Tree :=
  .fork (if b then .stem (.stem .leaf) else .fork .leaf .leaf) r

def qtm14GateAt (p v : Tree) : Bool :=
  if p = qtm14Root then
    match v with
    | .fork (.fork .leaf .leaf) _ => true
    | .fork (.stem (.stem .leaf)) _ => true
    | _ => false
  else decide (p = qtm14Phase)

theorem qtm14GateAt_classify {p v : Tree} (h : qtm14GateAt p v = true) :
    p = qtm14Root ∨ p = qtm14Phase := by
  unfold qtm14GateAt at h
  split at h
  · exact .inl (by assumption)
  · exact .inr (of_decide_eq_true h)

theorem qtm14GateAt_root (b : Bool) (r : Tree) :
    qtm14GateAt qtm14Root (qtm14RootValue b r) = true := by
  cases b <;> rfl

theorem qtm14GateAt_phase (v : Tree) : qtm14GateAt qtm14Phase v = true := by rfl

def qtm14WireNext : qtm14Cfg → Option qtm14Cfg
  | .run false ⟨.enter, p, v, fs⟩ =>
      if qtm14GateAt p v then some (.run false ⟨.leave, p, v, fs⟩) else none
  | .run true ⟨.leave, p, v, fs⟩ =>
      if qtm14GateAt p v then some (.run true ⟨.enter, p, v, fs⟩) else none
  | _ => none

def qtm14WirePrev : qtm14Cfg → Option qtm14Cfg
  | .run false ⟨.leave, p, v, fs⟩ =>
      if qtm14GateAt p v then some (.run false ⟨.enter, p, v, fs⟩) else none
  | .run true ⟨.enter, p, v, fs⟩ =>
      if qtm14GateAt p v then some (.run true ⟨.leave, p, v, fs⟩) else none
  | _ => none

theorem qtm14WireNext_prev {c d : qtm14Cfg} (h : qtm14WireNext c = some d) :
    qtm14WirePrev d = some c := by
  unfold qtm14WireNext at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals simp_all [qtm14WirePrev]

theorem qtm14WirePrev_next {c d : qtm14Cfg} (h : qtm14WirePrev d = some c) :
    qtm14WireNext c = some d := by
  unfold qtm14WirePrev at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals simp_all [qtm14WireNext]

theorem qtm14Wire_inverse {c d : qtm14Cfg} :
    qtm14WireNext c = some d ↔ qtm14WirePrev d = some c :=
  ⟨qtm14WireNext_prev, qtm14WirePrev_next⟩

theorem qtm14Wire_disjoint {c d : qtm14Cfg} (h : qtm14WireNext c = some d) :
    qtm14Step c = none ∧ qtm14Unstep d = none := by
  unfold qtm14WireNext at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals have hp := qtm14GateAt_classify (by assumption)
  all_goals rcases hp with rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

end Gat
end TreeCalculus
