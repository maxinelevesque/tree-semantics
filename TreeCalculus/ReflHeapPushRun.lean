/-
# Executable observation of the recursive continuation machine

The next-state functions inspect finite control or delegate one elementary
unary/list transition. The bounded runner is an observer of those steps;
its natural-number clock and resource sums are ghost observations, not free
arithmetic operations added to the represented implementation.

Not proved here: source adequacy, global termination/polynomial complexity,
external I/O, host runtime, or the complete fixed-program separation.
-/
import TreeCalculus.ReflHeapPushRecursive

namespace TreeCalculus
namespace Tree

def rhpENext (c : rhpECfg) : Option (Nat × rhpECfg) :=
  match rhpEControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | ⟨D, .primitive q resume⟩ =>
        (rhpNext q).map (fun p => (p.1.val, ⟨D, .primitive p.2 resume⟩))
    | _ => none

theorem rhpEControl_micro_none {D : rhpRuntime} {q q' : rhpCfg}
    {resume : rhpResume} {a : Nat} (h : rhpStep q a q') :
    rhpEControl ⟨D, .primitive q resume⟩ = none := by
  cases q <;> try rfl
  case ret value stack =>
    cases stack with
    | nil => simp [rhpStep, rhpNext] at h
    | cons frame stack => cases resume <;> cases value <;> rfl

theorem rhpEStep_next {c d : rhpECfg} {a : Nat} (h : rhpEStep c a d) :
    rhpENext c = some (a, d) := by
  cases h with
  | micro h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpENext, rhpEControl_micro_none h, hn, Option.map_some]
  | control h => simp only [rhpENext, h]

def rhpRNext (c : rhpRCfg) : Option (Nat × rhpRCfg) :=
  match rhpRControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | ⟨D, .terminal code caller, k⟩ =>
        (rhpENext ⟨D, code⟩).map
          (fun p => (p.1, ⟨p.2.data, .terminal p.2.code caller, k⟩))
    | ⟨D, .primitive q resume, k⟩ =>
        (rhpNext q).map (fun p => (p.1.val, ⟨D, .primitive p.2 resume, k⟩))
    | _ => none

theorem rhpRControl_terminal_none {D E : rhpRuntime} {code code' : rhpECode}
    {caller : rhpCall} {k : rhpRStack} {a : Nat}
    (h : rhpEStep ⟨D, code⟩ a ⟨E, code'⟩) :
    rhpRControl ⟨D, .terminal code caller, k⟩ = none := by
  cases h with
  | micro h => rfl
  | control h =>
    cases code with
    | call f => rfl
    | primitive q resume => rfl
    | done r => simp only [rhpEControl, reduceCtorEq] at h
    | exhausted => simp only [rhpEControl, reduceCtorEq] at h
    | invalid => simp only [rhpEControl, reduceCtorEq] at h
    | unsupported => simp only [rhpEControl, reduceCtorEq] at h

theorem rhpRControl_micro_none {D : rhpRuntime} {q q' : rhpCfg}
    {resume : rhpRResume} {k : rhpRStack} {a : Nat} (h : rhpStep q a q') :
    rhpRControl ⟨D, .primitive q resume, k⟩ = none := by
  cases q <;> try rfl
  case ret value stack =>
    cases stack with
    | nil => simp [rhpStep, rhpNext] at h
    | cons frame stack => cases resume <;> cases value <;> rfl

theorem rhpRStep_next {c d : rhpRCfg} {a : Nat} (h : rhpRStep c a d) :
    rhpRNext c = some (a, d) := by
  cases h with
  | terminal h =>
    simp only [rhpRNext, rhpRControl_terminal_none h, rhpEStep_next h, Option.map_some]
  | micro h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpRNext, rhpRControl_micro_none h, hn, Option.map_some]
  | control h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpRNext, hn]

/-- Deterministic bounded execution, retaining actual cumulative allocation.
Stopping early on a stuck configuration does not discard prior allocations. -/
def rhpRRunFor : Nat → rhpRCfg → Nat × rhpRCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpRNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpRRunFor n d
        (allocated + next.1, next.2)

theorem rhpRExec_runFor {c d : rhpRCfg} {steps allocated : Nat}
    (h : rhpRExec c steps allocated d) : rhpRRunFor steps c = (allocated, d) := by
  induction h with
  | refl c => rfl
  | cons hs ht ih =>
    simp only [rhpRRunFor, rhpRStep_next hs, ih]

theorem rhpRStep_deterministic {c d e : rhpRCfg} {a b : Nat}
    (h : rhpRStep c a d) (g : rhpRStep c b e) : a = b ∧ d = e := by
  exact Prod.mk.inj (Option.some.inj ((rhpRStep_next h).symm.trans (rhpRStep_next g)))

end Tree
end TreeCalculus
