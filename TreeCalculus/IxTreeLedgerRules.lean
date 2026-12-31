/-
# Finishing constructor conservation by individual rule multiplicities

**`trace_rule_counts`** expands copies, erases, and dispatch burns into the
three D rules, three E rules, and seven consuming dispatch rules respectively.
**`finishing_rule_counts`** states the resulting explicit linear relation
among input/output sizes and the thirteen relevant rule multiplicities.
AL and AS have zero constructor coefficient. All fifteen agent coefficients
remain checked in `agent_increments` and telescope in `finishing_agents`.

Not proved here. Rule multiplicities are those of the supplied actual trace;
their invariance across schedules and their equality to a reversible evaluator
trace's volume fields are not consequences asserted by this module.
-/
import TreeCalculus.IxTreeLedgerSize

namespace TreeCalculus.Ix.TC.Ledger

private instance : DecidableEq treeSig.Kind := inferInstanceAs (DecidableEq Kind)

private theorem occurrences_cons (r s : Rule treeSig) (rs : List (Rule treeSig)) :
    occurrences s (r :: rs) = (if r = s then 1 else 0) + occurrences s rs := by
  by_cases he : r = s <;> simp [occurrences, he, Nat.add_comm]

private theorem event_rules {r : Rule treeSig} (hr : r ∈ eagerTable) :
    copyEvent r = (if r = ruleDL then 1 else 0) + (if r = ruleDS then 1 else 0) +
      (if r = ruleDF then 1 else 0) ∧
    eraseEvent r = (if r = ruleEL then 1 else 0) + (if r = ruleES then 1 else 0) +
      (if r = ruleEF then 1 else 0) ∧
    burnEvent r = (if r = ruleAF then 1 else 0) + (if r = ruleTL then 1 else 0) +
      (if r = ruleTS then 1 else 0) + (if r = ruleTF then 1 else 0) +
      (if r = ruleSelL then 1 else 0) + (if r = ruleSelS then 1 else 0) +
      (if r = ruleSelF then 1 else 0) := by
  have h : ∀ r ∈ eagerTable,
      copyEvent r = (if r = ruleDL then 1 else 0) + (if r = ruleDS then 1 else 0) +
        (if r = ruleDF then 1 else 0) ∧
      eraseEvent r = (if r = ruleEL then 1 else 0) + (if r = ruleES then 1 else 0) +
        (if r = ruleEF then 1 else 0) ∧
      burnEvent r = (if r = ruleAF then 1 else 0) + (if r = ruleTL then 1 else 0) +
        (if r = ruleTS then 1 else 0) + (if r = ruleTF then 1 else 0) +
        (if r = ruleSelL then 1 else 0) + (if r = ruleSelS then 1 else 0) +
        (if r = ruleSelF then 1 else 0) := by decide
  exact h r hr

/-- The actual trace counts are sums of precisely the corresponding rule kinds. -/
theorem trace_rule_counts {N G : Net treeSig} {rs : List (Rule treeSig)} {l : Nat}
    (h : Ix.Ledger.Run eagerTable N rs l G) :
    copies rs = occurrences ruleDL rs + occurrences ruleDS rs + occurrences ruleDF rs ∧
    erases rs = occurrences ruleEL rs + occurrences ruleES rs + occurrences ruleEF rs ∧
    burns rs = occurrences ruleAF rs + occurrences ruleTL rs + occurrences ruleTS rs +
      occurrences ruleTF rs + occurrences ruleSelL rs + occurrences ruleSelS rs +
      occurrences ruleSelF rs := by
  induction h with
  | refl => simp [copies, erases, burns, occurrences]
  | step hr _ _ _ _ _ ih =>
    have hp := event_rules hr
    simp only [copies, erases, burns, List.map_cons, List.sum_cons] at ih ⊢
    simp only [occurrences_cons]
    omega

/-- Explicit constructor conservation: D counts supply volume, E and the seven
consuming dispatch counts spend it. AL/AS have coefficient zero. -/
theorem finishing_rule_counts {f x v : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat}
    (h : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v) :
    (f.size : Int) + (x.size : Int) +
      ((occurrences ruleDL rs + occurrences ruleDS rs + occurrences ruleDF rs : Nat) : Int) =
    (v.size : Int) +
      ((occurrences ruleEL rs + occurrences ruleES rs + occurrences ruleEF rs : Nat) : Int) +
      ((occurrences ruleAF rs + occurrences ruleTL rs + occurrences ruleTS rs +
        occurrences ruleTF rs + occurrences ruleSelL rs + occurrences ruleSelS rs +
        occurrences ruleSelF rs : Nat) : Int) := by
  have hc := finishing_nodes h ho
  obtain ⟨hcopy, herase, hburn⟩ := trace_rule_counts h
  rwa [hcopy, herase, hburn] at hc

end TreeCalculus.Ix.TC.Ledger
