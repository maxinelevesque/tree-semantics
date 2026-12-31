/-
# Checked binary-word length normalization

**`rpc14MachineLength_checked`** unconditionally appends a checked length fold
to any checked prefix. **`rpc14MachineWordLength_run`** proves its independent
word semantics: one unary cell per Boolean symbol, including fork-encoded true
symbols. It does not count tree nodes in place of word length.

Not proved here. This normalization fragment alone is not machine completeness.
-/
import TreeCalculus.ReflPolyMachineClockRun

namespace TreeCalculus
namespace Tree

def rpc14MachineLengthDefs (base : List RptDef) : List RptDef :=
  ((base ++ [.plain (.var 0)]) ++ [.plain (.stem (.var 0))]) ++
    [.fold base.length (base.length+1) (base.length+1) .keep .keep .keep]

def rpc14MachineLengthEntry (base : List RptDef) : Nat := base.length+2

theorem rpc14MachineLength_extends (base : List RptDef) :
    rpc14MachineExtends base (rpc14MachineLengthDefs base) :=
  ⟨[.plain (.var 0), .plain (.stem (.var 0)),
    .fold base.length (base.length+1) (base.length+1) .keep .keep .keep],
    by simp [rpc14MachineLengthDefs, List.append_assoc]⟩

theorem rpc14MachineLength_checked (base : List RptDef) (hb : rpc14MachineChecked base) :
    rpc14MachineChecked (rpc14MachineLengthDefs base) ∧
      rpc14MachineKnown (rpc14MachineSigs (rpc14MachineLengthDefs base))
        (rpc14MachineLengthEntry base) := by
  obtain ⟨hi, hii⟩ := rpc14MachineChecked_plain hb (.var 0) ⟨.c 1, .c 0, rfl⟩
  have hs : rpc14MachineAn (rpc14MachineSigs (base ++ [.plain (.var 0)]))
      [.sf, .nrm, .no] (.stem (.var 0)) [1] := ⟨_, _, rfl⟩
  obtain ⟨hj, hji⟩ := rpc14MachineChecked_plain hi (.stem (.var 0)) hs
  have hii' := rpc14MachineKnown_prefix (base ++ [.plain (.var 0)])
    [.plain (.stem (.var 0))] hi hj base.length hii
  have hji' : rpc14MachineKnown
      (rpc14MachineSigs ((base ++ [.plain (.var 0)]) ++ [.plain (.stem (.var 0))]))
      (base.length+1) := by simpa using hji
  obtain ⟨hf, hfi⟩ := rpc14MachineChecked_fold hj base.length (base.length+1) (base.length+1)
    hii' hji' hji'
  exact ⟨hf, by simpa [rpc14MachineLengthDefs, rpc14MachineLengthEntry, Nat.add_assoc] using hfi⟩

theorem rpc14MachineLength_id_known (base : List RptDef) (hb : rpc14MachineChecked base) :
    rpc14MachineKnown (rpc14MachineSigs (rpc14MachineLengthDefs base)) base.length := by
  obtain ⟨hi, hii⟩ := rpc14MachineChecked_plain hb (.var 0) ⟨.c 1, .c 0, rfl⟩
  have he : rpc14MachineExtends (base ++ [.plain (.var 0)]) (rpc14MachineLengthDefs base) :=
    ⟨[.plain (.stem (.var 0)),
      .fold base.length (base.length+1) (base.length+1) .keep .keep .keep],
      by simp [rpc14MachineLengthDefs, List.append_assoc]⟩
  exact rpc14MachineKnown_extends he hi (rpc14MachineLength_checked base hb).1 hii

theorem rpc14MachineId_run (P : List FO) (f : Nat) (n s : Tree) :
    Run P [fork n s] ((RptDef.plain (.var 0)).body f) s :=
  .caseFork (.var rfl) (.var rfl)

theorem rpc14MachineInc_run (P : List FO) (f : Nat) (n s : Tree) :
    Run P [fork n s] ((RptDef.plain (.stem (.var 0))).body f) (stem s) :=
  .caseFork (.var rfl) (.stem (.var rfl))

theorem rpc14MachineWordLength_run (P : List FO) (f i j : Nat)
    (hf : P[f]? = some (rptFoldBody f i j j .keep .keep .keep))
    (hi : P[i]? = some ((RptDef.plain (.var 0)).body i))
    (hj : P[j]? = some ((RptDef.plain (.stem (.var 0))).body j)) :
    ∀ (w : List Bool) (p s : Tree),
      Run P [fork (fork (rpcEncode w leaf) p) s] (rptFoldBody f i j j .keep .keep .keep)
        (rptStems w.length s) := by
  intro w
  induction w with
  | nil =>
    intro p s
    apply Run.caseFork (.var rfl)
    apply Run.caseFork (.var rfl)
    apply Run.caseLeaf (.var rfl)
    exact .call (.fork (.var rfl) (.var rfl)) hi (rpc14MachineId_run P i _ s)
  | cons b w ih =>
    intro p s
    cases b with
    | false =>
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseStem (.var rfl)
      exact .call
        (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf (ih p s))) hj
        (rpc14MachineInc_run P j _ (rptStems w.length s))

    | true =>
      have hb : Run P [fork (fork leaf p) s] (rptFoldBody f i j j .keep .keep .keep) s := by
        apply Run.caseFork (.var rfl)
        apply Run.caseFork (.var rfl)
        apply Run.caseLeaf (.var rfl)
        exact .call (.fork (.var rfl) (.var rfl)) hi (rpc14MachineId_run P i _ s)
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      exact .call
        (.fork (.var rfl)
          (.call (.fork (.fork (.var rfl) (.var rfl))
            (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf hb)) hf (ih p s))) hj
        (rpc14MachineInc_run P j _ (rptStems w.length s))

theorem rpc14MachineLength_lookups (base : List RptDef) :
    (rptProg (rpc14MachineLengthDefs base))[base.length]? =
        some ((RptDef.plain (.var 0)).body base.length) ∧
    (rptProg (rpc14MachineLengthDefs base))[base.length+1]? =
        some ((RptDef.plain (.stem (.var 0))).body (base.length+1)) ∧
    (rptProg (rpc14MachineLengthDefs base))[base.length+2]? =
        some (rptFoldBody (base.length+2) base.length (base.length+1) (base.length+1)
          .keep .keep .keep) := by
  let I := RptDef.plain (.var 0)
  let J := RptDef.plain (.stem (.var 0))
  let T := RptDef.fold base.length (base.length+1) (base.length+1) .keep .keep .keep
  let Di := base ++ [I]
  let Dj := Di ++ [J]
  refine ⟨rpc14MachineProg_prefix [T] (rpc14MachineProg_prefix [J] (rpc14MachineProg_last base I)), ?_, ?_⟩
  · simpa [rpc14MachineLengthDefs, Di] using rpc14MachineProg_prefix [T] (rpc14MachineProg_last Di J)
  · simpa [rpc14MachineLengthDefs, Dj, Di, I, J, T, RptDef.body, Nat.add_assoc] using
      rpc14MachineProg_last Dj T

theorem rpc14MachineLength_spec (base : List RptDef) (w : List Bool) (p s : Tree) :
    Run (rptProg (rpc14MachineLengthDefs base)) [fork (fork (rpcEncode w leaf) p) s]
      (.call (rpc14MachineLengthEntry base) (.var 0)) (rptStems w.length s) := by
  obtain ⟨hi, hj, hf⟩ := rpc14MachineLength_lookups base
  exact .call (.var rfl) hf (rpc14MachineWordLength_run _ _ _ _ hf hi hj w p s)

end Tree
end TreeCalculus
