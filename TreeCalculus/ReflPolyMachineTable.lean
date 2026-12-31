/-
# Finite tables of checked stack transfers

**`rpc14MachineTransfers_check`** checks every generated finite list of local
transfers and proves that every resulting signature has safe coefficient one.
This is uniform over the instruction list; acceptance is not a table-specific
host assumption. Nine normalized cells per active state retain missing-entry
halting behavior and provide concrete references for finite dispatch.

Not proved here. A transfer table alone does not provide polynomial clock
generation or complete word-machine execution.
-/
import TreeCalculus.ReflPolyMachineDispatch

namespace TreeCalculus
namespace Tree

def rpc14MachineTransfersDefs (acts : List (Option Rpc14WordMachineInstr)) : List RptDef :=
  acts.map (fun a => .plain (rpc14MachineTransferFO a))

def rpc14MachineTransfersSigs (acts : List (Option Rpc14WordMachineInstr)) : List RptSig :=
  (rptCheck (rpc14MachineTransfersDefs acts)).getD []

theorem rpc14MachineTransfers_aux (acts : List (Option Rpc14WordMachineInstr)) :
    ∀ sigs, ∃ rest,
      rptCheckAux sigs (rpc14MachineTransfersDefs acts) = some (sigs ++ rest) ∧
      rest.length = acts.length ∧ ∀ σ ∈ rest, σ.c = 1 := by
  induction acts with
  | nil => intro sigs; exact ⟨[], by simp [rpc14MachineTransfersDefs, rptCheckAux], rfl, by simp⟩
  | cons a acts ih =>
    intro sigs
    obtain ⟨σ, hσ, hc⟩ := rpc14MachineTransfer_defSig sigs a
    obtain ⟨rest, hr, hl, hall⟩ := ih (sigs ++ [σ])
    refine ⟨σ :: rest, ?_, by simp [hl], ?_⟩
    · simpa [rpc14MachineTransfersDefs, rptCheckAux, hσ, List.append_assoc] using hr
    · intro τ hτ
      simp only [List.mem_cons] at hτ
      rcases hτ with rfl | hτ
      · exact hc
      · exact hall τ hτ

theorem rpc14MachineTransfers_check (acts : List (Option Rpc14WordMachineInstr)) :
    rptCheck (rpc14MachineTransfersDefs acts) = some (rpc14MachineTransfersSigs acts) ∧
      (rpc14MachineTransfersSigs acts).length = acts.length ∧
      ∀ σ ∈ rpc14MachineTransfersSigs acts, σ.c = 1 := by
  obtain ⟨rest, hr, hl, hall⟩ := rpc14MachineTransfers_aux acts []
  simp only [List.nil_append] at hr
  have hs : rpc14MachineTransfersSigs acts = rest := by
    simp [rpc14MachineTransfersSigs, rptCheck, hr]
  rw [hs]
  exact ⟨hr, hl, hall⟩

theorem rpc14MachineTransfers_known (acts : List (Option Rpc14WordMachineInstr))
    (i : Nat) (hi : i < acts.length) :
    rpc14MachineKnown (rpc14MachineTransfersSigs acts) i := by
  obtain ⟨_, hl, hc⟩ := rpc14MachineTransfers_check acts
  have hi' : i < (rpc14MachineTransfersSigs acts).length := by omega
  have hs : (rpc14MachineTransfersSigs acts)[i]? =
      some ((rpc14MachineTransfersSigs acts)[i]) := by simp [hi']
  exact ⟨_, hs, hc _ (List.mem_of_getElem? hs)⟩

def rpc14MachineCells (table : List (List (Option Rpc14WordMachineInstr))) :
    List (Option Rpc14WordMachineInstr) :=
  table.flatMap (fun row => List.ofFn (fun k : Fin 9 => row[k.val]?.join))

def rpc14MachineActions (M : Rpc14WordMachine) : List (Option Rpc14WordMachineInstr) :=
  none :: rpc14MachineCells M.table

def rpc14MachineRefs (M : Rpc14WordMachine) : List (List Nat) :=
  (List.range M.table.length).map (fun q => (List.range 9).map (fun k => 1 + q * 9 + k))

theorem rpc14MachineCells_length (table : List (List (Option Rpc14WordMachineInstr))) :
    (rpc14MachineCells table).length = table.length * 9 := by
  induction table with
  | nil => rfl
  | cons row table ih =>
    simp [rpc14MachineCells] at ih ⊢
    omega

theorem rpc14MachineRefs_known (M : Rpc14WordMachine) :
    ∀ row ∈ rpc14MachineRefs M, ∀ k : Nat,
      rpc14MachineKnown (rpc14MachineTransfersSigs (rpc14MachineActions M))
        (row[k]?.getD 0) := by
  intro row hrow k
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hrow
  have hq' : q < M.table.length := List.mem_range.1 hq
  cases hk : ((List.range 9).map (fun j => 1 + q * 9 + j))[k]? with
  | none =>
    apply rpc14MachineTransfers_known
    simp [rpc14MachineActions]
  | some f =>
    have hm := List.mem_of_getElem? hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    have hj' : j < 9 := List.mem_range.1 hj
    simp only [Option.getD_some]
    apply rpc14MachineTransfers_known
    simp only [rpc14MachineActions, List.length_cons, rpc14MachineCells_length]
    omega

def rpc14MachineStepDefs (M : Rpc14WordMachine) : List RptDef :=
  rpc14MachineTransfersDefs (rpc14MachineActions M) ++ [.plain (rpc14MachineStepFO (rpc14MachineRefs M))]

def rpc14MachineStepSigs (M : Rpc14WordMachine) : List RptSig :=
  (rptCheck (rpc14MachineStepDefs M)).getD []

theorem rpc14MachineStep_checked (M : Rpc14WordMachine) :
    rptCheck (rpc14MachineStepDefs M) = some (rpc14MachineStepSigs M) ∧
      rpc14MachineKnown (rpc14MachineStepSigs M) (rpc14MachineActions M).length := by
  have h0 : rpc14MachineKnown (rpc14MachineTransfersSigs (rpc14MachineActions M)) 0 :=
    rpc14MachineTransfers_known _ 0 (by simp [rpc14MachineActions])
  obtain ⟨st, sz, ha⟩ := rpc14MachineStep_an _ _ h0 (rpc14MachineRefs_known M)
  let σ : RptSig := ⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 1⟩
  have hd : rptDefSig (rpc14MachineTransfersSigs (rpc14MachineActions M))
      (.plain (rpc14MachineStepFO (rpc14MachineRefs M))) = some σ := by
    simp [rptDefSig, ha, rptSplit, σ]
  obtain ⟨hb, hl, _⟩ := rpc14MachineTransfers_check (rpc14MachineActions M)
  have hc := rptCheckAux_append (rpc14MachineTransfersDefs (rpc14MachineActions M))
    (.plain (rpc14MachineStepFO (rpc14MachineRefs M))) []
    (rpc14MachineTransfersSigs (rpc14MachineActions M)) σ hb hd
  have hs : rpc14MachineStepSigs M = rpc14MachineTransfersSigs (rpc14MachineActions M) ++ [σ] := by
    simp [rpc14MachineStepSigs, rpc14MachineStepDefs, rptCheck, hc]
  rw [hs]
  refine ⟨hc, σ, ?_, rfl⟩
  rw [← hl]
  simp

theorem rpc14MachineCells_get (table : List (List (Option Rpc14WordMachineInstr))) :
    ∀ q k, q < table.length → k < 9 →
      (rpc14MachineCells table)[q * 9 + k]? = some (((table[q]?).getD [])[k]?.join) := by
  induction table with
  | nil => intro q k hq; simp at hq
  | cons row table ih =>
    intro q k hq hk
    cases q with
    | zero =>
      simp only [rpc14MachineCells, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem?_cons_zero, Option.getD_some]
      change ((List.ofFn (fun j : Fin 9 => row[j.val]?.join)) ++ rpc14MachineCells table)[k]? = _
      rw [List.getElem?_append_left (by simpa using hk)]
      exact (List.getElem?_ofFn (f := fun j : Fin 9 => row[j.val]?.join) (i := k)).trans
        (by simp only [hk, dite_true])
    | succ q =>
      simp only [rpc14MachineCells, List.flatMap_cons]
      change ((List.ofFn (fun j : Fin 9 => row[j.val]?.join)) ++ rpc14MachineCells table)[(q+1)*9+k]? = _
      rw [List.getElem?_append_right (by simp; omega)]
      have he : (q+1)*9+k-9 = q*9+k := by omega
      simpa only [List.length_ofFn, he, List.getElem?_cons_succ] using
        ih q k (by simpa using hq) hk

end Tree
end TreeCalculus
