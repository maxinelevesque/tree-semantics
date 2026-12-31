/-
# Operational components inside the single assembled U_d

**`rpu14UCheck_run`** executes the actual relocated certificate traversal.
**`rpu14URoot_run`** executes exact root and input binding, and
**`rpu14UClock_run`** constructs its unary clock from the complete input.
**`rpu14UBackend_run`** executes the all-rule backend inside that same table.
Every interface below is a source Run of the literal assembled program.

Not proved here. Certificate soundness must still connect an accepted root
to the source-resource witness, and the resulting valid/default entry
behavior and uniform hierarchy are separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertUCode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14UProg (rules : List Rpu14Schema) (d : Nat) : List FO :=
  rptProg (rpu14UDefs rules d)

theorem rpu14UClock_extend (d : Nat) : rpc14MachineExtends rpu14FullDefs (rpu14ClockDefs d) := by
  induction d with
  | zero => exact ⟨_,rfl⟩
  | succ d ih =>
    apply rpc14MachineExtends_trans ih
    refine ⟨[.plain (rpc14MachineClockGFO ((rpu14ClockDefs d).length-1)),
      .fold (rpu14ClockDefs d).length (rpu14ClockDefs d).length (rpu14ClockDefs d).length .keep .keep .keep,
      .plain (rpc14MachineClockWrapFO ((rpu14ClockDefs d).length+1))],?_⟩
    simp only [rpu14ClockDefs,rpc14MachineClockMore,List.append_assoc,List.cons_append,List.nil_append]

theorem rpu14U_from_clock {d : Nat} (rules : List Rpu14Schema)
    {env e r} (h : Run (rptProg (rpu14ClockDefs d)) env e r) :
    Run (rpu14UProg rules d) env e r :=
  rpc14MachineRun_prefix [.plain (rpu14UBodyAt d 1)]
    (rpc14MachineRun_prefix (rpu14RelocDefs (rpu14UBase d)
      (rpu14CertDefs (rpu14Schemas_pred rules))) h)

theorem rpu14U_from_full (rules : List Rpu14Schema) (d : Nat)
    {env e r} (h : Run rpu14FullProg env e r) : Run (rpu14UProg rules d) env e r :=
  rpu14U_from_clock rules (rpc14MachineRun_extends (rpu14UClock_extend d) h)

theorem rpu14U_component_run (rules : List Rpu14Schema) (d : Nat)
    {env e r} (h : Run (rpu14CertProg (rpu14Schemas_pred rules)) env e r) :
    Run (rpu14UProg rules d) env (rpu14RelocFO (rpu14UBase d) e) r :=
  rpc14MachineRun_prefix [.plain (rpu14UBodyAt d 1)]
    (rpu14RelocProgram_run h (rpu14ClockDefs d))

theorem rpu14U_component_lookup (rules : List Rpu14Schema) (d : Nat)
    {f e} (h : (rpu14CertProg (rpu14Schemas_pred rules))[f]?=some e) :
    (rpu14UProg rules d)[rpu14UBase d+f]?=some (rpu14RelocFO (rpu14UBase d) e) := by
  apply rpc14MachineProg_prefix
  rw [rpu14UCore]
  unfold rpu14UBase
  rw [rpu14Reloc_prog]
  have hlen : (rptProg (rpu14ClockDefs d)).length=(rpu14ClockDefs d).length := rptProgAux_length _ 0
  change (rptProg (rpu14CertDefs (rpu14Schemas_pred rules)))[f]?=some e at h
  rw [←hlen,rpu14Reloc_get,List.getElem?_map,h]
  rfl

theorem rpu14U_terms (rules : List Rpu14Schema) (d : Nat) (t : Rpu14CertTerm)
    {env i n} (hv : env[i]?=some n) :
    Run (rpu14UProg rules d) env (t.code (rpu14UBase d+15) i) (t.value n) :=
  rpu14CertTerm_run (rpu14U_component_lookup rules d (rpu14CertDecode_lookup _))
    (fun word => rpu14U_component_run rules d (rpu14CertDecode_run _ word)) t hv

theorem rpu14U_preds (rules : List Rpu14Schema) (d : Nat) (p : Rpu14CertPred)
    {env i n} (hv : env[i]?=some n) :
    Run (rpu14UProg rules d) env (p.code (rpu14UBase d+7) (rpu14UBase d+15) i)
      (rptB (p.value n)) :=
  rpu14CertPred_run (rpu14U_component_lookup rules d (rpu14CertEq_lookup _))
    (rpu14U_component_lookup rules d (rpu14CertDecode_lookup _))
    (fun x y => rpu14U_component_run rules d (rpu14CertEq_run _ x y))
    (fun word => rpu14U_component_run rules d (rpu14CertDecode_run _ word)) p hv

theorem rpu14UField_value (j : Nat) (n : Tree) :
    (rpu14UField j).value n=rpu14FrameAt j n :=
  rpu14FrameTermAt_value j .input n

theorem rpu14UCheck_run (rules : List Rpu14Schema) (d : Nat) {env i n}
    (hv : env[i]?=some n) : Run (rpu14UProg rules d) env (rpu14UCheckFO d i)
      (rptB (rpu14CertAllValue (rpu14Schemas_pred rules) (rpu14FrameAt 0 n) (rpu14FrameAt 0 n))) := by
  have hl := rpu14U_component_lookup rules d
    (rptProg_get (show (rpu14CertDefs (rpu14Schemas_pred rules))[18]?=
      some (.plain rpu14CertEntryFO) from rfl))
  have he := rpu14U_component_run rules d
    (rpu14CertAll_entry (rpu14Schemas_pred rules) (rpu14FrameAt 0 n) leaf)
  exact .call (.fork (by simpa only [rpu14UField_value] using rpu14U_terms rules d (rpu14UField 0) hv) .leaf) hl he

theorem rpu14URoot_run (rules : List Rpu14Schema) (d : Nat) {env i n}
    (hv : env[i]?=some n) : Run (rpu14UProg rules d) env
      ((rpu14URootPred d).code (rpu14UBase d+7) (rpu14UBase d+15) i)
      (rptB ((rpu14URootPred d).value n)) := rpu14U_preds rules d _ hv

def rpu14UClockValue (d : Nat) (n : Tree) : Nat :=
  rpu14ClockCoefficient (fork n (rpu14FrameAt 3 n))*(fork n (rpu14FrameAt 3 n)).size^d

theorem rpu14UClock_run (rules : List Rpu14Schema) (d : Nat) {env i n}
    (hv : env[i]?=some n) : Run (rpu14UProg rules d) env (rpu14UClockFO d i)
      (num (rpu14UClockValue d n)) := by
  have h := rpu14U_from_clock rules
    (rpu14Clock_unary_spec d (fork n (rpu14FrameAt 3 n)) leaf)
  have hc : Run (rpu14UProg rules d) [fork (fork n (rpu14FrameAt 3 n)) leaf]
      (.call (rpu14ClockEntry d) (.var 0)) (num (rpu14UClockValue d n)) := by
    simpa only [rpu14UClockValue,rptStems_num] using h
  apply rpc14MachineApply_run hc
  exact .fork (.fork (.var hv)
    (by simpa only [rpu14UField_value] using rpu14U_terms rules d (rpu14UField 3) hv)) .leaf

theorem rpu14UBackend_run (rules : List Rpu14Schema) (d : Nat) {env i n r k}
    (hv : env[i]?=some n)
    (h : Rpu14Bounded (rpu14UClockValue d n) (rpu14FrameAt 4 n)
      (fork (rpu14FrameAt 5 n) leaf) r k) (hk : k≤rpu14UClockValue d n) :
    Run (rpu14UProg rules d) env (rpu14UBackendFO d i) r := by
  have hr := rpu14U_from_full rules d (rpu14FullOut_run h hk leaf)
  have hf : (rpu14UProg rules d)[9]?=some ((RptDef.plain rpu14FullOutFO).body 9) := by
    apply rpc14MachineProg_prefix
    apply rpc14MachineProg_prefix
    exact rpc14MachineProg_extends (rpu14UClock_extend d) rfl
  exact .call (.fork (.fork (rpu14UClock_run rules d hv)
    (.fork (rpu14UClock_run rules d hv)
      (.fork (by simpa only [rpu14UField_value] using rpu14U_terms rules d (rpu14UField 4) hv)
        (.fork (by simpa only [rpu14UField_value] using rpu14U_terms rules d (rpu14UField 5) hv) .leaf)))) .leaf) hf hr

end Tree
end TreeCalculus
