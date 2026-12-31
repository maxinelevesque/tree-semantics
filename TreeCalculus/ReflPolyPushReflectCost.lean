/-
# Exact operational composition ledger for descriptor production and U

`rppReflect_compose_cost` joins actual component executions in the same
compiled source table. Its rule count is producer cost + interpreter cost +
the literal interpreter entry index + 163. This is an equality of executed
tree-rule counts, not a comparison between unrelated asymptotic upper bounds.
The upper bound includes the full emitted certificate, unary allowance,
source and compiled code before the actual runtime input is added.

Not proved here. Host certificate assembly, physical time, allocation and
live heap are not priced. This is a fixed-source family; the machine, its
clock exponent and its certificate are not changing runtime inputs.
-/
import TreeCalculus.ReflPolyPushReflect
import TreeCalculus.ReflPolyMachineReverse

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem rppRunC_append {P Q : List FO} {env : List Tree} {e : FO} {r : Tree} {k w : Nat}
    (h : gcRunC P env e r k w) : gcRunC (P ++ Q) env e r k w := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ie ib => exact .caseLeaf ie ib
  | caseStem _ _ ie ib => exact .caseStem ie ib
  | caseFork _ _ ie ib => exact .caseFork ie ib
  | call _ hf _ ie ib =>
    have hi := (List.getElem?_eq_some_iff.mp hf).1
    exact .call ie (by rw [List.getElem?_append_left hi]; exact hf) ib

theorem rppRunC_source_append {ds : List RptDef} (more : List RptDef)
    {env : List Tree} {e : FO} {r : Tree} {k w : Nat}
    (h : gcRunC (rptProg ds) env e r k w) :
    gcRunC (rptProg (ds ++ more)) env e r k w := by
  rw [rptProg, rpc14MachineProg_append]
  exact rppRunC_append h

theorem rppReflect_trace (fields : List Tree) (d : Nat) (x s r : Tree) {ku wu : Nat}
    (hu : gcRunC (rptProg (rpu14UDefs rpu14AllRules d)) [fork (rppEmitValue fields x) leaf]
      ((RptDef.plain (rpu14UBodyAt d 1)).body (rpu14UEntry rpu14AllRules d)) r ku wu) :
    gcRunC (rptProg (rppReflectDefs fields d)) [fork x s]
      ((RptDef.plain (rppReflectFO fields d)).body (rppReflectEntry d)) r
      (rppEmitMass fields + ku + 6) (rppEmitWeight fields + wu + rpu14UEntry rpu14AllRules d + 623) := by
  have hu' := rppRunC_source_append [.plain (rppReflectFO fields d)] hu
  have hf := rpc14MachineProg_prefix [.plain (rppReflectFO fields d)]
    (rptProg_get (rpu14U_entry_lookup rpu14AllRules d))
  have ha := gcRunC.fork (rppEmit_trace (rptProg (rppReflectDefs fields d))
    [s, x, fork x s] fields x rfl) gcRunC.leaf
  have hc := gcRunC.call ha hf hu'
  have hb := gcRunC.caseFork (e0 := FO.leaf) (e1 := FO.leaf)
    (gcRunC.var (show [fork x s][0]? = some (fork x s) from rfl)) hc
  exact rppRunC_cast hb (by omega) (by omega)

/-- Actual component costs compose with this exact fixed dispatch overhead. -/
theorem rppReflect_compose_cost (fields : List Tree) (d : Nat) (x s : Tree) :
    ∃ r mp mu m,
      EvalC (fxEntry (rptProg (rppEmitDefs fields)) 0) (fork x s) (rppEmitValue fields x) mp ∧
      EvalC (rpu14Uniform d) (fork (rppEmitValue fields x) leaf) r mu ∧
      EvalC (rppReflectTree fields d) (fork x s) r m ∧
      m = mp + mu + rpu14UEntry rpu14AllRules d + 163 ∧
      mp ≤ 17 * rppEmitMass fields + 475 ∧
      mu ≤ rpu14UC rpu14AllRules d * (rppEmitMass fields + x.size + 1) ^ rpu14Uq rpu14AllRules d + 18 ∧
      m ≤ 17 * rppEmitMass fields +
        rpu14UC rpu14AllRules d * (rppEmitMass fields + x.size + 1) ^ rpu14Uq rpu14AllRules d +
        rpu14UEntry rpu14AllRules d + 656 := by
  obtain ⟨r, mu, heu, hmu⟩ := rpu14U_runtime rpu14AllRules d (rppEmitValue fields x) leaf
  have hrun := (rpt_eval_iff (rpu14U_analysis rpu14AllRules d).1
    (rpu14U_entry_lookup rpu14AllRules d) (fork (rppEmitValue fields x) leaf) r).2 heu.eval
  obtain ⟨ku, wu, hu⟩ := gcRunC_of_run hrun
  have heu' := TreeCalculus.Gat.gcEntry_sim (rptProg_get (rpu14U_entry_lookup rpu14AllRules d)) hu
  have hecost := heu'.det heu
  have hmu' : wu + 18 ≤ rpu14UC rpu14AllRules d *
      (rppEmitMass fields + x.size + 1) ^ rpu14Uq rpu14AllRules d + 18 := by
    rw [hecost.2]
    simpa only [rppEmit_value_size] using hmu
  have htrace := rppReflect_trace fields d x s r hu
  have he := TreeCalculus.Gat.gcEntry_sim (rptProg_get (rppReflect_body_lookup fields d)) htrace
  have hp := (rppEmit_price fields).2
  refine ⟨r, rppEmitWeight fields + 460, wu + 18,
    rppEmitWeight fields + wu + rpu14UEntry rpu14AllRules d + 641,
    rppEmit_cost fields x s, heu', ?_, ?_, hp, hmu', ?_⟩
  · simpa only [rppReflectTree, Nat.add_assoc, Nat.reduceAdd] using he
  · omega
  · omega

/-- Sound for every source derivation, including all retained environments. -/
theorem rppReflect_peak_sem (fields : List Tree) (d : Nat) :
    rpu14PeakSem (rptProg (rppReflectDefs fields d)) (rppReflectEntry d) (rppReflectPeak fields d) :=
  rpu14PeakCheck_sound (rppReflect_checked fields d).1 (rppReflect_checked fields d).2.1
    (rppReflectEntry d) (rppReflectPeak fields d) (rppReflect_checked fields d).2.2.2.1

theorem rppMachine_reflect_cost (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w v : List Bool) (hv : rpc14MachineWordEval M w v) (s : Tree) :
    ∃ m, EvalC (rppMachineReflectTree M C d) (fork (rpcEncode w leaf) s) (rpcEncode v leaf) m ∧
      m ≤ 17 * rppMachineMass M C d +
        rpu14UC rpu14AllRules (rppMachineGrade M C d) *
          (rppMachineMass M C d + (rpcEncode w leaf).size + 1) ^
            rpu14Uq rpu14AllRules (rppMachineGrade M C d) +
        rpu14UEntry rpu14AllRules (rppMachineGrade M C d) + 656 := by
  obtain ⟨r, mp, mu, m, hp, hu, hr, heq, hmp, hmu, hm⟩ :=
    rppReflect_compose_cost (rppMachineFields M C d) (rppMachineGrade M C d) (rpcEncode w leaf) s
  have he := hr.eval.det (rppMachine_reflect_word M C d h w v hv s)
  subst r
  exact ⟨m, hr, hm⟩

/-- Nonvacuous operational witness: the generated producer and actual U run
the baseline two-way reversal machine on every word, in the same table. -/
theorem rppMachine_reflect_reversal (w : List Bool) (s : Tree) :
    Eval (rppMachineReflectTree rpc14MachineReverse 4 1)
      (fork (rpcEncode w leaf) s) (rpcEncode w.reverse leaf) :=
  rppMachine_reflect_word rpc14MachineReverse 4 1 rpc14MachineReverse_halts w w.reverse
    (rpc14MachineReverse_eval w) s

end Tree
end TreeCalculus
