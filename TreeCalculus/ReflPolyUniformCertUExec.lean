/-
# Actual valid and invalid executions of the assembled interpreter

**`rpu14U_valid_eval`** proves exact literal compiled-entry output for every
descriptor accepted by the concrete runtime validator. **`rpu14U_invalid_eval`**
proves leaf default in that same tree when its executable admission rejects.
**`rpu14U_valid_iff`** identifies its output with the named source entry on
all admitted inputs. No evaluator result is passed to the running program.

Not proved here. The current grammar admits two source tables. All-source
canonical descriptors, a closed degree expression and fresh compatible
strictness remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertUAdmission

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14UBody_valid_run (rules : List Rpu14Schema) (d : Nat) {env i n r k}
    (hv : env[i]?=some n) (ha : rpu14UAccept rules d n=true)
    (hb : Rpu14Bounded (rpu14UClockValue d n) (rpu14FrameAt 4 n)
      (fork (rpu14FrameAt 5 n) leaf) r k) (hk : k≤rpu14UClockValue d n) :
    Run (rpu14UProg rules d) env (rpu14UBodyAt d i) r := by
  have hh := Bool.and_eq_true_iff.mp ha
  have hc := rpu14UCheck_run rules d hv
  rw [hh.1] at hc
  have hi1 : (leaf::env)[i+1]?=some n := by simpa using hv
  have hp := rpu14URoot_run rules d hi1
  rw [hh.2] at hp
  have hi2 : (leaf::leaf::env)[i+2]?=some n := by simpa using hv
  exact .caseStem hc (.caseStem hp (rpu14UBackend_run rules d hi2 hb hk))

theorem rpu14UBody_invalid_run (rules : List Rpu14Schema) (d : Nat) {env i n}
    (hv : env[i]?=some n) (ha : rpu14UAccept rules d n=false) :
    Run (rpu14UProg rules d) env (rpu14UBodyAt d i) leaf := by
  have hc := rpu14UCheck_run rules d hv
  cases hcheck : rpu14CertAllValue (rpu14Schemas_pred rules) (rpu14FrameAt 0 n) (rpu14FrameAt 0 n) with
  | false =>
    rw [hcheck] at hc
    exact .caseLeaf hc .leaf
  | true =>
    have hroot : (rpu14URootPred d).value n=false := by
      simpa only [rpu14UAccept,hcheck,Bool.true_and] using ha
    rw [hcheck] at hc
    have hp := rpu14URoot_run rules d
      (env:=leaf::env) (i:=i+1) (n:=n) (by simpa using hv)
    rw [hroot] at hp
    exact .caseStem hc (.caseLeaf hp .leaf)

theorem rpu14U_entry_lookup (rules : List Rpu14Schema) (d : Nat) :
    (rpu14UDefs rules d)[rpu14UEntry rules d]?=some (.plain (rpu14UBodyAt d 1)) := by
  unfold rpu14UDefs rpu14UEntry
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self,List.getElem?_cons_zero]

theorem rpu14U_valid_eval {d : Nat} {n : Tree}
    (ha : rpu14UAccept rpu14VerticalRules d n=true) (s : Tree) :
    ∃ r, Eval (rpu14UTree rpu14VerticalRules d) (fork n s) r ∧
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r ∧
      r.size≤rpu14UClockValue d n := by
  obtain ⟨r,k,hb,hk,he,hz⟩ := rpu14U_admitted_bound ha
  have hbody := rpu14UBody_valid_run rpu14VerticalRules d
    (env:=[s,n,fork n s]) (i:=1) rfl ha hb hk
  refine ⟨r,?_,he,hz⟩
  apply (rpt_eval_iff (rpu14U_analysis rpu14VerticalRules d).1
    (rpu14U_entry_lookup rpu14VerticalRules d) _ _).1
  exact .caseFork (.var rfl) hbody

theorem rpu14U_invalid_eval (rules : List Rpu14Schema) (d : Nat) {n : Tree}
    (ha : rpu14UAccept rules d n=false) (s : Tree) :
    Eval (rpu14UTree rules d) (fork n s) leaf := by
  have hbody := rpu14UBody_invalid_run rules d (env:=[s,n,fork n s]) (i:=1) rfl ha
  apply (rpt_eval_iff (rpu14U_analysis rules d).1 (rpu14U_entry_lookup rules d) _ _).1
  exact .caseFork (.var rfl) hbody

theorem rpu14U_valid_iff {d : Nat} {n : Tree}
    (ha : rpu14UAccept rpu14VerticalRules d n=true) (s r : Tree) :
    Eval (rpu14UTree rpu14VerticalRules d) (fork n s) r ↔
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r := by
  obtain ⟨r0,hu,hf,hz⟩ := rpu14U_valid_eval ha s
  constructor
  · intro h
    have he := h.det hu
    exact he.symm ▸ hf
  · intro h
    have he := h.det hf
    exact he.symm ▸ hu

end Tree
end TreeCalculus
