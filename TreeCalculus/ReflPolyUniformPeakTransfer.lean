/-
# Proof-independent coverage and shared-budget composition

**`rpu14SourceCovered_transfer`** transfers intermediate coverage between
actual runs of the same deterministic source expression, regardless of
proof or cost indices. **`rpu14Covered_call_at`** and the case rules compose
at one common budget, preserving the safe coefficient needed by folds.

Not proved here. These are structural trace lemmas; they supply no assumed
peak bound and do not replace the global checked-analysis induction.
-/
import TreeCalculus.ReflPolyUniformPeakExtract

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14SourceCovered_transfer {P env e r k w Q} (h : gcRunC P env e r k w)
    (hp : rpu14SourceCovered h Q) : ∀ {r' k' w'} (h' : gcRunC P env e r' k' w'),
    rpu14SourceCovered h' Q := by
  change Rpu14BoundedRun P Q env e r k w at hp
  clear h
  induction hp with
  | var hv he hr =>
    intro r' k' w' h'
    cases h' with
    | var hv' =>
      have hEq := Option.some.inj (hv.symm.trans hv')
      subst r'
      exact .var hv' he hr
  | leaf he hr =>
    intro r' k' w' h'
    cases h'
    exact .leaf he hr
  | stem he hr hp ih =>
    intro r' k' w' h'
    cases h' with
    | stem hc =>
      have hs := ih hc
      have hEq := Eval.det (gcSim (rpu14BoundedRun_erase hp)).eval (gcSim hc).eval
      cases hEq
      exact .stem he hr hs
  | fork he hr ha hb iha ihb =>
    intro r' k' w' h'
    cases h' with
    | fork ha' hb' =>
      have h1 := iha ha'
      have h2 := ihb hb'
      have he1 := Eval.det (gcSim (rpu14BoundedRun_erase ha)).eval (gcSim ha').eval
      have he2 := Eval.det (gcSim (rpu14BoundedRun_erase hb)).eval (gcSim hb').eval
      cases he1
      cases he2
      exact .fork he hr h1 h2
  | caseLeaf henv hr he hb ihe ihb =>
    intro r' k' w' h'
    cases h' with
    | caseLeaf he' hb' =>
      have h1 := ihe he'
      have h2 := ihb hb'
      exact .caseLeaf henv (rpu14BoundedRun_result h2) h1 h2
    | caseStem he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
    | caseFork he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
  | caseStem henv hr he hb ihe ihb =>
    intro r' k' w' h'
    cases h' with
    | caseLeaf he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
    | caseStem he' hb' =>
      have heq := Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
      cases heq
      have h1 := ihe he'
      have h2 := ihb hb'
      exact .caseStem henv (rpu14BoundedRun_result h2) h1 h2
    | caseFork he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
  | caseFork henv hr he hb ihe ihb =>
    intro r' k' w' h'
    cases h' with
    | caseLeaf he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
    | caseStem he' hb' => cases Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
    | caseFork he' hb' =>
      have heq := Eval.det (gcSim (rpu14BoundedRun_erase he)).eval (gcSim he').eval
      cases heq
      have h1 := ihe he'
      have h2 := ihb hb'
      exact .caseFork henv (rpu14BoundedRun_result h2) h1 h2
  | call henv hr ha hf hb iha ihb =>
    intro r' k' w' h'
    cases h' with
    | call ha' hf' hb' =>
      have heq := Eval.det (gcSim (rpu14BoundedRun_erase ha)).eval (gcSim ha').eval
      cases heq
      have hbeq := Option.some.inj (hf.symm.trans hf')
      cases hbeq
      have h1 := iha ha'
      have h2 := ihb hb'
      exact .call henv (rpu14BoundedRun_result h2) h1 hf' h2

theorem rpu14Covered_call_at {P env f e a body r k1 k2 w1 w2 Q}
    (ha : gcRunC P env e a k1 w1) (hf : P[f]?=some body)
    (hb : gcRunC P [a] body r k2 w2)
    (hpa : rpu14SourceCovered ha Q) (hpb : rpu14SourceCovered hb Q) :
    rpu14SourceCovered (gcRunC.call ha hf hb) Q :=
  .call (rpu14BoundedRun_env hpa) (rpu14BoundedRun_result hpb) hpa hf hpb

theorem rpu14Covered_fork_at {P env a b u v k1 k2 w1 w2 Q}
    (ha : gcRunC P env a u k1 w1) (hb : gcRunC P env b v k2 w2)
    (hpa : rpu14SourceCovered ha Q) (hpb : rpu14SourceCovered hb Q) (hr : (fork u v).size≤Q) :
    rpu14SourceCovered (gcRunC.fork ha hb) Q :=
  .fork (rpu14BoundedRun_env hpa) hr hpa hpb

theorem rpu14Covered_caseLeaf_at {P env e a b c r k1 k2 w1 w2 Q}
    (he : gcRunC P env e leaf k1 w1) (hb : gcRunC P env a r k2 w2)
    (hpe : rpu14SourceCovered he Q) (hpb : rpu14SourceCovered hb Q) :
    rpu14SourceCovered (gcRunC.caseLeaf (e1:=b) (e2:=c) he hb) Q :=
  .caseLeaf (rpu14BoundedRun_env hpe) (rpu14BoundedRun_result hpb) hpe hpb

theorem rpu14Covered_caseStem_at {P env e a b c u r k1 k2 w1 w2 Q}
    (he : gcRunC P env e (stem u) k1 w1) (hb : gcRunC P (u::env) b r k2 w2)
    (hpe : rpu14SourceCovered he Q) (hpb : rpu14SourceCovered hb Q) :
    rpu14SourceCovered (gcRunC.caseStem (e0:=a) (e2:=c) he hb) Q :=
  .caseStem (rpu14BoundedRun_env hpe) (rpu14BoundedRun_result hpb) hpe hpb

theorem rpu14Covered_caseFork_at {P env e a b c u v r k1 k2 w1 w2 Q}
    (he : gcRunC P env e (fork u v) k1 w1) (hb : gcRunC P (v::u::env) c r k2 w2)
    (hpe : rpu14SourceCovered he Q) (hpb : rpu14SourceCovered hb Q) :
    rpu14SourceCovered (gcRunC.caseFork (e0:=a) (e1:=b) he hb) Q :=
  .caseFork (rpu14BoundedRun_env hpe) (rpu14BoundedRun_result hpb) hpe hpb

end Tree
end TreeCalculus
