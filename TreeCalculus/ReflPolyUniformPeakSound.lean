/-
# Local soundness rules for intermediate-value analysis

**`rpu14Covered_stem`** and **`rpu14Covered_fork`** bound complete source
subderivations, including every retained environment. **`rpu14Covered_call`**
composes the actual argument and function-body derivations. These rules
preserve literal source traces used by the compiled-copy theorem.

Not proved here. The full computed-analysis induction, especially safe
case binding and accumulated folds, remains necessary before descriptor
validation may use the computed peak polynomials.
-/
import TreeCalculus.ReflPolyUniformPeak

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem rpu14EncEnv_positive (env : List Tree) : 1≤(encEnv env).size := by
  cases env <;> simp only [encEnv,size] <;> omega

theorem rpu14EncEnv_lookup : ∀ (env : List Tree) (i : Nat) (t : Tree),
    env[i]?=some t → t.size≤(encEnv env).size
  | [],i,t,h => by cases h
  | u::env,0,t,h => by cases h;simp only [encEnv,size];omega
  | u::env,i+1,t,h => by
    have ih := rpu14EncEnv_lookup env i t h
    simp only [encEnv,size]
    omega

theorem rpu14Covered_var {P env i t} (h : env[i]?=some t) :
    rpu14SourceCovered (gcRunC.var (P:=P) h) (encEnv env).size :=
  .var h (Nat.le_refl _) (rpu14EncEnv_lookup env i t h)

theorem rpu14Covered_leaf (P : List FO) (env : List Tree) :
    rpu14SourceCovered (gcRunC.leaf (P:=P) (env:=env)) (encEnv env).size :=
  .leaf (Nat.le_refl _) (rpu14EncEnv_positive env)

theorem rpu14Covered_stem {P env e t k w Q} (h : gcRunC P env e t k w)
    (hp : rpu14SourceCovered h Q) : rpu14SourceCovered (gcRunC.stem h) (Q+1) := by
  have hc := rpu14SourceCovered_mono hp (show Q≤Q+1 by omega)
  exact .stem (rpu14BoundedRun_env hc)
    (by have hh:=rpu14BoundedRun_result hp;simp only [size];omega) hc

theorem rpu14Covered_fork {P env e1 e2 t1 t2 k1 k2 w1 w2 Q1 Q2}
    (h1 : gcRunC P env e1 t1 k1 w1) (h2 : gcRunC P env e2 t2 k2 w2)
    (hp1 : rpu14SourceCovered h1 Q1) (hp2 : rpu14SourceCovered h2 Q2) :
    rpu14SourceCovered (gcRunC.fork h1 h2) (Q1+Q2+1) := by
  have hp := rpu14SourceCovered_mono hp1 (show Q1≤Q1+Q2+1 by omega)
  have hq := rpu14SourceCovered_mono hp2 (show Q2≤Q1+Q2+1 by omega)
  exact .fork (rpu14BoundedRun_env hp)
    (by have hu:=rpu14BoundedRun_result hp1;have hv:=rpu14BoundedRun_result hp2;simp only [size];omega) hp hq

theorem rpu14Covered_call {P env f e a body r k1 k2 w1 w2 Q1 Q2}
    (ha : gcRunC P env e a k1 w1) (hf : P[f]?=some body)
    (hb : gcRunC P [a] body r k2 w2)
    (hpa : rpu14SourceCovered ha Q1) (hpb : rpu14SourceCovered hb Q2) :
    rpu14SourceCovered (gcRunC.call ha hf hb) (Q1+Q2) := by
  have hp := rpu14SourceCovered_mono hpa (show Q1≤Q1+Q2 by omega)
  have hq := rpu14SourceCovered_mono hpb (show Q2≤Q1+Q2 by omega)
  exact .call (rpu14BoundedRun_env hp) (rpu14BoundedRun_result hq) hp hf hq

theorem rpu14Covered_caseLeaf {P env e e0 e1 e2 r k1 k2 w1 w2 Q1 Q2}
    (he : gcRunC P env e leaf k1 w1) (hb : gcRunC P env e0 r k2 w2)
    (hpe : rpu14SourceCovered he Q1) (hpb : rpu14SourceCovered hb Q2) :
    rpu14SourceCovered (gcRunC.caseLeaf (e1:=e1) (e2:=e2) he hb) (Q1+Q2) := by
  have hp := rpu14SourceCovered_mono hpe (show Q1≤Q1+Q2 by omega)
  have hq := rpu14SourceCovered_mono hpb (show Q2≤Q1+Q2 by omega)
  exact .caseLeaf (rpu14BoundedRun_env hp) (rpu14BoundedRun_result hq) hp hq

theorem rpu14Covered_caseStem {P env e e0 e1 e2 u r k1 k2 w1 w2 Q1 Q2}
    (he : gcRunC P env e (stem u) k1 w1) (hb : gcRunC P (u::env) e1 r k2 w2)
    (hpe : rpu14SourceCovered he Q1) (hpb : rpu14SourceCovered hb Q2) :
    rpu14SourceCovered (gcRunC.caseStem (e0:=e0) (e2:=e2) he hb) (Q1+Q2) := by
  have hp := rpu14SourceCovered_mono hpe (show Q1≤Q1+Q2 by omega)
  have hq := rpu14SourceCovered_mono hpb (show Q2≤Q1+Q2 by omega)
  exact .caseStem (rpu14BoundedRun_env hp) (rpu14BoundedRun_result hq) hp hq

theorem rpu14Covered_caseFork {P env e e0 e1 e2 u v r k1 k2 w1 w2 Q1 Q2}
    (he : gcRunC P env e (fork u v) k1 w1) (hb : gcRunC P (v::u::env) e2 r k2 w2)
    (hpe : rpu14SourceCovered he Q1) (hpb : rpu14SourceCovered hb Q2) :
    rpu14SourceCovered (gcRunC.caseFork (e0:=e0) (e1:=e1) he hb) (Q1+Q2) := by
  have hp := rpu14SourceCovered_mono hpe (show Q1≤Q1+Q2 by omega)
  have hq := rpu14SourceCovered_mono hpb (show Q2≤Q1+Q2 by omega)
  exact .caseFork (rpu14BoundedRun_env hp) (rpu14BoundedRun_result hq) hp hq

theorem rpu14Peak_stem_budget (p : Rpu14PeakSig) (N E : Nat) :
    p.normal.ev N+p.safe*E+1=(RptPoly.add p.normal (.c 1)).ev N+p.safe*E := by
  simp only [RptPoly.ev];omega

theorem rpu14Peak_fork_budget (p q : Rpu14PeakSig) (N E : Nat) :
    (p.normal.ev N+p.safe*E)+(q.normal.ev N+q.safe*E)+1=
      (RptPoly.add (.add p.normal q.normal) (.c 1)).ev N+(p.safe+q.safe)*E := by
  simp only [RptPoly.ev,Nat.add_mul];omega

end Tree
end TreeCalculus
