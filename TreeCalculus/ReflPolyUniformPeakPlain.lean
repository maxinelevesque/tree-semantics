/-
# Intermediate soundness of checked plain definitions

**`rpu14PeakPlain_sound`** derives the computed full-body peak signature
from local analysis. It includes the literal original argument retained in
the compiler's environment and the entry inspection. The safe coefficient
is derived from the complete serialized environment, including its framing.

Not proved here. Structural folds and the global program induction are
separate obligations; no claim of a validated own-tier interpreter follows
from the plain-definition case alone.
-/
import TreeCalculus.ReflPolyUniformPeakTransfer

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14Plain_env (n s : Tree) :
    rptEnvOK [.sf,.nrm,.no] n.size [s,n,fork n s] := by
  refine ⟨rfl,?_⟩
  intro i t hi ht
  cases i with
  | zero => simp at hi
  | succ i =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at ht
      subst t
      exact Nat.le_refl _
    | succ i =>
      cases i with
      | zero => simp at hi
      | succ i => simp at hi

theorem rpu14PeakPlain_budget (p : Rpu14PeakSig) (n s : Tree) :
    rpu14PeakValue p n.size (encEnv [s,n,fork n s]).size=
      (RptPoly.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5)))).ev n.size+
      (2*p.safe)*s.size := by
  simp only [rpu14PeakValue,encEnv,size,RptPoly.ev,rptMulC_ev,
    Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm p.safe 2]
  omega

theorem rpu14PeakPlain_sound {P : List FO} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    (hσ : ∀ f σ, sigs[f]?=some σ → rptFnSem P f σ)
    (hτ : ∀ f p, peaks[f]?=some p → rpu14PeakSem P f p)
    {f : Nat} {e : FO} {p : Rpu14PeakSig}
    (hf : P[f]?=some ((RptDef.plain e).body f))
    (hp : rpu14PeakAn sigs peaks [.sf,.nrm,.no] e=some p) :
    rpu14PeakSem P f
      ⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩ := by
  refine ⟨_,hf,?_⟩
  intro n s r k w h
  cases h with
  | caseLeaf he hb =>
    cases he with
    | var hv => cases hv
  | caseStem he hb =>
    cases he with
    | var hv => cases hv
  | @caseFork env a e0 e1 e2 u v r k1 k2 w1 w2 he hb =>
    cases he with
    | var hv =>
      cases hv
      have hc := rpu14PeakAn_sound hσ hτ hp (rpu14Plain_env n s) hb
      have henv : (encEnv [fork n s]).size≤(encEnv [s,n,fork n s]).size := by
        simp only [encEnv,size];omega
      have hcvar := rpu14SourceCovered_mono
        (rpu14Covered_var (P:=P) (show [fork n s][0]?=some (fork n s) from rfl))
        (Nat.le_trans henv (rpu14BoundedRun_env hc))
      have hout := rpu14Covered_caseFork_at (a:=.leaf) (b:=.leaf) (gcRunC.var rfl) hb hcvar hc
      simpa only [RptDef.body,rpu14SourceCovered,rpu14PeakPlain_budget] using hout

end Tree
end TreeCalculus
