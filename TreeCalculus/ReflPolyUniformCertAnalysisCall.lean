/-
# Authenticated foreign-call analysis in the finite certificate theory

**`rpu14AnCall_rule_sound`** proves the original call rule against rptAn.
It recovers the actual earlier-table signature, both typed child analyses,
the zero normal-input coefficient test and the exact scalar operations.
No foreign signature or computed coefficient is trusted as a free annotation.

Not proved here. Both case branches and canonical all-expression analysis,
peak/compiler/resource certificates and full all-source admission remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisCore
import TreeCalculus.ReflPolyUniformCertPolyOps

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Lookup_encoded {α : Type} (encode : α → Tree) (xs : List α) (i : Nat) (out : Tree)
    (h : Rpu14Lookup (rpu14FrameList (xs.map encode)) (num i) out) :
    ∃ x, xs[i]?=some x ∧ out=encode x := by
  have hh := (rpu14Lookup_frame _ _ _).mp h
  rw [List.getElem?_map] at hh
  cases hx : xs[i]? with
  | none => simp only [hx,Option.map_none] at hh;cases hh
  | some x =>
    simp only [hx,Option.map_some,Option.some.injEq] at hh
    exact ⟨x,rfl,hh.symm⟩

theorem rpu14RptB_true {b : Bool} (h : rptB b=stem leaf) : b=true := by
  cases b with
  | false => cases h
  | true => rfl

theorem rpu14SigCode_fields {a b c : Tree} {σ : RptSig}
    (h : rpu14FrameList [a,b,c]=rpu14SigCode σ) :
    a=rpu14PolyCode σ.st ∧ b=rpu14PolyCode σ.sz ∧ c=num σ.c :=
  ⟨congrArg (rpu14FrameAt 0) h,congrArg (rpu14FrameAt 1) h,congrArg (rpu14FrameAt 2) h⟩

theorem rpu14AnCall_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hl : ∀ xs i y, S (rpu14Claim 18 [xs,i] y) ↔ Rpu14Lookup xs i y)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hv : ∀ k a out, S (rpu14Claim 12 [k,a] out) ↔ rpu14VectorSmul k a=out) :
    rpu14AnCallRule.Sound S := by
  intro ρ hp
  have hs := hp (rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PatternFrame [.var 5,.var 6,.var 7]))
    (by simp [rpu14AnCallRule])
  have hn := rpu14An_premise han hp (.var 0) (.var 1) (.var 3) (.var 8) (.var 9) (.var 10)
    (by simp [rpu14AnCallRule])
  have ha := rpu14An_premise han hp (.var 0) (.var 1) (.var 4) (.var 11) (.var 12) (.var 13)
    (by simp [rpu14AnCallRule])
  have hzero := hp (rpu14ClaimPattern 20 [.var 10] (.stem .leaf)) (by simp [rpu14AnCallRule])
  have hmul := hp (rpu14ClaimPattern 26 [.var 7,.var 12] (.var 14)) (by simp [rpu14AnCallRule])
  have hvec := hp (rpu14ClaimPattern 12 [.var 7,.var 13] (.var 15)) (by simp [rpu14AnCallRule])
  simp only [rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hs hzero hmul hvec
  simp only [Rpu14Pattern.value] at hn ha
  simp only [rpu14AnCallRule,rpu14AnPattern_value,Rpu14Pattern.value]
  apply (han _ _ _ _).mpr
  intro ss ks e hss hΓ he
  obtain ⟨f,arg,rfl,hf,harg⟩ := rpu14FoCode_call_shape he
  simp only [Rpu14Pattern.value] at hf harg
  obtain ⟨en,es,rfl,hen,hes⟩ := rpu14FoCode_fork_shape harg
  simp only [Rpu14Pattern.value] at hen hes
  have hlookup := (hl _ _ _).mp hs
  rw [hss,hf] at hlookup
  obtain ⟨σ,hσ,hσcode⟩ := rpu14Lookup_encoded rpu14SigCode ss f _ hlookup
  have hsf := rpu14SigCode_fields hσcode
  obtain ⟨sn,zn,cn,han,hon⟩ := hn ss ks en hss hΓ hen
  obtain ⟨sa,za,ca,haa,hoa⟩ := ha ss ks es hss hΓ hes
  have hnf := rpu14AnCode_fields hon
  have haf := rpu14AnCode_fields hoa
  have hze := (hz _ _).mp hzero
  rw [hnf.2.2,rpu14VectorZero_code] at hze
  have hcn := rpu14RptB_true hze
  have hme := (hm _ _ _).mp hmul
  rw [hsf.2.2,haf.2.1,rpu14PolyMulC_code] at hme
  have hve := (hv _ _ _).mp hvec
  rw [hsf.2.2,haf.2.2,rpu14VectorSmul_code] at hve
  refine ⟨.add (.add (.add sn sa) (.c 2)) (.comp σ.st zn),
    .add (.comp σ.sz zn) (rptMulC σ.c za),rptVSmul σ.c ca,
    by simp only [rptAn,hσ,han,haa,hcn,ite_true],?_⟩
  simp only [rpu14PAdd,rpu14PComp,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [hnf.1,haf.1,hsf.1,hnf.2.1,hsf.2.1,←hme,←hve]
  rfl

end Tree
end TreeCalculus
