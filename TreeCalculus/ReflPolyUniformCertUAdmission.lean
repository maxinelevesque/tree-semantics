/-
# Exact root admission and the complete-input clock comparison

**`rpu14U_admission_sound`** connects the executable eight-rule admission
verdict to an actual checked source, peak analysis, literal compiled entry
and resource witness. **`rpu14U_admitted_bound`** derives the all-rule copying
and step bounds at precisely the clock constructed from the complete input.
The unary allowance and certificate framing are charged as normal data.

Not proved here. Canonical admission for all original accepted tables and
the fresh padded-code hierarchy remain separate obligations; the concrete
eight-rule theory here admits the two stated copying/folding sources.
-/
import TreeCalculus.ReflPolyUniformCertUComponents

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14UAccept (rules : List Rpu14Schema) (d : Nat) (n : Tree) : Bool :=
  rpu14CertAllValue (rpu14Schemas_pred rules) (rpu14FrameAt 0 n) (rpu14FrameAt 0 n) &&
    (rpu14URootPred d).value n

theorem rpu14UFrame_value (n : Tree) :
    (rpu14FrameTerm ((List.range 6).map rpu14UField)).value n=
      rpu14FrameList ((List.range 6).map (fun i => rpu14FrameAt i n)) := by
  rw [rpu14FrameTerm_value,List.map_map]
  congr 1

theorem rpu14UClaim_value (d : Nat) (n : Tree) :
    (rpu14UClaimTerm d).value n=rpu14Claim 35
      [rpu14FrameAt 1 n,rpu14FrameAt 2 n,num d,rpu14FrameAt 3 n,rpu14FrameAt 4 n] (stem leaf) := by
  simp only [rpu14UClaimTerm,Rpu14CertTerm.value,rpu14FrameTerm_value,List.map_cons,List.map_nil,
    rpu14UField_value,rpu14Claim]

theorem rpu14URoot_binding (d : Nat) (n : Tree) : (rpu14URootPred d).value n=true ↔
    n=rpu14FrameList ((List.range 6).map (fun i => rpu14FrameAt i n)) ∧
    (∃ payload, rpu14FrameAt 0 n=fork rpu14ProofMarker payload) ∧
    rpu14CertLabel (rpu14FrameAt 0 n)=rpu14Claim 35
      [rpu14FrameAt 1 n,rpu14FrameAt 2 n,num d,rpu14FrameAt 3 n,rpu14FrameAt 4 n] (stem leaf) := by
  constructor
  · intro h
    have hall := (rpu14PredAll_true _ n).mp h
    have hf := hall (.equal .input (rpu14FrameTerm ((List.range 6).map rpu14UField))) (by simp)
    have hn := hall (rpu14CertIsNode (rpu14UField 0)) (by simp)
    have hl := hall (.equal (rpu14CertConclusionTerm (rpu14UField 0)) (rpu14UClaimTerm d)) (by simp)
    have hf' := of_decide_eq_true hf
    have hl' := of_decide_eq_true hl
    refine ⟨?_,?_,?_⟩
    · simpa only [Rpu14CertTerm.value,rpu14UFrame_value] using hf'
    · simpa only [rpu14UField_value] using (rpu14CertIsNode_true _ _).mp hn
    · simpa only [rpu14CertConclusion_value,rpu14UField_value,rpu14UClaim_value] using hl'
  · rintro ⟨hf,hn,hl⟩
    apply (rpu14PredAll_true _ n).mpr
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · apply decide_eq_true
      simpa only [Rpu14CertTerm.value,rpu14UFrame_value] using hf
    · apply (rpu14CertIsNode_true _ _).mpr
      simpa only [rpu14UField_value] using hn
    · apply decide_eq_true
      simpa only [rpu14CertConclusion_value,rpu14UField_value,rpu14UClaim_value] using hl

theorem rpu14U_admission_sound (d : Nat) (n : Tree)
    (h : rpu14UAccept rpu14VerticalRules d n=true) :
    rpu14RootResource (rpu14FrameAt 1 n) (rpu14FrameAt 2 n) (num d)
      (rpu14FrameAt 3 n) (rpu14FrameAt 4 n) := by
  have hh := Bool.and_eq_true_iff.mp h
  have hb := (rpu14URoot_binding d n).mp hh.2
  have hs := rpu14Schemas_sound rpu14Vertical_rules_sound (rpu14FrameAt 0 n) (rpu14FrameAt 0 n) hh.1 hb.2.1
  rw [hb.2.2] at hs
  exact (rpu14VerticalMeaning_root _ _ _ _ _).mp hs

theorem rpu14U_resource_bound {d : Nat} {n : Tree}
    (h : rpu14RootResource (rpu14FrameAt 1 n) (rpu14FrameAt 2 n) (num d)
      (rpu14FrameAt 3 n) (rpu14FrameAt 4 n)) :
    ∃ r k, Rpu14Bounded (rpu14UClockValue d n) (rpu14FrameAt 4 n)
      (fork (rpu14FrameAt 5 n) leaf) r k ∧ k≤rpu14UClockValue d n ∧
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r ∧ r.size≤rpu14UClockValue d n := by
  obtain ⟨w,hsource,hentry,hdegree,hallowance,hcompiled,hcheck,hpeak,hσ,hp,hres⟩ := h
  have hd : w.degree=d := (num_injective _ _ hdegree).symm
  rw [hd] at hres
  let z := fork n (num w.allowance)
  let L := z.size-1
  have hn : 1≤n.size := by cases n <;> simp only [size] <;> omega
  have hz : 1≤z.size := by dsimp only [z];simp only [size];omega
  have hx : (rpu14FrameAt 5 n).size≤L := by
    have hs := rpu14Subtree_size (rpu14FrameAt_subtree 5 n)
    dsimp only [L,z]
    simp only [size]
    omega
  have hL : L+1=z.size := by dsimp only [L];omega
  have hclock : rpu14UClockValue d n=w.allowance*(L+1)^d := by
    unfold rpu14UClockValue
    rw [hallowance]
    simp only [rpu14ClockCoefficient,rpu14ClockCount_num,hL]
    rfl
  obtain ⟨r,k,hb,hk,hr⟩ := rpu14Source_bounded hcheck hpeak hσ hp hres (rpu14FrameAt 5 n) L hx
  rw [←hclock,←hcompiled] at hb
  rw [←hclock] at hk hr
  exact ⟨r,k,hb,hk,(rpu14Bounded_evalC hb).eval,hr⟩

theorem rpu14U_admitted_bound {d : Nat} {n : Tree}
    (h : rpu14UAccept rpu14VerticalRules d n=true) :
    ∃ r k, Rpu14Bounded (rpu14UClockValue d n) (rpu14FrameAt 4 n)
      (fork (rpu14FrameAt 5 n) leaf) r k ∧ k≤rpu14UClockValue d n ∧
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r ∧ r.size≤rpu14UClockValue d n :=
  rpu14U_resource_bound (rpu14U_admission_sound d n h)

end Tree
end TreeCalculus
