/-
# Exact independent whole-table peak checking certificates

**`rpu14PeakTable_rules_sound`** authenticates the original peak checker
with both original signature and peak prefixes. Every definition computation
and each of the two literal table extensions is checked before recursion;
the root starts both prefixes empty.

Not proved here. Canonical whole-table peak and compiler/resource-root
certificates, full all-source descriptors and the fresh hierarchy remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakDefSound
import TreeCalculus.ReflPolyUniformCertCheckSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Peaks_append (ps : List Rpu14PeakSig) (p : Rpu14PeakSig) :
    rpu14ListAppend (rpu14PeaksCode ps) (rpu14FrameList [rpu14PeakCode p])=rpu14PeaksCode (ps++[p]) := by
  change rpu14ListAppend (rpu14FrameList (ps.map rpu14PeakCode))
    (rpu14FrameList ([p].map rpu14PeakCode))=rpu14FrameList ((ps++[p]).map rpu14PeakCode)
  rw [rpu14ListAppend_code,List.map_append]

theorem rpu14PeakTable_rules_sound (S : Tree → Prop)
    (hd : ∀ s d out, S (rpu14Claim 51 [s,d] out) ↔ rpu14DefGraph s d out)
    (hp : ∀ s p d out, S (rpu14Claim 61 [s,p,d] out) ↔ rpu14PeakDefGraph s p d out)
    (ha : ∀ a b out, S (rpu14Claim 27 [a,b] out) ↔ rpu14ListAppend a b=out)
    (hc : ∀ s p ds out, S (rpu14Claim 62 [s,p,ds] out) ↔ rpu14PeakCheckAuxGraph s p ds out)
    (hr : ∀ ds out, S (rpu14Claim 63 [ds] out) ↔ rpu14PeakCheckGraph ds out) :
    ∀ rule, rule∈rpu14PeakTableRules → rule.Sound S := by
  intro rule hmem
  simp only [rpu14PeakTableRules,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl
  · intro ρ hprem
    simp only [rpu14PeakCheckNilRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _ _ _).mpr
    intro ss ps ds hss hps hds
    cases ds with
    | nil => exact ⟨ps,rfl,hps⟩
    | cons d ds => simp [rpu14DefsCode] at hds
  · intro ρ hprem
    have hdef := hprem (rpu14ClaimPattern 51 [.var 0,.var 2] (.var 4)) (by simp [rpu14PeakCheckConsRule])
    have hpeak := hprem (rpu14ClaimPattern 61 [.var 0,.var 1,.var 2] (.var 5)) (by simp [rpu14PeakCheckConsRule])
    have happS := hprem (rpu14ClaimPattern 27 [.var 0,rpu14PatternFrame [.var 4]] (.var 6)) (by simp [rpu14PeakCheckConsRule])
    have happP := hprem (rpu14ClaimPattern 27 [.var 1,rpu14PatternFrame [.var 5]] (.var 7)) (by simp [rpu14PeakCheckConsRule])
    have htail := hprem (rpu14ClaimPattern 62 [.var 6,.var 7,.var 3] (.var 8)) (by simp [rpu14PeakCheckConsRule])
    simp only [rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hdef hpeak happS happP htail
    simp only [rpu14PeakCheckConsRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _ _ _).mpr
    intro ss ps ds hss hps hds
    cases ds with
    | nil => simp [rpu14DefsCode] at hds
    | cons d ds =>
      have hhead : ρ 2=rpu14DefCode d := (Tree.fork.inj hds).1
      have hrest : ρ 3=rpu14DefsCode ds := (Tree.fork.inj hds).2
      obtain ⟨σ,hσ,hcodeS⟩ := (hd _ _ _).mp hdef ss d hss hhead
      obtain ⟨p,hp',hcodeP⟩ := (hp _ _ _ _).mp hpeak ss ps d hss hps hhead
      have hapeS := (ha _ _ _).mp happS
      have hapeP := (ha _ _ _).mp happP
      rw [hss,hcodeS,rpu14Sigs_append] at hapeS
      rw [hps,hcodeP,rpu14Peaks_append] at hapeP
      obtain ⟨out,hout,houtcode⟩ := (hc _ _ _ _).mp htail (ss++[σ]) (ps++[p]) ds hapeS.symm hapeP.symm hrest
      exact ⟨out,by simpa [rpu14PeakCheckAux,hσ,hp'] using hout,houtcode⟩
  · intro ρ hprem
    have hchild := hprem (rpu14ClaimPattern 62 [.leaf,.leaf,.var 0] (.var 1)) (by simp [rpu14PeakCheckRootRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hchild
    simp only [rpu14PeakCheckRootRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hr _ _).mpr
    intro ds hds
    exact (hc _ _ _ _).mp hchild [] [] ds rfl rfl hds

end Tree
end TreeCalculus
