/-
# Soundness of exact original whole-table checking certificates

**`rpu14Check_rules_sound`** authenticates the full original rptCheck
recursion. Every newly computed definition signature is appended literally
to the earlier table before the tail proof is used. The root starts from the
empty signature table and requires an actual typed source code at admission.

Not proved here. Canonical whole-table/peak/compiler/resource certificates,
full all-source descriptor admission and the hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCheckRules
import TreeCalculus.ReflPolyUniformCertDefSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Sigs_append (ss : List RptSig) (σ : RptSig) :
    rpu14ListAppend (rpu14SigsCode ss) (rpu14FrameList [rpu14SigCode σ])=rpu14SigsCode (ss++[σ]) := by
  change rpu14ListAppend (rpu14FrameList (ss.map rpu14SigCode))
    (rpu14FrameList ([σ].map rpu14SigCode))=rpu14FrameList ((ss++[σ]).map rpu14SigCode)
  rw [rpu14ListAppend_code,List.map_append]

theorem rpu14Check_rules_sound (S : Tree → Prop)
    (hd : ∀ s d out, S (rpu14Claim 51 [s,d] out) ↔ rpu14DefGraph s d out)
    (ha : ∀ a b out, S (rpu14Claim 27 [a,b] out) ↔ rpu14ListAppend a b=out)
    (hc : ∀ s ds out, S (rpu14Claim 52 [s,ds] out) ↔ rpu14CheckAuxGraph s ds out)
    (hr : ∀ ds out, S (rpu14Claim 53 [ds] out) ↔ rpu14CheckGraph ds out) :
    ∀ rule, rule∈rpu14CheckRules → rule.Sound S := by
  intro rule hmem
  simp only [rpu14CheckRules,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl
  · intro ρ hp
    simp only [rpu14CheckNilRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _ _).mpr
    intro ss ds hss hds
    cases ds with
    | nil => exact ⟨ss,rfl,hss⟩
    | cons d ds => simp [rpu14DefsCode] at hds
  · intro ρ hp
    have hdef := hp (rpu14ClaimPattern 51 [.var 0,.var 1] (.var 3)) (by simp [rpu14CheckConsRule])
    have happ := hp (rpu14ClaimPattern 27 [.var 0,rpu14PatternFrame [.var 3]] (.var 4)) (by simp [rpu14CheckConsRule])
    have htail := hp (rpu14ClaimPattern 52 [.var 4,.var 2] (.var 5)) (by simp [rpu14CheckConsRule])
    simp only [rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hdef happ htail
    simp only [rpu14CheckConsRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _ _).mpr
    intro ss ds hss hds
    cases ds with
    | nil => simp [rpu14DefsCode] at hds
    | cons d ds =>
      have hhead : ρ 1=rpu14DefCode d := (Tree.fork.inj hds).1
      have hrest : ρ 2=rpu14DefsCode ds := (Tree.fork.inj hds).2
      obtain ⟨σ,hσ,hcode⟩ := (hd _ _ _).mp hdef ss d hss hhead
      have hape := (ha _ _ _).mp happ
      rw [hss,hcode,rpu14Sigs_append] at hape
      obtain ⟨out,hout,houtcode⟩ := (hc _ _ _).mp htail (ss++[σ]) ds hape.symm hrest
      exact ⟨out,by simpa only [rptCheckAux,hσ] using hout,houtcode⟩
  · intro ρ hp
    have hchild := hp (rpu14ClaimPattern 52 [.leaf,.var 0] (.var 1)) (by simp [rpu14CheckRootRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hchild
    simp only [rpu14CheckRootRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hr _ _).mpr
    intro ds hds
    exact (hc _ _ _).mp hchild [] ds rfl hds

end Tree
end TreeCalculus
