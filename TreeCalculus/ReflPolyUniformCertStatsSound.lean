/-
# Sound numeric metadata for actual checked source and compiled code

**`rpu14Stats_rules_sound`** proves all seventeen finite metadata rules
against actual tree size, polynomial degree/coefficient, source variable
maxima and program length. Typed child graphs recover every original
constructor. The final wrapper rule uses the actual selector graph, so the
charged compiler size cannot be replaced by an unrelated small tree.

Not proved here. These metadata facts still must be composed with the
whole-source checks at the resource root and running interpreter.
-/
import TreeCalculus.ReflPolyUniformCertStatsRules
import TreeCalculus.ReflPolyUniformCertSyntaxSound
import TreeCalculus.ReflPolyUniformCertPow

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Claim_premise {S : Tree → Prop} {ps : List Rpu14Pattern} {ρ : Nat → Tree}
    (hp : ∀ p, p∈ps → S (p.value ρ)) (tag : Nat) (args : List Rpu14Pattern) (out : Rpu14Pattern)
    (hm : rpu14ClaimPattern tag args out∈ps) :
    S (rpu14Claim tag (args.map (fun p => p.value ρ)) (out.value ρ)) := by
  simpa only [rpu14ClaimPattern_value] using hp _ hm

theorem rpu14PolyStats_fields {t a b : Tree}
    (h : rpu14PolyStatsGraph t (rpu14StatsPair a b)) :
    ∃ p : RptPoly, t=rpu14PolyCode p ∧ a=num p.deg ∧ b=num p.coef := by
  obtain ⟨p,ht,ho⟩ := h
  exact ⟨p,ht,rpu14StatsPair_fields ho⟩

theorem rpu14ProgramStats_fields {t a b : Tree}
    (h : rpu14ProgramStatsGraph t (rpu14StatsPair a b)) :
    ∃ P : List FO, t=rpu14ProgramCode P ∧ a=num P.length ∧ b=num (rptVmax P) := by
  obtain ⟨P,ht,ho⟩ := h
  exact ⟨P,ht,rpu14StatsPair_fields ho⟩

theorem rpu14Stats_rules_sound (S : Tree → Prop)
    (hnum : ∀ t, S (rpu14Claim 40 [t] (stem leaf)) ↔ ∃ n, t=num n)
    (hadd : ∀ a b r, S (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r)
    (hmul : ∀ a b r, S (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r)
    (hpow : ∀ a b r, S (rpu14Claim 2 [a,b] r) ↔ rpu14ArithPow a b=r)
    (hmax : ∀ a b r, S (rpu14Claim 3 [a,b] r) ↔ rpu14ArithMax a b=r)
    (hsize : ∀ t out, S (rpu14Claim 80 [t] out) ↔ out=num t.size)
    (hpoly : ∀ t out, S (rpu14Claim 81 [t] out) ↔ rpu14PolyStatsGraph t out)
    (hfo : ∀ t out, S (rpu14Claim 82 [t] out) ↔ rpu14FoStatsGraph t out)
    (hprog : ∀ t out, S (rpu14Claim 83 [t] out) ↔ rpu14ProgramStatsGraph t out)
    (hsel : ∀ t out, S (rpu14Claim 73 [t] out) ↔ rpu14SelectorGraph t out)
    (homega : ∀ t out, S (rpu14Claim 79 [t] out) ↔ rpu14OmegaGraph t out) :
    ∀ rule, rule∈rpu14StatsRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14StatsRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 80 [leaf] (num 1))
    exact (hsize _ _).mpr rfl
  · intro ρ hp
    have hh := rpu14Claim_premise hp 80 [.var 0] (.var 1) (by simp [rpu14SizeStemRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    have he := (hsize _ _).mp hh
    change S (rpu14Claim 80 [stem (ρ 0)] (stem (ρ 1)))
    apply (hsize _ _).mpr
    rw [he]
    rfl
  · intro ρ hp
    have ha := rpu14Claim_premise hp 80 [.var 0] (.var 2) (by simp [rpu14SizeForkRule])
    have hb := rpu14Claim_premise hp 80 [.var 1] (.var 3) (by simp [rpu14SizeForkRule])
    have hc := rpu14Claim_premise hp 0 [.var 2,.var 3] (.var 4) (by simp [rpu14SizeForkRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at ha hb hc
    have hea := (hsize _ _).mp ha
    have heb := (hsize _ _).mp hb
    have hec := (hadd _ _ _).mp hc
    rw [hea,heb,rpu14ArithAdd_num] at hec
    change S (rpu14Claim 80 [fork (ρ 0) (ρ 1)] (stem (ρ 4)))
    apply (hsize _ _).mpr
    rw [←hec]
    rfl
  · intro ρ hp
    obtain ⟨n,hn⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14PolyConstStatsRule]))
    simp only [Rpu14Pattern.value] at hn
    change S (rpu14Claim 81 [fork leaf (ρ 0)] (rpu14StatsPair leaf (ρ 0)))
    apply (hpoly _ _).mpr
    refine ⟨.c n,?_,?_⟩ <;> rw [hn] <;> rfl
  · intro ρ hp
    change S (rpu14Claim 81 [stem leaf] (rpu14StatsPair (num 1) (num 1)))
    exact (hpoly _ _).mpr ⟨.x,rfl,rfl⟩
  · intro ρ hp
    have ha := rpu14Claim_premise hp 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)) (by simp [rpu14PolyAddStatsRule])
    have hb := rpu14Claim_premise hp 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)) (by simp [rpu14PolyAddStatsRule])
    have hd := rpu14Claim_premise hp 3 [.var 2,.var 4] (.var 6) (by simp [rpu14PolyAddStatsRule])
    have hc := rpu14Claim_premise hp 0 [.var 3,.var 5] (.var 7) (by simp [rpu14PolyAddStatsRule])
    simp only [List.map_cons,List.map_nil,rpu14PStatsPair_value,Rpu14Pattern.value] at ha hb hd hc
    obtain ⟨a,hea,hda,hca⟩ := rpu14PolyStats_fields ((hpoly _ _).mp ha)
    obtain ⟨b,heb,hdb,hcb⟩ := rpu14PolyStats_fields ((hpoly _ _).mp hb)
    have hde := (hmax _ _ _).mp hd
    have hce := (hadd _ _ _).mp hc
    rw [hda,hdb,rpu14ArithMax_num] at hde
    rw [hca,hcb,rpu14ArithAdd_num] at hce
    change S (rpu14Claim 81 [fork (num 1) (fork (ρ 0) (ρ 1))] (rpu14StatsPair (ρ 6) (ρ 7)))
    apply (hpoly _ _).mpr
    refine ⟨.add a b,?_,?_⟩
    · rw [hea,heb];rfl
    · rw [←hde,←hce];rfl
  · intro ρ hp
    have ha := rpu14Claim_premise hp 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)) (by simp [rpu14PolyMulStatsRule])
    have hb := rpu14Claim_premise hp 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)) (by simp [rpu14PolyMulStatsRule])
    have hd := rpu14Claim_premise hp 0 [.var 2,.var 4] (.var 6) (by simp [rpu14PolyMulStatsRule])
    have hc := rpu14Claim_premise hp 1 [.var 3,.var 5] (.var 7) (by simp [rpu14PolyMulStatsRule])
    simp only [List.map_cons,List.map_nil,rpu14PStatsPair_value,Rpu14Pattern.value] at ha hb hd hc
    obtain ⟨a,hea,hda,hca⟩ := rpu14PolyStats_fields ((hpoly _ _).mp ha)
    obtain ⟨b,heb,hdb,hcb⟩ := rpu14PolyStats_fields ((hpoly _ _).mp hb)
    have hde := (hadd _ _ _).mp hd
    have hce := (hmul _ _ _).mp hc
    rw [hda,hdb,rpu14ArithAdd_num] at hde
    rw [hca,hcb,rpu14ArithMul_num] at hce
    change S (rpu14Claim 81 [fork (num 2) (fork (ρ 0) (ρ 1))] (rpu14StatsPair (ρ 6) (ρ 7)))
    apply (hpoly _ _).mpr
    refine ⟨.mul a b,?_,?_⟩
    · rw [hea,heb];rfl
    · rw [←hde,←hce];rfl
  · intro ρ hp
    have ha := rpu14Claim_premise hp 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)) (by simp [rpu14PolyCompStatsRule])
    have hb := rpu14Claim_premise hp 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)) (by simp [rpu14PolyCompStatsRule])
    have hd := rpu14Claim_premise hp 1 [.var 2,.var 4] (.var 6) (by simp [rpu14PolyCompStatsRule])
    have hplus := rpu14Claim_premise hp 0 [.var 5,rpu14PatternNum 1] (.var 8) (by simp [rpu14PolyCompStatsRule])
    have hpo := rpu14Claim_premise hp 2 [.var 8,.var 2] (.var 9) (by simp [rpu14PolyCompStatsRule])
    have hc := rpu14Claim_premise hp 1 [.var 3,.var 9] (.var 7) (by simp [rpu14PolyCompStatsRule])
    simp only [List.map_cons,List.map_nil,rpu14PStatsPair_value,Rpu14Pattern.value,rpu14PatternNum_value] at ha hb hd hplus hpo hc
    obtain ⟨a,hea,hda,hca⟩ := rpu14PolyStats_fields ((hpoly _ _).mp ha)
    obtain ⟨b,heb,hdb,hcb⟩ := rpu14PolyStats_fields ((hpoly _ _).mp hb)
    have hde := (hmul _ _ _).mp hd
    have hpluse := (hadd _ _ _).mp hplus
    have hpoe := (hpow _ _ _).mp hpo
    have hce := (hmul _ _ _).mp hc
    rw [hda,hdb,rpu14ArithMul_num] at hde
    rw [hcb,rpu14ArithAdd_num] at hpluse
    rw [←hpluse,hda,rpu14ArithPow_num] at hpoe
    rw [hca,←hpoe,rpu14ArithMul_num] at hce
    change S (rpu14Claim 81 [fork (num 3) (fork (ρ 0) (ρ 1))] (rpu14StatsPair (ρ 6) (ρ 7)))
    apply (hpoly _ _).mpr
    refine ⟨.comp a b,?_,?_⟩
    · rw [hea,heb];rfl
    · rw [←hde,←hce];rfl
  · intro ρ hp
    obtain ⟨n,hn⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14FoVarStatsRule]))
    simp only [Rpu14Pattern.value] at hn
    change S (rpu14Claim 82 [fork leaf (ρ 0)] (ρ 0))
    apply (hfo _ _).mpr
    exact ⟨.var n,by rw [hn];rfl,hn⟩
  · intro ρ hp
    change S (rpu14Claim 82 [fork (stem leaf) leaf] leaf)
    exact (hfo _ _).mpr ⟨.leaf,rfl,rfl⟩
  · intro ρ hp
    have hh := rpu14Claim_premise hp 82 [.var 0] (.var 1) (by simp [rpu14FoStemStatsRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    obtain ⟨e,he,ho⟩ := (hfo _ _).mp hh
    change S (rpu14Claim 82 [fork (num 2) (ρ 0)] (ρ 1))
    exact (hfo _ _).mpr ⟨.stem e,by rw [he];rfl,ho⟩
  · intro ρ hp
    have ha := rpu14Claim_premise hp 82 [.var 0] (.var 2) (by simp [rpu14FoForkStatsRule])
    have hb := rpu14Claim_premise hp 82 [.var 1] (.var 3) (by simp [rpu14FoForkStatsRule])
    have hm := rpu14Claim_premise hp 3 [.var 2,.var 3] (.var 4) (by simp [rpu14FoForkStatsRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at ha hb hm
    obtain ⟨a,hea,hoa⟩ := (hfo _ _).mp ha
    obtain ⟨b,heb,hob⟩ := (hfo _ _).mp hb
    have he := (hmax _ _ _).mp hm
    rw [hoa,hob,rpu14ArithMax_num] at he
    change S (rpu14Claim 82 [fork (num 3) (fork (ρ 0) (ρ 1))] (ρ 4))
    exact (hfo _ _).mpr ⟨.fork a b,by rw [hea,heb];rfl,he.symm⟩
  · intro ρ hp
    have h0 := rpu14Claim_premise hp 82 [.var 0] (.var 4) (by simp [rpu14FoCaseStatsRule])
    have h1 := rpu14Claim_premise hp 82 [.var 1] (.var 5) (by simp [rpu14FoCaseStatsRule])
    have h2 := rpu14Claim_premise hp 82 [.var 2] (.var 6) (by simp [rpu14FoCaseStatsRule])
    have h3 := rpu14Claim_premise hp 82 [.var 3] (.var 7) (by simp [rpu14FoCaseStatsRule])
    have h01 := rpu14Claim_premise hp 3 [.var 4,.var 5] (.var 8) (by simp [rpu14FoCaseStatsRule])
    have h23 := rpu14Claim_premise hp 3 [.var 6,.var 7] (.var 9) (by simp [rpu14FoCaseStatsRule])
    have hm := rpu14Claim_premise hp 3 [.var 8,.var 9] (.var 10) (by simp [rpu14FoCaseStatsRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at h0 h1 h2 h3 h01 h23 hm
    obtain ⟨e0,he0,ho0⟩ := (hfo _ _).mp h0
    obtain ⟨e1,he1,ho1⟩ := (hfo _ _).mp h1
    obtain ⟨e2,he2,ho2⟩ := (hfo _ _).mp h2
    obtain ⟨e3,he3,ho3⟩ := (hfo _ _).mp h3
    have he01 := (hmax _ _ _).mp h01
    have he23 := (hmax _ _ _).mp h23
    have he := (hmax _ _ _).mp hm
    rw [ho0,ho1,rpu14ArithMax_num] at he01
    rw [ho2,ho3,rpu14ArithMax_num] at he23
    rw [←he01,←he23,rpu14ArithMax_num] at he
    change S (rpu14Claim 82 [fork (num 4) (fork (ρ 0) (fork (ρ 1) (fork (ρ 2) (ρ 3))))] (ρ 10))
    exact (hfo _ _).mpr ⟨.case e0 e1 e2 e3,by rw [he0,he1,he2,he3];rfl,he.symm⟩
  · intro ρ hp
    obtain ⟨f,hf⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14FoCallStatsRule]))
    have hh := rpu14Claim_premise hp 82 [.var 1] (.var 2) (by simp [rpu14FoCallStatsRule])
    simp only [Rpu14Pattern.value] at hf
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    obtain ⟨e,he,ho⟩ := (hfo _ _).mp hh
    change S (rpu14Claim 82 [fork (num 5) (fork (ρ 0) (ρ 1))] (ρ 2))
    exact (hfo _ _).mpr ⟨.call f e,by rw [hf,he];rfl,ho⟩
  · intro ρ hp
    change S (rpu14Claim 83 [leaf] (rpu14StatsPair leaf leaf))
    exact (hprog _ _).mpr ⟨[],rfl,rfl⟩
  · intro ρ hp
    have hh := rpu14Claim_premise hp 82 [.var 0] (.var 2) (by simp [rpu14ProgramConsStatsRule])
    have ht := rpu14Claim_premise hp 83 [.var 1] (rpu14PStatsPair (.var 3) (.var 4)) (by simp [rpu14ProgramConsStatsRule])
    have hm := rpu14Claim_premise hp 3 [.var 2,.var 4] (.var 5) (by simp [rpu14ProgramConsStatsRule])
    simp only [List.map_cons,List.map_nil,rpu14PStatsPair_value,Rpu14Pattern.value] at hh ht hm
    obtain ⟨e,he,ho⟩ := (hfo _ _).mp hh
    obtain ⟨P,hP,hL,hV⟩ := rpu14ProgramStats_fields ((hprog _ _).mp ht)
    have hme := (hmax _ _ _).mp hm
    rw [ho,hV,rpu14ArithMax_num] at hme
    change S (rpu14Claim 83 [fork (fork leaf (ρ 0)) (ρ 1)] (rpu14StatsPair (stem (ρ 3)) (ρ 5)))
    apply (hprog _ _).mpr
    refine ⟨e::P,?_,?_⟩
    · rw [he,hP];rfl
    · rw [hL,←hme];rfl
  · intro ρ hp
    have hh := rpu14Claim_premise hp 73 [.var 0] (.var 1) (by simp [rpu14OmegaRule])
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    change S (rpu14Claim 79 [ρ 0] ((rpu14POmegaTable (.var 1)).value ρ))
    apply (homega _ _).mpr
    intro P hP
    have he := (hsel _ _).mp hh P hP
    change fxOmega (Expr.lam ρ0 (Expr.abs
      (.app (.app (.const (ρ 1)) (.var none)) (.var (some none)))))=rpu14CompilerOmega P
    rw [he]
    rfl

end Tree
end TreeCalculus
