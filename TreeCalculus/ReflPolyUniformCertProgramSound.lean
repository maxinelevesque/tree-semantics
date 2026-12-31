/-
# Sound complete table, finite self-knot and literal final entry certificates

**`rpu14Program_rules_sound`** authenticates exact body closures, every
prefix-indexed source body, the selector, actual fxCompile finite wrapper
and final fxEntry. The final compiled child is tied to the literal selected
source body by a real program-table lookup, rather than semantic equivalence.

Not proved here. Canonical program/self/entry generation, numeric resource
roots, complete all-source admission and hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertBodySound
import TreeCalculus.ReflPolyUniformCertCompileSound
import TreeCalculus.ReflPolyUniformCertAnalysisCall

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Program_rules_sound (S : Tree → Prop)
    (hcomp : ∀ e out, S (rpu14Claim 71 [e] out) ↔ rpu14CompGraph e out)
    (hbody : ∀ e out, S (rpu14Claim 72 [e] out) ↔ rpu14BodyClosureGraph e out)
    (hsel : ∀ P out, S (rpu14Claim 73 [P] out) ↔ rpu14SelectorGraph P out)
    (hcode : ∀ d i out, S (rpu14Claim 74 [d,i] out) ↔ rpu14BodyCodeGraph d i out)
    (haux : ∀ ds i out, S (rpu14Claim 75 [ds,i] out) ↔ rpu14ProgramAuxGraph ds i out)
    (hprog : ∀ ds out, S (rpu14Claim 76 [ds] out) ↔ rpu14ProgramGraph ds out)
    (hself : ∀ P out, S (rpu14Claim 77 [P] out) ↔ rpu14SelfGraph P out)
    (hentry : ∀ ds i out, S (rpu14Claim 78 [ds,i] out) ↔ rpu14EntryGraph ds i out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    ∀ rule, rule∈rpu14ProgramRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14ProgramRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    have hc := hp (rpu14ClaimPattern 71 [.var 0] (.var 1)) (by simp [rpu14BodyClosureRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hc
    simp only [rpu14BodyClosureRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hbody _ _).mpr
    intro e he
    have hout := (hcomp _ _).mp hc e he
    rw [rpu14PBody_value]
    simp only [Rpu14Pattern.value]
    rw [hout]
    rfl
  · intro ρ hp
    simp only [rpu14SelectorNilRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hsel _ _).mpr
    intro P hP
    cases P with
    | nil => rfl
    | cons e es => simp [rpu14ProgramCode,rpu14FrameList] at hP
  · intro ρ hp
    have hb := hp (rpu14ClaimPattern 72 [.var 0] (.var 2)) (by simp [rpu14SelectorConsRule])
    have hs := hp (rpu14ClaimPattern 73 [.var 1] (.var 3)) (by simp [rpu14SelectorConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hb hs
    simp only [rpu14SelectorConsRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,rpu14VectorConsPattern,Rpu14Pattern.value]
    apply (hsel _ _).mpr
    intro P hP
    cases P with
    | nil => simp [rpu14ProgramCode,rpu14FrameList] at hP
    | cons e es =>
      have he : ρ 0=rpu14FoCode e := (Tree.fork.inj (Tree.fork.inj hP).1).2
      have hrest : ρ 1=rpu14ProgramCode es := (Tree.fork.inj hP).2
      have hbe := (hbody _ _).mp hb e he
      have hse := (hsel _ _).mp hs es hrest
      rw [hbe,hse]
      rfl
  · intro ρ hp
    simp only [rpu14ProgramAuxNilRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (haux _ _ _).mpr
    intro ds i hd hi
    cases ds with
    | nil => rfl
    | cons d ds => simp [rpu14DefsCode] at hd
  · intro ρ hp
    have hb := hp (rpu14ClaimPattern 74 [.var 0,.var 2] (.var 3)) (by simp [rpu14ProgramAuxConsRule])
    have hs := hp (rpu14ClaimPattern 0 [.var 2,rpu14PatternNum 1] (.var 4)) (by simp [rpu14ProgramAuxConsRule])
    have ht := hp (rpu14ClaimPattern 75 [.var 1,.var 4] (.var 5)) (by simp [rpu14ProgramAuxConsRule])
    simp only [rpu14ClaimPattern_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hb hs ht
    simp only [rpu14ProgramAuxConsRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,rpu14VectorConsPattern,Rpu14Pattern.value]
    apply (haux _ _ _).mpr
    intro ds i hd hi
    cases ds with
    | nil => simp [rpu14DefsCode] at hd
    | cons d ds =>
      have hhead : ρ 0=rpu14DefCode d := (Tree.fork.inj hd).1
      have hrest : ρ 1=rpu14DefsCode ds := (Tree.fork.inj hd).2
      have hbe := (hcode _ _ _).mp hb d i hhead hi
      have hse := (hadd _ _ _).mp hs
      rw [hi,rpu14ArithAdd_num] at hse
      have hte := (haux _ _ _).mp ht ds (i+1) hrest hse.symm
      rw [hbe,hte]
      rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 75 [.var 0,.leaf] (.var 1)) (by simp [rpu14ProgramRootRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    simp only [rpu14ProgramRootRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hprog _ _).mpr
    intro ds hd
    exact (haux _ _ _).mp hh ds 0 hd rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 73 [.var 0] (.var 1)) (by simp [rpu14SelfCodeRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    simp only [rpu14SelfCodeRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hself _ _).mpr
    intro P hP
    have hse := (hsel _ _).mp hh P hP
    rw [rpu14PSelf_value]
    simp only [Rpu14Pattern.value]
    rw [hse]
    rfl
  · intro ρ hp
    have hP := hp (rpu14ClaimPattern 76 [.var 0] (.var 2)) (by simp [rpu14EntryCodeRule])
    have hS := hp (rpu14ClaimPattern 77 [.var 2] (.var 3)) (by simp [rpu14EntryCodeRule])
    have hL := hp (rpu14ClaimPattern 18 [.var 2,.var 1] (.var 4)) (by simp [rpu14EntryCodeRule])
    have hC := hp (rpu14ClaimPattern 71 [.var 4] (.var 5)) (by simp [rpu14EntryCodeRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hP hS hL hC
    simp only [rpu14EntryCodeRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hentry _ _ _).mpr
    intro ds f hd hf
    have hPe := (hprog _ _).mp hP ds hd
    have hSe := (hself _ _).mp hS (rptProg ds) hPe
    have hLe := (hl _ _ _).mp hL
    rw [hPe,hf] at hLe
    obtain ⟨body,hbody,hbodycode⟩ := rpu14Lookup_encoded rpu14FoCode (rptProg ds) f _ hLe
    have hCe := (hcomp _ _).mp hC body hbodycode
    rw [rpu14PEntry_value]
    simp only [Rpu14Pattern.value]
    rw [hSe,hCe,fxEntry_eq hbody]

end Tree
end TreeCalculus
