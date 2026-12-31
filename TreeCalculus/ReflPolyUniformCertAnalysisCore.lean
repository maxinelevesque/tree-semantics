/-
# Sound variable and constructor branches of the original analysis graph

**`rpu14AnalysisCore_rules_sound`** proves the first five expression-analysis
clauses against the exact original rptAn function: normal/safe variables,
leaf, stem and fork. The proof authenticates raw context lookup, typed unit
vectors and both child coefficient vectors, rather than assuming annotation
well-formedness from an untyped label.

Not proved here. The normal/safe case and foreign-call clauses, canonical
analysis generation, peak/compiler/root certificates and full all-source
admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisModel

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Lookup_typed {α : Type} (encode : α → Tree) (decode : Tree → Option α)
    (hinv : ∀ a, decode (encode a)=some a) (xs : List α) (i : Nat) (y : α) :
    Rpu14Lookup (rpu14FrameList (xs.map encode)) (num i) (encode y) ↔ xs[i]?=some y := by
  rw [rpu14Lookup_frame,List.getElem?_map]
  constructor
  · intro h
    cases hx : xs[i]? with
    | none => simp only [hx,Option.map_none] at h;cases h
    | some x =>
      simp only [hx,Option.map_some,Option.some.injEq] at h
      have he := rpu14Codec_injective encode decode hinv h
      subst x
      rfl
  · intro h
    rw [h]
    rfl

theorem rpu14An_premise {S : Tree → Prop} {ps : List Rpu14Pattern} {ρ : Nat → Tree}
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hp : ∀ p, p∈ps → S (p.value ρ)) (s Γ e st sz cs : Rpu14Pattern)
    (hm : rpu14AnPattern s Γ e st sz cs∈ps) :
    rpu14AnGraph (s.value ρ) (Γ.value ρ) (e.value ρ)
      (rpu14FrameList [st.value ρ,sz.value ρ,cs.value ρ]) := by
  have hh := hp _ hm
  rw [rpu14AnPattern_value] at hh
  exact (han _ _ _ _).mp hh

def rpu14AnalysisCoreRules : List Rpu14Schema :=
  [rpu14AnVarNormalRule,rpu14AnVarSafeRule,rpu14AnLeafRule,rpu14AnStemRule,rpu14AnForkRule]

theorem rpu14AnalysisCore_rules_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hl : ∀ xs i y, S (rpu14Claim 18 [xs,i] y) ↔ Rpu14Lookup xs i y)
    (hu : ∀ i out, S (rpu14Claim 22 [i] out) ↔ rpu14VectorUnit i=out)
    (hva : ∀ a b out, S (rpu14Claim 10 [a,b] out) ↔ rpu14VectorAdd a b=out) :
    ∀ rule, rule∈rpu14AnalysisCoreRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14AnalysisCoreRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    have hlookup := hp (rpu14ClaimPattern 18 [.var 1,.var 2] .leaf) (by simp [rpu14AnVarNormalRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hlookup
    simp only [rpu14AnVarNormalRule,rpu14AnPattern_value,Rpu14Pattern.value]
    apply (han _ _ _ _).mpr
    intro ss ks e hs hΓ he
    obtain ⟨i,rfl,hi⟩ := rpu14FoCode_var_shape he
    have hget := (hl _ _ _).mp hlookup
    rw [hΓ,hi] at hget
    have hkind : ks[i]?=some .nrm :=
      (rpu14Lookup_typed rpu14KindCode rpu14KindDecode rpu14KindDecode_code ks i .nrm).mp hget
    exact ⟨.c 1,.x,[],by simp only [rptAn,hkind],rfl⟩
  · intro ρ hp
    have hlookup := hp (rpu14ClaimPattern 18 [.var 1,.var 2] (.stem .leaf)) (by simp [rpu14AnVarSafeRule])
    have hunit := hp (rpu14ClaimPattern 22 [.var 2] (.var 3)) (by simp [rpu14AnVarSafeRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hlookup hunit
    simp only [rpu14AnVarSafeRule,rpu14AnPattern_value,Rpu14Pattern.value]
    apply (han _ _ _ _).mpr
    intro ss ks e hs hΓ he
    obtain ⟨i,rfl,hi⟩ := rpu14FoCode_var_shape he
    have hget := (hl _ _ _).mp hlookup
    rw [hΓ,hi] at hget
    have hkind : ks[i]?=some .sf :=
      (rpu14Lookup_typed rpu14KindCode rpu14KindDecode rpu14KindDecode_code ks i .sf).mp hget
    have hu' := (hu _ _).mp hunit
    rw [hi,rpu14VectorUnit_code] at hu'
    refine ⟨.c 1,.c 0,rptUnit i,by simp only [rptAn,hkind],?_⟩
    rw [←hu']
    rfl
  · intro ρ hp
    simp only [rpu14AnLeafRule,rpu14AnPattern_value,Rpu14Pattern.value]
    apply (han _ _ _ _).mpr
    intro ss ks e hs hΓ he
    have he' := rpu14FoCode_leaf_shape he
    subst e
    exact ⟨.c 1,.c 1,[],rfl,rfl⟩
  · intro ρ hp
    have hc := rpu14An_premise han hp (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (by simp [rpu14AnStemRule])
    simp only [Rpu14Pattern.value] at hc
    simp only [rpu14AnStemRule,rpu14AnPattern_value,Rpu14Pattern.value]
    apply (han _ _ _ _).mpr
    intro ss ks e hs hΓ he
    obtain ⟨b,rfl,hb⟩ := rpu14FoCode_stem_shape he
    have hchild := hc ss ks b hs hΓ hb
    obtain ⟨st,sz,cs,ha,hout⟩ := hchild
    have hf := rpu14AnCode_fields hout
    refine ⟨.add st (.c 1),.add sz (.c 1),cs,by simp only [rptAn,ha],?_⟩
    simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [hf.1,hf.2.1,hf.2.2]
    rfl
  · intro ρ hp
    have hlc := rpu14An_premise han hp (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6)
      (by simp [rpu14AnForkRule])
    have hrc := rpu14An_premise han hp (.var 0) (.var 1) (.var 3) (.var 7) (.var 8) (.var 9)
      (by simp [rpu14AnForkRule])
    have hv := hp (rpu14ClaimPattern 10 [.var 6,.var 9] (.var 10)) (by simp [rpu14AnForkRule])
    simp only [Rpu14Pattern.value] at hlc hrc
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hv
    simp only [rpu14AnForkRule,rpu14AnPattern_value,Rpu14Pattern.value]
    apply (han _ _ _ _).mpr
    intro ss ks e hs hΓ he
    obtain ⟨l,r,rfl,hl',hr'⟩ := rpu14FoCode_fork_shape he
    obtain ⟨sl,zl,cl,hal,hol⟩ := hlc ss ks l hs hΓ hl'
    obtain ⟨sr,zr,cr,har,hor⟩ := hrc ss ks r hs hΓ hr'
    have hfl := rpu14AnCode_fields hol
    have hfr := rpu14AnCode_fields hor
    have hve := (hva _ _ _).mp hv
    rw [hfl.2.2,hfr.2.2,rpu14VectorAdd_code] at hve
    refine ⟨.add (.add sl sr) (.c 1),.add (.add zl zr) (.c 1),rptVAdd cl cr,
      by simp only [rptAn,hal,har],?_⟩
    simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [hfl.1,hfr.1,hfl.2.1,hfr.2.1,←hve]
    rfl

end Tree
end TreeCalculus
