/-
# A typed graph interface for source-analysis certificates

**`rpu14AnGraph_code`** relates a literal analysis claim to the original
rptAn result. **`rpu14AnGraph_fields`** recovers every typed polynomial and
coefficient vector from an actual matched annotation. The graph is
conditional on typed source/context/table codes; root syntax authentication
supplies those conditions, so no malformed-input acceptance is inferred.

Not proved here. The finite analysis schemas must still be proved sound
for this graph and canonically generated; all-source root admission and the
fresh hierarchy remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Codec_injective {α : Type} (encode : α → Tree) (decode : Tree → Option α)
    (h : ∀ a, decode (encode a)=some a) {a b : α} (he : encode a=encode b) : a=b := by
  have hd := congrArg decode he
  simpa only [h,Option.some.injEq] using hd

def rpu14AnGraph (sigs Γ e out : Tree) : Prop :=
  ∀ (ss : List RptSig) (ks : List RptK) (body : FO),
    sigs=rpu14SigsCode ss → Γ=rpu14ContextCode ks → e=rpu14FoCode body →
    ∃ st sz cs, rptAn ss ks body=some (st,sz,cs) ∧ out=rpu14AnCode st sz cs

theorem rpu14AnGraph_code (sigs : List RptSig) (Γ : List RptK) (e : FO) (out : Tree) :
    rpu14AnGraph (rpu14SigsCode sigs) (rpu14ContextCode Γ) (rpu14FoCode e) out ↔
      ∃ st sz cs, rptAn sigs Γ e=some (st,sz,cs) ∧ out=rpu14AnCode st sz cs := by
  constructor
  · intro h;exact h sigs Γ e rfl rfl rfl
  · intro h ss ks body hs hΓ he
    have hs' := rpu14Codec_injective _ _ rpu14SigsDecode_code hs
    have hΓ' := rpu14Codec_injective _ _ rpu14ContextDecode_code hΓ
    have he' := rpu14Codec_injective _ _ rpu14FoDecode_code he
    subst ss ks body
    exact h

theorem rpu14AnCode_fields {a b c : Tree} {st sz : RptPoly} {cs : List Nat}
    (h : rpu14FrameList [a,b,c]=rpu14AnCode st sz cs) :
    a=rpu14PolyCode st ∧ b=rpu14PolyCode sz ∧ c=rpu14VectorCode cs := by
  have h0 := congrArg (rpu14FrameAt 0) h
  have h1 := congrArg (rpu14FrameAt 1) h
  have h2 := congrArg (rpu14FrameAt 2) h
  exact ⟨h0,h1,h2⟩

theorem rpu14AnGraph_fields {sigs : List RptSig} {Γ : List RptK} {e : FO} {a b c : Tree}
    (h : rpu14AnGraph (rpu14SigsCode sigs) (rpu14ContextCode Γ) (rpu14FoCode e)
      (rpu14FrameList [a,b,c])) :
    ∃ st sz cs, rptAn sigs Γ e=some (st,sz,cs) ∧
      a=rpu14PolyCode st ∧ b=rpu14PolyCode sz ∧ c=rpu14VectorCode cs := by
  obtain ⟨st,sz,cs,ha,hout⟩ := (rpu14AnGraph_code _ _ _ _).mp h
  exact ⟨st,sz,cs,ha,rpu14AnCode_fields hout⟩

theorem rpu14FoCode_var_shape {t : Tree} {e : FO} (h : fork leaf t=rpu14FoCode e) :
    ∃ i, e=.var i ∧ t=num i := by
  cases e with
  | var i => exact ⟨i,rfl,(Tree.fork.inj h).2⟩
  | leaf => simp [rpu14FoCode,num] at h
  | stem e => simp [rpu14FoCode,num] at h
  | fork a b => simp [rpu14FoCode,num] at h
  | case e a b c => simp [rpu14FoCode,num] at h
  | call f e => simp [rpu14FoCode,num] at h

theorem rpu14FoCode_leaf_shape {e : FO} (h : fork (stem leaf) leaf=rpu14FoCode e) : e=.leaf := by
  cases e with
  | var i => simp [rpu14FoCode,num] at h
  | leaf => rfl
  | stem e => simp [rpu14FoCode,num] at h
  | fork a b => simp [rpu14FoCode,num] at h
  | case e a b c => simp [rpu14FoCode,num] at h
  | call f e => simp [rpu14FoCode,num] at h

theorem rpu14FoCode_stem_shape {t : Tree} {e : FO} (h : fork (num 2) t=rpu14FoCode e) :
    ∃ b, e=.stem b ∧ t=rpu14FoCode b := by
  cases e with
  | var i => simp [rpu14FoCode,num] at h
  | leaf => simp [rpu14FoCode,num] at h
  | stem e => exact ⟨e,rfl,(Tree.fork.inj h).2⟩
  | fork a b => simp [rpu14FoCode,num] at h
  | case e a b c => simp [rpu14FoCode,num] at h
  | call f e => simp [rpu14FoCode,num] at h

theorem rpu14FoCode_fork_shape {a b : Tree} {e : FO} (h : fork (num 3) (fork a b)=rpu14FoCode e) :
    ∃ l r, e=.fork l r ∧ a=rpu14FoCode l ∧ b=rpu14FoCode r := by
  cases e with
  | var i => simp [rpu14FoCode,num] at h
  | leaf => simp [rpu14FoCode,num] at h
  | stem e => simp [rpu14FoCode,num] at h
  | fork l r => exact ⟨l,r,rfl,(Tree.fork.inj (Tree.fork.inj h).2).1,(Tree.fork.inj (Tree.fork.inj h).2).2⟩
  | case e a b c => simp [rpu14FoCode,num] at h
  | call f e => simp [rpu14FoCode,num] at h

theorem rpu14FoCode_case_shape {x a b c : Tree} {e : FO}
    (h : fork (num 4) (fork x (fork a (fork b c)))=rpu14FoCode e) :
    ∃ e0 e1 e2 e3, e=.case e0 e1 e2 e3 ∧ x=rpu14FoCode e0 ∧ a=rpu14FoCode e1 ∧
      b=rpu14FoCode e2 ∧ c=rpu14FoCode e3 := by
  cases e with
  | var i => simp [rpu14FoCode,num] at h
  | leaf => simp [rpu14FoCode,num] at h
  | stem e => simp [rpu14FoCode,num] at h
  | fork l r => simp [rpu14FoCode,num] at h
  | case e0 e1 e2 e3 =>
    have hp := (Tree.fork.inj h).2
    have hq := (Tree.fork.inj hp).2
    exact ⟨e0,e1,e2,e3,rfl,(Tree.fork.inj hp).1,(Tree.fork.inj hq).1,
      (Tree.fork.inj (Tree.fork.inj hq).2).1,(Tree.fork.inj (Tree.fork.inj hq).2).2⟩
  | call f e => simp [rpu14FoCode,num] at h

theorem rpu14FoCode_call_shape {i a : Tree} {e : FO} (h : fork (num 5) (fork i a)=rpu14FoCode e) :
    ∃ f b, e=.call f b ∧ i=num f ∧ a=rpu14FoCode b := by
  cases e with
  | var i => simp [rpu14FoCode,num] at h
  | leaf => simp [rpu14FoCode,num] at h
  | stem e => simp [rpu14FoCode,num] at h
  | fork l r => simp [rpu14FoCode,num] at h
  | case e0 e1 e2 e3 => simp [rpu14FoCode,num] at h
  | call f b => exact ⟨f,b,rfl,(Tree.fork.inj (Tree.fork.inj h).2).1,(Tree.fork.inj (Tree.fork.inj h).2).2⟩

end Tree
end TreeCalculus
