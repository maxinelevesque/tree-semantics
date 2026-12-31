/-
# Exact typed graphs for independent intermediate-peak analysis

**`rpu14PeakAnGraph_code`** identifies literal peak-expression claims with
the original computed peak analysis, separately from time and final output.
**`rpu14PeakCode_fields`** recovers both the actual polynomial and safe
multiplier from matched annotations. Definition and whole-table graph
meanings retain both original signature and peak prefixes explicitly.

Not proved here. Peak schema soundness/canonical generation and the final
compiler/resource-root assembly for all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakRules
import TreeCalculus.ReflPolyUniformCertAnalysisModel

namespace TreeCalculus
namespace Tree

def rpu14PeakAnGraph (sigs peaks Γ e out : Tree) : Prop :=
  ∀ (ss : List RptSig) (ps : List Rpu14PeakSig) (ks : List RptK) (body : FO),
    sigs=rpu14SigsCode ss → peaks=rpu14PeaksCode ps → Γ=rpu14ContextCode ks → e=rpu14FoCode body →
    ∃ p, rpu14PeakAn ss ps ks body=some p ∧ out=rpu14PeakCode p

def rpu14PeakDefGraph (sigs peaks defn out : Tree) : Prop :=
  ∀ (ss : List RptSig) (ps : List Rpu14PeakSig) (d : RptDef),
    sigs=rpu14SigsCode ss → peaks=rpu14PeaksCode ps → defn=rpu14DefCode d →
    ∃ p, rpu14PeakDef ss ps d=some p ∧ out=rpu14PeakCode p

def rpu14PeakCheckAuxGraph (sigs peaks defs out : Tree) : Prop :=
  ∀ (ss : List RptSig) (ps : List Rpu14PeakSig) (ds : List RptDef),
    sigs=rpu14SigsCode ss → peaks=rpu14PeaksCode ps → defs=rpu14DefsCode ds →
    ∃ result, rpu14PeakCheckAux ss ps ds=some result ∧ out=rpu14PeaksCode result

def rpu14PeakCheckGraph (defs out : Tree) : Prop :=
  ∀ ds : List RptDef, defs=rpu14DefsCode ds →
    ∃ ps, rpu14PeakCheck ds=some ps ∧ out=rpu14PeaksCode ps

theorem rpu14PeakAnGraph_code (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (e : FO) (out : Tree) :
    rpu14PeakAnGraph (rpu14SigsCode ss) (rpu14PeaksCode ps) (rpu14ContextCode Γ) (rpu14FoCode e) out ↔
      ∃ p, rpu14PeakAn ss ps Γ e=some p ∧ out=rpu14PeakCode p := by
  constructor
  · intro h;exact h ss ps Γ e rfl rfl rfl rfl
  · intro h ss' ps' Γ' e' hs hp hΓ he
    have hs' := rpu14Codec_injective _ _ rpu14SigsDecode_code hs
    have hp' := rpu14Codec_injective _ _ rpu14PeaksDecode_code hp
    have hΓ' := rpu14Codec_injective _ _ rpu14ContextDecode_code hΓ
    have he' := rpu14Codec_injective _ _ rpu14FoDecode_code he
    subst ss' ps' Γ' e'
    exact h

theorem rpu14PeakCode_fields {a b : Tree} {p : Rpu14PeakSig}
    (h : rpu14FrameList [a,b]=rpu14PeakCode p) : a=rpu14PolyCode p.normal ∧ b=num p.safe :=
  ⟨congrArg (rpu14FrameAt 0) h,congrArg (rpu14FrameAt 1) h⟩

theorem rpu14Peak_premise {S : Tree → Prop} {ps : List Rpu14Pattern} {ρ : Nat → Tree}
    (hpeak : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hp : ∀ p, p∈ps → S (p.value ρ)) (s p Γ e normal safe : Rpu14Pattern)
    (hm : rpu14PeakAnPattern s p Γ e normal safe∈ps) :
    rpu14PeakAnGraph (s.value ρ) (p.value ρ) (Γ.value ρ) (e.value ρ)
      (rpu14FrameList [normal.value ρ,safe.value ρ]) := by
  have hh := hp _ hm
  rw [rpu14PeakAnPattern_value] at hh
  exact (hpeak _ _ _ _ _).mp hh

end Tree
end TreeCalculus
