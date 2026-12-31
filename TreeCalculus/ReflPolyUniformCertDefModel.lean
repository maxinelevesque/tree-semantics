/-
# Exact original definition and whole-table graph meanings

**`rpu14DefGraph_code`** identifies literal definition-signature claims with
the original rptDefSig function. **`rpu14CheckGraph_code`** does the same
for the original whole-table checker. The conditional typed interfaces
explicitly expose the source-code assumption needed at an admitted root.

Not proved here. Definition/table rule soundness and canonical generation,
the peak/compiler/resource clusters and full all-source admission remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertDefRules
import TreeCalculus.ReflPolyUniformCertAnalysisModel

namespace TreeCalculus
namespace Tree

def rpu14DefGraph (sigs defn out : Tree) : Prop :=
  ∀ (ss : List RptSig) (d : RptDef), sigs=rpu14SigsCode ss → defn=rpu14DefCode d →
    ∃ σ, rptDefSig ss d=some σ ∧ out=rpu14SigCode σ

def rpu14CheckAuxGraph (sigs defs out : Tree) : Prop :=
  ∀ (ss : List RptSig) (ds : List RptDef), sigs=rpu14SigsCode ss → defs=rpu14DefsCode ds →
    ∃ result, rptCheckAux ss ds=some result ∧ out=rpu14SigsCode result

def rpu14CheckGraph (defs out : Tree) : Prop :=
  ∀ ds : List RptDef, defs=rpu14DefsCode ds →
    ∃ ss, rptCheck ds=some ss ∧ out=rpu14SigsCode ss

theorem rpu14DefGraph_code (ss : List RptSig) (d : RptDef) (out : Tree) :
    rpu14DefGraph (rpu14SigsCode ss) (rpu14DefCode d) out ↔
      ∃ σ, rptDefSig ss d=some σ ∧ out=rpu14SigCode σ := by
  constructor
  · intro h;exact h ss d rfl rfl
  · intro h ss' d' hs hd
    have hs' := rpu14Codec_injective _ _ rpu14SigsDecode_code hs
    have hd' := rpu14Codec_injective _ _ rpu14DefDecode_code hd
    subst ss' d'
    exact h

theorem rpu14CheckGraph_code (ds : List RptDef) (out : Tree) :
    rpu14CheckGraph (rpu14DefsCode ds) out ↔
      ∃ ss, rptCheck ds=some ss ∧ out=rpu14SigsCode ss := by
  constructor
  · intro h;exact h ds rfl
  · intro h ds' hd
    have hd' := rpu14Codec_injective _ _ rpu14DefsDecode_code hd
    subst ds'
    exact h

theorem rpu14DefCode_plain_shape {a : Tree} {d : RptDef} (h : fork leaf a=rpu14DefCode d) :
    ∃ e, d=.plain e ∧ a=rpu14FoCode e := by
  cases d with
  | plain e => exact ⟨e,rfl,(Tree.fork.inj h).2⟩
  | fold a b c ms ml mr => simp [rpu14DefCode] at h

theorem rpu14DefCode_fold_shape {a b c ms ml mr : Tree} {d : RptDef}
    (h : fork (stem leaf) (fork a (fork b (fork c (fork ms (fork ml mr)))))=rpu14DefCode d) :
    ∃ f0 f1 f2 m0 m1 m2, d=.fold f0 f1 f2 m0 m1 m2 ∧
      a=num f0 ∧ b=num f1 ∧ c=num f2 ∧ ms=rpu14ModeCode m0 ∧ ml=rpu14ModeCode m1 ∧ mr=rpu14ModeCode m2 := by
  cases d with
  | plain e => simp [rpu14DefCode] at h
  | fold f0 f1 f2 m0 m1 m2 =>
    have hp := (Tree.fork.inj h).2
    have hq := (Tree.fork.inj hp).2
    have hr := (Tree.fork.inj hq).2
    have hs := (Tree.fork.inj hr).2
    have ht := (Tree.fork.inj hs).2
    exact ⟨f0,f1,f2,m0,m1,m2,rfl,(Tree.fork.inj hp).1,(Tree.fork.inj hq).1,(Tree.fork.inj hr).1,
      (Tree.fork.inj hs).1,(Tree.fork.inj ht).1,(Tree.fork.inj ht).2⟩

end Tree
end TreeCalculus
