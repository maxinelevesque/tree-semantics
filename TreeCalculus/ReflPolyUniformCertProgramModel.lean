/-
# Typed literal graphs for complete compiler table and self-knot construction

**`rpu14ProgramGraph_code`**, **`rpu14SelfGraph_code`** and
**`rpu14EntryGraph_code`** identify the actual original table, finite
self-application compiler and final entry trees. Body quotation, selector
and prefix-indexed program construction retain their exact separate graphs.

Not proved here. Finite program-rule soundness/canonical generation,
numeric resource roots and full all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertProgramRules

namespace TreeCalculus
namespace Tree

def rpu14BodyCodeGraph (d i out : Tree) : Prop :=
  ∀ (defn : RptDef) (f : Nat), d=rpu14DefCode defn → i=num f → out=rpu14FoCode (defn.body f)
def rpu14BodyClosureGraph (e out : Tree) : Prop :=
  ∀ body : FO, e=rpu14FoCode body → out=bodyT body
def rpu14SelectorGraph (code out : Tree) : Prop :=
  ∀ P : List FO, code=rpu14ProgramCode P → out=sel P
def rpu14ProgramAuxGraph (ds i out : Tree) : Prop :=
  ∀ (defs : List RptDef) (f : Nat), ds=rpu14DefsCode defs → i=num f →
    out=rpu14ProgramCode (rptProgAux f defs)
def rpu14ProgramGraph (ds out : Tree) : Prop :=
  ∀ defs : List RptDef, ds=rpu14DefsCode defs → out=rpu14ProgramCode (rptProg defs)
def rpu14SelfGraph (code out : Tree) : Prop :=
  ∀ P : List FO, code=rpu14ProgramCode P → out=fxCompile P
def rpu14EntryGraph (ds i out : Tree) : Prop :=
  ∀ (defs : List RptDef) (f : Nat), ds=rpu14DefsCode defs → i=num f → out=fxEntry (rptProg defs) f

theorem rpu14ProgramGraph_code (ds : List RptDef) (out : Tree) :
    rpu14ProgramGraph (rpu14DefsCode ds) out ↔ out=rpu14ProgramCode (rptProg ds) := by
  constructor
  · intro h;exact h ds rfl
  · intro h ds' hd
    have he := rpu14Codec_injective _ _ rpu14DefsDecode_code hd
    subst ds'
    exact h

theorem rpu14SelfGraph_code (P : List FO) (out : Tree) :
    rpu14SelfGraph (rpu14ProgramCode P) out ↔ out=fxCompile P := by
  constructor
  · intro h;exact h P rfl
  · intro h Q hQ
    have he := rpu14Codec_injective _ _ rpu14ProgramDecode_code hQ
    subst Q
    exact h

theorem rpu14EntryGraph_code (ds : List RptDef) (i : Nat) (out : Tree) :
    rpu14EntryGraph (rpu14DefsCode ds) (num i) out ↔ out=fxEntry (rptProg ds) i := by
  constructor
  · intro h;exact h ds i rfl rfl
  · intro h ds' i' hd hi
    have he := rpu14Codec_injective _ _ rpu14DefsDecode_code hd
    have hj := num_injective _ _ hi
    subst ds' i'
    exact h

end Tree
end TreeCalculus
