/-
# Assemblies and entailment for eager tree-net application

**`assemblies_equiv_tree`** and **`assemblies_equiv_k1`** apply
`AsmGen.equivalence_of_pca` to the eager tree-net PCA. `toTree`, `ofTree`
and their morphism actions additionally give an explicit isomorphism with
the existing `Tree.Asm`: functions and realizability predicates are kept,
and tracking is transported through soundness and adequacy.

**`net_entails_iff_tree`** identifies entailment on every predicate fibre.
**`net_entails_iff_kleene`** uses the existing `Tree.entails_iff_kleene`;
**`entK_iff_net`** uses `Tree.entK_iff_trees` for any `Tree.KleeneAlg`.
The separate Mathlib bridge `Bridge.effective_tripos` instantiates the latter
tree comparison with Mathlib's partial-recursive codes; it is not imported here.

Not proved here. A general realizability topos over a PCA and a mechanized
tripos-to-topos construction are absent from this interface. Thus the formal
conclusions here are assembly equivalences and equality of entailment fibres,
not a newly constructed equivalence of topos categories. The usual passage
from the effective tripos to the effective topos is not formalized here.
-/
import TreeCalculus.AsmGenNetPca
import TreeCalculus.AsmGen

namespace TreeCalculus.AsmGen.Net

/-- Generic assemblies over net application are equivalent to tree assemblies. -/
theorem assemblies_equiv_tree : Nonempty (AsmGen.Equivalence pk1Net pk1Tree) :=
  AsmGen.equivalence_of_pca pk1Net_equiv_tree

/-- Generic assemblies over net application are equivalent to K1 assemblies. -/
theorem assemblies_equiv_k1 : Nonempty (AsmGen.Equivalence pk1Net pk1K1) :=
  AsmGen.equivalence_of_pca pk1Net_equiv

/-- Keep the carrier and realizability predicate in the existing tree interface. -/
def toTree (X : AsmGen.Asm pk1Net) : Tree.Asm :=
  ⟨X.carrier, X.real, X.inhab⟩

/-- Regard an existing tree assembly as realized by eager compiled net runs. -/
def ofTree (X : Tree.Asm) : AsmGen.Asm pk1Net :=
  ⟨X.carrier, X.real, X.inhab⟩

/-- A tree tracks a function by net application exactly when it tracks by Eval. -/
theorem tracks_net_iff_tree (X Y : AsmGen.Asm pk1Net) (e : Tree)
    (f : X.carrier → Y.carrier) :
    AsmGen.Tracks X Y e f ↔ Tree.Asm.Tracks (toTree X) (toTree Y) e f := by
  constructor
  · intro ht x a ha
    obtain ⟨b, hb, hr⟩ := ht x a ha
    exact ⟨b, (netApp_iff_eval _ _ _).mp hb, hr⟩
  · intro ht x a ha
    obtain ⟨b, hb, hr⟩ := ht x a ha
    exact ⟨b, (netApp_iff_eval _ _ _).mpr hb, hr⟩

/-- Forward morphism action, keeping the tracked function. -/
def toTreeHom {X Y : AsmGen.Asm pk1Net} (f : AsmGen.Hom X Y) :
    Tree.Asm.Hom (toTree X) (toTree Y) :=
  ⟨f.fn, by
    obtain ⟨e, he⟩ := f.tracked
    exact ⟨e, (tracks_net_iff_tree X Y e f.fn).mp he⟩⟩

/-- Backward morphism action, implementing each tracking application by a net run. -/
def ofTreeHom {X Y : Tree.Asm} (f : Tree.Asm.Hom X Y) :
    AsmGen.Hom (ofTree X) (ofTree Y) :=
  ⟨f.fn, by
    obtain ⟨e, he⟩ := f.tracked
    exact ⟨e, (tracks_net_iff_tree (ofTree X) (ofTree Y) e f.fn).mpr he⟩⟩

/-- The object maps are inverse on net assemblies. -/
theorem ofTree_toTree (X : AsmGen.Asm pk1Net) : ofTree (toTree X) = X := rfl

/-- The object maps are inverse on existing tree assemblies. -/
theorem toTree_ofTree (X : Tree.Asm) : toTree (ofTree X) = X := rfl

/-- The morphism maps are inverse on net assembly morphisms. -/
theorem ofTreeHom_toTreeHom {X Y : AsmGen.Asm pk1Net} (f : AsmGen.Hom X Y) :
    ofTreeHom (toTreeHom f) = f := AsmGen.Hom.ext rfl

/-- The morphism maps are inverse on existing tree assembly morphisms. -/
theorem toTreeHom_ofTreeHom {X Y : Tree.Asm} (f : Tree.Asm.Hom X Y) :
    toTreeHom (ofTreeHom f) = f := Tree.Asm.Hom.ext rfl

/-- The forward morphism action preserves identity. -/
theorem toTree_id (X : AsmGen.Asm pk1Net) :
    toTreeHom (AsmGen.id X) = Tree.Asm.id (toTree X) := Tree.Asm.Hom.ext rfl

/-- The backward morphism action preserves identity. -/
theorem ofTree_id (X : Tree.Asm) :
    ofTreeHom (Tree.Asm.id X) = AsmGen.id (ofTree X) := AsmGen.Hom.ext rfl

/-- The forward morphism action preserves composition. -/
theorem toTree_comp {X Y Z : AsmGen.Asm pk1Net} (g : AsmGen.Hom Y Z) (f : AsmGen.Hom X Y) :
    toTreeHom (AsmGen.comp g f) = Tree.Asm.comp (toTreeHom g) (toTreeHom f) :=
  Tree.Asm.Hom.ext rfl

/-- The backward morphism action preserves composition. -/
theorem ofTree_comp {X Y Z : Tree.Asm} (g : Tree.Asm.Hom Y Z) (f : Tree.Asm.Hom X Y) :
    ofTreeHom (Tree.Asm.comp g f) = AsmGen.comp (ofTreeHom g) (ofTreeHom f) :=
  AsmGen.Hom.ext rfl

/-- Net and tree application give exactly the same entailments in every fibre. -/
theorem net_entails_iff_tree {X : Type} (φ ψ : Tree.RPred X) :
    Tree.Entails netApp φ ψ ↔ Tree.Ent φ ψ := by
  rw [netApp_eq_eval]

/-- The existing tree/Kleene entailment comparison applies to net application. -/
theorem net_entails_iff_kleene {X : Type} (φ ψ : Tree.RPred X) :
    Tree.Entails netApp φ ψ ↔ Tree.Entails Tree.KApp φ ψ :=
  (net_entails_iff_tree φ ψ).trans (Tree.entails_iff_kleene φ ψ)

/-- Every Kleene algebra has the same coded entailments as eager tree nets. -/
theorem entK_iff_net (K : Tree.KleeneAlg) {X : Type} (φ ψ : X → Nat → Prop) :
    Tree.EntK K φ ψ ↔ Tree.Entails netApp
      (fun x t => φ x (Tree.code t)) (fun x t => ψ x (Tree.code t)) :=
  (Tree.entK_iff_trees K φ ψ).trans (net_entails_iff_tree _ _).symm

end TreeCalculus.AsmGen.Net
