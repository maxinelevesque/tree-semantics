/-
# Generic assemblies and PCA comparison

This entry point collects assemblies over any `Pk1Pca`, their category
laws and terminal object (`AsmGenCore`), the action of applicative morphisms
and equivalence of assembly categories (`AsmGenMor`), and the concrete
isomorphism with the existing tree assemblies (`AsmGenTree`). All names are
in `TreeCalculus.AsmGen`.

**`equivalence_of_pca`** states that applicatively equivalent PCAs have
equivalent categories of assemblies, with explicit functors and natural
isomorphisms. **`ofTree_toTree`**, **`toTree_ofTree`**, and their hom-set
counterparts establish exact agreement with the tree-specific development.
`identityIso` and `compositionIso` give the functorial comparison maps.

Not proved here. Binary products and other finite limits over arbitrary
PCAs, general realizability toposes, geometric morphisms and Longley's
correspondence, the PCA of tree calculus on nets, and combinator-PCA or
reflection conjectures are outside this development.
-/
import TreeCalculus.AsmGenMor
import TreeCalculus.AsmGenTree
