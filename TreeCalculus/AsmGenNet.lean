/-
# The PCA and assemblies of eager tree calculus on interaction nets

**`Net.netApp_iff_eval`** connects finite finishing compiled net runs to
strict tree application. **`Net.pk1Net_eq_tree`** identifies their PCA with
`pk1Tree`; **`Net.pk1Net_equiv`** and **`Net.pk1NetGodel`** give its K1
equivalence and internal Gödel numbering. **`Net.assemblies_equiv_tree`**
uses `AsmGen.equivalence_of_pca`, while the concrete object and morphism maps
agree with existing `Tree.Asm`. Entailment is exactly tree entailment, hence
has the existing Kleene comparisons. **`Net.netAppC_iff_evalNet`** and
**`Net.netAppC_comparison_evalC`** additionally identify exact interaction costs.
All declarations are in `TreeCalculus.AsmGen.Net`.

Not proved here. This entry point concerns trees represented and applied by
eager compiled nets, not arbitrary interaction nets. No general realizability
topos or mechanized tripos-to-topos construction is added; categorical
conclusions are limited to assemblies and the stated entailment comparisons.
-/
import TreeCalculus.AsmGenNetAssemblies
import TreeCalculus.AsmGenNetCost
