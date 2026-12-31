/-
# Exact eager costs and a growing lazy-discard separation

`copyFunction` is S with both branches leaf; on z it returns fork z (stem z).
**`copy_eager`** computes its exact eager cost as size(z)+5. `tall n` has n+1
constructors. **`discard_need_eager`** compares the same closed program
K leaf (copyFunction (tall n)): the specialized lazy K compiler takes n+8
interactions and the eager compiler takes 3*n+12, a gap of 2*n+4.

The K compiler is the existing `Lazy.compileK` in Need's conservative old
signature plane. Its discarded application is genuinely suspended; no S
dispatch is performed in this lazy run. This scope avoids assuming general
soundness of the new S dispatcher. Both runs return leaf with no garbage.

Not proved here. This is an additive growing gap, not a separation of
asymptotic complexity classes. The N-driven general compiler is not identified
with the specialized K compiler. Heap time and memo counts for this family
are separate from the interaction comparison; conversion is not priced here.
-/
import TreeCalculus.IxShareModels
import TreeCalculus.IxTreeCostCompare

namespace TreeCalculus.Ix.Share

/-- S whose two branches apply the same leaf function. -/
def copyFunction : Tree := .fork (.stem .leaf) .leaf

/-- Result of the common copying application. -/
def copyValue (z : Tree) : Tree := .fork z (.stem z)

/-- Eager S performs a size-priced copy and three constructor applications. -/
theorem copy_eager (z : Tree) : TC.Cost.EvalNet copyFunction z (copyValue z) (z.size + 5) := by
  have h := TC.Cost.EvalNet.s (.leaf z) (.leaf z) (.stem z (.stem z))
  exact h.cast (by rw [TC.treeSize_eq_size]; omega)

/-- A family with unbounded constructor size. -/
def tall : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (tall n)

theorem tall_size (n : Nat) : (tall n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tall, Tree.size, ih]

/-- The very same source term is used by strict and lazy evaluation. -/
def discardTerm (n : Nat) : TC.Tm :=
  .app (.value (.fork .leaf .leaf)) (.app (.value copyFunction) (.value (tall n)))

/-- Exact all-rule eager interaction cost, including evaluating the discarded argument. -/
theorem discard_eager (n : Nat) : TC.Cost.EvalTmN (discardTerm n) .leaf (3 * n + 12) := by
  have h := TC.Cost.EvalTmN.app (.value (.fork .leaf .leaf))
    (TC.Cost.EvalTmN.app (.value copyFunction) (.value (tall n)) (copy_eager (tall n)))
    (TC.Cost.EvalNet.k .leaf (copyValue (tall n)))
  have eq : 0 + (0 + 0 + ((tall n).size + 5)) +
      (2 + TC.treeSize (copyValue (tall n))) = 3 * n + 12 := by
    simp only [copyValue, TC.treeSize_eq_size, Tree.size, tall_size]
    omega
  exact eq ▸ h

/-- Specialized lazy K compilation, embedded literally in the need table. -/
def discardNet (n : Nat) : Net Lazy.Need.needSig :=
  Lazy.Need.oldEmbedding.toMorphism.net (Lazy.compileK copyFunction (tall n))

/-- This compiler returns leaf without forcing its discarded S application. -/
theorem discard_need (n : Nat) :
    ∃ G, Steps Lazy.Need.needTable (discardNet n) (n + 8) G ∧
      Lazy.Need.Output G .leaf ∧
      Normal Lazy.Need.needTable G ∧
      Lazy.readback (Lazy.Need.forget.net G) 1 (.free 0) = some .leaf := by
  obtain ⟨G, hs, _, ho, _⟩ := Lazy.k_suspension_sound copyFunction (tall n)
  have eq : 3 + TC.treeSize copyFunction + TC.treeSize (tall n) = n + 8 := by
    simp only [copyFunction, TC.treeSize_eq_size, Tree.size, tall_size]
    omega
  let H := Lazy.Need.oldEmbedding.toMorphism.net (Lazy.eagerEmbedding.toMorphism.net G)
  have hout : Lazy.Need.Output H .leaf := by
    change Lazy.Output (Lazy.Need.forget.net H) .leaf
    have heq : Lazy.Need.forget.net H = Lazy.eagerEmbedding.toMorphism.net G := by
      apply Net.ext'
      · intro a
        change (((G.agents a).map Lazy.Kind.old).map Lazy.Need.Kind.old).map
          Lazy.Need.forgetKind = (G.agents a).map Lazy.Kind.old
        cases G.agents a <;> rfl
      · intro p; rfl
      · rfl
      · rfl
    rw [heq]
    exact Lazy.output_of_eager ho
  exact ⟨H, eq ▸ Lazy.Need.old_steps hs, hout, Lazy.Need.output_normal hout,
    Lazy.output_readback hout 1 (by decide)⟩

/-- Every finishing schedule of this lazy compiler has the computed count. -/
theorem discard_need_finishing (n : Nat) {G : Net Lazy.Need.needSig} {k : Nat}
    (hs : Steps Lazy.Need.needTable (discardNet n) k G)
    (hn : Normal Lazy.Need.needTable G) : k = n + 8 := by
  obtain ⟨H, ht, _, hnormal, _⟩ := discard_need n
  have hw : WF (discardNet n) :=
    Lazy.Need.oldEmbedding.toMorphism.wf (Lazy.compileK_wf copyFunction (tall n))
  exact (Steps.unique Lazy.Need.needTable_wellFormed Lazy.Need.needTable_deterministic
    hw ht hnormal hs hn).1

/-- Both counts are computed on the same source; the gap grows by two per n. -/
theorem discard_need_eager (n : Nat) :
    TC.Cost.EvalTmN (discardTerm n) .leaf (3 * n + 12) ∧
    (∃ G, Steps Lazy.Need.needTable (discardNet n) (n + 8) G ∧
      Normal Lazy.Need.needTable G) ∧
    (n + 8) + (2 * n + 4) = 3 * n + 12 ∧ n + 8 < 3 * n + 12 := by
  obtain ⟨G, hs, _, hn, _⟩ := discard_need n
  exact ⟨discard_eager n, ⟨G, hs, hn⟩, by omega, by omega⟩

/-- A linear leaf application already has a strictly smaller eager count
than the fully normalizing need driver on the common one-application program. -/
theorem linear_eager_need :
    TC.Cost.EvalNet .leaf .leaf (.stem .leaf) 1 ∧
    NeedCount (Lazy.Spine.tower 1).syntax (.stem .leaf) 4 ∧ 1 < 4 := by
  obtain ⟨G, hs, ho, _, _⟩ := Lazy.Need.tower_sound 1
  exact ⟨.leaf _, ⟨G, hs, ho⟩, by decide⟩

end TreeCalculus.Ix.Share
