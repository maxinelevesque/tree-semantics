/-
# A finishing K net whose suspended argument has no strict value

**`discarded_divergence`** instantiates `k_suspension_sound` with the
repository's self-applied `Tree.omegaT`. The demanded K net finishes in
27 interactions, reads back a leaf, and has no other agents or scalar loops.
**`discarded_no_strict_value`** proves that the corresponding closed expression
has no strict `TC.EvalTm` result; **`suspended_no_value`** proves its stored
application has no `Tree.Eval` result. `discarded_every_run` bounds every
prefix by 27 and extends it to the same final named net.

This is a term-level instance of the K-discard separation discussed in
`LaterStep.later_value_hole`, not a simulation of that eliminator. [disp]
The ε/P distinction is a precedent only (`disp-ic.md` §2.4).

Not proved here. The exact S-rule/recursive-eliminator example in
`later_value_hole` is not compiled here. General suspended-compilation
soundness, lazy completeness, and at-most-once evaluation remain open.
-/
import TreeCalculus.IxLazyK
import TreeCalculus.Eager

namespace TreeCalculus.Ix.Lazy

/-- Constructor readback for the extended signature; suspended or consumer
principals do not count as constructor values. -/
def readback (N : Net lazySig) : Nat → Port → Option Tree
  | 0, _ => none
  | fuel + 1, q =>
    match N.wire q with
    | some (.principal a) =>
      match N.agents a with
      | some (.old .L) => some .leaf
      | some (.old .S) => (readback N fuel (.auxiliary a 0)).map Tree.stem
      | some (.old .F) => do
        let f ← readback N fuel (.auxiliary a 0)
        let x ← readback N fuel (.auxiliary a 1)
        pure (.fork f x)
      | _ => none
    | _ => none

/-- The signature embedding preserves actual constructor readback. -/
theorem readback_eager_image (N : Net TC.treeSig) (fuel : Nat) (q : Port) :
    readback (eagerEmbedding.toMorphism.net N) fuel q = TC.readback N fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    cases hw : N.wire q with
    | none => simp [readback, TC.readback, Polar.Morphism.net, hw]
    | some p =>
      cases p with
      | free i => simp [readback, TC.readback, Polar.Morphism.net, hw]
      | auxiliary a i => simp [readback, TC.readback, Polar.Morphism.net, hw]
      | principal a =>
        cases ha : N.agents a with
        | none => simp [readback, TC.readback, Polar.Morphism.net, hw, ha, Option.map]
        | some k =>
          cases k <;> simp [readback, TC.readback, Polar.Morphism.net,
            eagerEmbedding, hw, ha, Option.map]
          · exact congrArg (fun v : Option Tree => v.map Tree.stem)
              (ih (.auxiliary a 0))
          · have h₀ := ih (.auxiliary a 0)
            have h₁ := ih (.auxiliary a 1)
            change ((readback (eagerEmbedding.toMorphism.net N) fuel (.auxiliary a 0)).bind
              fun f => (readback (eagerEmbedding.toMorphism.net N) fuel
                (.auxiliary a 1)).bind fun x => some (Tree.fork f x)) = _
            rw [h₀, h₁]

/-- The suspended application is omegaT applied to itself. -/
def discardedTerm : TC.Tm :=
  .app (.value (.fork .leaf .leaf)) (.app (.value Tree.omegaT) (.value Tree.omegaT))

/-- The expression's argument diverges under strict tree application. -/
theorem suspended_no_value (v : Tree) : ¬ Tree.Eval Tree.omegaT Tree.omegaT v :=
  fun h => Tree.omegaT_div v h.evalD

/-- Strict expression evaluation cannot discard its diverging argument. -/
theorem discarded_no_strict_value (v : Tree) : ¬ TC.EvalTm discardedTerm v := by
  intro h
  cases h with
  | app _ harg _ =>
    cases harg with
    | app hf hx he =>
      cases hf
      cases hx
      exact suspended_no_value _ he

/-- A demanded K application erases the divergent suspension and all its
stored syntax, finishing in exactly 27 interactions with readback leaf. -/
theorem discarded_divergence :
    ∃ G, Steps lazyTable (compileK Tree.omegaT Tree.omegaT) 27
        (eagerEmbedding.toMorphism.net G) ∧
      Normal lazyTable (eagerEmbedding.toMorphism.net G) ∧ TC.Output G .leaf ∧
      readback (eagerEmbedding.toMorphism.net G) 1 (.free 0) = some .leaf ∧
      ∀ v, ¬ TC.EvalTm discardedTerm v := by
  obtain ⟨G, hs, hn, ho, hr⟩ := k_suspension_sound Tree.omegaT Tree.omegaT
  have count : 3 + TC.treeSize Tree.omegaT + TC.treeSize Tree.omegaT = 27 := by decide
  exact ⟨G, count ▸ hs, hn, ho, (readback_eager_image G 1 (.free 0)).trans hr,
    discarded_no_strict_value⟩

/-- Every run prefix extends to the same result, within the same 27-step
budget; there is no infinite run of this net. -/
theorem discarded_every_run :
    ∃ G, TC.Output G .leaf ∧
      (∀ k C, Steps lazyTable (compileK Tree.omegaT Tree.omegaT) k C →
        k ≤ 27 ∧ Steps lazyTable C (27 - k) (eagerEmbedding.toMorphism.net G)) ∧
      ¬ ∃ s : Nat → Net lazySig, s 0 = compileK Tree.omegaT Tree.omegaT ∧
        ∀ i, Step lazyTable (s i) (s (i + 1)) := by
  obtain ⟨G, hs, hn, ho, _, _⟩ := discarded_divergence
  have hw := compileK_wf Tree.omegaT Tree.omegaT
  exact ⟨G, ho, (fun _ _ hr => Steps.bound lazyTable_wellFormed
    lazyTable_deterministic hw hs hn hr),
    Ix.no_infinite_run lazyTable_wellFormed lazyTable_deterministic hw hs hn⟩

end TreeCalculus.Ix.Lazy
