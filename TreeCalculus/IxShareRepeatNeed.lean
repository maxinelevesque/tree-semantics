/-
# A complete need run with repeated identical applications

**`Repeated.run`** composes nineteen checked F3 events. **`output`** proves
that exactly one stem and its leaf remain, with no other agents or loops.
**`need_count`** gives `NeedCount source (stem leaf) 19`, hence fixes every
finishing schedule through `NeedCount.finishing`. Both triage branches run.

Not proved here. This is a finite repeated-application example, not a general
S simulation or a family-optimality theorem. Its memo and heap comparisons
are proved separately, with their own resource units.
-/
import TreeCalculus.IxShareRepeatRun4

namespace TreeCalculus.Ix.Share.Repeated

def labels : List Event.Label := [((.base 0), (.base 1)), (n0_0, (.base 2)), (n1_0, (.base 3)), (n2_0, (.base 14)), (n2_3, n2_1), (n4_0, (.base 4)), (n5_0, (.base 5)), (n6_0, n3_0), (n4_1, (.base 6)), (n0_1, n8_0), (n7_0, (.base 7)), (n7_1, (.base 8)), (n9_0, n2_2), (n12_0, (.base 9)), (n13_0, (.base 10)), (n14_0, n3_1), (n12_1, (.base 11)), (n15_0, (.base 12)), (n15_1, (.base 13))]
theorem run : Event.Run Lazy.Need.needTable start labels after18 :=
  .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5 (.cons step6 (.cons step7 (.cons step8 (.cons step9 (.cons step10 (.cons step11 (.cons step12 (.cons step13 (.cons step14 (.cons step15 (.cons step16 (.cons step17 (.cons step18 (.nil _)))))))))))))))))))

set_option maxRecDepth 8192 in
theorem output : Lazy.Need.Output after18 (.stem .leaf) := by
  refine ⟨[n9_1, n16_0], ⟨.stem (by decide) (by decide)
    (.leaf (by decide) (by decide)), by decide, ?_⟩, ?_, by decide⟩
  · intro a ha
    simp [Port.owner]
  · intro x
    have h := support18 x
    change ((after18.agents x).map Lazy.Need.forgetKind).isSome ↔ _
    cases ha : after18.agents x with
    | none =>
      change (false = true) ↔ _
      simpa [ha, names18, List.mem_cons, or_comm, or_left_comm, or_assoc] using h
    | some k =>
      change (true = true) ↔ _
      simpa [ha, names18, List.mem_cons, or_comm, or_left_comm, or_assoc] using h

/-- Both repeated triage applications run on the net; the final value is complete. -/
theorem need_count : NeedCount source (.stem .leaf) 19 :=
  ⟨after18, run.steps, output⟩

end TreeCalculus.Ix.Share.Repeated
