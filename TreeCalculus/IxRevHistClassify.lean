/-
# The archive table's rule-local reversibility obstructions

**`history_components`** classifies the fifteen rule graphs. All except K
dispatch and leaf-triage are connected; those two retain a separate ordinary
wire component. **`k_bodyClash`** and **`leafTriage_bodyClash`** exhibit their
self-clashes by swapping the two ends of that wire while leaving every
archive attachment fixed. Consequently **`history_not_bodyReversible`**
refutes W2's finite rule-body surrogate for this table. **`k_collision`**
realizes the obstruction by well-formed sources with isomorphic reducts;
**`not_unrestricted_injective`** refutes unrestricted predecessor uniqueness.

Not proved here. `BodyClash` is not Salikhmetov's pre-indirection clash, and
W3's Proposition 6 gap remains. No Salikhmetov classification is inferred
from passing a local test. The checked obstructions explain why the local
recovery theorem needs paired framings. Inverting intermediate steps still
needs ordinary wire seams or a sufficiently strong preserved pairing
invariant; compiled inputs are recovered from the archive cap in
`IxRevHistRecover` without either.
-/
import TreeCalculus.IxRevHist
import TreeCalculus.IxRevBodyRealize

namespace TreeCalculus.Ix.Rev.Hist

/-- Components in `tags` order: only the two ordinary return-wire rules split. -/
theorem history_components : historyTable.map components =
    [1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by decide

/-- Exact nonempty connectedness classification, not a confluence theorem. -/
theorem history_connected : historyTable.map (fun r => decide (Connected r)) =
    [true, true, true, false, true, true, false, true, true,
      true, true, true, true, true, true] := by decide

/-- K's ordinary return wire can be reversed independently of its archive. -/
theorem k_bodyClash : BodyClash Tag.TL.rule Tag.TL.rule := by
  apply (bodyClash_iff_witness _ _).mpr
  exact ⟨by decide, [2, 1, 0, 3, 4, 5, 6, 7], [0, 1], by decide, by decide⟩

/-- Leaf triage has the same unmarked ordinary return-wire obstruction. -/
theorem leafTriage_bodyClash : BodyClash Tag.SelL.rule Tag.SelL.rule := by
  apply (bodyClash_iff_witness _ _).mpr
  exact ⟨by decide, [3, 1, 2, 0, 4, 5, 6, 7, 8, 9], [0, 1, 2], by decide, by decide⟩

/-- This archive extension does not satisfy W2's finite body criterion. -/
theorem history_not_bodyReversible : ¬ BodyReversible historyTable := by
  intro h
  exact h.2 Tag.TL.rule Tag.TL.mem_table Tag.TL.rule Tag.TL.mem_table k_bodyClash

/-- Strict connectedness already fails independently of the clash witness. -/
theorem history_not_all_connected : ¬ (∀ r ∈ historyTable, Connected r) := by
  intro h
  have hc := h Tag.TL.rule Tag.TL.mem_table
  change 2 = 1 at hc
  cases hc

/-- The K obstruction is realized by well-formed nonisomorphic sources,
each with one active pair, whose reducts are structurally isomorphic.
The swap exchanges ordinary slots 0 and 2, whose auxiliary colours differ;
the witnesses cannot share one fixed free-interface polarization. This
refutes only the unrestricted `WF` formulation. -/
theorem k_collision : SingleRedexCollision historyTable Tag.TL.rule Tag.TL.rule :=
  bodyClash_collision Tag.TL.mem_table Tag.TL.mem_table
    (historyTable_wellFormed _ Tag.TL.mem_table)
    (historyTable_wellFormed _ Tag.TL.mem_table) k_bodyClash

/-- The unrestricted inverse specification, without a reachable-state invariant. -/
def UnrestrictedInjective : Prop :=
  ∀ (N M G H : Net historySig), WF N → WF M →
    Step historyTable N G → Step historyTable M H → NetIso G H → NetIso N M

/-- An inverse theorem for arbitrary well-formed nets is false for this table.
Any global recovery interface must restrict admissible archive states. -/
theorem not_unrestricted_injective : ¬ UnrestrictedInjective := by
  intro h
  obtain ⟨N, M, a, b, c, d, hn, hm, hs, ht, hne, hi⟩ := k_collision
  exact hne (h N M _ _ hn hm hs.step ht.step hi)

end TreeCalculus.Ix.Rev.Hist
