/-
# One persistent residual per actual interaction

**`records_steps`** proves that every finite well-formed run of the archive
table increases the number of residual cells by exactly its interaction
count. **`record_persists`** proves that every existing residual remains
present across every later step. Both results concern the actual `Ix.Step`
and `Ix.Steps`, without a selected evaluation order or a simulation premise.

Not proved here. The count is per archive-table interaction, not yet per
interaction in a projected eager run. A compiled-program projection and a
whole-input recovery theorem are not supplied. The count measures residual
cells, not their ports, retained data volume, or a minimal history size.
-/
import TreeCalculus.IxRevHist
import TreeCalculus.IxLedgerRun

namespace TreeCalculus.Ix.Rev.Hist

/-- Count residual cells while giving ordinary live cells weight zero. -/
def recordWeight : Kind → Int
  | .live _ => 0
  | .record _ => 1
  | .cap _ => 0

/-- Every rule produces one record and consumes no records. -/
theorem record_increment : Ledger.UniformBurn recordWeight historyTable (-1) := by
  unfold Ledger.UniformBurn
  decide

/-- **Every actual run leaves exactly one additional residual per step.** -/
theorem records_steps {N M : Net historySig} {n : Nat} (hw : WF N)
    (h : Steps historyTable N n M) :
    Ledger.count recordWeight M = Ledger.count recordWeight N + (n : Int) := by
  have hc := Ledger.uniform_size_law historyTable_wellFormed record_increment hw h
  omega

/-- Existing records cannot be consumed, even in arbitrary surrounding nets. -/
theorem record_persists {N M : Net historySig} (hw : WF N)
    (h : Step historyTable N M) {n : Name} {t : Tag}
    (hn : N.agents n = some (.record t)) : M.agents n = some (.record t) := by
  cases h with
  | @fire r a b hr ha hb hj _ =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    have hna : n ≠ a := by
      intro he
      subst n
      rw [hn] at ha
      cases ha
    have hnb : n ≠ b := by
      intro he
      subst n
      rw [hn] at hb
      cases hb
    rw [fire_agents_old hw (by rw [ha]; rfl) (by rw [hn]; rfl) hna hnb]
    exact hn

/-- Residual presence is preserved throughout an arbitrary finite run. -/
theorem records_persist {N M : Net historySig} {k : Nat} (hw : WF N)
    (h : Steps historyTable N k M) {n : Name} {t : Tag}
    (hn : N.agents n = some (.record t)) : M.agents n = some (.record t) := by
  induction h with
  | refl => exact hn
  | step hs _ ih =>
    exact ih (hs.wf historyTable_wellFormed hw) (record_persists hw hs hn)

end TreeCalculus.Ix.Rev.Hist
