/-
# Explicit retained-tree storage recurrences

These are expanded tree-node counts for the actual serialized state/archive,
not allocation, graph sharing, live heap or physical storage. Every retained
packet costs its own size plus a cons node. No history lookup or memo benefit
is credited. Native component execution charges are in gapEpisode_exec.

Not proved here. Item4's pending readback is not imported; no heap theorem is
silently specialized to this agent. Physical copying and cache population
need a concrete implementation and its own simulation/resource proof.
-/
import TreeCalculus.GatAdaptivePushHistory
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat

theorem gapSize_positive : ∀ t : Tree, 1 ≤ Tree.gcSz t
  | .leaf => Nat.le_refl _
  | .stem t => by simp only [Tree.gcSz]; omega
  | .fork a b => by simp only [Tree.gcSz]; omega

def gapArchiveSize : List Tree → Nat
  | [] => 1
  | packet::rest => Tree.gcSz packet + gapArchiveSize rest + 1

theorem gapArchive_size : ∀ packets, Tree.gcSz (gapArchive packets) = gapArchiveSize packets
  | [] => rfl
  | packet::rest => by simp only [gapArchive,Tree.gcSz,gapArchiveSize,gapArchive_size rest]

theorem gapArchive_size_lower : ∀ packets, 2*packets.length+1 ≤ gapArchiveSize packets
  | [] => by simp [gapArchiveSize]
  | packet::rest => by
    have hp := gapSize_positive packet
    have hr := gapArchive_size_lower rest
    simp only [gapArchiveSize,List.length_cons]
    omega

theorem gapState_size (s : gapState) :
    Tree.gcSz (gapStateCode s) = Tree.gcSz (gtPres gapPresentation) + s.allowance+s.epoch+
      Tree.gcSz (gapInstalled s) + gapArchiveSize s.history + 6 := by
  simp only [gapStateCode,Tree.gcSz,Tree.gcSz_num,gapArchive_size]
  omega

theorem gapAfter_archive_size (s : gapState) (bit : Bool) (packet : Tree) :
    gapArchiveSize (gapAfter s bit packet).history = Tree.gcSz packet + gapArchiveSize s.history + 1 := rfl

/-- Exact byte-tree storage, including the currently stored executable and
all old received evidence. Installation count is not a storage cost. -/
theorem gapAfter_storage_balance (s : gapState) (bit : Bool) (packet : Tree) (hf : 0 < s.allowance) :
    Tree.gcSz (gapStateCode (gapAfter s bit packet)) + Tree.gcSz (gapInstalled s) =
      Tree.gcSz (gapStateCode s) + Tree.gcSz (r15LoopCapability bit) + Tree.gcSz packet + 1 := by
  rw [gapState_size,gapState_size]
  simp only [gapAfter,gapInstalled,gapArchiveSize]
  omega

def gapSessionStorage (context : Tree) : gapState → List Bool → Nat
  | _, [] => 0
  | s, bit::bits =>
    let next := gapAdvance s context bit
    (if 0 < s.allowance then
      Tree.gcSz (gapGoodPacket s (gapEpisodeEndpoint s (gapSignal bit) context (gapPayload bit)) bit)+1
      else 0) + gapSessionStorage context next bits

theorem gapSession_archive_size (context : Tree) (bits : List Bool) : ∀ s,
    gapArchiveSize (gapSession context s bits).history =
      gapArchiveSize s.history + gapSessionStorage context s bits := by
  induction bits with
  | nil => intro s; simp [gapSession,gapSessionStorage]
  | cons bit bits ih =>
    intro s
    rw [gapSession, ih]
    by_cases hf : 0 < s.allowance <;>
      simp only [gapSessionStorage,gapAdvance,hf,ite_true,ite_false,gapEpisodeState,gapAfter,gapArchiveSize] <;>
      omega

/-- Funded finite sessions must retain at least two nodes per admitted packet;
this claim grants neither free stale evidence nor a memo speedup. -/
theorem gapFunded_storage_lower (context : Tree) (bits : List Bool) (s : gapState)
    (hf : bits.length ≤ s.allowance) :
    2*(s.history.length+bits.length)+1 ≤
      Tree.gcSz (gapArchive (gapSession context s bits).history) := by
  have hh := (gapSession_funded context bits s hf).2.2
  rw [gapArchive_size,← hh]
  exact gapArchive_size_lower _

end Gat
end TreeCalculus
