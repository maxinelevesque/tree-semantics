/-
# Updating the instance returned by the guarded network wrapper

The two EvalC runs share the actual instance bytes. Their counts are added
externally. The caller supplies the update instruction, allowance and table.
There is no claim that a single tree constructs this second input, or that
the first certificate still applies after a toggle.
-/
import TreeCalculus.GatAffinePushRecordWrapD
import TreeCalculus.GatAffinePushDriveSize
import TreeCalculus.GatAffinePushUpdateControls

namespace TreeCalculus
namespace Gat

def r15APWDRequest (inst : Tree) (F k : Nat) (table : Tree) : Tree :=
  .fork (.fork (.fork (Tree.num F) inst) (Tree.num k)) table

/-- The selected graph explains both returned fields. Only the instance
field goes into the updater. The supplied table faces the changed tests. -/
def r15APWDNext (x : r15APIVRaw) (inst raw : Tree) (c : Nat) : Prop :=
  r15APHSNoConflict x ∧ r15APHSMergeExact x ∧
  ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
    inst = r15APInstance G b ∧ raw = r15APRawCode (r15AffinePushSolveRaw G b) ∧
    r15APPVEdgesFrom x G b ∧
    (∀ (k F : Nat), x.m ≤ k → ∀ table, ∃ d,
      Tree.EvalC r15APUpdater (r15APWDRequest inst F k table) .leaf d) ∧
    (∀ (e : Fin x.m) (F : Nat), F < r15APPolicy → ∀ table, ∃ d,
      Tree.EvalC r15APUpdater (r15APWDRequest inst F e.val table) .leaf d) ∧
    (∀ (e : Fin x.m) (F : Nat), r15APPolicy ≤ F → ∀ a : r15AffineAssignment x.n,
      ∃ d, Tree.EvalC r15APUpdater (r15APWDRequest inst F e.val (r15APTableCode (Array.ofFn a)))
          (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
            (r15APTripleOutcome a)) (F - r15APPolicy))) d ∧
        c + d ≤ r15APWDWrapB x (r15APWDWidth x.ins) +
          (r15APUpdaterB (r15APSize inst) (r15APSize inst) (r15APSize inst) + 18))

theorem r15APWDNext_of_run (x : r15APIVRaw) (hx : x.WF) {inst raw : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck x.encode (.fork (.fork inst raw) Tree.tt) c) :
    r15APWDNext x inst raw c := by
  obtain ⟨hc, hcls, _⟩ := r15APWDWrap_run x hx (r15APWDWidth x.ins)
    ((r15APWDWidth_le _ _).mp (Nat.le_refl _)) h
  rcases hcls with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, hn, hm, G, b, he, hp⟩
  · cases he
  · cases he
  obtain ⟨hi, hr⟩ := Tree.fork.inj (Tree.fork.inj he).1
  subst inst
  subst raw
  refine ⟨hn, hm, G, b, rfl, rfl, hp, ?_, ?_, ?_⟩
  · intro k F hk table
    obtain ⟨_, hd⟩ := r15APUpdater_denied G b k F hk table
    exact ⟨_, hd⟩
  · intro e F hF table
    obtain ⟨_, hd⟩ := r15APUpdater_underfunded G b e F hF table
    exact ⟨_, hd⟩
  · intro e F hF a
    obtain ⟨d, hd, hb⟩ := r15APUpdater_size G b e F hF a
    exact ⟨d, hd, Nat.add_le_add hc hb⟩

/-- No well-formedness assumption on the raw input. A successful return
forces a decoding for which all three update cases apply. -/
theorem r15APWDNext_decode {I inst raw : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I (.fork (.fork inst raw) Tree.tt) c) :
    ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ r15APWDNext x inst raw c := by
  obtain ⟨_, _, _, _, hu, hf, ht⟩ := r15APWDWrap_every I
  obtain ⟨hr, _⟩ := hu h
  cases hi : r15APIVInputT I with
  | false => cases hr.trans (hf hi).1
  | true =>
    obtain ⟨x, hx, he, _⟩ := ht hi
    subst I
    exact ⟨x, hx, rfl, r15APWDNext_of_run x hx h⟩

/-- The successful shape occurs after a peer learns a missing record.
The two edges of this example give nonempty update choices. -/
theorem r15APWDNext_learning :
    ∃ inst raw c, Tree.EvalC r15APIVGuardSolveCheck r15APWHLearnRaw.encode
      (.fork (.fork inst raw) Tree.tt) c ∧ r15APWDNext r15APWHLearnRaw inst raw c := by
  obtain ⟨hD, _⟩ := r15APWD_ctl_learning
  obtain ⟨_, _, _, _, _, hg, _, _, _, _, hcls⟩ :=
    r15APWDGuard_run _ r15APWH_learnWF 1 hD
  obtain ⟨_, _, _, _, hout, _⟩ := r15APWH_ctl_learning
  rcases hcls with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, _, G, b, he, _⟩
  · cases hout.symm.trans he
  · cases hout.symm.trans he
  rw [he] at hg
  obtain ⟨c, h, _⟩ := r15APWHWrap_stem G b hg
  exact ⟨_, _, c, h, r15APWDNext_of_run _ r15APWH_learnWF h⟩

end Gat
end TreeCalculus
