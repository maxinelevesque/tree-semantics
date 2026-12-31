/-
# Contextual observations after a pending input is produced

**`pending_copy_finish`** applies in any well-formed valid net, given a
finite prefix exposing a tree at a duplicator and a finishing continuation.
Every schedule has the same normal form and total count, including schedules
that interact with the copy before the exposing prefix has finished.
**`pending_counit_sound`** transports `short_sound` through such a prefix,
with its exact count. **`finishing_observation`** transports designated tree
read-backs and counts from one finishing witness to every finishing schedule.

These hypotheses deliberately state both what "eventually carries a tree"
means and which surrounding context finishes. Exposing one tree does not
imply termination of unrelated agents. The observations are the non-vacuous
tree read-backs and charged counts defined in `NetsComonoid`.

Not proved here. Moving an arbitrary shortcut backwards across a producing
prefix, before its input becomes a tree, is not established by the staged
context theorem. An early pending-port example is handled separately in
`NetsComonoidRoute`. General contextual equivalence under arbitrary contexts,
linearity, and the eager tree table remain outside this fragment.
-/
import TreeCalculus.NetsComonoidTriple

namespace TreeCalculus.INet.Comonoid

/-- Any finishing witness fixes counts and all designated observations in every schedule. -/
theorem finishing_observation {q : Nat} {N F G : Net} {m k : Nat}
    (hN : WF N) (h : Steps N m F) (hF : Normal F) (g : Steps N k G) (hG : Normal G)
    (oa : Fin q → Nat) (trees : Fin q → Tree)
    (hout : ∀ i, F.out[oa i]? = some (W.ofTree (trees i))) :
    ObsEq (identityOutputs q) oa oa G k F m := by
  obtain ⟨hk, rfl⟩ := h.unique hN hF g hG
  exact ⟨hk, fun i => ⟨trees i, hout i, hout i⟩⟩

/-- A pending input exposed by a prefix may be copied in any terminating context. -/
theorem pending_copy_finish {N P F G : Net} {p c k : Nat} {n : Name} (t : Tree)
    (hN : WF N) (hV : Valid N) (hp : Steps N p P)
    (hn : P.dup n = some (W.ofTree t))
    (hf : Steps (supply P n (W.ofTree t)) c F) (hF : Normal F)
    (hg : Steps N k G) (hG : Normal G) :
    k = p + Tree.size t + c ∧ G = F := by
  have hc := copy_run t P n hn ((hp.valid hV).fresh (hp.wf hN) (by simp [hn]))
  exact ((hp.trans hc).trans hf).unique hN hF hg hG

/-- The counit shortcut saves exactly twice the exposed value's size after any prefix. -/
theorem pending_counit_sound {N P F : Net} {p : Nat} {n e : Name} {i : Bool} (t : Tree)
    (hN : WF N) (hV : Valid N) (hp : Steps N p P)
    (hn : P.dup n = some (W.ofTree t)) (he : P.era e = some (W.port n i))
    (hF : Normal F) (c : Nat) :
    Steps (short P n e (W.ofTree t)) c F ↔ Steps N (p + (c + 2 * Tree.size t)) F := by
  have hs := short_sound t (hp.wf hN) (hp.valid hV) hn he hF c
  constructor
  · intro h
    exact hp.trans (hs.mp h)
  · intro h
    apply hs.mpr
    have hc := (h.confluent hN hF hp).2
    simpa using hc

/-- Designated tree outputs exposed by copying survive all subsequent context steps. -/
theorem pending_copy_output {N P F : Net} {p c j : Nat} {n : Name} {i : Bool} (t : Tree)
    (_hp : Steps N p P) (hout : P.out[j]? = some (W.port n i))
    (hf : Steps (supply P n (W.ofTree t)) c F) :
    F.out[j]? = some (W.ofTree t) := by
  apply Steps.output_tree hf
  simp [INet.supply, List.getElem?_map, hout, W.subst]

end TreeCalculus.INet.Comonoid
