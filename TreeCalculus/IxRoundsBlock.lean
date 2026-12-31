/-
# Serializing a finite partitioned clock into substrate micro-steps

**`serialUpdate_eq_update`** proves that updating every block of a finite
partition once, in any enumeration, gives exactly `Block.update`. Each local
map reads only its own block, so earlier updates leave the input of every
remaining block unchanged. Empty fibers are allowed.

**`blockSubstrate`** turns individually labelled block updates into a substrate,
under an explicit local projection contract. **`clock_projects`** shows that
the whole partitioned clock projects to a net run with at most one interaction
per listed block. The premise is a contract to verify for an implementation;
it is not a fact about disp [disp], `docs/interaction-nets/disp-ic.md` section 4.

Not proved here. A whole clock need not project to a single interaction:
several blocks can rewrite in one clock. The micro-step is one block update,
not the simultaneous clock. No locality contract, fairness, net encoding,
finite occupied-block reduction for infinite grids, or correspondence with
net maximal rounds is established for a concrete lattice.
-/
import TreeCalculus.IxRoundsSubstrate
import TreeCalculus.IxBlock

namespace TreeCalculus.Ix.Rounds

variable {ι β σ : Type}

/-- Apply one fiber map, leaving every other block unchanged. -/
noncomputable def updateOne (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (b : β) (c : ι → σ) : ι → σ := by
  classical
  exact fun i => if hi : blk i = b then F b (Block.restrict blk c b) ⟨i, hi⟩ else c i

theorem restrict_updateOne_same (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (b : β) (c : ι → σ) :
    Block.restrict blk (updateOne blk F b c) b = F b (Block.restrict blk c b) := by
  funext i
  simp only [Block.restrict, updateOne, dite_eq_left i.property]

theorem restrict_updateOne_other (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (b d : β) (c : ι → σ) (hne : d ≠ b) :
    Block.restrict blk (updateOne blk F b c) d = Block.restrict blk c d := by
  funext i
  have hi : blk i.val ≠ b := fun he => hne (i.property.symm.trans he)
  simp only [Block.restrict, updateOne, dite_eq_right hi]

/-- Execute the listed blocks in order. -/
noncomputable def serialUpdate (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b) :
    List β → (ι → σ) → (ι → σ)
  | [], c => c
  | b :: bs, c => serialUpdate blk F bs (updateOne blk F b c)

/-- A block is changed exactly when it occurs in the distinct enumeration. -/
theorem restrict_serialUpdate [DecidableEq β] (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (bs : List β) (hnd : bs.Nodup) (c : ι → σ) (b : β) :
    Block.restrict blk (serialUpdate blk F bs c) b =
      if b ∈ bs then F b (Block.restrict blk c b) else Block.restrict blk c b := by
  classical
  induction bs generalizing c with
  | nil => simp [serialUpdate]
  | cons a as ih =>
    have hparts := List.nodup_cons.mp hnd
    by_cases he : b = a
    · subst b
      simp only [serialUpdate, ih hparts.2, ite_eq_right hparts.1,
        restrict_updateOne_same, List.mem_cons_self, ite_true]
    · simp only [serialUpdate, ih hparts.2,
        restrict_updateOne_other blk F a b c he, List.mem_cons, he, false_or]

/-- A full finite clock equals sequential execution of its blocks in any order. -/
theorem serialUpdate_eq_update (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (bs : List β) (hnd : bs.Nodup) (hall : ∀ b, b ∈ bs) (c : ι → σ) :
    serialUpdate blk F bs c = Block.update blk F c := by
  classical
  funext i
  have hh := restrict_serialUpdate blk F bs hnd c (blk i)
  rw [ite_eq_left (hall (blk i))] at hh
  exact congrFun hh ⟨i, rfl⟩

variable {S : Signature} {T : Table S}

/-- The local projection obligation for individually labelled block updates.
For disp this remains an assumption [disp], `disp-ic.md` section 4. -/
def BlockSound (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (project : (ι → σ) → Net S) (label : β → (ι → σ) → Option Event.Label) : Prop :=
  ∀ b c, match label b c with
    | none => project c = project (updateOne blk F b c)
    | some e => Event.LStep T (project c) e (project (updateOne blk F b c))

/-- One block update is a substrate micro-step under the local contract. -/
noncomputable def blockSubstrate (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (project : (ι → σ) → Net S) (label : β → (ι → σ) → Option Event.Label)
    (hs : BlockSound (T := T) blk F project label) : Substrate T where
  State := ι → σ
  project := project
  micro c e d := ∃ b, e = label b c ∧ d = updateOne blk F b c
  sound := by
    rintro c d e ⟨b, rfl, rfl⟩
    exact hs b c

/-- Labels retain their order in the sequential block execution. -/
noncomputable def blockLabels (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (label : β → (ι → σ) → Option Event.Label) :
    List β → (ι → σ) → List (Option Event.Label)
  | [], _ => []
  | b :: bs, c => label b c :: blockLabels blk F label bs (updateOne blk F b c)

theorem blockLabels_length (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (label : β → (ι → σ) → Option Event.Label) (bs : List β) (c : ι → σ) :
    (blockLabels blk F label bs c).length = bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [blockLabels, List.length_cons, ih]

/-- Serialization is an actual trace in the induced block substrate. -/
theorem serialUpdate_trace (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (project : (ι → σ) → Net S) (label : β → (ι → σ) → Option Event.Label)
    (hs : BlockSound (T := T) blk F project label) (bs : List β) (c : ι → σ) :
    Trace (blockSubstrate blk F project label hs) c (blockLabels blk F label bs c)
      (serialUpdate blk F bs c) := by
  induction bs generalizing c with
  | nil => exact .nil _
  | cons b bs ih => exact .cons ⟨b, rfl, rfl⟩ (ih _)

/-- A finite simultaneous clock projects to a net run, with at most one
interaction per block. It need not project to at most one interaction overall. -/
theorem clock_projects (blk : ι → β)
    (F : (b : β) → Block.Local blk σ b → Block.Local blk σ b)
    (project : (ι → σ) → Net S) (label : β → (ι → σ) → Option Event.Label)
    (hs : BlockSound (T := T) blk F project label)
    (bs : List β) (hnd : bs.Nodup) (hall : ∀ b, b ∈ bs) (c : ι → σ) :
    ∃ es, Event.Run T (project c) es (project (Block.update blk F c)) ∧
      es.length ≤ bs.length := by
  have hr := (serialUpdate_trace blk F project label hs bs c).project
  change Event.Run T (project c) (eraseTransport (blockLabels blk F label bs c))
    (project (serialUpdate blk F bs c)) at hr
  rw [serialUpdate_eq_update blk F bs hnd hall c] at hr
  refine ⟨eraseTransport (blockLabels blk F label bs c), hr, ?_⟩
  calc
    (eraseTransport (blockLabels blk F label bs c)).length ≤
        (blockLabels blk F label bs c).length := eraseTransport_length_le _
    _ = bs.length := blockLabels_length blk F label bs c

end TreeCalculus.Ix.Rounds
