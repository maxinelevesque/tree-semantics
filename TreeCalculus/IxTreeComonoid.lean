/-
# Observations and ordered duplication in the eager tree table

`OutputPermutation` carries an explicit inverse. **`ObsEq`** compares actual
tree readbacks at designated ports, under that permutation, and equal charged
interaction counts. It forgets names, unobserved context, and scalar loops;
it is not contextual equivalence. Missing readbacks cannot witness it.
**`copy_ordered`** duplicates a value in exactly `Tree.size` interactions,
with either physical output selected first and exact local replacement.
**`cocommutativity`** observes the explicit swap of the two resulting ports.

Not proved here. Counits and iterated copying are in the following modules.
No categorical comonoid object or renaming equivalence of nets is asserted.
-/
import TreeCalculus.IxTreeCopyAll
import TreeCalculus.IxTreeEraseAll

namespace TreeCalculus.Ix.TC.Comonoid

/-- A permutation of a finite observation interface, with a checked inverse. -/
structure OutputPermutation (q : Nat) where
  forward : Fin q → Fin q
  backward : Fin q → Fin q
  left_inv : ∀ i, backward (forward i) = i
  right_inv : ∀ i, forward (backward i) = i

def identityOutputs (q : Nat) : OutputPermutation q :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Exchange the two designated outputs. -/
def swapOutputs : OutputPermutation 2 where
  forward i := ⟨1 - i.val, by omega⟩
  backward i := ⟨1 - i.val, by omega⟩
  left_inv i := by apply Fin.ext; simp; omega
  right_inv i := by apply Fin.ext; simp; omega

/-- All observed ports must read the same actual trees under the permutation. -/
def SameOutputs {q : Nat} (π : OutputPermutation q) (oa ob : Fin q → Port)
    (A B : Net treeSig) : Prop :=
  ∀ i, ∃ t : Tree,
    (∀ fuel, treeDepth t < fuel → readback A fuel (oa i) = some t) ∧
    (∀ fuel, treeDepth t < fuel → readback B fuel (ob (π.forward i)) = some t)

/-- Equal output readbacks and equal charged counts, with explicit permutation. -/
def ObsEq {q : Nat} (π : OutputPermutation q) (oa ob : Fin q → Port)
    (A : Net treeSig) (n : Nat) (B : Net treeSig) (k : Nat) : Prop :=
  n = k ∧ SameOutputs π oa ob A B

/-- Regions of a common tree give observations under any stated permutation. -/
theorem obsEq_of_regions {q : Nat} (π : OutputPermutation q)
    {oa ob : Fin q → Port} {A B : Net treeSig} {n k : Nat} {t : Tree}
    (hc : n = k) (ha : ∀ i, ∃ ns, Region A (oa i) t ns)
    (hb : ∀ i, ∃ ns, Region B (ob i) t ns) : ObsEq π oa ob A n B k := by
  refine ⟨hc, fun i => ?_⟩
  obtain ⟨as, hra⟩ := ha i
  obtain ⟨bs, hrb⟩ := hb (π.forward i)
  exact ⟨t, hra.shape.readback, hrb.shape.readback⟩

/-- Copy with either physical D output selected first (`side = true` selects
auxiliary one). The result order and replacement support follow that choice. -/
theorem copy_ordered (N : Net treeSig) (d : Name) (t : Tree) (ns : List Name)
    (u v : Port) (side : Bool) (hw : WF N) (hd : N.agents d = some .D)
    (hr : Region N (.principal d) t ns) (hn : (d :: ns).Nodup) (huv : u ≠ v)
    (hu : N.wire u = some (.auxiliary d (if side then 1 else 0)))
    (hv : N.wire v = some (.auxiliary d (if side then 0 else 1)))
    (hout : ∀ a ∈ d :: ns, u.owner ≠ some a ∧ v.owner ≠ some a) :
    ∃ G us vs, Steps eagerTable N t.size G ∧ Region G u t us ∧ Region G v t vs ∧
      (us ++ vs).Nodup ∧ LocalChange N G (d :: ns) (us ++ vs) := by
  cases side with
  | false => simpa only [treeSize_eq_size] using copy_local N d t ns u v hw hd hr hn huv hu hv hout
  | true =>
    obtain ⟨G, vs, us, hs, hv', hu', hnd, hc⟩ :=
      copy_local N d t ns v u hw hd hr hn (Ne.symm huv) hv hu
        (fun a ha => ⟨(hout a ha).2, (hout a ha).1⟩)
    refine ⟨G, us, vs, by simpa only [treeSize_eq_size] using hs, hu', hv', ?_, ?_⟩
    · exact (List.perm_append_comm.nodup_iff).mp hnd
    · exact hc.congr (fun _ => Iff.rfl) (by intro a; simp [List.mem_append, or_comm])

/-- A copied value is unchanged by the explicit swap of observation ports. -/
theorem cocommutativity {G : Net treeSig} {u v : Port} {t : Tree} {us vs : List Name}
    (hu : Region G u t us) (hv : Region G v t vs) (n : Nat) :
    ObsEq swapOutputs (fun i => if i.val = 0 then u else v)
      (fun i => if i.val = 0 then u else v) G n G n := by
  apply obsEq_of_regions (t := t) swapOutputs rfl <;>
    intro i <;> split <;> exact ⟨_, by assumption⟩

end TreeCalculus.Ix.TC.Comonoid
