/-
# Output observations and both counit laws for tree duplicators

`OutputPermutation` names the output permutation, with a checked inverse.
`SameOutputs` compares tree read-back at designated output indices, requiring
an actual tree at every designated output. **`ObsEq`** adds equality of the
charged interaction counts. These are observations of a finishing run, not
literal equality of the intermediate nets or an equation in a cartesian
category. `swapOutputs` makes cocommutativity's two-port swap explicit.

**`counit_run`** proves both counits (the Boolean selects the erased output):
copying and erasing leaves the other output carrying the input tree in exactly
twice its size interactions. **`counit_shortcut`** reaches the same wire in
zero interactions after applying the shortcut. **`counit_unique`** quantifies
over every normalizing schedule. **`counit_observation`** compares the ordinary and shortcut read-backs,
recording the exact cost offset. The unshortened counit and a bare wire have
different costs; no cost-preserving equivalence between them is asserted.

Not proved here. Coassociativity and pending-copy results are in the following
`NetsComonoid*` modules. Linearity, free inputs, arbitrary interaction tables,
and categorical comonoid packaging are not supplied by this textual fragment.
-/
import TreeCalculus.Nets

namespace TreeCalculus.INet.Comonoid

/-- An explicitly invertible permutation of a fixed finite output interface. -/
structure OutputPermutation (q : Nat) where
  forward : Fin q → Fin q
  backward : Fin q → Fin q
  left_inv : ∀ i, backward (forward i) = i
  right_inv : ∀ i, forward (backward i) = i

/-- The identity output permutation. -/
def identityOutputs (q : Nat) : OutputPermutation q :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Exchange ports zero and one. -/
def swapOutputs : OutputPermutation 2 where
  forward := fun i => ⟨1 - i.val, by omega⟩
  backward := fun i => ⟨1 - i.val, by omega⟩
  left_inv := fun i => by apply Fin.ext; simp; omega
  right_inv := fun i => by apply Fin.ext; simp; omega

/-- Every selected output reads back a tree, equal under the stated permutation.
Missing outputs and unresolved ports cannot witness this relation. -/
def SameOutputs {q : Nat} (π : OutputPermutation q) (oa ob : Fin q → Nat)
    (A B : Net) : Prop :=
  ∀ i, ∃ t : Tree, A.out[oa i]? = some (W.ofTree t) ∧
    B.out[ob (π.forward i)]? = some (W.ofTree t)

/-- Same designated tree read-backs and the same charged interaction count. -/
def ObsEq {q : Nat} (π : OutputPermutation q) (oa ob : Fin q → Nat)
    (A : Net) (c : Nat) (B : Net) (d : Nat) : Prop :=
  c = d ∧ SameOutputs π oa ob A B

/-- A tree already visible at an output remains there after any interaction. -/
theorem Step.output_tree {N M : Net} {j : Nat} {t : Tree}
    (h : Step N M) (hj : N.out[j]? = some (W.ofTree t)) :
    M.out[j]? = some (W.ofTree t) := by
  cases h with
  | dup => simp [fireDup, List.getElem?_map, hj, sig, W.subst_ofTree]
  | era => exact hj

/-- Existing output read-back is invariant along every reduction schedule. -/
theorem Steps.output_tree {N M : Net} {j k : Nat} {t : Tree}
    (h : Steps N k M) (hj : N.out[j]? = some (W.ofTree t)) :
    M.out[j]? = some (W.ofTree t) := by
  induction h with
  | refl => exact hj
  | step hs _ ih => exact ih (Step.output_tree hs hj)

/-- Erase output `i`; expose the other output on the single free port. -/
def counitNet (t : Tree) (i : Bool) : Net where
  dup := fun x => if x = [] then some (W.ofTree t) else none
  era := fun x => if x = [] then some (W.port [] i) else none
  out := [W.port [] (!i)]

theorem counitNet_wf (t : Tree) (i : Bool) : WF (counitNet t i) :=
  ⟨anti_root _, anti_root _⟩

theorem counitNet_valid (t : Tree) (i : Bool) : Valid (counitNet t i) := by
  refine ⟨sfree_root _ (W.free_ofTree _ _), sfree_root _ ?_, ?_⟩
  · simp [W.Free, counitNet]
  · intro w hw
    simp only [counitNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
    subst w
    simp [W.Free, counitNet]

/-- Both shortcut counits leave the same one-output tree wire. -/
theorem counit_short (t : Tree) (i : Bool) :
    short (counitNet t i) [] [] (W.ofTree t) = done [W.ofTree t] := by
  apply Net.ext'
  · intro x; by_cases hx : x = [] <;> simp [short, unera, INet.supply, counitNet, done, hx]
  · intro x; by_cases hx : x = [] <;> simp [short, unera, INet.supply, counitNet, done, hx]
  · simp [short, unera, INet.supply, counitNet, done, W.subst]

/-- Either output can be erased: exactly `2 * size t` ordinary interactions. -/
theorem counit_run (t : Tree) (i : Bool) :
    Steps (counitNet t i) (2 * Tree.size t) (done [W.ofTree t]) := by
  have h := short_run (i := i) t (N := counitNet t i) (n := []) (k := [])
    (by simp [counitNet]) (by simp [counitNet])
    ((counitNet_valid t i).fresh (counitNet_wf t i) (by simp [counitNet]))
    (fun x hx => by simp [counitNet, below_root_ne hx])
  rwa [counit_short] at h

/-- The left counit erases the first (false) output. -/
theorem counit_left (t : Tree) :
    Steps (counitNet t false) (2 * Tree.size t) (done [W.ofTree t]) := counit_run t false

/-- The right counit erases the second (true) output. -/
theorem counit_right (t : Tree) :
    Steps (counitNet t true) (2 * Tree.size t) (done [W.ofTree t]) := counit_run t true

/-- After the shortcut, either counit requires zero ordinary interactions. -/
theorem counit_shortcut (t : Tree) (i : Bool) :
    Steps (short (counitNet t i) [] [] (W.ofTree t)) 0 (done [W.ofTree t]) := by
  rw [counit_short]
  exact .refl _

/-- Both unshortened counits have the same output and count in every schedule. -/
theorem counit_unique (t : Tree) (i : Bool) {F : Net} {k : Nat}
    (h : Steps (counitNet t i) k F) (hF : Normal F) :
    k = 2 * Tree.size t ∧ F = done [W.ofTree t] :=
  (counit_run t i).unique (counitNet_wf t i) (done_normal _) h hF

/-- Ordinary and shortcut counits have the same read-back with the exact cost offset. -/
theorem counit_observation (t : Tree) (i : Bool) {F G : Net} {k l : Nat}
    (h : Steps (counitNet t i) k F) (hF : Normal F)
    (g : Steps (short (counitNet t i) [] [] (W.ofTree t)) l G) (_hG : Normal G) :
    k = l + 2 * Tree.size t ∧
      SameOutputs (identityOutputs 1) Fin.val Fin.val F G := by
  obtain ⟨hk, rfl⟩ := counit_unique t i h hF
  rw [counit_short] at g
  obtain ⟨hl, rfl⟩ := g.of_normal (done_normal _)
  refine ⟨by omega, fun j => ⟨t, ?_, ?_⟩⟩
  · have hj : j.val = 0 := by omega
    simp [done]
  · have hj : j.val = 0 := by omega
    simp [done, identityOutputs]

/-- Cocommutativity compares actual finishing runs, with the two outputs swapped. -/
theorem cocommutativity (t : Tree) {F G : Net} {k l : Nat}
    (h : Steps (copyNet t) k F) (hF : Normal F)
    (g : Steps (copyNet t) l G) (hG : Normal G) :
    ObsEq swapOutputs Fin.val Fin.val F k G l := by
  obtain ⟨hk, rfl⟩ := (copy_tree_unique t h).2 hF
  obtain ⟨hl, rfl⟩ := (copy_tree_unique t g).2 hG
  refine ⟨hk.trans hl.symm, fun i => ⟨t, ?_, ?_⟩⟩
  · have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi <;> simp [done, hi]
  · have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi <;> simp [done, swapOutputs, hi]

end TreeCalculus.INet.Comonoid
