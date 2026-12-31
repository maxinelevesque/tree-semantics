/-
# Coassociativity with a genuinely pending duplicator input

`tripleNet t i` feeds one output of a duplicator on `t` into a second
duplicator. The second input is initially a port, not a tree. Names `[false]`
and `[true]` are incomparable, so constructor descendants cannot collide.
**`triple_run`** constructs a run to three copies in exactly twice the tree
size. **`triple_unique`** applies confluence to all finishing schedules,
including those interleaving both duplicators before the first finishes.

**`coassociativity`** compares copying the first and second output with an
explicit cycle `(0,1,2) ↦ (2,0,1)`. The raw interface is always
`[inner false, inner true, outer survivor]`: for the left side it is
`[a₁,a₂,b]`, for the right side `[b₁,b₂,a]`. The cycle therefore presents the
right side in the conventional order `[a,b₁,b₂]`. Both sides have actual
finishing witnesses and equal counts, so the observation is non-vacuous.

Not proved here. These are nets of the textual δ/ε tree fragment, not a
translation to general port graphs. No claim about arbitrary nonterminating
contexts or an eager tree-calculus table is made. Contextual staged-input
results appear in `NetsComonoidPending`.
-/
import TreeCalculus.NetsComonoid

namespace TreeCalculus.INet.Comonoid

/-- A two-duplicator network whose downstream principal input is pending. -/
def tripleNet (t : Tree) (i : Bool) : Net where
  dup := fun x => if x = [false] then some (W.ofTree t)
    else if x = [true] then some (W.port [false] i) else none
  era := fun _ => none
  out := [W.port [true] false, W.port [true] true, W.port [false] (!i)]

private theorem anti_level {S : Store} (hl : ∀ x, (S x).isSome → x.length = 1) : Anti S := by
  intro n r hn hnr
  have h₁ := hl n hn
  have h₂ := hl (n ++ r) hnr
  simp only [List.length_append] at h₂
  exact List.length_eq_zero_iff.mp (by omega)

/-- Both duplicators are named at the same level, hence satisfy `WF`. -/
theorem tripleNet_wf (t : Tree) (i : Bool) : WF (tripleNet t i) := by
  refine ⟨anti_level ?_, anti_none⟩
  intro x hx
  by_cases h₁ : x = [false]
  · simp [h₁]
  · by_cases h₂ : x = [true]
    · simp [h₂]
    · simp [tripleNet, h₁, h₂] at hx

/-- The pending input and all three outputs refer to present duplicators. -/
theorem tripleNet_valid (t : Tree) (i : Bool) : Valid (tripleNet t i) := by
  refine ⟨?_, fun _ _ h => by simp [tripleNet] at h, ?_⟩
  · intro x w hx
    by_cases h₁ : x = [false]
    · simp [tripleNet, h₁] at hx
      subst w
      exact W.free_ofTree _ _
    · by_cases h₂ : x = [true]
      · simp [tripleNet, h₂] at hx
        subst w
        simp [W.Free, tripleNet]
      · simp [tripleNet, h₁, h₂] at hx
  · intro w hw
    simp only [tripleNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [W.Free, tripleNet]

/-- Supplying both duplicators leaves exactly the three tree wires. -/
theorem triple_supplies (t : Tree) (i : Bool) : supply (supply (tripleNet t i) [false] (W.ofTree t)) [true] (W.ofTree t) =
      done [W.ofTree t, W.ofTree t, W.ofTree t] := by
  apply Net.ext'
  · intro x
    by_cases h₁ : x = [false]
    · simp [INet.supply, tripleNet, done, h₁]
    · by_cases h₂ : x = [true] <;> simp [INet.supply, tripleNet, done, h₁, h₂]
  · intro x; simp [INet.supply, tripleNet, done]
  · simp [INet.supply, tripleNet, done, W.subst, W.subst_ofTree]

/-- Two full copies finish in `2 * size t` interactions. -/
theorem triple_run (t : Tree) (i : Bool) :
    Steps (tripleNet t i) (2 * Tree.size t) (done [W.ofTree t, W.ofTree t, W.ofTree t]) := by
  have h₁ := copy_run t (tripleNet t i) [false] (by simp [tripleNet])
    ((tripleNet_valid t i).fresh (tripleNet_wf t i) (by simp [tripleNet]))
  have hn : (supply (tripleNet t i) [false] (W.ofTree t)).dup [true] = some (W.ofTree t) := by
    simp [INet.supply, tripleNet, W.subst]
  have h₂ := copy_run t _ [true] hn
    ((h₁.valid (tripleNet_valid t i)).fresh (h₁.wf (tripleNet_wf t i)) (by simp [hn]))
  rw [triple_supplies] at h₂
  simpa only [Nat.two_mul] using h₁.trans h₂

/-- Interleaving a downstream copy cannot change either outputs or total count. -/
theorem triple_unique (t : Tree) (i : Bool) {F : Net} {k : Nat}
    (h : Steps (tripleNet t i) k F) (hF : Normal F) :
    k = 2 * Tree.size t ∧ F = done [W.ofTree t, W.ofTree t, W.ofTree t] :=
  (triple_run t i).unique (tripleNet_wf t i) (done_normal _) h hF

/-- Explicit associativity output permutation: raw right `[b₁,b₂,a]` becomes `[a,b₁,b₂]`. -/
def associativityOutputs : OutputPermutation 3 where
  forward := fun i => ⟨if i.val = 0 then 2 else if i.val = 1 then 0 else 1, by split <;> (try split) <;> omega⟩
  backward := fun i => ⟨if i.val = 0 then 1 else if i.val = 1 then 2 else 0, by split <;> (try split) <;> omega⟩
  left_inv := fun i => by
    apply Fin.ext
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h | h | h <;> simp [h]
  right_inv := fun i => by
    apply Fin.ext
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h | h | h <;> simp [h]

private theorem done_three_read (t : Tree) (i : Fin 3) :
    (done [W.ofTree t, W.ofTree t, W.ofTree t]).out[i.val]? = some (W.ofTree t) := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hi with h | h | h <;> simp [done, h]

/-- Both associations of copying have equal counts and equal read-backs under the cycle. -/
theorem coassociativity (t : Tree) {F G : Net} {k l : Nat}
    (h : Steps (tripleNet t false) k F) (hF : Normal F)
    (g : Steps (tripleNet t true) l G) (hG : Normal G) :
    ObsEq associativityOutputs Fin.val Fin.val F k G l := by
  obtain ⟨hk, rfl⟩ := triple_unique t false h hF
  obtain ⟨hl, rfl⟩ := triple_unique t true g hG
  exact ⟨hk.trans hl.symm, fun i =>
    ⟨t, done_three_read t i, done_three_read t (associativityOutputs.forward i)⟩⟩

/-- A finite prefix is bounded by the same finishing cost even with a pending second input. -/
theorem triple_bound (t : Tree) (i : Bool) {F : Net} {k : Nat}
    (h : Steps (tripleNet t i) k F) :
    k ≤ 2 * Tree.size t ∧ Steps F (2 * Tree.size t - k)
      (done [W.ofTree t, W.ofTree t, W.ofTree t]) :=
  (triple_run t i).confluent (tripleNet_wf t i) (done_normal _) h

end TreeCalculus.INet.Comonoid
