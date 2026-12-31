/-
# A concrete compiled closed term with a waiting duplicator

`duplicateTm` compiles the same `Tm.code` presentation as `compileTm`, at
offset one, and attaches its result to D at base zero. D's two outputs are
free zero and free one. **`duplicateTm_wf`** checks exact linear coverage;
**`duplicateTm_circuit`** locates the compiled input. **`duplicateTm_every_run`**
proves that an `EvalTm m v` input finishes with two value regions in every
order, in `n + size v` interactions, exhibiting the `n`-step evaluation phase.

Not proved here. The contextual phase length `n` is not identified with the
standalone `compileTm m` length. That comparison needs step transport under
changing the external interface and offset; `readback_rename` alone is not
such a theorem. This is a concrete compiled input, with no extra WF premise.
-/
import TreeCalculus.IxTreeComonoidTerms

namespace TreeCalculus.Ix.TC.Comonoid

def duplicateLinks (m : Tm) : List (Port × Port) :=
  [(.free 0, .auxiliary (.base 0) 0), (.free 1, .auxiliary (.base 0) 1)] ++
    m.code.links 1 (.principal (.base 0))

/-- The closed term's result faces D; its two outputs are distinct free ports. -/
def duplicateTm (m : Tm) : Net treeSig where
  agents := baseStore (.D :: m.code.kinds) 0
  wire := wireOf (duplicateLinks m)
  interface := 2
  loops := 0

private theorem reorder (f₀ a₀ f₁ a₁ p : Port) (rest : List Port) :
    (f₀ :: a₀ :: f₁ :: a₁ :: p :: rest).Perm (f₀ :: f₁ :: p :: a₀ :: a₁ :: rest) :=
  ((List.Perm.swap a₀ f₁ (a₁ :: p :: rest)).symm.cons f₀).trans
    ((((List.Perm.swap a₁ p rest).symm.cons a₀).cons f₁).cons f₀) |>.trans
      (((List.Perm.swap a₀ p (a₁ :: rest)).symm.cons f₁).cons f₀)

theorem duplicateTm_ports (m : Tm) :
    (wireEnds (duplicateLinks m)).Perm
      (.free 0 :: .free 1 :: basePorts (.D :: m.code.kinds) 0) := by
  have hp := (m.code.links_ports 1 (.principal (.base 0))).cons (.auxiliary (.base 0) 1)
    |>.cons (.free 1) |>.cons (.auxiliary (.base 0) 0) |>.cons (.free 0)
  have hp' := hp.trans (reorder _ _ _ _ _ _)
  simpa [duplicateLinks, wireEnds, basePorts, cellPorts, treeSig, List.range_succ] using hp'

private theorem free_not_basePorts (i : Nat) (ks : List Kind) (start : Nat) :
    Port.free i ∉ basePorts ks start := by
  intro hm; obtain ⟨j, hj, _, _⟩ := basePorts_owner hm; cases hj

private theorem duplicateTm_linear (m : Tm) : (wireEnds (duplicateLinks m)).Nodup := by
  apply (duplicateTm_ports m).nodup_iff.mpr
  simp only [List.nodup_cons, List.mem_cons, not_or]
  exact ⟨⟨by decide, free_not_basePorts 0 _ _⟩,
    free_not_basePorts 1 _ _, basePorts_nodup _ _⟩

/-- The two-output compiled net meets every substrate invariant. -/
theorem duplicateTm_wf (m : Tm) : WF (duplicateTm m) := by
  constructor
  · exact ⟨_, baseStore_support (.D :: m.code.kinds) 0⟩
  · exact wireOf_valid (duplicateTm_linear m)
  · intro p
    change (wireOf (duplicateLinks m) p).isSome ↔ HasPort (duplicateTm m) p
    rw [wireOf_support, (duplicateTm_ports m).mem_iff]
    cases p with
    | principal a => simp [basePorts_coverage, HasPort, duplicateTm]; rfl
    | auxiliary a j => simp [basePorts_coverage, HasPort, duplicateTm]; rfl
    | free i =>
      simp only [List.mem_cons, Port.free.injEq, basePorts_coverage, or_false,
        HasPort, duplicateTm]
      omega
  · intro a b ha hb hab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((baseStore_support _ _ a).mp ha)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ((baseStore_support _ _ b).mp hb)
    simpa [Name.ancestors] using hab

theorem duplicateTm_edge (m : Tm) {p q : Port} (h : (p, q) ∈ duplicateLinks m) :
    (duplicateTm m).wire p = some q :=
  wireOf_edge (duplicateTm_linear m) h

/-- The compiled closed circuit is at offset one, with D as its attachment. -/
theorem duplicateTm_circuit (m : Tm) :
    Circuit (duplicateTm m) (.principal (.base 0)) m (termNames m 1) := by
  refine ⟨term_circuitShape m 1 (.principal (.base 0)) (duplicateTm m) ?_ ?_, ?_, ?_⟩
  · intro a k ha
    exact baseStore_cons_tail ha
  · intro p q hpq
    exact duplicateTm_edge m (by simp [duplicateLinks, hpq])
  · exact List.Pairwise.map Name.base (fun _ _ hn he => hn (Name.base.inj he)) List.nodup_range'
  · intro a ha heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hl := (List.mem_range'_1.mp hi).1
    simp only [Port.owner, Option.some.injEq, Name.base.injEq] at heq
    omega

/-- Every schedule finishes with two copies of the evaluated compiled input. -/
theorem duplicateTm_every_run {m : Tm} {v : Tree} (he : EvalTm m v) :
    ∃ n C G us ws, Steps eagerTable (duplicateTm m) n C ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable (duplicateTm m) (n + v.size) G ∧
      Region G (.free 0) v us ∧ Region G (.free 1) v ws ∧ Normal eagerTable G ∧
      (∀ k H, Steps eagerTable (duplicateTm m) k H → k ≤ n + v.size ∧
        Steps eagerTable H (n + v.size - k) G) ∧
      (∀ k H, Steps eagerTable (duplicateTm m) k H → Normal eagerTable H →
        k = n + v.size ∧ H = G) := by
  apply copy_computation_every_run he (duplicateTm m) (.base 0) (termNames m 1)
    (.free 0) (.free 1) (duplicateTm_wf m) rfl (duplicateTm_circuit m) (by decide)
  · exact duplicateTm_edge m (by simp [duplicateLinks])
  · exact duplicateTm_edge m (by simp [duplicateLinks])
  · intro a _; simp [Port.owner]
  · intro a
    change (baseStore (.D :: m.code.kinds) 0 a).isSome ↔ a ∈ .base 0 :: termNames m 1
    rw [baseStore_support]
    simp only [List.length_cons, List.range'_succ, List.map_cons, termNames]

end TreeCalculus.Ix.TC.Comonoid
