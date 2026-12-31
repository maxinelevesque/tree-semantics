/-
# Port polarity and absence of reachable stuck pairs

**`treePolarity`** colors constructor principals and consumer outputs as
sources. **`eagerTable_portChecked`** checks every RHS link, and
`eagerTable_covers` gives F1's sink-first coverage. **`Code.net_polar`**
proves the invariant for every compiled circuit, including closed terms.
**`compile_reachable_normal_iff`** says every net reachable from a compiled
tree application is normal exactly when it has no active principal pair.

Not proved here. Polarity and coverage do not imply termination, exclude
vicious circles, or establish application simulation or adequacy.
-/
import TreeCalculus.IxTreeInputs
import TreeCalculus.IxPolarPreserve

namespace TreeCalculus.Ix.TC

/-- True means source. Inputs are sinks; A/T/Sel return one result and D two. -/
def treePolarity : Polar.Assignment treeSig where
  principal := producer
  auxiliary := fun k i => match k with
    | .A => decide (i = 1)
    | .T => decide (i = 2)
    | .Sel => decide (i = 3)
    | .D => true
    | _ => false

/-- The compiler's single free output is a sink. -/
def treeInterface : Nat → Bool := fun _ => false

/-- All fifteen rules preserve port colors, including boundary-to-boundary links. -/
theorem eagerTable_portChecked : Polar.TableChecked treePolarity eagerTable := by decide

/-- The consumer-first eager rules match F1's sink-first coverage convention. -/
theorem eagerTable_covers : Polar.Covers treePolarity eagerTable := by
  intro c p hc hp
  apply eagerTable_covered c p
  · simp only [treePolarity] at hc
    simp [consumer, hc]
  · exact hp

/-- Lookup equations retain the abstract attachment color in compiler proofs. -/
theorem tree_principal_color {N : Net treeSig} {a : Name} {k : Kind}
    (h : N.agents a = some k) :
    Polar.netColor treePolarity treeInterface N (.principal a) = producer k := by
  change ((N.agents a).map producer).getD false = producer k
  rw [h]
  rfl

theorem tree_auxiliary_color {N : Net treeSig} {a : Name} {k : Kind}
    (h : N.agents a = some k) (i : Nat) :
    Polar.netColor treePolarity treeInterface N (.auxiliary a i) =
      treePolarity.auxiliary k i := by
  change ((N.agents a).map (fun k => treePolarity.auxiliary k i)).getD false = _
  rw [h]
  rfl

/-- Every code link connects opposite colors in any containing agent store,
provided the exposed output attachment is a sink. -/
theorem Code.links_polar (c : Code) (i : Nat) (q : Port) (N : Net treeSig)
    (hs : ∀ a k, baseStore c.kinds i a = some k → N.agents a = some k)
    (hq : Polar.netColor treePolarity treeInterface N q = false) :
    ∀ e ∈ c.links i q,
      Polar.netColor treePolarity treeInterface N e.1 ≠
        Polar.netColor treePolarity treeInterface N e.2 := by
  induction c generalizing i q with
  | leaf =>
    have hk := hs (.base i) .L (by simp [Code.kinds, baseStore])
    intro e he
    have ee : e = (q, .principal (.base i)) := by simpa [Code.links] using he
    subst e
    rw [hq, tree_principal_color hk]; decide
  | stem t ih =>
    have hk := hs (.base i) .S (by simp [Code.kinds, baseStore])
    have child := ih (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (baseStore_cons_tail ha))
      (by rw [tree_auxiliary_color hk]; rfl)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [hq, tree_principal_color hk]; decide
    · exact child e he
  | fork t u iht ihu =>
    have hk := hs (.base i) .F (by simp [Code.kinds, baseStore])
    have left := iht (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_left ha)))
      (by rw [tree_auxiliary_color hk]; rfl)
    have right := ihu (i + 1 + t.kinds.length) (.auxiliary (.base i) 1)
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_right ha)))
      (by rw [tree_auxiliary_color hk]; rfl)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [hq, tree_principal_color hk]; decide
    · rcases List.mem_append.mp he with he | he
      · exact left e he
      · exact right e he
  | app t u iht ihu =>
    have hk := hs (.base i) .A (by simp [Code.kinds, baseStore])
    have left := iht (i + 1) (.principal (.base i))
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_left ha)))
      (by rw [tree_principal_color hk]; rfl)
    have right := ihu (i + 1 + t.kinds.length) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_right ha)))
      (by rw [tree_auxiliary_color hk]; rfl)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [hq, tree_auxiliary_color hk]; decide
    · rcases List.mem_append.mp he with he | he
      · exact left e he
      · exact right e he

/-- The initial circuit graph is polarized, for every constructor/application code. -/
theorem Code.net_polar (c : Code) : Polar.Invariant treePolarity treeInterface c.net := by
  apply Polar.wireOf_opposite
  exact c.links_polar 0 (.free 0) c.net (fun _ _ h => h) rfl

/-- Tree applications satisfy the port invariant before reduction. -/
theorem compile_polar (f x : Tree) :
    Polar.Invariant treePolarity treeInterface (compile f x) := Code.net_polar _

/-- Closed application terms satisfy the same initial invariant. -/
theorem compileTm_polar (m : Tm) :
    Polar.Invariant treePolarity treeInterface (compileTm m) := Code.net_polar _

/-- Every reachable tree-application net retains opposite colors on all wires. -/
theorem compile_reachable_polar {f x : Tree} {N : Net treeSig} {n : Nat}
    (h : Steps eagerTable (compile f x) n N) :
    Polar.Invariant treePolarity treeInterface N :=
  Polar.steps_invariant eagerTable_wellFormed eagerTable_portChecked
    (compile_wf f x) (compile_polar f x) h

/-- No reachable tree application has an active pair stuck for lack of a rule. -/
theorem compile_reachable_normal_iff {f x : Tree} {N : Net treeSig} {n : Nat}
    (h : Steps eagerTable (compile f x) n N) :
    Normal eagerTable N ↔ ¬ ∃ a b, ActivePair N a b :=
  Polar.normal_iff_no_activePair eagerTable_covers
    (h.wf eagerTable_wellFormed (compile_wf f x)) (compile_reachable_polar h)

/-- The no-stuck-pair result also applies to compiled closed terms. -/
theorem compileTm_reachable_normal_iff {m : Tm} {N : Net treeSig} {n : Nat}
    (h : Steps eagerTable (compileTm m) n N) :
    Normal eagerTable N ↔ ¬ ∃ a b, ActivePair N a b :=
  Polar.normal_iff_no_activePair eagerTable_covers
    (h.wf eagerTable_wellFormed (compileTm_wf m))
    (Polar.steps_invariant eagerTable_wellFormed eagerTable_portChecked
      (compileTm_wf m) (compileTm_polar m) h)

end TreeCalculus.Ix.TC
