/-
# A call-by-name table which copies suspended application syntax

**`CallByName.nameTable`** replaces the old and new D/P forcing rules by syntax
copy rules. Each creates two P cells and two child duplicators; neither
starts an application. Other consumer/P rules still force. The table is
checked for well-formedness, determinism, port polarity, and coverage.
`driveSyntax` compiles arbitrary nested syntax with a new N driver, and
`driveSyntax_wf` proves its graph invariants independently of either table.

Not proved here. General call-by-name soundness, adequacy, and cost formulas
are not asserted. Concrete, fully finishing runs comparing the tables are
checked in the following example modules. Name linearity holds for both
tables and therefore does not express their sharing difference.
-/
import TreeCalculus.IxLazySharing

namespace TreeCalculus.Ix.Lazy

/-- One-output syntax compilation, with recursive normalization at the root. -/
def driveSyntax (s : Syntax) : Net lazySig where
  agents := syntaxStore (.N :: s.kinds) 0
  wire := wireOf ((.free 0, .auxiliary (.base 0) 0) :: s.links 1 (.principal (.base 0)))
  interface := 1
  loops := 0

/-- Exact linear coverage of the normalizing syntax compiler. -/
theorem driveSyntax_ports (s : Syntax) :
    (wireEnds ((.free 0, .auxiliary (.base 0) 0) :: s.links 1 (.principal (.base 0)))).Perm
      (.free 0 :: TC.basePorts (.S :: (TC.ofTree s.erasure).kinds) 0) := by
  have h := ((TC.ofTree s.erasure).links_ports 1 (.principal (.base 0)))
    |>.cons (.auxiliary (.base 0) 0) |>.cons (.free 0)
  have perm : ([.free 0, .auxiliary (.base 0) 0, .principal (.base 0)] : List Port).Perm
      [.free 0, .principal (.base 0), .auxiliary (.base 0) 0] := by decide
  simpa [Syntax.links, TC.ofTreeLinks, wireEnds, TC.basePorts,
    TC.cellPorts, TC.treeSig] using h.trans (perm.append_right _)

/-- N has the same arity as the eager stem surrogate; its principal and
auxiliary roles are accounted for by an explicit endpoint permutation. -/
theorem driveSyntax_wf (s : Syntax) : WF (driveSyntax s) := by
  apply wf_reflect skeleton
  have eq : skeleton.net (driveSyntax s) = TC.baseNet
      (.S :: (TC.ofTree s.erasure).kinds)
      ((.free 0, .auxiliary (.base 0) 0) :: s.links 1 (.principal (.base 0))) := by
    apply Net.ext'
    · intro a
      change (syntaxStore (.N :: s.kinds) 0 a).map skeletonKind = _
      rw [syntaxStore_skeleton]
      simp only [List.map_cons, Syntax.kinds_skeleton]
      rfl
    · intro p; rfl
    · rfl
    · rfl
  rw [eq]
  apply TC.baseNet_wf
  exact driveSyntax_ports s

theorem driveSyntax_support (s : Syntax) (a : Name) :
    ((driveSyntax s).agents a).isSome ↔ a ∈ .base 0 :: s.names 1 := by
  change (syntaxStore (.N :: s.kinds) 0 a).isSome ↔ _
  rw [syntaxStore_support]
  change a ∈ (.base 0 :: s.names 1) ↔ a ∈ (.base 0 :: s.names 1)
  rfl

namespace Need

/-- The new consumer plane, with an N driver for arbitrary nested syntax. -/
def compileSyntax (s : Syntax) : Net needSig := dispatchTranslation.net (driveSyntax s)

theorem compileSyntax_wf (s : Syntax) : WF (compileSyntax s) :=
  dispatchTranslation.wf (driveSyntax_wf s)

/-- One-output no-garbage certificate, over the actual need signature. -/
def Output (N : Net needSig) (v : Tree) : Prop :=
  Lazy.Output (forget.net N) v

theorem output_normal {N : Net needSig} {v : Tree} (h : Output N v) : Normal needTable N := by
  obtain ⟨ns, hr, exacts, _⟩ := h
  intro M hs
  cases hs with
  | @fire r a b hm ha hb hw ho =>
    have hpres : ((forget.net N).agents a).isSome := by
      change ((N.agents a).map forgetKind).isSome
      rw [ha]; rfl
    obtain ⟨k, hk, hp⟩ := hr.shape.producers _ ((exacts _).mp hpres)
    have he := Option.some.inj ((congrArg (Option.map forgetKind) ha).symm.trans hk)
    have hh := needTable_left_sink hm
    rw [he] at hh
    rw [hh] at hp
    cases hp

end Need

namespace CallByName

/-- Syntax copying, with the same boundary order as constructor copying. -/
def copySuspension (d : Need.Kind) : Rule Need.needSig :=
  ⟨d, .old .P, ⟨[.old .P, .old .P, d, d],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0),
     (.boundary 2, .cell 2 0), (.boundary 3, .cell 3 0),
     (.cell 0 1, .cell 2 1), (.cell 1 1, .cell 2 2),
     (.cell 0 2, .cell 3 1), (.cell 1 2, .cell 3 2)], 0⟩, []⟩

abbrev oldForce : Rule Need.needSig := Need.oldEmbedding.toMorphism.rule (forceRule (.old .D))
abbrev newForce : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule (.old .D))

/-- Both old and new duplicators copy P; all other interactions are retained. -/
def nameTable : Table Need.needSig :=
  Need.needTable.filter (fun r => decide (r ≠ oldForce ∧ r ≠ newForce)) ++
    [copySuspension (.old (.old .D)), copySuspension .D]

theorem nameTable_wellFormed : WellFormed nameTable := by decide
theorem nameTable_deterministic : Deterministic nameTable := by decide
theorem nameTable_portChecked : Polar.TableChecked Need.needPolarity nameTable := by decide

/-- The complete sink/source plane is retained by replacing the same pairs. -/
theorem nameTable_covers : Polar.Covers Need.needPolarity nameTable := by
  intro c p hc hp
  obtain ⟨r, hr, hl, hright⟩ := Need.needTable_covers c p hc hp
  by_cases hOld : r = oldForce
  · subst r
    exact ⟨copySuspension (.old (.old .D)), by simp [nameTable], hl, hright⟩
  by_cases hNew : r = newForce
  · subst r
    exact ⟨copySuspension .D, by simp [nameTable], hl, hright⟩
  exact ⟨r, List.mem_append_left _ (List.mem_filter.mpr ⟨hr, by simp [hOld, hNew]⟩), hl, hright⟩

theorem nameTable_left_sink {r : Rule Need.needSig} (hr : r ∈ nameTable) :
    lazyPolarity.principal (Need.forgetKind r.left) = false := by
  have h : ∀ r ∈ nameTable, lazyPolarity.principal (Need.forgetKind r.left) = false := by decide
  exact h r hr

theorem output_normal {N : Net Need.needSig} {v : Tree} (h : Need.Output N v) :
    Normal nameTable N := by
  obtain ⟨ns, hr, exacts, _⟩ := h
  intro M hs
  cases hs with
  | @fire r a b hm ha hb hw ho =>
    have hpres : ((Need.forget.net N).agents a).isSome := by
      change ((N.agents a).map Need.forgetKind).isSome
      rw [ha]; rfl
    obtain ⟨k, hk, hp⟩ := hr.shape.producers _ ((exacts _).mp hpres)
    have he := Option.some.inj ((congrArg (Option.map Need.forgetKind) ha).symm.trans hk)
    have hh := nameTable_left_sink hm
    rw [he] at hh
    rw [hh] at hp
    cases hp

end CallByName

/-- Track exact finite support through a real firing, without computing a
large nested function store. This certificate does not assume termination. -/
theorem support_after_fire {S : Signature} {N : Net S} {r : Rule S} {a b : Name}
    (hw : WF N) (hen : Enabled N r a b) (ns : List Name)
    (hs : ∀ c, (N.agents c).isSome ↔ c ∈ ns) (c : Name) :
    ((fire N r a b).agents c).isSome ↔
      c ∈ ns.filter (fun n => decide (n ≠ a ∧ n ≠ b)) ++ allocated r a b := by
  constructor
  · intro hp
    rcases fire_present_cases hp with ⟨hna, hnb, hn⟩ | ⟨k, rfl, hk⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨(hs c).mp hn, by simp [hna, hnb]⟩)
    · apply List.mem_append_right _
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr ?_, rfl⟩
      by_cases hlt : k < r.rhs.kinds.length
      · exact hlt
      · rw [List.getElem?_eq_none (by omega)] at hk
        cases hk
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hm, he⟩ := List.mem_filter.mp hm
      have he' : c ≠ a ∧ c ≠ b := of_decide_eq_true he
      rw [fire_agents_old hw hen.active.left ((hs c).mpr hm) he'.1 he'.2]
      exact (hs c).mpr hm
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rw [fire_agents_created, List.getElem?_eq_getElem (List.mem_range.mp hk)]
      rfl

end TreeCalculus.Ix.Lazy
