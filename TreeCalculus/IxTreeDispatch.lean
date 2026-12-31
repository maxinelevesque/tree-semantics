/-
# The context-general first fork dispatch

**`TriageInput`** records the three disjoint value regions and result wire
around a triage consumer. **`apply_fork_dispatch`** performs A·F in an
arbitrary context, producing that input with an exact local-change certificate.
`ApplyAt` and `TriageAt` state the local simulation contracts for fixed trees.

Not proved here. Dispatch is only the first interaction of fork application.
The K, S, and selection continuations must still be simulated.
-/
import TreeCalculus.IxTreeBoundary
import TreeCalculus.IxTreeLeaf
import TreeCalculus.IxTreeStem

namespace TreeCalculus.Ix.TC

/-- A constructor shape attached to a consumer is externally attached. -/
theorem RegionShape.at_consumer {N : Net treeSig} {a : Name} {k : Kind}
    {q : Port} {t : Tree} {ns : List Name} (h : RegionShape N q t ns)
    (hn : ns.Nodup) (hk : N.agents a = some k) (hc : consumer k = true)
    (hq : q.owner = some a) : Region N q t ns := by
  refine ⟨h, hn, ?_⟩
  intro c hm he
  have eq : a = c := Option.some.inj (hq.symm.trans he)
  exact h.consumer_not_mem hk hc (eq ▸ hm)

/-- The local application contract at fixed input and output trees. -/
def ApplyAt (f x v : Tree) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A →
    Region N (.principal a) f fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs

/-- A triage consumer and its three value regions, with a free context result. -/
structure TriageInput (N : Net treeSig) (a : Name) (u y z : Tree)
    (us ys zs : List Name) (q : Port) : Prop where
  wf : WF N
  kind : N.agents a = some .T
  operator : Region N (.principal a) u us
  middle : Region N (.auxiliary a 0) y ys
  argument : Region N (.auxiliary a 1) z zs
  distinct : (a :: (us ++ ys ++ zs)).Nodup
  result : N.wire q = some (.auxiliary a 2)
  external : ∀ c ∈ a :: (us ++ ys ++ zs), q.owner ≠ some c

/-- The triage continuation contract at fixed trees. -/
def TriageAt (u y z v : Tree) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (us ys zs : List Name) (q : Port),
    TriageInput N a u y z us ys zs q →
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (us ++ ys ++ zs)) vs

/-- A·F exposes its left child to a new triage consumer and retains all inputs. -/
theorem apply_fork_dispatch (N : Net treeSig) (a : Name) (u y z : Tree)
    (fs zs : List Name) (q : Port) (hw : WF N) (ha : N.agents a = some .A)
    (hf : Region N (.principal a) (.fork u y) fs)
    (hz : Region N (.auxiliary a 0) z zs)
    (hn : (a :: (fs ++ zs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ zs), q.owner ≠ some c) :
    ∃ C c us ys, Steps eagerTable N 1 C ∧ TriageInput C c u y z us ys zs q ∧
      LocalChange N C (a :: (fs ++ zs)) (c :: (us ++ ys ++ zs)) := by
  cases hf.shape with
  | @fork p b u y us ys hop hb hu hy =>
    have hen : Enabled N ruleAF a b := ⟨ha, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleAF (by decide)
    have hpa := hen.active.left
    have wfC := fire_wf hw hwr ha hb hop
    have nd : a ≠ b ∧ a ∉ (us ++ ys) ++ zs ∧ b ∉ (us ++ ys) ++ zs ∧
        ((us ++ ys) ++ zs).Nodup := by
      simpa only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
    have apart : ∀ c ∈ (us ++ ys) ++ zs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have oldU : RegionShape N (ruleAF.oldAux a b 2) u us := by
      simpa [Rule.oldAux, ruleAF, treeSig] using hu
    have oldY : RegionShape N (ruleAF.oldAux a b 3) y ys := by
      simpa [Rule.oldAux, ruleAF, treeSig] using hy
    have oldZ : RegionShape N (ruleAF.oldAux a b 0) z zs := by
      simpa [Rule.oldAux, ruleAF, treeSig] using hz.shape
    have newU := oldU.reconnect_frame (k := 0) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ (List.mem_append_left _ hm)))
      (by decide) (by decide)
    have newY := oldY.reconnect_frame (k := 0) (j := 1) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ (List.mem_append_right _ hm)))
      (by decide) (by decide)
    have newZ := oldZ.reconnect_frame (k := 0) (j := 2) hw hwr hen
      (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
    have newK : (fire N ruleAF a b).agents (.made a b 0) = some .T :=
      fire_agents_created N ruleAF a b 0
    have oldQ : N.wire (ruleAF.oldAux a b 1) = some q := by
      simpa [Rule.oldAux, ruleAF, treeSig] using hw.wiring.reverse hq
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have loops : (fire N ruleAF a b).loops = N.loops := by
      apply fire_no_loops_external hw hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases ei with rfl | rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldZ.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
      · exact ⟨q, oldQ, qAway⟩
      · obtain ⟨c, hc, hm⟩ := oldU.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ (List.mem_append_left _ hm))⟩
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ (List.mem_append_right _ hm))⟩
    have hc₀ := (fire_localChange hw hwr hen loops).keep (kept := (us ++ ys) ++ zs) (by
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newU.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newY.producers c hm
          rw [hk]; rfl
      · obtain ⟨k, hk, _⟩ := newZ.producers c hm
        rw [hk]; rfl)
    have hc : LocalChange N (fire N ruleAF a b) (a :: (b :: (us ++ ys)) ++ zs)
        (.made a b 0 :: (us ++ ys ++ zs)) := by
      have heNames : createdNames ruleAF a b = [.made a b 0] := rfl
      rw [heNames] at hc₀
      simpa only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] using hc₀
    have ndTail : (us ++ ys ++ zs).Nodup := by simpa only [List.append_assoc] using nd.2.2.2
    have fresh : .made a b 0 ∉ us ++ ys ++ zs := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hu.fresh_not_mem hw hpa 0 hm
        · exact hy.fresh_not_mem hw hpa 0 hm
      · exact hz.shape.fresh_not_mem hw hpa 0 hm
    refine ⟨fire N ruleAF a b, .made a b 0, us, ys,
      Ars.Run.single (hen.step (by decide)), ?_, hc⟩
    constructor
    · exact wfC
    · exact newK
    · exact newU.at_consumer (List.nodup_append.mp (List.nodup_append.mp ndTail).1).1 newK rfl rfl
    · exact newY.at_consumer (List.nodup_append.mp (List.nodup_append.mp ndTail).1).2.1 newK rfl rfl
    · exact newZ.at_consumer hz.distinct newK rfl rfl
    · exact List.nodup_cons.mpr ⟨fresh, ndTail⟩
    · exact fire_boundary_to_cell hw hwr hen (i := 1) (k := 0) (j := 3)
        (by decide) oldQ (by decide) qAway
    · exact hc.external_owner hw (by rw [hq]; rfl) hout

/-- Any correct triage continuation gives correct application of the fork. -/
theorem apply_fork_of_triage {u y z v : Tree} (ht : TriageAt u y z v) :
    ApplyAt (.fork u y) z v := by
  intro N a fs zs q hw ha hf hz hn hq hout
  obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
    apply_fork_dispatch N a u y z fs zs q hw ha hf hz hn hq hout
  obtain ⟨n, G, vs, hs', hr, hc'⟩ := ht C c us ys zs q hi
  exact ⟨1 + n, G, vs, hs.trans hs', hr, hc.trans hc' hw⟩

end TreeCalculus.Ix.TC
