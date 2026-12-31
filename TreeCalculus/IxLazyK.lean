/-
# K discards a suspended application in syntax volume

**`k_suspension_sound`** starts with a demanded K application whose argument
is `P(f,x)`. It finishes with the selected leaf and no garbage in exactly
`3 + treeSize f + treeSize x` interactions, without evaluating `f x`.
`triage_k_suspension` and `apply_k_suspension` prove the context-general
local statements, preserving the eager surrogate's exact frame certificate.

`compileK` is a specialized compiler for `K leaf (f x)`: K is demanded and
its argument is suspended. The surrogate binary node represents stored syntax,
not the value of the argument. [disp] The ε/P precedent is `disp-ic.md` §2.4;
this proof and the table use our own direct-auxiliary representation.

Not proved here. This is a specialized compiler and a K simulation. General
soundness of root-normalized suspended terms, nested suspension erasure, and
full lazy evaluation of S remain open.
-/
import TreeCalculus.IxLazyErase
import TreeCalculus.IxTreeK

namespace TreeCalculus.Ix.Lazy

/-- The first name in a binary constructor region is its F agent. -/
theorem fork_head_kind {N : Net TC.treeSig} {q : Port} {f x : Tree} {ns : List Name}
    (h : TC.RegionShape N q (.fork f x) ns) {p : Name}
    (hp : ns.head? = some p) : N.agents p = some .F := by
  cases h with
  | fork _ hk _ _ =>
    have eq := Option.some.inj hp
    subst p
    exact hk

/-- The K dispatcher returns its middle region and erases a suspension,
including both stored tree regions, without applying either child. -/
theorem triage_k_suspension (N : Net TC.treeSig) (a : Name) (y f x : Tree)
    (us ys zs : List Name) (q : Port)
    (h : TC.TriageInput N a .leaf y (.fork f x) us ys zs q) :
    ∃ p G, N.agents p = some .F ∧ zs.head? = some p ∧
      Steps lazyTable (suspendAt N p) (2 + TC.treeSize f + TC.treeSize x)
        (eagerEmbedding.toMorphism.net G) ∧
      TC.Region G q y ys ∧ TC.LocalChange N G (a :: (us ++ ys ++ zs)) ys := by
  cases h.operator.shape with
  | @leaf _ b hop hb =>
    cases h.argument.shape with
    | @fork _ p _ _ fs xs harg hp hf hx =>
      have hw := h.wf
      have hen : Enabled N TC.ruleTL a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
      have hwr := TC.eagerTable_wellFormed TC.ruleTL (by decide)
      have hpa := hen.active.left
      have wfM := fire_wf hw hwr h.kind hb hop
      have nd : a ≠ b ∧ a ∉ ys ++ (p :: (fs ++ xs)) ∧
          b ∉ ys ++ (p :: (fs ++ xs)) ∧ (ys ++ (p :: (fs ++ xs))).Nodup := by
        simpa only [List.singleton_append, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or, and_assoc] using h.distinct
      have apart : ∀ c ∈ ys ++ (p :: (fs ++ xs)), c ≠ a ∧ c ≠ b := by
        intro c hc
        exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
      have pp := apart p (by simp)
      have oldY : TC.RegionShape N (TC.ruleTL.oldAux a b 0) y ys := by
        simpa [Rule.oldAux, TC.ruleTL, TC.treeSig] using h.middle.shape
      have oldZ : TC.RegionShape N (TC.ruleTL.oldAux a b 1) (.fork f x)
          (p :: (fs ++ xs)) := by
        simpa [Rule.oldAux, TC.ruleTL, TC.treeSig] using h.argument.shape
      have oldQ : N.wire (TC.ruleTL.oldAux a b 2) = some q := by
        simpa [Rule.oldAux, TC.ruleTL, TC.treeSig] using hw.wiring.reverse h.result
      have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
        not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
      have newY : TC.RegionShape (fire N TC.ruleTL a b) q y ys := by
        apply oldY.frame_retarget hw hwr hpa
          (fun c hm => apart c (List.mem_append_left _ hm))
        intro c hc
        exact TC.fire_boundary_to_boundary hw hwr hen (i := 2) (j := 0)
          (by decide) (by decide) oldQ hc (by decide) qAway (by
            simpa [Port.owner, not_or] using
              apart c (List.mem_append_left _ (oldY.root_mem hc)))
      have newZ := oldZ.reconnect_frame (k := 0) (j := 0) hw hwr hen
        (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
      have newE : (fire N TC.ruleTL a b).agents (.made a b 0) = some .E :=
        fire_agents_created N TC.ruleTL a b 0
      have newP : (fire N TC.ruleTL a b).agents p = some .F := by
        rw [fire_agents_old hw hpa (by rw [hp]; rfl) pp.1 pp.2]
        exact hp
      have pAway : ¬ ((Port.principal p).owner = some a ∨
          (Port.principal p).owner = some b) := by
        simpa [Port.owner, not_or] using pp
      have root : (fire N TC.ruleTL a b).wire (.principal (.made a b 0)) =
          some (.principal p) := by
        apply wfM.wiring.reverse
        exact TC.fire_boundary_to_cell hw hwr hen (i := 1) (k := 0) (j := 0)
          (by decide) harg (by decide) pAway
      have childrenApart : ∀ c ∈ fs ++ xs, c ≠ a ∧ c ≠ b := by
        intro c hc
        exact apart c (by simp [hc])
      have newF := hf.frame hw hwr hpa
        (fun c hc => childrenApart c (List.mem_append_left _ hc)) (by
          simpa [Port.owner, not_or] using pp)
      have newX := hx.frame hw hwr hpa
        (fun c hc => childrenApart c (List.mem_append_right _ hc)) (by
          simpa [Port.owner, not_or] using pp)
      have loops : (fire N TC.ruleTL a b).loops = N.loops := by
        apply TC.fire_no_loops_external hw hwr hen rfl
        intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases ei with rfl | rfl | rfl
        · obtain ⟨c, hc, hm⟩ := oldY.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
        · obtain ⟨c, hc, hm⟩ := oldZ.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
        · exact ⟨q, oldQ, qAway⟩
      have hcHead : TC.LocalChange N (fire N TC.ruleTL a b)
          (a :: b :: (ys ++ (p :: (fs ++ xs))))
          (.made a b 0 :: (ys ++ (p :: (fs ++ xs)))) :=
        (TC.fire_localChange hw hwr hen loops).keep (by
          intro c hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨k, hk, _⟩ := newY.producers c hm
            rw [hk]; rfl
          · obtain ⟨k, hk, _⟩ := newZ.producers c hm
            rw [hk]; rfl)
      have hn : (.made a b 0 :: p :: (fs ++ xs)).Nodup :=
        List.nodup_cons.mpr ⟨h.argument.shape.fresh_not_mem hw hpa 0,
          h.argument.distinct⟩
      obtain ⟨G, hs, hcErase⟩ := erase_suspension_local (fire N TC.ruleTL a b)
        (.made a b 0) p f x fs xs wfM newE newP root newF newX hn
      have yAway : ∀ c ∈ ys, c ∉ .made a b 0 :: p :: (fs ++ xs) := by
        intro c hm
        simp only [List.mem_cons, not_or]
        have dis := (List.nodup_append.mp nd.2.2.2).2.2
        exact ⟨fun he => h.middle.shape.fresh_not_mem hw hpa 0 (he ▸ hm),
          (fun he => dis c hm c (by simp [he]) rfl),
          (fun hc => dis c hm c (by simp [hc]) rfl)⟩
      have yFinal := newY.frame_change hcErase yAway (by
        intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c
          exact TC.owner_not_created hw hpa (by rw [h.result]; rfl) 0
        · exact h.external c (by simp [hm]))
      have hcKeep := hcErase.keep (kept := ys) (by
        intro c hm
        obtain ⟨k, hk, _⟩ := yFinal.producers c hm
        rw [hk]; rfl)
      have hcKeep' : TC.LocalChange (fire N TC.ruleTL a b) G
          (.made a b 0 :: (ys ++ (p :: (fs ++ xs)))) ys := by
        apply hcKeep.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            or_assoc, or_comm, false_or]
      have total := hcHead.trans hcKeep' hw
      refine ⟨p, G, hp, rfl, ?_, ⟨yFinal, h.middle.distinct, ?_⟩, ?_⟩
      · have first := suspend_step hw hp newP (hen.step (by decide))
        have count : (1 + TC.treeSize f + TC.treeSize x) + 1 =
            2 + TC.treeSize f + TC.treeSize x := by omega
        exact count ▸ Ars.Run.step first hs
      · exact total.external_owner hw (by rw [h.result]; rfl) (by
          intro c hm; exact h.external c (by simpa using hm))
      · simpa only [List.singleton_append, List.cons_append, List.nil_append] using total

/-- Context-general K application with a suspended argument f x. -/
theorem apply_k_suspension (N : Net TC.treeSig) (a : Name) (y f x : Tree)
    (fs zs : List Name) (q : Port) (hw : WF N) (ha : N.agents a = some .A)
    (hf : TC.Region N (.principal a) (.fork .leaf y) fs)
    (hz : TC.Region N (.auxiliary a 0) (.fork f x) zs)
    (hn : (a :: (fs ++ zs)).Nodup)
    (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ zs), q.owner ≠ some c) :
    ∃ p G vs, N.agents p = some .F ∧ zs.head? = some p ∧
      Steps lazyTable (suspendAt N p) (3 + TC.treeSize f + TC.treeSize x)
        (eagerEmbedding.toMorphism.net G) ∧
      TC.Region G q y vs ∧ TC.LocalChange N G (a :: (fs ++ zs)) vs := by
  obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
    TC.apply_fork_dispatch N a .leaf y (.fork f x) fs zs q hw ha hf hz hn hq hout
  obtain ⟨p, G, hpC, hhead, tail, hr, hlocal⟩ :=
    triage_k_suspension C c y f x us ys zs q hi
  have hpN := fork_head_kind hz.shape hhead
  have first := suspend_step hw hpN hpC (one_step hs)
  exact ⟨p, G, ys, hpN, hhead,
    by
      have count : (2 + TC.treeSize f + TC.treeSize x) + 1 =
          3 + TC.treeSize f + TC.treeSize x := by omega
      exact count ▸ Ars.Run.step first tail,
    hr, hc.trans hlocal hw⟩

/-- Compile a demanded K application with a suspended, tree-valued f x argument. -/
def compileK (f x : Tree) : Net lazySig :=
  suspendAt (TC.compile (.fork .leaf .leaf) (.fork f x)) (.base 4)

/-- The specialized compiler is well formed, including the suspended region. -/
theorem compileK_wf (f x : Tree) : WF (compileK f x) :=
  suspendAt_wf (TC.compile_wf _ _) rfl

/-- The specialized compiler satisfies the full port-polarity invariant. -/
theorem compileK_polar (f x : Tree) :
    Polar.Invariant lazyPolarity TC.treeInterface (compileK f x) :=
  suspendAt_polar rfl (TC.compile_polar _ _)

/-- Every reachable specialized K net has no uncovered active pair. -/
theorem compileK_reachable_normal_iff {f x : Tree} {G : Net lazySig} {n : Nat}
    (hs : Steps lazyTable (compileK f x) n G) :
    Normal lazyTable G ↔ ¬ ∃ a b, ActivePair G a b :=
  normal_iff_no_activePair (hs.wf lazyTable_wellFormed (compileK_wf f x))
    (Polar.steps_invariant lazyTable_wellFormed lazyTable_portChecked
      (compileK_wf f x) (compileK_polar f x) hs)

/-- K on a suspension finishes in an explicit bound, returns its selected
leaf, and leaves neither scalar nor agent garbage. -/
theorem k_suspension_sound (f x : Tree) :
    ∃ G, Steps lazyTable (compileK f x) (3 + TC.treeSize f + TC.treeSize x)
        (eagerEmbedding.toMorphism.net G) ∧
      Normal lazyTable (eagerEmbedding.toMorphism.net G) ∧ TC.Output G .leaf ∧
      TC.readback G 1 (.free 0) = some .leaf := by
  obtain ⟨hf, hz, hn⟩ := TC.compile_regions (.fork .leaf .leaf) (.fork f x)
  obtain ⟨p, G, vs, _, hhead, hs, hr, hc⟩ := apply_k_suspension
    (TC.compile (.fork .leaf .leaf) (.fork f x)) (.base 0) .leaf f x _ _ (.free 0)
    (TC.compile_wf _ _) (TC.compile_application _ _) hf hz hn
    (TC.compile_result_wire _ _) (by intro c _; simp [Port.owner])
  have hroot : p = .base 4 := by
    have head : (TC.ofTreeNames (.fork f x) 4).head? = some (.base 4) := by
      simp [TC.ofTreeNames, TC.ofTree, TC.Code.kinds, List.range'_succ]
    exact Option.some.inj (hhead.symm.trans head)
  subst p
  have ho := TC.output_of_exact_replacement (TC.compile_agents _ _) hr hc rfl
  have hnormal := eagerEmbedding.normal_iff_of_restriction eager_image eager_restriction
    |>.2 (TC.output_normal ho)
  exact ⟨G, hs, hnormal, ho, TC.output_readback ho 1 (by decide)⟩

end TreeCalculus.Ix.Lazy
