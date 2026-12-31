/-
# Count-indexed local application and circuit evaluation

**`ApplyAtN`** fixes the local interaction count in an arbitrary well-formed
context. **`eval_circuit_local_n`** adds the counts of a finite circuit plan;
the two indexed dispatch lemmas each charge precisely one interaction.

Not proved here. These local certificates do not make the surrounding context
normal or identify arbitrary context activity with the local evaluation.
-/
import TreeCalculus.IxTreeSelect
import TreeCalculus.IxTreeCircuitEval

namespace TreeCalculus.Ix.TC.Cost

/-- Application in any context, retaining its exact interaction count. -/
def ApplyAtN (f x v : Tree) (n : Nat) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A →
    Region N (.principal a) f fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs

/-- Exact-count triage continuation. -/
def TriageAtN (u y z v : Tree) (n : Nat) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (us ys zs : List Name) (q : Port),
    TriageInput N a u y z us ys zs q →
    ∃ G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (us ++ ys ++ zs)) vs

/-- Exact-count selector continuation. -/
def SelectionAtN (w x y z v : Tree) (n : Nat) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (ws xs ys zs : List Name) (q : Port),
    SelectionInput N a w x y z ws xs ys zs q →
    ∃ G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (((ws ++ xs) ++ ys) ++ zs)) vs

/-- Circuit plans add their subcircuit and application counts. -/
inductive EvalPlanN : Tm → Tree → Nat → Prop where
  | value (t : Tree) : EvalPlanN (.value t) t 0
  | app {m n f x v nf nx na} : EvalPlanN m f nf → EvalPlanN n x nx →
      ApplyAtN f x v na → EvalPlanN (.app m n) v (nf + nx + na)

/-- The first fork dispatch costs one interaction. -/
theorem apply_fork_of_triage_n {u y z v : Tree} {n : Nat}
    (ht : TriageAtN u y z v n) : ApplyAtN (.fork u y) z v (1 + n) := by
  intro N a fs zs q hw ha hf hz hn hq hout
  obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
    apply_fork_dispatch N a u y z fs zs q hw ha hf hz hn hq hout
  obtain ⟨G, vs, hs', hr, hc'⟩ := ht C c us ys zs q hi
  exact ⟨G, vs, hs.trans hs', hr, hc.trans hc' hw⟩

/-- The second fork dispatch costs one interaction. -/
theorem triage_fork_of_selection_n {w x y z v : Tree} {n : Nat}
    (hs : SelectionAtN w x y z v n) : TriageAtN (.fork w x) y z v (1 + n) := by
  intro N a us ys zs q h
  obtain ⟨C, c, ws, xs, hrun, hi, hc⟩ := triage_fork_dispatch N a w x y z us ys zs q h
  obtain ⟨G, vs, hrun', hr, hc'⟩ := hs C c ws xs ys zs q hi
  exact ⟨G, vs, hrun.trans hrun', hr, hc.trans hc' h.wf⟩

/-- Local circuit execution, with all intermediate result agents cancelled. -/
theorem eval_circuit_local_n {m : Tm} {v : Tree} {n : Nat} (he : EvalPlanN m v n)
    (N : Net treeSig) (q : Port) (ns : List Name) (hw : WF N)
    (hr : Circuit N q m ns) :
    ∃ G vs, Steps eagerTable N n G ∧ Region G q v vs ∧ LocalChange N G ns vs := by
  induction he generalizing N q ns with
  | value t =>
    cases hr.shape with
    | value hs =>
      exact ⟨N, ns, .refl _, ⟨hs, hr.distinct, hr.external⟩,
        .refl N ns (CircuitShape.value hs).present⟩
  | @app m n f x v nf nx na hm hn happ ihm ihn =>
    cases hr.shape with
    | @app q a m n fs xs hwire ha hf hx =>
      have nd := List.nodup_cons.mp hr.distinct
      have ndPair := List.nodup_append.mp nd.2
      have aF : a ∉ fs := fun he => nd.1 (List.mem_append_left _ he)
      have aX : a ∉ xs := fun he => nd.1 (List.mem_append_right _ he)
      have xAway : ∀ c ∈ xs, c ∉ fs := by
        intro c hc hcf
        exact ndPair.2.2 c hcf c hc rfl
      obtain ⟨C, fs', hsF, regF, hcF⟩ := ihm N (.principal a) fs hw
        ⟨hf, ndPair.1, by
          intro c hm he
          exact aF ((Option.some.inj he) ▸ hm)⟩
      have aC := hcF.preserve_agent ha aF
      have aF' := hcF.disjoint_after (by rw [ha]; rfl) aF
      have frameX := hx.frame_change hcF xAway (by
        intro c hm he
        exact aF ((Option.some.inj he) ▸ hm))
      have xF' : ∀ c ∈ xs, c ∉ fs' := by
        intro c hm
        exact hcF.disjoint_after (hx.present c hm) (xAway c hm)
      have wireC := hcF.wires _ _ hwire
        (fun c hm => hr.external c (by simp [hm])) (by
          intro c hm he; exact aF ((Option.some.inj he) ▸ hm))
      have wfC := hsF.wf eagerTable_wellFormed hw
      obtain ⟨D, xs', hsX, regX, hcX⟩ := ihn C (.auxiliary a 0) xs wfC
        ⟨frameX, ndPair.2.1, by
          intro c hm he
          exact aX ((Option.some.inj he) ▸ hm)⟩
      have aD := hcX.preserve_agent aC aX
      have aX' := hcX.disjoint_after (by rw [aC]; rfl) aX
      have fAway : ∀ c ∈ fs', c ∉ xs := by
        intro c hm hx'
        exact xF' c hx' hm
      have frameF := regF.shape.frame_change hcX fAway (by
        intro c hm he
        exact aX ((Option.some.inj he) ▸ hm))
      have wireD := hcX.wires _ _ wireC
        (fun c hm => hr.external c (by simp [hm])) (by
          intro c hm he; exact aX ((Option.some.inj he) ▸ hm))
      have ndFinal : (a :: (fs' ++ xs')).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, hcX.nodup_kept regX.distinct regF.distinct (by
          intro c hm
          obtain ⟨k, hk, _⟩ := regF.shape.producers c hm
          rw [hk]; rfl) fAway⟩
        simp only [List.mem_append, not_or]
        exact ⟨aF', aX'⟩
      have hcFkeep := hcF.keep (kept := a :: xs) (by
        intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c; rw [aC]; rfl
        · exact frameX.present c hm)
      have hcF' : LocalChange N C (a :: (fs ++ xs)) (a :: (fs' ++ xs)) := by
        apply hcFkeep.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons,
            or_assoc, or_left_comm, or_comm]
      have hcXkeep := hcX.keep (kept := a :: fs') (by
        intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c; rw [aD]; rfl
        · obtain ⟨k, hk, _⟩ := frameF.producers c hm
          rw [hk]; rfl)
      have hcX' : LocalChange C D (a :: (fs' ++ xs)) (a :: (fs' ++ xs')) := by
        apply hcXkeep.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons,
            or_assoc, or_left_comm, or_comm]
      have total := hcF'.trans hcX' hw
      obtain ⟨G, vs, hsA, regV, hcA⟩ := happ D a fs' xs' q
        (hsX.wf eagerTable_wellFormed wfC) aD
        ⟨frameF, regF.distinct, by
          intro c hm he
          exact aF' ((Option.some.inj he) ▸ hm)⟩ regX ndFinal wireD
        (total.external_owner hw (by rw [hwire]; rfl) hr.external)
      exact ⟨G, vs, (hsF.trans hsX).trans hsA, regV, total.trans hcA hw⟩


end TreeCalculus.Ix.TC.Cost
