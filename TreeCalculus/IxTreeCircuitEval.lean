/-
# Compositional evaluation of local circuits

**`eval_circuit_local`** executes any `EvalPlan` in any well-formed context.
It returns a value region, exact support replacement, external framing,
freshness, and unchanged scalar loops. Applications evaluate their two
subcircuits before invoking the supplied local tree-application proof.

Not proved here. The supplied `ApplyAt` proofs are essential hypotheses.
The concrete S and triage clauses are proved separately from this evaluator.
-/
import TreeCalculus.IxTreeCircuit

namespace TreeCalculus.Ix.TC

/-- Local circuit execution, with all intermediate result agents cancelled. -/
theorem eval_circuit_local {m : Tm} {v : Tree} (he : EvalPlan m v)
    (N : Net treeSig) (q : Port) (ns : List Name) (hw : WF N)
    (hr : Circuit N q m ns) :
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧ LocalChange N G ns vs := by
  induction he generalizing N q ns with
  | value t =>
    cases hr.shape with
    | value hs =>
      exact ⟨0, N, ns, .refl _, ⟨hs, hr.distinct, hr.external⟩,
        .refl N ns (CircuitShape.value hs).present⟩
  | @app m n f x v hm hn happ ihm ihn =>
    cases hr.shape with
    | @app q a m n fs xs hwire ha hf hx =>
      have nd := List.nodup_cons.mp hr.distinct
      have ndPair := List.nodup_append.mp nd.2
      have aF : a ∉ fs := fun he => nd.1 (List.mem_append_left _ he)
      have aX : a ∉ xs := fun he => nd.1 (List.mem_append_right _ he)
      have xAway : ∀ c ∈ xs, c ∉ fs := by
        intro c hc hcf
        exact ndPair.2.2 c hcf c hc rfl
      obtain ⟨nf, C, fs', hsF, regF, hcF⟩ := ihm N (.principal a) fs hw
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
      obtain ⟨nx, D, xs', hsX, regX, hcX⟩ := ihn C (.auxiliary a 0) xs wfC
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
      obtain ⟨na, G, vs, hsA, regV, hcA⟩ := happ D a fs' xs' q
        (hsX.wf eagerTable_wellFormed wfC) aD
        ⟨frameF, regF.distinct, by
          intro c hm he
          exact aF' ((Option.some.inj he) ▸ hm)⟩ regX ndFinal wireD
        (total.external_owner hw (by rw [hwire]; rfl) hr.external)
      exact ⟨nf + nx + na, G, vs, (hsF.trans hsX).trans hsA, regV, total.trans hcA hw⟩

end TreeCalculus.Ix.TC
