/-
# Exact compositional execution of generic circuits

**`eval_circuit_local`** executes a supplied `Plan` in any well-formed
containing net. It returns a value region and exact support replacement,
preserves all external wires and scalar loops, and uses exactly the sum of
the plan's application counts. Intermediate result agents cancel.

Not proved here. Applications are supplied local simulation hypotheses;
this theorem does not assert that a specific source evaluation has a plan.
-/
import TreeCalculus.IxRegionCircuit

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} {A : Application C}

/-- Local circuit execution, with all intermediate result agents cancelled. -/
theorem eval_circuit_local {T : Table S} (hW : WellFormed T)
    {m : TC.Tm} {v : Tree} {k : Nat} (he : Plan A T m v k)
    (N : Net S) (q : Port) (ns : List Name) (hw : WF N)
    (hr : Circuit C A N q m ns) :
    ∃ G vs, Steps T N k G ∧ Region C G q v vs ∧ LocalChange N G ns vs := by
  induction he generalizing N q ns with
  | value t =>
    cases hr.shape with
    | value hs =>
      exact ⟨N, ns, .refl _, ⟨hs, hr.distinct, hr.external⟩,
        .refl N ns (CircuitShape.value (A := A) hs).present⟩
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
      obtain ⟨M, fs', hsF, regF, hcF⟩ := ihm N (.principal a) fs hw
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
      have wfC := hsF.wf hW hw
      obtain ⟨D, xs', hsX, regX, hcX⟩ := ihn M (.auxiliary a 0) xs wfC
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
          obtain ⟨k, hk, _⟩ := regF.shape.kinds c hm
          rw [hk]; rfl) fAway⟩
        simp only [List.mem_append, not_or]
        exact ⟨aF', aX'⟩
      have hcFkeep := hcF.keep (kept := a :: xs) (by
        intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c; rw [aC]; rfl
        · exact frameX.present c hm)
      have hcF' : LocalChange N M (a :: (fs ++ xs)) (a :: (fs' ++ xs)) := by
        apply hcFkeep.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons,
            or_assoc, or_left_comm, or_comm]
      have hcXkeep := hcX.keep (kept := a :: fs') (by
        intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c; rw [aD]; rfl
        · obtain ⟨k, hk, _⟩ := frameF.kinds c hm
          rw [hk]; rfl)
      have hcX' : LocalChange M D (a :: (fs' ++ xs)) (a :: (fs' ++ xs')) := by
        apply hcXkeep.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons,
            or_assoc, or_left_comm, or_comm]
      have total := hcF'.trans hcX' hw
      obtain ⟨G, vs, hsA, regV, hcA⟩ := happ D a fs' xs' q
        (hsX.wf hW wfC) aD
        ⟨frameF, regF.distinct, by
          intro c hm he
          exact aF' ((Option.some.inj he) ▸ hm)⟩ regX ndFinal wireD
        (total.external_owner hw (by rw [hwire]; rfl) hr.external)
      exact ⟨G, vs, (hsF.trans hsX).trans hsA, regV, total.trans hcA hw⟩

end TreeCalculus.Ix.Region
