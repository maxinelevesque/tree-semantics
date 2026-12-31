/-
# Lower bounds on completed local simulation

**`ApplyAtLeast`** and **`MinPlan`** attach lower bounds to completed local
runs. **`eval_circuit_min`** adds those bounds while evaluating a circuit.
**`applyAt_least_one`** observes that a completed application must remove its
application consumer, so its interaction count is positive.

Not proved here. These are lower bounds, not an exact interaction-cost formula.
The plans still require local application proofs at their application nodes.
-/
import TreeCalculus.IxTreeAdequateTree

namespace TreeCalculus.Ix.TC.Adequate

/-- Completed context-general application with a lower interaction bound. -/
def ApplyAtLeast (d : Nat) (f x v : Tree) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A →
    Region N (.principal a) f fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ n G vs, d ≤ n ∧ Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs

/-- Completed circuit simulation with a lower interaction bound. -/
def CircuitAtLeast (d : Nat) (m : Tm) (v : Tree) : Prop :=
  ∀ (N : Net treeSig) (q : Port) (ns : List Name), WF N → Circuit N q m ns →
    ∃ n G vs, d ≤ n ∧ Steps eagerTable N n G ∧ Region G q v vs ∧ LocalChange N G ns vs

/-- Plans add the lower bounds of their children and their application. -/
inductive MinPlan : Tm → Tree → Nat → Prop where
  | value (t : Tree) : MinPlan (.value t) t 0
  | app {m n f x v dm dn da} : MinPlan m f dm → MinPlan n x dn →
      ApplyAtLeast da f x v → MinPlan (.app m n) v (dm + dn + da)

/-- The exact support and framing proof of circuit evaluation, augmented by
additive lower bounds at every recursive application. -/
theorem eval_circuit_min {m : Tm} {v : Tree} {d : Nat} (he : MinPlan m v d) :
    CircuitAtLeast d m v := by
  intro N q ns hw hr
  induction he generalizing N q ns with
  | value t =>
    cases hr.shape with
    | value hs =>
      exact ⟨0, N, ns, Nat.le_refl 0, .refl _, ⟨hs, hr.distinct, hr.external⟩,
        .refl N ns (CircuitShape.value hs).present⟩
  | @app m n f x v dm dn da hm hn happ ihm ihn =>
    cases hr.shape with
    | @app q a m n fs xs hwire ha hf hx =>
      have nd := List.nodup_cons.mp hr.distinct
      have ndPair := List.nodup_append.mp nd.2
      have aF : a ∉ fs := fun he => nd.1 (List.mem_append_left _ he)
      have aX : a ∉ xs := fun he => nd.1 (List.mem_append_right _ he)
      have xAway : ∀ c ∈ xs, c ∉ fs := by
        intro c hc hcf
        exact ndPair.2.2 c hcf c hc rfl
      obtain ⟨nf, C, fs', boundF, hsF, regF, hcF⟩ := ihm N (.principal a) fs hw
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
      obtain ⟨nx, D, xs', boundX, hsX, regX, hcX⟩ := ihn C (.auxiliary a 0) xs wfC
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
      obtain ⟨na, G, vs, boundA, hsA, regV, hcA⟩ := happ D a fs' xs' q
        (hsX.wf eagerTable_wellFormed wfC) aD
        ⟨frameF, regF.distinct, by
          intro c hm he
          exact aF' ((Option.some.inj he) ▸ hm)⟩ regX ndFinal wireD
        (total.external_owner hw (by rw [hwire]; rfl) hr.external)
      exact ⟨nf + nx + na, G, vs, by omega, (hsF.trans hsX).trans hsA, regV, total.trans hcA hw⟩

/-- A completed application consumes at least one interaction. -/
theorem applyAt_least_one {f x v : Tree} (he : ApplyAt f x v) : ApplyAtLeast 1 f x v := by
  intro N a fs xs q hw ha hf hx hn hq hout
  obtain ⟨n, G, vs, hs, hv, hc⟩ := he N a fs xs q hw ha hf hx hn hq hout
  have pos : 1 ≤ n := by
    cases n with
    | zero =>
      cases hs
      have gone := hc.removed a (by simp) (hv.shape.consumer_not_mem ha rfl)
      rw [ha] at gone
      cases gone
    | succ n => omega
  exact ⟨n, G, vs, pos, hs, hv, hc⟩

end TreeCalculus.Ix.TC.Adequate
