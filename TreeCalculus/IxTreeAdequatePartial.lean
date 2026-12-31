/-
# Fuel exhaustion inside arbitrary application circuits

**`PartialApply`** asks for long prefixes at an application in any well-formed
context. **`circuitFuel`** uses a uniform tree-application fuel throughout a
finite circuit. **`circuit_fuel_progress`** lifts partial application to
circuits, stopping inside either child or the final application. Completed
children use the existing exact local replacement certificates.

Not proved here. The partial application hypothesis is discharged separately.
Uniform circuit fuel is distinct from the depth fuel `termFuel`.
-/
import TreeCalculus.IxTreeAdequateFuel

namespace TreeCalculus.Ix.TC.Adequate

/-- A finite run with at least the specified number of interactions. -/
def LongRun (k : Nat) (N : Net treeSig) : Prop :=
  ∃ n G, k ≤ n ∧ Steps eagerTable N n G

/-- Cut an arbitrary finite run at an exact earlier length. -/
theorem run_take {N G : Net treeSig} {n k : Nat}
    (hs : Steps eagerTable N n G) (hk : k ≤ n) :
    ∃ C, Steps eagerTable N k C := by
  induction k generalizing N n with
  | zero => exact ⟨N, .refl N⟩
  | succ k ih =>
    cases hs with
    | refl => omega
    | step h hs =>
      obtain ⟨C, hc⟩ := ih hs (by omega)
      exact ⟨C, .step h hc⟩

/-- A long prefix can be shortened without a normality assumption. -/
theorem LongRun.take {N : Net treeSig} {k : Nat} (h : LongRun k N) :
    ∃ C, Steps eagerTable N k C := by
  obtain ⟨n, G, hk, hs⟩ := h
  exact run_take hs hk

/-- Prefixing a long run adds its interaction count. -/
theorem LongRun.prepend {N C : Net treeSig} {n k : Nat}
    (hs : Steps eagerTable N n C) (h : LongRun k C) : LongRun (n + k) N := by
  obtain ⟨m, G, hm, hr⟩ := h
  exact ⟨n + m, G, by omega, hs.trans hr⟩

/-- Forget surplus interactions in a lower bound. -/
theorem LongRun.mono {N : Net treeSig} {k l : Nat}
    (h : LongRun k N) (hl : l ≤ k) : LongRun l N := by
  obtain ⟨n, G, hn, hs⟩ := h
  exact ⟨n, G, Nat.le_trans hl hn, hs⟩

/-- Context-general failure simulation. One interaction is available even at
zero tree fuel, since an application on two values has an active pair. -/
def PartialApply (k : Nat) (f x : Tree) : Prop :=
  Tree.ap k f x = none →
  ∀ (N : Net treeSig) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A →
    Region N (.principal a) f fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) → LongRun (k + 1) N

/-- Fuel is charged only by tree application, uniformly at every circuit node. -/
def circuitFuel (k : Nat) : Tm → Option Tree
  | .value t => some t
  | .app m n =>
    match circuitFuel k m, circuitFuel k n with
    | some f, some x => Tree.ap k f x
    | _, _ => none

/-- Uniform fuel returns only strict closed-term values. -/
theorem circuitFuel_sound {k : Nat} {m : Tm} {v : Tree}
    (h : circuitFuel k m = some v) : EvalTm m v := by
  induction m generalizing v with
  | value t => exact Option.some.inj h ▸ EvalTm.value t
  | app m n ihm ihn =>
    cases hf : circuitFuel k m with
    | none => simp [circuitFuel, hf] at h
    | some f =>
      cases hx : circuitFuel k n with
      | none => simp [circuitFuel, hf, hx] at h
      | some x =>
        exact EvalTm.app (ihm hf) (ihn hx)
          (Tree.ap_sound k f x v (by simpa only [circuitFuel, hf, hx] using h))

/-- Evaluate the function child, retaining the entire application circuit. -/
theorem circuit_eval_left {N : Net treeSig} {q : Port} {m n : Tm}
    {ns : List Name} {f : Tree} (hw : WF N) (hr : Circuit N q (.app m n) ns)
    (he : EvalTm m f) :
    ∃ j C cs, Steps eagerTable N j C ∧ Circuit C q (.app (.value f) n) cs := by
  cases hr.shape with
  | @app q a m n fs xs hwire ha hf hx =>
    have nd := List.nodup_cons.mp hr.distinct
    have pair := List.nodup_append.mp nd.2
    have aF : a ∉ fs := fun hm => nd.1 (List.mem_append_left _ hm)
    have aX : a ∉ xs := fun hm => nd.1 (List.mem_append_right _ hm)
    have xAway : ∀ c ∈ xs, c ∉ fs := by
      intro c hc hcf
      exact pair.2.2 c hcf c hc rfl
    obtain ⟨j, C, fs', hs, regF, hc⟩ := eval_circuit_local he.plan N (.principal a) fs hw
      ⟨hf, pair.1, by intro c hm hh; exact aF ((Option.some.inj hh) ▸ hm)⟩
    have aC := hc.preserve_agent ha aF
    have aF' := hc.disjoint_after (by rw [ha]; rfl) aF
    have frameX := hx.frame_change hc xAway (by
      intro c hm hh; exact aF ((Option.some.inj hh) ▸ hm))
    have wireC := hc.wires _ _ hwire
      (fun c hm => hr.external c (by simp [hm]))
      (by intro c hm hh; exact aF ((Option.some.inj hh) ▸ hm))
    have ndFinal : (a :: (fs' ++ xs)).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_, ?_⟩
      · simp only [List.mem_append, not_or]
        exact ⟨aF', aX⟩
      · have hh := hc.nodup_kept regF.distinct pair.2.1 hx.present xAway
        exact (List.perm_append_comm).nodup_iff.mp hh
    have kept := hc.keep (kept := a :: xs) (by
      intro c hm
      rcases List.mem_cons.mp hm with hh | hm
      · subst c; rw [aC]; rfl
      · exact frameX.present c hm)
    have total : LocalChange N C (a :: (fs ++ xs)) (a :: (fs' ++ xs)) := by
      apply kept.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm]
    exact ⟨j, C, _, hs, ⟨.app wireC aC (.value regF.shape) frameX, ndFinal,
      total.external_owner hw (by rw [hwire]; rfl) hr.external⟩⟩

/-- Evaluate the argument child, retaining the outer value application. -/
theorem circuit_eval_right {N : Net treeSig} {q : Port} {n : Tm}
    {ns : List Name} {f x : Tree} (hw : WF N)
    (hr : Circuit N q (.app (.value f) n) ns) (he : EvalTm n x) :
    ∃ j C cs, Steps eagerTable N j C ∧ Circuit C q (.app (.value f) (.value x)) cs := by
  cases hr.shape with
  | @app q a _ n fs xs hwire ha hf hx =>
    cases hf with
    | value hf =>
      have nd := List.nodup_cons.mp hr.distinct
      have pair := List.nodup_append.mp nd.2
      have aF : a ∉ fs := fun hm => nd.1 (List.mem_append_left _ hm)
      have aX : a ∉ xs := fun hm => nd.1 (List.mem_append_right _ hm)
      have fAway : ∀ c ∈ fs, c ∉ xs := by
        intro c hc hcx
        exact pair.2.2 c hc c hcx rfl
      obtain ⟨j, C, xs', hs, regX, hc⟩ := eval_circuit_local he.plan N (.auxiliary a 0) xs hw
        ⟨hx, pair.2.1, by intro c hm hh; exact aX ((Option.some.inj hh) ▸ hm)⟩
      have aC := hc.preserve_agent ha aX
      have aX' := hc.disjoint_after (by rw [ha]; rfl) aX
      have frameF := hf.frame_change hc fAway (by
        intro c hm hh; exact aX ((Option.some.inj hh) ▸ hm))
      have wireC := hc.wires _ _ hwire
        (fun c hm => hr.external c (by simp [hm]))
        (by intro c hm hh; exact aX ((Option.some.inj hh) ▸ hm))
      have ndFinal : (a :: (fs ++ xs')).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, hc.nodup_kept regX.distinct pair.1 (CircuitShape.value hf).present fAway⟩
        simp only [List.mem_append, not_or]
        exact ⟨aF, aX'⟩
      have kept := hc.keep (kept := a :: fs) (by
        intro c hm
        rcases List.mem_cons.mp hm with hh | hm
        · subst c; rw [aC]; rfl
        · exact (CircuitShape.value frameF).present c hm)
      have total : LocalChange N C (a :: (fs ++ xs)) (a :: (fs ++ xs')) := by
        apply kept.congr <;> intro c <;>
          simp only [List.mem_append, List.mem_cons, or_assoc, or_comm]
      exact ⟨j, C, _, hs, ⟨.app wireC aC (.value frameF) (.value regX.shape), ndFinal,
        total.external_owner hw (by rw [hwire]; rfl) hr.external⟩⟩

/-- A failed uniform computation stops in a recursive child or at a value
application; successful siblings are executed and framed in their contexts. -/
theorem circuit_fuel_progress {k : Nat} (hp : ∀ f x, PartialApply k f x)
    {m : Tm} (he : circuitFuel k m = none)
    (N : Net treeSig) (q : Port) (ns : List Name) (hw : WF N)
    (hr : Circuit N q m ns) : LongRun (k + 1) N := by
  induction m generalizing N q ns with
  | value t => cases he
  | app m n ihm ihn =>
    cases hf : circuitFuel k m with
    | none =>
      cases hr.shape with
      | @app q a m n fs xs hwire ha hf' hx =>
        have nd := List.nodup_cons.mp hr.distinct
        have pair := List.nodup_append.mp nd.2
        exact ihm hf N (.principal a) fs hw ⟨hf', pair.1, by
          intro c hm hh
          exact nd.1 (List.mem_append_left _ ((Option.some.inj hh) ▸ hm))⟩
    | some f =>
      obtain ⟨j, C, cs, hs, hc⟩ := circuit_eval_left hw hr (circuitFuel_sound hf)
      have hwC := hs.wf eagerTable_wellFormed hw
      cases hx : circuitFuel k n with
      | none =>
        cases hc.shape with
        | @app q a _ n fs xs hwire ha hf' hx' =>
          have nd := List.nodup_cons.mp hc.distinct
          have pair := List.nodup_append.mp nd.2
          have hlong := ihn hx C (.auxiliary a 0) xs hwC ⟨hx', pair.2.1, by
            intro c hm hh
            exact nd.1 (List.mem_append_right _ ((Option.some.inj hh) ▸ hm))⟩
          exact (hlong.prepend hs).mono (by omega)
      | some x =>
        obtain ⟨l, D, ds, ht, hd⟩ := circuit_eval_right hwC hc (circuitFuel_sound hx)
        have fail : Tree.ap k f x = none := by simpa only [circuitFuel, hf, hx] using he
        cases hd.shape with
        | @app q a _ _ fs xs hwire ha hf' hx' =>
          cases hf' with
          | value hf' =>
            cases hx' with
            | value hx' =>
              have nd := List.nodup_cons.mp hd.distinct
              have pair := List.nodup_append.mp nd.2
              have hlong := hp f x fail D a fs xs q (ht.wf eagerTable_wellFormed hwC) ha
                (hf'.at_consumer pair.1 ha rfl rfl)
                (hx'.at_consumer pair.2.1 ha rfl rfl) hd.distinct hwire hd.external
              exact ((hlong.prepend ht).prepend hs).mono (by omega)

end TreeCalculus.Ix.TC.Adequate
