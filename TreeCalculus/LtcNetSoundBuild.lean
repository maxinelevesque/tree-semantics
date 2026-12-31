/-
# LTC's two constructor-building application interactions

**`apply_leaf_local`** and **`apply_stem_local`** construct one actual
interaction in any well-formed containing net, retaining the argument
regions and replacing exactly the application and its function constructor.
Both results preserve external wiring, the interface and scalar loops.
`apply_leaf` and `apply_stem` expose the exact-length generic circuit API.

LTC is Zya's design [disp], `disp-ic.md` §3.1. These are constructor-building
interactions of the independent net table, not source root contractions.

Not proved here. Application of a binary constructor requires the three-stage
LTC dispatcher. The nine contextual dispatch simulations are not supplied here.
-/
import TreeCalculus.IxRegionCircuitEval
import TreeCalculus.LtcNetSoundRegion

namespace TreeCalculus.Ltc.Interaction

open Ix

/-- The LTC application consumer has argument and result auxiliaries. -/
def application : Ix.Region.Application constructors where
  kind := .app
  arity := rfl
  ne_leaf := by intro h; cases h
  ne_stem := by intro h; cases h
  ne_fork := by intro h; cases h

/-- Local leaf application, in the same form as the leaf clause of
`LocalApplicationSoundness`. It works with arbitrary context and names. -/
theorem apply_leaf_local (N : Net signature) (a : Name) (x : Tree)
    (fs xs : List Name) (q : Port) (hwf : WF N) (ha : N.agents a = some .app)
    (hf : ValueRegion N (.principal a) .leaf fs)
    (hx : ValueRegion N (.auxiliary a 0) x xs)
    (hnd : (a :: (fs ++ xs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) :
    ∃ G vs, Steps table N 1 G ∧ ValueRegion G q (.stem x) vs ∧
      Ix.Region.LocalChange N G (a :: (fs ++ xs)) vs := by
  cases hf.shape with
  | @leaf p b hop hb =>
    have hpa : (N.agents a).isSome := by rw [ha]; rfl
    have hen : Enabled N appLeaf a b := ⟨ha, hb, hop, .inl (by intro he; cases he)⟩
    have hwr : appLeaf.WellFormed := table_wellFormed appLeaf (by decide)
    have hfw := fire_wf hwf hwr ha hb hop
    have hnd' : a ≠ b ∧ a ∉ xs ∧ b ∉ xs ∧ xs.Nodup := by
      simpa only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have apart : ∀ c ∈ xs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => hnd'.2.1 (he ▸ hc), fun he => hnd'.2.2.1 (he ▸ hc)⟩
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have old₁ : N.wire (appLeaf.oldAux a b 1) = some q := by
      simpa [Ix.Rule.oldAux, appLeaf, signature] using hwf.wiring.reverse hq
    have outWire := Ix.Lazy.boundary_to_cell hwf hwr hen (i := 1) (k := 0) (j := 0)
      (by decide) old₁ (by decide) qAway
    have newX : Ix.Region.RegionShape constructors (fire N appLeaf a b) (.auxiliary (.made a b 0) 0) x xs := by
      apply hx.shape.frame_retarget hwf hwr hpa apart
      intro c hc
      have hca := apart c (hx.shape.root_mem hc)
      have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
        simpa [Port.owner, not_or] using hca
      have old₀ : N.wire (appLeaf.oldAux a b 0) = some (.principal c) := by
        simpa [Ix.Rule.oldAux, appLeaf, signature] using hc
      exact hfw.wiring.reverse (Ix.Lazy.boundary_to_cell hwf hwr hen
        (i := 0) (k := 0) (j := 1) (by decide) old₀ (by decide) cAway)
    have loopEq : (fire N appLeaf a b).loops = N.loops := by
      apply Ix.Lazy.no_loops_external hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · obtain ⟨c, hc, hcm⟩ := hx.shape.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Ix.Rule.oldAux, appLeaf, signature] using hc
          · simpa [Port.owner, not_or] using apart c hcm
        · exact ⟨q, old₁, qAway⟩
    refine ⟨fire N appLeaf a b, .made a b 0 :: xs,
      .step (hen.step (by decide)) (.refl _), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact .stem outWire (fire_agents_created N appLeaf a b 0) newX
    · exact List.nodup_cons.mpr ⟨hx.shape.fresh_not_mem hwf hpa 0, hx.distinct⟩
    · intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact Ix.Lazy.owner_not_allocated hwf hpa (by rw [hq]; rfl) 0
      · exact hout c (by simp [ht])
    · have hl := (Ix.Lazy.fire_local_change hwf hwr hen loopEq).keep (kept := xs) (by
        intro c hc
        obtain ⟨k, hk, _⟩ := newX.kinds c hc
        rw [hk]
        rfl)
      have heNames : Ix.Lazy.allocated appLeaf a b = [.made a b 0] := rfl
      rw [heNames] at hl
      exact hl

/-- Context-general simulation of the stem constructor application clause. -/
theorem apply_stem_local (N : Net signature) (a : Name) (u x : Tree)
    (fs xs : List Name) (q : Port) (hwf : WF N) (ha : N.agents a = some .app)
    (hf : ValueRegion N (.principal a) (.stem u) fs)
    (hx : ValueRegion N (.auxiliary a 0) x xs)
    (hnd : (a :: (fs ++ xs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) :
    ∃ G vs, Steps table N 1 G ∧ ValueRegion G q (.fork u x) vs ∧
      Ix.Region.LocalChange N G (a :: (fs ++ xs)) vs := by
  cases hf.shape with
  | @stem p b t us hop hb hu =>
    have hpa : (N.agents a).isSome := by rw [ha]; rfl
    have hen : Enabled N appStem a b := ⟨ha, hb, hop, .inl (by intro he; cases he)⟩
    have hwr : appStem.WellFormed := table_wellFormed appStem (by decide)
    have hnd' : a ≠ b ∧ a ∉ us ++ xs ∧ b ∉ us ++ xs ∧ (us ++ xs).Nodup := by
      simpa only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have apart : ∀ c ∈ us ++ xs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => hnd'.2.1 (he ▸ hc), fun he => hnd'.2.2.1 (he ▸ hc)⟩
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have old₁ : N.wire (appStem.oldAux a b 1) = some q := by
      simpa [Ix.Rule.oldAux, appStem, signature] using hwf.wiring.reverse hq
    have outWire := Ix.Lazy.boundary_to_cell hwf hwr hen (i := 1) (k := 0) (j := 0)
      (by decide) old₁ (by decide) qAway
    have newU : Ix.Region.RegionShape constructors (fire N appStem a b) (.auxiliary (.made a b 0) 0) u us := by
      have oldU : Ix.Region.RegionShape constructors N (appStem.oldAux a b 2) u us := by
        simpa [Ix.Rule.oldAux, appStem, signature] using hu
      exact oldU.reconnect_frame (k := 0) (j := 1) hwf hwr hen
        (fun c hc => apart c (List.mem_append_left _ hc)) (by decide) (by decide)
    have newX : Ix.Region.RegionShape constructors (fire N appStem a b) (.auxiliary (.made a b 0) 1) x xs := by
      have oldX : Ix.Region.RegionShape constructors N (appStem.oldAux a b 0) x xs := by
        simpa [Ix.Rule.oldAux, appStem, signature] using hx.shape
      exact oldX.reconnect_frame (k := 0) (j := 2) hwf hwr hen
        (fun c hc => apart c (List.mem_append_right _ hc)) (by decide) (by decide)
    have loopEq : (fire N appStem a b).loops = N.loops := by
      apply Ix.Lazy.no_loops_external hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases hi' with rfl | rfl | rfl
        · obtain ⟨c, hc, hcm⟩ := hx.shape.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Ix.Rule.oldAux, appStem, signature] using hc
          · simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hcm)
        · exact ⟨q, old₁, qAway⟩
        · obtain ⟨c, hc, hcm⟩ := hu.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Ix.Rule.oldAux, appStem, signature] using hc
          · simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hcm)
    refine ⟨fire N appStem a b, .made a b 0 :: (us ++ xs),
      .step (hen.step (by decide)) (.refl _), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact .fork outWire (fire_agents_created N appStem a b 0) newU newX
    · refine List.nodup_cons.mpr ⟨?_, hnd'.2.2.2⟩
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hu.fresh_not_mem hwf hpa 0 hm
      · exact hx.shape.fresh_not_mem hwf hpa 0 hm
    · intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact Ix.Lazy.owner_not_allocated hwf hpa (by rw [hq]; rfl) 0
      · exact hout c (by simpa only [List.cons_append, List.mem_cons] using Or.inr (Or.inr ht))
    · have hl := (Ix.Lazy.fire_local_change hwf hwr hen loopEq).keep (kept := us ++ xs) (by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨k, hk, _⟩ := newU.kinds c hc
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newX.kinds c hc
          rw [hk]; rfl)
      have heNames : Ix.Lazy.allocated appStem a b = [.made a b 0] := rfl
      rw [heNames] at hl
      exact hl

/-- Exact constructor-building application at a leaf, in the generic circuit API. -/
theorem apply_leaf (x : Tree) : Ix.Region.ApplyAt application table .leaf x (.stem x) 1 := by
  intro N a fs xs q hw ha hf hx hn hq hout
  exact apply_leaf_local N a x fs xs q hw ha hf hx hn hq hout

/-- Exact constructor-building application at a stem, in the generic circuit API. -/
theorem apply_stem (u x : Tree) :
    Ix.Region.ApplyAt application table (.stem u) x (.fork u x) 1 := by
  intro N a fs xs q hw ha hf hx hn hq hout
  exact apply_stem_local N a u x fs xs q hw ha hf hx hn hq hout

end TreeCalculus.Ltc.Interaction
