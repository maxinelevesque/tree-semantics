/-
# Preservation of the finite linear textual fragment

Constructor interactions move references from one consumer root to its child
roots; duplicator interactions additionally replace the two unique output
occurrences by copied heads. **`fragment_step`** and **`fragment_steps`**
preserve the frozen `Fragment` predicate for actual textual reductions.

Not proved here. No naming-based port-graph representation or one-step
simulation is asserted in this module; those require separate graph proofs.
-/
import TreeCalculus.IxPolarSimCount

namespace TreeCalculus.Ix.Polar

private theorem finite_nodup_cover {A : Type} [DecidableEq A] (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hd, he⟩ := ih
    by_cases hx : x ∈ ys
    · exact ⟨ys, hd, fun a => by
        simp only [List.mem_cons]
        constructor
        · intro ha; exact .inr ((he a).1 ha)
        · rintro (rfl | ha); exact hx; exact (he a).2 ha⟩
    · exact ⟨x :: ys, by simp [hx, hd], fun a => by simp [he]⟩

/-- Every finite-support textual net admits a finite covering root list. -/
theorem rootCover_exists {N : INet.Net} (h : FiniteSupport N) :
    ∃ rs, RootCover N rs := by
  obtain ⟨ds, hd⟩ := h.1
  obtain ⟨es, he⟩ := h.2
  obtain ⟨rs, hr, hm⟩ := finite_nodup_cover
    (ds.map TextRoot.dup ++ es.map TextRoot.era ++ (List.range N.out.length).map TextRoot.output)
  refine ⟨rs, hr, ?_⟩
  intro r hh
  apply (hm r).2
  cases r with
  | dup n =>
    have hp : (N.dup n).isSome := by cases hx : N.dup n <;> simp_all [rootReferences]
    simp [hd n hp]
  | era n =>
    have hp : (N.era n).isSome := by cases hx : N.era n <;> simp_all [rootReferences]
    simp [he n hp]
  | output i =>
    have hi : i < N.out.length := by
      by_cases hn : i < N.out.length
      · exact hn
      have hz : N.out[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      simp [rootReferences, hz] at hh
    simp [hi]

/-- One roster can cover two finite nets and any finitely many extra roots. -/
theorem rootCover_common {N M : INet.Net} (hn : FiniteSupport N) (hm : FiniteSupport M)
    (extra : List TextRoot) :
    ∃ rs, RootCover N rs ∧ RootCover M rs ∧ ∀ r ∈ extra, r ∈ rs := by
  obtain ⟨ns, hns⟩ := rootCover_exists hn
  obtain ⟨ms, hms⟩ := rootCover_exists hm
  obtain ⟨rs, hd, he⟩ := finite_nodup_cover (ns ++ ms ++ extra)
  refine ⟨rs, ⟨hd, fun r hr => (he r).2 (by simp [hns.2 r hr])⟩,
    ⟨hd, fun r hr => (he r).2 (by simp [hms.2 r hr])⟩,
    fun r hr => (he r).2 (by simp [hr])⟩

/-- Relocate a duplicator's children before performing output substitution. -/
def relocateDup (N : INet.Net) (n : INet.Name) (t : INet.W) : INet.Net :=
  { N with dup := INet.kids n t N.dup }

/-- Substitute a wire function uniformly at every textual root. -/
def mapText (N : INet.Net) (f : INet.W → INet.W) : INet.Net :=
  ⟨fun n => (N.dup n).map f, fun n => (N.era n).map f, N.out.map f⟩

/-- References of the replacement for one old output occurrence. -/
def replaceReferences (n : INet.Name) (f : Bool → INet.W) (q : INet.Name × Bool) :
    List (INet.Name × Bool) := if q.1 = n then references (f q.2) else [q]

/-- Substitution acts on reference lists by list substitution, retaining uses. -/
theorem references_subst (n : INet.Name) (f : Bool → INet.W) (w : INet.W) :
    references (w.subst n f) = (references w).flatMap (replaceReferences n f) := by
  induction w with
  | leaf => rfl
  | stem w ih => exact ih
  | fork u v ihu ihv => simp [INet.W.subst, references, ihu, ihv, List.flatMap_append]
  | port m b => by_cases h : m = n <;> simp [INet.W.subst, references, replaceReferences, h]

/-- Uniform substitution acts rootwise, including at free outputs. -/
theorem rootReferences_subst (N : INet.Net) (n : INet.Name) (f : Bool → INet.W)
    (r : TextRoot) :
    rootReferences (mapText N (INet.W.subst n f)) r =
      (rootReferences N r).flatMap (replaceReferences n f) := by
  cases r with
  | dup m => cases h : N.dup m <;> simp [rootReferences, mapText, h, references_subst]
  | era m => cases h : N.era m <;> simp [rootReferences, mapText, h, references_subst]
  | output i => cases h : N.out[i]? <;>
      simp [rootReferences, mapText, List.getElem?_map, h, references_subst]

/-- Substitution cannot create references from a root with no references. -/
theorem rootCover_subst {N : INet.Net} {rs : List TextRoot} (hr : RootCover N rs)
    (n : INet.Name) (f : Bool → INet.W) :
    RootCover (mapText N (INet.W.subst n f)) rs := by
  refine ⟨hr.1, fun r hh => hr.2 r ?_⟩
  intro hz
  rw [rootReferences_subst, hz] at hh
  exact hh rfl

/-- Child references together are exactly the consumed constructor's references. -/
theorem references_children {t : INet.W} (ht : t.isCons = true) (q : INet.Name × Bool) :
    (references t).count q =
      (((t.child false).map references).getD []).count q +
      (((t.child true).map references).getD []).count q := by
  cases t <;> simp_all [INet.W.isCons, INet.W.child, references]

private theorem kids_balance (S : INet.Store) (ha : INet.Anti S)
    {n : INet.Name} {t : INet.W} (hn : S n = some t) (q : INet.Name × Bool) (x : INet.Name) :
    (((INet.kids n t S x).map references).getD []).count q +
        (if x = n then (references t).count q else 0) =
      (((S x).map references).getD []).count q +
        (if x = n ++ [false] then (((t.child false).map references).getD []).count q else 0) +
        (if x = n ++ [true] then (((t.child true).map references).getD []).count q else 0) := by
  have fresh := ha.below_none (k := n) (by simp [hn])
  have hf := fresh (n ++ [false]) (INet.below_child n false)
  have ht := fresh (n ++ [true]) (INet.below_child n true)
  have hnf := INet.child_ne_self n false
  have hnt := INet.child_ne_self n true
  have hft : n ++ [false] ≠ n ++ [true] := by simp
  by_cases h0 : x = n
  · subst x
    simp [INet.kids, hn, Ne.symm hnf, Ne.symm hnt]
  by_cases h1 : x = n ++ [false]
  · subst x
    simp [INet.kids, INet.W.childAt, hnf, hf, hft]
  by_cases h2 : x = n ++ [true]
  · subst x
    simp [INet.kids, INet.W.childAt, hnt, ht, Ne.symm hft]
  simp [INet.kids, INet.W.childAt, h0, h1, h2]

/-- Moving a constructor's children preserves the global reference multiset. -/
theorem referenceCount_relocateDup {N : INet.Net} (ha : INet.Anti N.dup)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    {rs : List TextRoot} (hd : rs.Nodup)
    (hr : ∀ r ∈ [TextRoot.dup n, .dup (n ++ [false]), .dup (n ++ [true])], r ∈ rs)
    (q : INet.Name × Bool) :
    referenceCount (relocateDup N n t) rs q = referenceCount N rs q := by
  have hp : ∀ r, (rootReferences (relocateDup N n t) r).count q +
        (if r = .dup n then (references t).count q else 0) =
      (rootReferences N r).count q +
        (if r = .dup (n ++ [false]) then (((t.child false).map references).getD []).count q else 0) +
        (if r = .dup (n ++ [true]) then (((t.child true).map references).getD []).count q else 0) := by
    intro r
    cases r with
    | dup x => simpa [rootReferences, relocateDup] using kids_balance N.dup ha hn q x
    | era x => simp [rootReferences, relocateDup]
    | output i => simp [rootReferences, relocateDup]
  have he := refSum_congr (xs := rs) (fun r _ => hp r)
  simp only [refSum_add] at he
  rw [refSum_single hd (hr _ (by simp)), refSum_single hd (hr _ (by simp)),
    refSum_single hd (hr _ (by simp))] at he
  have hc := references_children ht q
  unfold referenceCount
  omega

/-- Eraser propagation preserves references, including cyclic duplicator uses. -/
theorem referenceCount_fireEra {N : INet.Net} (ha : INet.Anti N.era)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true)
    {rs : List TextRoot} (hd : rs.Nodup)
    (hr : ∀ r ∈ [TextRoot.era n, .era (n ++ [false]), .era (n ++ [true])], r ∈ rs)
    (q : INet.Name × Bool) :
    referenceCount (INet.fireEra N n t) rs q = referenceCount N rs q := by
  have hp : ∀ r, (rootReferences (INet.fireEra N n t) r).count q +
        (if r = .era n then (references t).count q else 0) =
      (rootReferences N r).count q +
        (if r = .era (n ++ [false]) then (((t.child false).map references).getD []).count q else 0) +
        (if r = .era (n ++ [true]) then (((t.child true).map references).getD []).count q else 0) := by
    intro r
    cases r with
    | era x => simpa [rootReferences, INet.fireEra] using kids_balance N.era ha hn q x
    | dup x => simp [rootReferences, INet.fireEra]
    | output i => simp [rootReferences, INet.fireEra]
  have he := refSum_congr (xs := rs) (fun r _ => hp r)
  simp only [refSum_add] at he
  rw [refSum_single hd (hr _ (by simp)), refSum_single hd (hr _ (by simp)),
    refSum_single hd (hr _ (by simp))] at he
  have hc := references_children ht q
  unfold referenceCount
  omega

/-- The eraser half of linear full-coverage preservation. -/
theorem linearCovered_fireEra {N : INet.Net} (hw : INet.WF N)
    (hf : FiniteSupport N) (hl : LinearCovered N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true) :
    LinearCovered (INet.fireEra N n t) := by
  have hs : INet.Step N (INet.fireEra N n t) := .era hn ht
  obtain ⟨rs, hrn, hrm, he⟩ := rootCover_common hf (finiteSupport_step hf hs)
    [.era n, .era (n ++ [false]), .era (n ++ [true])]
  apply (linear_iff_count hrm).2
  intro m b hm
  rw [referenceCount_fireEra hw.2 hn ht hrn.1 he]
  exact (linear_iff_count hrn).1 hl m b hm

/-- Exact multiplicities after replacing the two output references. -/
theorem count_replaceReferences (xs : List (INet.Name × Bool)) (n : INet.Name)
    (f : Bool → INet.W) (q : INet.Name × Bool) :
    (xs.flatMap (replaceReferences n f)).count q =
      (if q.1 = n then 0 else xs.count q) +
      xs.count (n, false) * (references (f false)).count q +
      xs.count (n, true) * (references (f true)).count q := by
  rcases q with ⟨m, b⟩
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rcases q with ⟨p, i⟩
    by_cases hpn : p = n <;> by_cases hmn : m = n <;>
      by_cases hpm : p = m <;> cases i <;> cases b <;>
      simp_all [replaceReferences, Nat.add_mul] <;> omega

/-- The substitution count formula summed over all roots. -/
theorem referenceCount_subst (N : INet.Net) (rs : List TextRoot) (n : INet.Name)
    (f : Bool → INet.W) (q : INet.Name × Bool) :
    referenceCount (mapText N (INet.W.subst n f)) rs q =
      (if q.1 = n then 0 else referenceCount N rs q) +
      referenceCount N rs (n, false) * (references (f false)).count q +
      referenceCount N rs (n, true) * (references (f true)).count q := by
  have he := refSum_congr (xs := rs) (fun r _ =>
    (congrArg (List.count q) (rootReferences_subst N n f r)).trans
      (count_replaceReferences (rootReferences N r) n f q))
  simp only [refSum_add, refSum_mul] at he
  unfold referenceCount
  by_cases hq : q.1 = n
  · simpa [hq, refSum_zero] using he
  · simpa [hq] using he

/-- A free-name condition excludes every reference to a forbidden name. -/
theorem references_free {P : INet.Name → Prop} {w : INet.W} (hw : w.Free P)
    {m : INet.Name} (hm : P m) (b : Bool) : (references w).count (m, b) = 0 := by
  induction w with
  | leaf => rfl
  | stem w ih => exact ih hw
  | fork u v ihu ihv => simp [references, ihu hw.1, ihv hw.2]
  | port p i =>
    have hpm : p ≠ m := fun e => hw (e.symm ▸ hm)
    simp [references, hpm]

/-- Valid nets have zero references to an absent duplicator. -/
theorem referenceCount_absent {N : INet.Net} (hv : INet.Valid N)
    {m : INet.Name} (hm : N.dup m = none) (b : Bool) (rs : List TextRoot) :
    referenceCount N rs (m, b) = 0 := by
  have hz : ∀ r, (rootReferences N r).count (m, b) = 0 := by
    intro r
    cases r with
    | dup n =>
      cases hn : N.dup n with
      | none => simp [rootReferences, hn]
      | some w => simpa [rootReferences, hn] using references_free (hv.1 n w hn) hm b
    | era n =>
      cases hn : N.era n with
      | none => simp [rootReferences, hn]
      | some w => simpa [rootReferences, hn] using references_free (hv.2.1 n w hn) hm b
    | output i =>
      cases hi : N.out[i]? with
      | none => simp [rootReferences, hi]
      | some w =>
        simpa [rootReferences, hi] using
          references_free (hv.2.2 w (List.mem_of_getElem? hi)) hm b
  exact (refSum_congr (xs := rs) (fun r _ => hz r)).trans (refSum_zero rs)

private theorem head_count_other {t : INet.W} (ht : t.isCons = true)
    (n m : INet.Name) (h₀ : m ≠ n ++ [false]) (h₁ : m ≠ n ++ [true]) (i b : Bool) :
    (references (t.head n i)).count (m, b) = 0 := by
  cases t <;> simp_all [INet.W.isCons, INet.W.head, references, Ne.symm h₀, Ne.symm h₁]

private theorem head_count_child {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (c : Bool) (hc : (t.child c).isSome) (i b : Bool) :
    (references (t.head n i)).count (n ++ [c], b) = if i = b then 1 else 0 := by
  cases t <;> cases c <;> cases i <;> cases b <;>
    simp_all [INet.W.isCons, INet.W.child, INet.W.head, references]

/-- The duplicator half of linear full-coverage preservation. -/
theorem linearCovered_fireDup {N : INet.Net} (hw : INet.WF N) (hv : INet.Valid N)
    (hf : FiniteSupport N) (hl : LinearCovered N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true) :
    LinearCovered (INet.fireDup N n t) := by
  have hfin : FiniteSupport (relocateDup N n t) :=
    ⟨finiteStore_kids hf.1 n t, hf.2⟩
  obtain ⟨rs, hrn, hra, he⟩ := rootCover_common hf hfin
    [.dup n, .dup (n ++ [false]), .dup (n ++ [true])]
  have hcounts := (linear_iff_count hrn).1 hl
  have hrel := referenceCount_relocateDup hw.1 hn ht hrn.1 he
  have hrb : RootCover (INet.fireDup N n t) rs :=
    rootCover_subst hra n (fun i => t.head n i)
  apply (linear_iff_count hrb).2
  intro m b hm
  have hm' : (INet.kids n t N.dup m).isSome := by simpa [INet.fireDup] using hm
  obtain ⟨hmn, hcases⟩ := INet.kids_isSome hm'
  have hn' : (N.dup n).isSome := by simp [hn]
  have hc0 := hcounts n false hn'
  have hc1 := hcounts n true hn'
  have hformula := referenceCount_subst (relocateDup N n t) rs n
    (fun i => t.head n i) (m, b)
  change referenceCount (INet.fireDup N n t) rs (m, b) = _ at hformula
  rw [hrel, hrel, hrel, hc0, hc1] at hformula
  simp only [hmn, ite_false, Nat.one_mul] at hformula
  rcases hcases with hold | ⟨c, rfl⟩
  · have hc := hw.1.ne_child hn' hold
    have hz0 := head_count_other ht n m (hc false) (hc true) false b
    have hz1 := head_count_other ht n m (hc false) (hc true) true b
    rw [hz0, hz1, hcounts m b hold] at hformula
    simpa using hformula
  · have fresh := hw.1.below_none hn'
    have hz := referenceCount_absent hv (fresh _ (INet.below_child n c)) b rs
    have hchild : (t.child c).isSome := by
      have hself := INet.child_ne_self n c
      cases c <;> simpa [INet.kids, INet.W.childAt, hself,
        fresh _ (INet.below_child n false), fresh _ (INet.below_child n true)] using hm'
    rw [hz, head_count_child ht n c hchild false b,
      head_count_child ht n c hchild true b] at hformula
    cases b <;> simpa using hformula

/-- Actual textual steps preserve linear use and full output coverage. -/
theorem linearCovered_step {N M : INet.Net} (hw : INet.WF N) (hv : INet.Valid N)
    (hf : FiniteSupport N) (hl : LinearCovered N) (hs : INet.Step N M) :
    LinearCovered M := by
  cases hs with
  | dup hn ht => exact linearCovered_fireDup hw hv hf hl hn ht
  | era hn ht => exact linearCovered_fireEra hw hf hl hn ht

/-- The full frozen fragment is closed under every textual interaction. -/
theorem fragment_step {N M : INet.Net} (h : Fragment N) (hs : INet.Step N M) : Fragment M :=
  ⟨hs.wf h.wf, hs.valid h.valid, finiteSupport_step h.finite hs,
    linearCovered_step h.wf h.valid h.finite h.linear hs⟩

/-- Exact-length textual runs stay in the finite linear fully covered fragment. -/
theorem fragment_steps {N M : INet.Net} {k : Nat} (h : Fragment N)
    (hs : INet.Steps N k M) : Fragment M := by
  induction hs with
  | refl => exact h
  | step hs _ ih => exact ih (fragment_step h hs)

end TreeCalculus.Ix.Polar
