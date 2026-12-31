/-
# Both eager counits with exact local support

**`counit`** selects either physical duplicator output for erasure and leaves
the other designated port carrying the original tree in exactly twice its
size interactions. The proof copies, erases, and frames the retained region;
the certificate removes both consumers and replaces the original region.
**`counit_observation`** compares any two such resulting regions at equal
charged counts. A bare identity wire would instead have zero copying cost.

Not proved here. There is no zero-cost shortcut rule in `eagerTable`, and
the unshortened counit is not cost-equivalent to an identity wire. Arbitrary
surrounding computations need not finish when this local counit finishes.
-/
import TreeCalculus.IxTreeComonoid

namespace TreeCalculus.Ix.TC.Comonoid

/-- Erase the selected physical output and retain `q`; `side` covers both laws. -/
theorem counit (N : Net treeSig) (d e : Name) (t : Tree) (ns : List Name)
    (q : Port) (side : Bool) (hw : WF N) (hd : N.agents d = some .D)
    (he : N.agents e = some .E) (hr : Region N (.principal d) t ns)
    (hn : (d :: ns).Nodup) (hde : d ≠ e) (hq : q ≠ .principal e)
    (heWire : N.wire (.principal e) = some (.auxiliary d (if side then 1 else 0)))
    (hqWire : N.wire q = some (.auxiliary d (if side then 0 else 1)))
    (hout : ∀ a ∈ d :: ns, (Port.principal e).owner ≠ some a ∧ q.owner ≠ some a)
    (hqe : q.owner ≠ some e) :
    ∃ G vs, Steps eagerTable N (2 * t.size) G ∧ Region G q t vs ∧
      LocalChange N G (e :: d :: ns) vs := by
  have en : e ∉ d :: ns := by
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm hde, hr.shape.consumer_not_mem he rfl⟩
  obtain ⟨C, us, vs, hs, hu, hv, hnd, hc⟩ :=
    copy_ordered N d t ns (.principal e) q side hw hd hr hn (Ne.symm hq)
      heWire hqWire hout
  have heC := hc.preserve_agent he en
  have en' := hu.shape.consumer_not_mem heC rfl
  obtain ⟨G, hsE, hcE⟩ := erase_local C e t us (hs.wf eagerTable_wellFormed hw)
    heC hu (List.nodup_cons.mpr ⟨en', hu.distinct⟩)
  have away : ∀ a ∈ vs, a ∉ e :: us := by
    intro a ha
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · intro heq; subst a; exact hv.shape.consumer_not_mem heC rfl ha
    · intro hau; exact (List.nodup_append.mp hnd).2.2 a hau a ha rfl
  have shape := hv.shape.frame_change hcE away (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hqe
    · exact hc.external_owner hw (by rw [hqWire]; rfl)
        (fun c hm => (hout c hm).2) a (List.mem_append_left _ ha)
    )
  have hvG : Region G q t vs := ⟨shape, hv.distinct, hv.external⟩
  have hcKeep := hc.keep (kept := [e]) (by
    intro a ha; have heq : a = e := by simpa using ha
    subst a; rw [heC]; rfl)
  have hc₁ : LocalChange N C (e :: d :: ns) (e :: (us ++ vs)) := by
    apply hcKeep.congr <;> intro a <;> simp [List.mem_append, or_comm, or_left_comm]
  have hcKeepE := hcE.keep (kept := vs) (by
    intro a ha; obtain ⟨k, hk, _⟩ := shape.producers a ha; rw [hk]; rfl)
  have hc₂ : LocalChange C G (e :: (us ++ vs)) vs := by
    simpa only [List.cons_append, List.nil_append] using hcKeepE
  have heq : 2 * t.size = t.size + treeSize t := by rw [treeSize_eq_size]; omega
  exact ⟨G, vs, by rw [heq]; exact hs.trans hsE,
    hvG, hc₁.trans hc₂ hw⟩

/-- Both surviving counit ports read the same tree at the same charged count. -/
theorem counit_observation {A B : Net treeSig} {p q : Port} {t : Tree}
    {as bs : List Name} (ha : Region A p t as) (hb : Region B q t bs) :
    ObsEq (identityOutputs 1) (fun _ => p) (fun _ => q)
      A (2 * t.size) B (2 * t.size) :=
  obsEq_of_regions _ rfl (fun _ => ⟨as, ha⟩) (fun _ => ⟨bs, hb⟩)

end TreeCalculus.Ix.TC.Comonoid
