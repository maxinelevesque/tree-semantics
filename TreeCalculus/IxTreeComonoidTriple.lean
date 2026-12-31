/-
# Eager coassociativity on constructor regions

**`copy_twice`** copies either physical output again, producing three disjoint
regions in exactly twice the tree size. It includes exact local replacement
of the two duplicators and the original tree, so the result can be framed.
**`coassociativity`** compares the two branching arrangements observationally,
under an explicit three-port permutation supplied with its inverse. The
natural leaf order uses `identityOutputs 3`; other port conventions can use
their own permutation. Canonical agent names need not agree across layouts.

Not proved here. No equality of differently named resulting nets is claimed.
These local statements do not normalize an arbitrary surrounding context.
-/
import TreeCalculus.IxTreeComonoidCounit

namespace TreeCalculus.Ix.TC.Comonoid

/-- Copy the selected output a second time; outputs are ordered `p,q,r`,
where `r` is the unselected first-stage output. Both choices of `side` work. -/
theorem copy_twice (N : Net treeSig) (d e : Name) (t : Tree) (ns : List Name)
    (p q r : Port) (side : Bool) (hw : WF N) (hd : N.agents d = some .D)
    (he : N.agents e = some .D) (hr : Region N (.principal d) t ns)
    (hn : (d :: ns).Nodup) (hde : d ≠ e) (hre : r ≠ .principal e) (hpq : p ≠ q)
    (heWire : N.wire (.principal e) = some (.auxiliary d (if side then 1 else 0)))
    (hrWire : N.wire r = some (.auxiliary d (if side then 0 else 1)))
    (hpWire : N.wire p = some (.auxiliary e 0))
    (hqWire : N.wire q = some (.auxiliary e 1))
    (hout : ∀ a ∈ d :: ns, (Port.principal e).owner ≠ some a ∧ r.owner ≠ some a)
    (hpout : ∀ a ∈ e :: d :: ns, p.owner ≠ some a ∧ q.owner ≠ some a)
    (hreOwner : r.owner ≠ some e) :
    ∃ G us vs ws, Steps eagerTable N (2 * t.size) G ∧
      Region G p t us ∧ Region G q t vs ∧ Region G r t ws ∧
      (us ++ vs ++ ws).Nodup ∧ LocalChange N G (e :: d :: ns) (us ++ vs ++ ws) := by
  have en : e ∉ d :: ns := by
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm hde, hr.shape.consumer_not_mem he rfl⟩
  obtain ⟨C, es, ws, hs, regE, regR, hnd, hc⟩ :=
    copy_ordered N d t ns (.principal e) r side hw hd hr hn (Ne.symm hre)
      heWire hrWire hout
  have heC := hc.preserve_agent he en
  have awayP : ∀ a ∈ d :: ns, p.owner ≠ some a := fun a ha =>
    (hpout a (List.mem_cons_of_mem _ ha)).1
  have awayQ : ∀ a ∈ d :: ns, q.owner ≠ some a := fun a ha =>
    (hpout a (List.mem_cons_of_mem _ ha)).2
  have ep : (Port.auxiliary e 0).owner = some e := rfl
  have eq : (Port.auxiliary e 1).owner = some e := rfl
  have wireP := hc.wires p _ hpWire awayP (by
    intro a ha heq; exact en ((Option.some.inj heq) ▸ ha))
  have wireQ := hc.wires q _ hqWire awayQ (by
    intro a ha heq; exact en ((Option.some.inj heq) ▸ ha))
  obtain ⟨G, us, vs, hs₂, regP, regQ, hnd₂, hc₂⟩ :=
    copy_ordered C e t es p q false (hs.wf eagerTable_wellFormed hw) heC regE
      (List.nodup_cons.mpr ⟨regE.shape.consumer_not_mem heC rfl, regE.distinct⟩)
      hpq wireP wireQ (by
        intro a ha
        rcases List.mem_cons.mp ha with heq | ha
        · subst a; exact hpout e (by simp)
        · exact ⟨hc.external_owner hw (by rw [hpWire]; rfl) awayP a
            (List.mem_append_left _ ha),
            hc.external_owner hw (by rw [hqWire]; rfl) awayQ a (List.mem_append_left _ ha)⟩)
  have awayR : ∀ a ∈ ws, a ∉ e :: es := by
    intro a ha
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · intro heq; subst a; exact regR.shape.consumer_not_mem heC rfl ha
    · intro hae; exact (List.nodup_append.mp hnd).2.2 a hae a ha rfl
  have shapeR := regR.shape.frame_change hc₂ awayR (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hreOwner
    · exact hc.external_owner hw (by rw [hrWire]; rfl)
        (fun c hm => (hout c hm).2) a (List.mem_append_left _ ha))
  have hcKeep := hc.keep (kept := [e]) (by
    intro a ha; have heq : a = e := by simpa using ha
    subst a; rw [heC]; rfl)
  have hc₁ : LocalChange N C (e :: d :: ns) (e :: (es ++ ws)) := by
    apply hcKeep.congr <;> intro a <;> simp [List.mem_append, or_comm, or_left_comm]
  have hcKeep₂ := hc₂.keep (kept := ws) (by
    intro a ha; obtain ⟨k, hk, _⟩ := shapeR.producers a ha; rw [hk]; rfl)
  have hc₂' : LocalChange C G (e :: (es ++ ws)) (us ++ vs ++ ws) := by
    simpa only [List.cons_append, List.append_assoc] using hcKeep₂
  have heq : 2 * t.size = t.size + t.size := by omega
  refine ⟨G, us, vs, ws, by rw [heq]; exact hs.trans hs₂,
    regP, regQ, ⟨shapeR, regR.distinct, regR.external⟩, ?_, hc₁.trans hc₂' hw⟩
  apply List.nodup_append.mpr
  refine ⟨hnd₂, regR.distinct, ?_⟩
  intro a ha b hb hab
  subst b
  obtain ⟨k, hk, _⟩ := regR.shape.producers a hb
  exact hc₂.disjoint_after (by rw [hk]; rfl) (awayR a hb) ha

/-- Compare two iterated-copy layouts under the explicitly chosen permutation.
Each side's regions are supplied by `copy_twice`, at total cost twice size. -/
theorem coassociativity {A B : Net treeSig} {oa ob : Fin 3 → Port} {t : Tree}
    (π : OutputPermutation 3) (ha : ∀ i, ∃ ns, Region A (oa i) t ns)
    (hb : ∀ i, ∃ ns, Region B (ob i) t ns) :
    ObsEq π oa ob A (2 * t.size) B (2 * t.size) :=
  obsEq_of_regions π rfl ha hb

/-- Move branch-first order `[p,q,r]` to physical right-branch order `[r,p,q]`. -/
def rotateOutputs : OutputPermutation 3 where
  forward i := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  backward i := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  left_inv i := by
    apply Fin.ext
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with hi | hi | hi <;> simp [hi]
  right_inv i := by
    apply Fin.ext
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with hi | hi | hi <;> simp [hi]

/-- Coassociativity's concrete cyclic output permutation: left branch order
`[p,q,r]` versus right branch order `[r',p',q']`. -/
theorem coassociativity_rotate {A B : Net treeSig} {p q r p' q' r' : Port} {t : Tree}
    {ps qs rs ps' qs' rs' : List Name}
    (hp : Region A p t ps) (hq : Region A q t qs) (hr : Region A r t rs)
    (hp' : Region B p' t ps') (hq' : Region B q' t qs') (hr' : Region B r' t rs') :
    ObsEq rotateOutputs
      (fun i => if i.val = 0 then p else if i.val = 1 then q else r)
      (fun i => if i.val = 0 then r' else if i.val = 1 then p' else q')
      A (2 * t.size) B (2 * t.size) := by
  apply obsEq_of_regions (t := t) rotateOutputs rfl
  · intro i; split
    · exact ⟨ps, hp⟩
    · split
      · exact ⟨qs, hq⟩
      · exact ⟨rs, hr⟩
  · intro i; split
    · exact ⟨rs', hr'⟩
    · split
      · exact ⟨ps', hp'⟩
      · exact ⟨qs', hq'⟩

end TreeCalculus.Ix.TC.Comonoid
