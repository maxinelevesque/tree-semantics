/-
# Counits and iterated duplication after closed-circuit evaluation

**`counit_computation`** evaluates a closed circuit, then applies either
physical counit in `n + 2 * size v` interactions. **`copy_twice_computation`**
does the same for either iterated-copy layout. Both retain exact support and
actual intermediate evaluation runs. Their final regions can be compared
using `counit_observation` and `coassociativity`, with the evaluation charges
included explicitly through `obsEq_of_regions`.
**`every_run_of_exact_regions`** upgrades such local plans to all schedules
when the initial support contains exactly the plan's agents and the final
support consists of observed constructor regions.

Not proved here. Equality of contextual input-evaluation counts between
different diagrams, or with standalone `compileTm`, needs step transport.
The theorems therefore exhibit their evaluation phase counts separately;
equal total charges are an explicit premise of an observational comparison.
-/
import TreeCalculus.IxTreeComonoidCompile

namespace TreeCalculus.Ix.TC.Comonoid

/-- Evaluate first, then erase either physical D output, retaining `q`. -/
theorem counit_computation {m : Tm} {v : Tree} (heval : EvalTm m v)
    (N : Net treeSig) (d e : Name) (ns : List Name) (q : Port) (side : Bool)
    (hw : WF N) (hd : N.agents d = some .D) (he : N.agents e = some .E)
    (hr : Circuit N (.principal d) m ns) (hn : (e :: d :: ns).Nodup)
    (hq : q ≠ .principal e)
    (heWire : N.wire (.principal e) = some (.auxiliary d (if side then 1 else 0)))
    (hqWire : N.wire q = some (.auxiliary d (if side then 0 else 1)))
    (hout : ∀ a ∈ e :: d :: ns, q.owner ≠ some a) :
    ∃ n C vs G ws, Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      Steps eagerTable N (n + 2 * v.size) G ∧ Region G q v ws ∧
      LocalChange N G (e :: d :: ns) ws := by
  obtain ⟨n, C, vs, hs, reg, hc, hdC⟩ := evaluate_at_consumer heval N d .D ns hw hd hr
  have nd := List.nodup_cons.mp hn
  have dn := (List.nodup_cons.mp nd.2).1
  have en : e ∉ ns := fun hm => nd.1 (by simp [hm])
  have hde : d ≠ e := by intro hh; exact nd.1 (by simp [hh])
  have heC := hc.preserve_agent he en
  have eAway : ∀ a ∈ ns, (Port.principal e).owner ≠ some a := by
    intro a ha heq; exact en ((Option.some.inj heq) ▸ ha)
  have dAway (j : Nat) : ∀ a ∈ ns, (Port.auxiliary d j).owner ≠ some a := by
    intro a ha heq; exact dn ((Option.some.inj heq) ▸ ha)
  have qAway : ∀ a ∈ ns, q.owner ≠ some a := fun a ha => hout a (by simp [ha])
  have heCwire := hc.wires _ _ heWire eAway (dAway _)
  have hqCwire := hc.wires _ _ hqWire qAway (dAway _)
  obtain ⟨G, ws, hsLaw, regQ, hcLaw⟩ := counit C d e v vs q side
    (hs.wf eagerTable_wellFormed hw) hdC heC reg
    (List.nodup_cons.mpr ⟨reg.shape.consumer_not_mem hdC rfl, reg.distinct⟩)
    hde hq heCwire hqCwire (by
      intro a ha
      rcases List.mem_cons.mp ha with heq | ha
      · subst a; exact ⟨by simpa [Port.owner] using Ne.symm hde, hout d (by simp)⟩
      · exact ⟨by
          intro heq; exact hc.disjoint_after (by rw [he]; rfl) en
            ((Option.some.inj heq) ▸ ha),
          hc.external_owner hw (by rw [hqWire]; rfl) qAway a ha⟩)
    (hout e (by simp))
  have keep := hc.keep (kept := [e, d]) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [heC]; rfl
    · have heq : a = d := by simpa using ha
      subst a; rw [hdC]; rfl)
  have hc' : LocalChange N C (e :: d :: ns) (e :: d :: vs) := by
    apply keep.congr <;> intro a <;> simp [List.mem_append, or_comm, or_left_comm, or_assoc]
  exact ⟨n, C, vs, G, ws, hs, reg, hs.trans hsLaw, regQ, hc'.trans hcLaw hw⟩

/-- Evaluate first, then copy either physical first-stage output again. -/
theorem copy_twice_computation {m : Tm} {v : Tree} (heval : EvalTm m v)
    (N : Net treeSig) (d e : Name) (ns : List Name) (p q r : Port) (side : Bool)
    (hw : WF N) (hd : N.agents d = some .D) (he : N.agents e = some .D)
    (hr : Circuit N (.principal d) m ns) (hn : (e :: d :: ns).Nodup)
    (hre : r ≠ .principal e) (hpq : p ≠ q)
    (heWire : N.wire (.principal e) = some (.auxiliary d (if side then 1 else 0)))
    (hrWire : N.wire r = some (.auxiliary d (if side then 0 else 1)))
    (hpWire : N.wire p = some (.auxiliary e 0))
    (hqWire : N.wire q = some (.auxiliary e 1))
    (hout : ∀ a ∈ e :: d :: ns,
      p.owner ≠ some a ∧ q.owner ≠ some a ∧ r.owner ≠ some a) :
    ∃ n C vs G us ws zs, Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      Steps eagerTable N (n + 2 * v.size) G ∧
      Region G p v us ∧ Region G q v ws ∧ Region G r v zs ∧
      LocalChange N G (e :: d :: ns) (us ++ ws ++ zs) := by
  obtain ⟨n, C, vs, hs, reg, hc, hdC⟩ := evaluate_at_consumer heval N d .D ns hw hd hr
  have nd := List.nodup_cons.mp hn
  have dn := (List.nodup_cons.mp nd.2).1
  have en : e ∉ ns := fun hm => nd.1 (by simp [hm])
  have hde : d ≠ e := by intro hh; exact nd.1 (by simp [hh])
  have heC := hc.preserve_agent he en
  have eAway (j : Nat) : ∀ a ∈ ns, (Port.auxiliary e j).owner ≠ some a := by
    intro a ha heq; exact en ((Option.some.inj heq) ▸ ha)
  have dAway (j : Nat) : ∀ a ∈ ns, (Port.auxiliary d j).owner ≠ some a := by
    intro a ha heq; exact dn ((Option.some.inj heq) ▸ ha)
  have pAway : ∀ a ∈ ns, p.owner ≠ some a := fun a ha => (hout a (by simp [ha])).1
  have qAway : ∀ a ∈ ns, q.owner ≠ some a := fun a ha => (hout a (by simp [ha])).2.1
  have rAway : ∀ a ∈ ns, r.owner ≠ some a := fun a ha => (hout a (by simp [ha])).2.2
  have ev : e ∉ vs := hc.disjoint_after (by rw [he]; rfl) en
  have oldOut : ∀ a ∈ e :: d :: vs,
      p.owner ≠ some a ∧ q.owner ≠ some a ∧ r.owner ≠ some a := by
    intro a ha
    rcases List.mem_cons.mp ha with heq | ha
    · subst a; exact hout e (by simp)
    · rcases List.mem_cons.mp ha with heq | ha
      · subst a; exact hout d (by simp)
      · exact ⟨hc.external_owner hw (by rw [hpWire]; rfl) pAway a ha,
          hc.external_owner hw (by rw [hqWire]; rfl) qAway a ha,
          hc.external_owner hw (by rw [hrWire]; rfl) rAway a ha⟩
  obtain ⟨G, us, ws, zs, hsLaw, regP, regQ, regR, _, hcLaw⟩ :=
    copy_twice C d e v vs p q r side (hs.wf eagerTable_wellFormed hw) hdC heC reg
      (List.nodup_cons.mpr ⟨reg.shape.consumer_not_mem hdC rfl, reg.distinct⟩)
      hde hre hpq
      (hc.wires _ _ heWire (by
        intro a ha heq; exact en ((Option.some.inj heq) ▸ ha)) (dAway _))
      (hc.wires _ _ hrWire rAway (dAway _))
      (hc.wires _ _ hpWire pAway (eAway 0))
      (hc.wires _ _ hqWire qAway (eAway 1)) (by
        intro a ha
        refine ⟨?_, (oldOut a (by simp [ha])).2.2⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · simpa [Port.owner] using Ne.symm hde
        · intro heq; exact ev ((Option.some.inj heq) ▸ ha))
      (fun a ha => ⟨(oldOut a ha).1, (oldOut a ha).2.1⟩)
      (oldOut e (by simp)).2.2
  have keep := hc.keep (kept := [e, d]) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [heC]; rfl
    · have heq : a = d := by simpa using ha
      subst a; rw [hdC]; rfl)
  have hc' : LocalChange N C (e :: d :: ns) (e :: d :: vs) := by
    apply keep.congr <;> intro a <;> simp [List.mem_append, or_comm, or_left_comm, or_assoc]
  exact ⟨n, C, vs, G, us, ws, zs, hs, reg, hs.trans hsLaw,
    regP, regQ, regR, hc'.trans hcLaw hw⟩

/-- Exact support consisting of constructor regions makes a local plan globally
finishing. All prefixes extend to it and all normal results coincide. -/
theorem every_run_of_exact_regions {N G : Net treeSig} {bs as : List Name} {n : Nat}
    (hw : WF N) (hs : Steps eagerTable N n G) (hc : LocalChange N G bs as)
    (hexact : ∀ a, (N.agents a).isSome ↔ a ∈ bs)
    (hp : ∀ a ∈ as, ∃ k, G.agents a = some k ∧ producer k = true) :
    Normal eagerTable G ∧
      (∀ k H, Steps eagerTable N k H → k ≤ n ∧ Steps eagerTable H (n - k) G) ∧
      (∀ k H, Steps eagerTable N k H → Normal eagerTable H → k = n ∧ H = G) := by
  have normal : Normal eagerTable G := by
    apply normal_of_producers
    intro a k ha
    have hm : a ∈ as := by
      by_cases hm : a ∈ as
      · exact hm
      · exfalso
        by_cases hb : a ∈ bs
        · rw [hc.removed a hb hm] at ha; cases ha
        · rw [hc.agents a hb hm] at ha
          exact hb ((hexact a).mp (by rw [ha]; rfl))
    obtain ⟨j, hj, hpj⟩ := hp a hm
    have e := Option.some.inj (ha.symm.trans hj)
    simpa only [e] using hpj
  exact ⟨normal, fun _ _ hh => eager_bound hw hs normal hh,
    fun _ _ hh hhN => eager_unique hw hs normal hh hhN⟩

end TreeCalculus.Ix.TC.Comonoid
