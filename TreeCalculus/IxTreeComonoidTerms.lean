/-
# Duplication of an evaluating closed circuit

**`evaluate_at_consumer`** runs a closed `EvalTm` circuit at a waiting
consumer while preserving its kind and external connections. It returns
the actual input-evaluation length `n`, not a postulated cost.
**`copy_computation`** then duplicates the result in `n + size v`
interactions with exact local support replacement. **`copy_computation_every_run`**
uses exact initial support to prove normality, bound every prefix, and identify
every finishing schedule's length and literal named result. In an arbitrary
larger context only the local run, rather than global termination, is claimed.

Not proved here. Equality of this contextual evaluation length `n` with the
standalone length of `compileTm m` needs a context/port transport theorem for
steps, which F2 does not export. No equality of those lengths is assumed.
The value laws apply to the returned region; a single theorem assembling all
computation-input comonoid diagrams is not provided here.
-/
import TreeCalculus.IxTreeComonoidTriple
import TreeCalculus.IxTreeTerms

namespace TreeCalculus.Ix.TC.Comonoid

/-- Evaluate a closed circuit while an external consumer waits at its result. -/
theorem evaluate_at_consumer {m : Tm} {v : Tree} (he : EvalTm m v)
    (N : Net treeSig) (d : Name) (k : Kind) (ns : List Name)
    (hw : WF N) (hd : N.agents d = some k)
    (hr : Circuit N (.principal d) m ns) :
    ∃ n C vs, Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      LocalChange N C ns vs ∧ C.agents d = some k := by
  obtain ⟨n, C, vs, hs, hv, hc⟩ := eval_circuit_local he.plan N (.principal d) ns hw hr
  have dn : d ∉ ns := by
    intro hm; exact hr.external d hm rfl
  exact ⟨n, C, vs, hs, hv, hc, hc.preserve_agent hd dn⟩

/-- A waiting D copies the evaluated closed circuit's value, with exact cost
relative to the exhibited contextual input-evaluation phase. -/
theorem copy_computation {m : Tm} {v : Tree} (he : EvalTm m v)
    (N : Net treeSig) (d : Name) (ns : List Name) (p q : Port)
    (hw : WF N) (hd : N.agents d = some .D)
    (hr : Circuit N (.principal d) m ns) (hpq : p ≠ q)
    (hp : N.wire p = some (.auxiliary d 0))
    (hq : N.wire q = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, p.owner ≠ some a ∧ q.owner ≠ some a) :
    ∃ n C vs G us ws,
      Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable N (n + v.size) G ∧
      Region G p v us ∧ Region G q v ws ∧ (us ++ ws).Nodup ∧
      LocalChange N G (d :: ns) (us ++ ws) := by
  obtain ⟨n, C, vs, hs, hv, hc, hdC⟩ := evaluate_at_consumer he N d .D ns hw hd hr
  have dn : d ∉ ns := by intro hm; exact hr.external d hm rfl
  have portAway (j : Nat) : ∀ a ∈ ns, (Port.auxiliary d j).owner ≠ some a := by
    intro a ha heq; exact dn ((Option.some.inj heq) ▸ ha)
  have pAway : ∀ a ∈ ns, p.owner ≠ some a := fun a ha => (hout a (by simp [ha])).1
  have qAway : ∀ a ∈ ns, q.owner ≠ some a := fun a ha => (hout a (by simp [ha])).2
  have hpC := hc.wires _ _ hp pAway (portAway 0)
  have hqC := hc.wires _ _ hq qAway (portAway 1)
  obtain ⟨G, us, ws, hsCopy, regP, regQ, hn, hcCopy⟩ :=
    copy_ordered C d v vs p q false (hs.wf eagerTable_wellFormed hw) hdC hv
      (List.nodup_cons.mpr ⟨hv.shape.consumer_not_mem hdC rfl, hv.distinct⟩)
      hpq hpC hqC (by
        intro a ha
        rcases List.mem_cons.mp ha with heq | ha
        · subst a; exact hout d (by simp)
        · exact ⟨hc.external_owner hw (by rw [hp]; rfl) pAway a ha,
            hc.external_owner hw (by rw [hq]; rfl) qAway a ha⟩)
  have keep := hc.keep (kept := [d]) (by
    intro a ha; have e : a = d := by simpa using ha
    subst a; rw [hdC]; rfl)
  have hc' : LocalChange N C (d :: ns) (d :: vs) := by
    apply keep.congr <;> intro a <;> simp [List.mem_append, or_comm]
  exact ⟨n, C, vs, G, us, ws, hs, hv, hsCopy, hs.trans hsCopy,
    regP, regQ, hn, hc'.trans hcCopy hw⟩

/-- With no external agent garbage, the copied result is normal in every order. -/
theorem copy_computation_every_run {m : Tm} {v : Tree} (he : EvalTm m v)
    (N : Net treeSig) (d : Name) (ns : List Name) (p q : Port)
    (hw : WF N) (hd : N.agents d = some .D)
    (hr : Circuit N (.principal d) m ns) (hpq : p ≠ q)
    (hp : N.wire p = some (.auxiliary d 0))
    (hq : N.wire q = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, p.owner ≠ some a ∧ q.owner ≠ some a)
    (hexact : ∀ a, (N.agents a).isSome ↔ a ∈ d :: ns) :
    ∃ n C G us ws, Steps eagerTable N n C ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable N (n + v.size) G ∧
      Region G p v us ∧ Region G q v ws ∧ Normal eagerTable G ∧
      (∀ k H, Steps eagerTable N k H → k ≤ n + v.size ∧
        Steps eagerTable H (n + v.size - k) G) ∧
      (∀ k H, Steps eagerTable N k H → Normal eagerTable H → k = n + v.size ∧ H = G) := by
  obtain ⟨n, C, vs, G, us, ws, hs, hv, hsC, hsG, regP, regQ, hn, hc⟩ :=
    copy_computation he N d ns p q hw hd hr hpq hp hq hout
  have support : ∀ a, (G.agents a).isSome ↔ a ∈ us ++ ws := by
    intro a
    constructor
    · intro ha
      by_cases hm : a ∈ us ++ ws
      · exact hm
      · exfalso
        by_cases hb : a ∈ d :: ns
        · rw [hc.removed a hb hm] at ha; cases ha
        · rw [hc.agents a hb hm] at ha; exact hb ((hexact a).mp ha)
    · exact hc.present a
  have normal : Normal eagerTable G := by
    apply normal_of_producers
    intro a k ha
    have hm := (support a).mp (by rw [ha]; rfl)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j, hj, hpj⟩ := regP.shape.producers a hm
      have e := Option.some.inj (ha.symm.trans hj); simpa only [e] using hpj
    · obtain ⟨j, hj, hpj⟩ := regQ.shape.producers a hm
      have e := Option.some.inj (ha.symm.trans hj); simpa only [e] using hpj
  exact ⟨n, C, G, us, ws, hs, hsC, hsG, regP, regQ, normal,
    fun _ _ hh => eager_bound hw hsG normal hh,
    fun _ _ hh hhN => eager_unique hw hsG normal hh hhN⟩

end TreeCalculus.Ix.TC.Comonoid
