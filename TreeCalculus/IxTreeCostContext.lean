/-
# Standalone costs inside computation-input duplication

**`evaluate_at_consumer_n`** and **`copy_computation_n`** keep the explicit
`EvalTmN` count through a waiting consumer and duplicator. **`duplicateTm_eq_standalone`**
proves that every finishing duplicated compilation takes exactly any
standalone finishing count plus the size of the result.

Not proved here. Arbitrary extra context interactions are not evaluation
phase steps. This module does not assert contextual equivalence of nets.
-/
import TreeCalculus.IxTreeCostTerms
import TreeCalculus.IxTreeComonoidCompile

namespace TreeCalculus.Ix.TC.Cost

/-- Evaluate a closed circuit while an external consumer waits at its result. -/
theorem evaluate_at_consumer_n {m : Tm} {v : Tree} {n : Nat} (he : EvalTmN m v n)
    (N : Net treeSig) (d : Name) (k : Kind) (ns : List Name)
    (hw : WF N) (hd : N.agents d = some k)
    (hr : Circuit N (.principal d) m ns) :
    ∃ C vs, Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      LocalChange N C ns vs ∧ C.agents d = some k := by
  obtain ⟨C, vs, hs, hv, hc⟩ := eval_circuit_local_n he.plan N (.principal d) ns hw hr
  have dn : d ∉ ns := by
    intro hm; exact hr.external d hm rfl
  exact ⟨C, vs, hs, hv, hc, hc.preserve_agent hd dn⟩

/-- A waiting D copies the evaluated closed circuit's value, with exact cost
using the same explicit cost as standalone evaluation. -/
theorem copy_computation_n {m : Tm} {v : Tree} {n : Nat} (he : EvalTmN m v n)
    (N : Net treeSig) (d : Name) (ns : List Name) (p q : Port)
    (hw : WF N) (hd : N.agents d = some .D)
    (hr : Circuit N (.principal d) m ns) (hpq : p ≠ q)
    (hp : N.wire p = some (.auxiliary d 0))
    (hq : N.wire q = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, p.owner ≠ some a ∧ q.owner ≠ some a) :
    ∃ C vs G us ws,
      Steps eagerTable N n C ∧ Region C (.principal d) v vs ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable N (n + v.size) G ∧
      Region G p v us ∧ Region G q v ws ∧ (us ++ ws).Nodup ∧
      LocalChange N G (d :: ns) (us ++ ws) := by
  obtain ⟨C, vs, hs, hv, hc, hdC⟩ := evaluate_at_consumer_n he N d .D ns hw hd hr
  have dn : d ∉ ns := by intro hm; exact hr.external d hm rfl
  have portAway (j : Nat) : ∀ a ∈ ns, (Port.auxiliary d j).owner ≠ some a := by
    intro a ha heq; exact dn ((Option.some.inj heq) ▸ ha)
  have pAway : ∀ a ∈ ns, p.owner ≠ some a := fun a ha => (hout a (by simp [ha])).1
  have qAway : ∀ a ∈ ns, q.owner ≠ some a := fun a ha => (hout a (by simp [ha])).2
  have hpC := hc.wires _ _ hp pAway (portAway 0)
  have hqC := hc.wires _ _ hq qAway (portAway 1)
  obtain ⟨G, us, ws, hsCopy, regP, regQ, hn, hcCopy⟩ :=
    Comonoid.copy_ordered C d v vs p q false (hs.wf eagerTable_wellFormed hw) hdC hv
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
  exact ⟨C, vs, G, us, ws, hs, hv, hsCopy, hs.trans hsCopy,
    regP, regQ, hn, hc'.trans hcCopy hw⟩

/-- With no external agent garbage, the copied result is normal in every order. -/
theorem copy_computation_every_run_n {m : Tm} {v : Tree} {n : Nat} (he : EvalTmN m v n)
    (N : Net treeSig) (d : Name) (ns : List Name) (p q : Port)
    (hw : WF N) (hd : N.agents d = some .D)
    (hr : Circuit N (.principal d) m ns) (hpq : p ≠ q)
    (hp : N.wire p = some (.auxiliary d 0))
    (hq : N.wire q = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, p.owner ≠ some a ∧ q.owner ≠ some a)
    (hexact : ∀ a, (N.agents a).isSome ↔ a ∈ d :: ns) :
    ∃ C G us ws, Steps eagerTable N n C ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable N (n + v.size) G ∧
      Region G p v us ∧ Region G q v ws ∧ Normal eagerTable G ∧
      (∀ k H, Steps eagerTable N k H → k ≤ n + v.size ∧
        Steps eagerTable H (n + v.size - k) G) ∧
      (∀ k H, Steps eagerTable N k H → Normal eagerTable H → k = n + v.size ∧ H = G) := by
  obtain ⟨C, vs, G, us, ws, hs, hv, hsC, hsG, regP, regQ, hn, hc⟩ :=
    copy_computation_n he N d ns p q hw hd hr hpq hp hq hout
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
  exact ⟨C, G, us, ws, hs, hsC, hsG, regP, regQ, normal,
    fun _ _ hh => eager_bound hw hsG normal hh,
    fun _ _ hh hhN => eager_unique hw hsG normal hh hhN⟩


/-- A waiting duplicator adds exactly the result size to the standalone term cost. -/
theorem duplicateTm_every_run_n {m : Tm} {v : Tree} {n : Nat} (he : EvalTmN m v n) :
    ∃ C G us ws, Steps eagerTable (Comonoid.duplicateTm m) n C ∧
      Steps eagerTable C v.size G ∧ Steps eagerTable (Comonoid.duplicateTm m) (n + v.size) G ∧
      Region G (.free 0) v us ∧ Region G (.free 1) v ws ∧ Normal eagerTable G ∧
      (∀ k H, Steps eagerTable (Comonoid.duplicateTm m) k H → k ≤ n + v.size ∧
        Steps eagerTable H (n + v.size - k) G) ∧
      (∀ k H, Steps eagerTable (Comonoid.duplicateTm m) k H → Normal eagerTable H →
        k = n + v.size ∧ H = G) := by
  apply copy_computation_every_run_n he (Comonoid.duplicateTm m) (.base 0) (termNames m 1)
    (.free 0) (.free 1) (Comonoid.duplicateTm_wf m) rfl (Comonoid.duplicateTm_circuit m) (by decide)
  · exact Comonoid.duplicateTm_edge m (by simp [Comonoid.duplicateLinks])
  · exact Comonoid.duplicateTm_edge m (by simp [Comonoid.duplicateLinks])
  · intro a _; simp [Port.owner]
  · intro a
    change (baseStore (.D :: m.code.kinds) 0 a).isSome ↔ a ∈ .base 0 :: termNames m 1
    rw [baseStore_support]
    simp only [List.length_cons, List.range'_succ, List.map_cons, termNames]

/-- The duplication count is any standalone finishing count plus the result size. -/
theorem duplicateTm_eq_standalone {m : Tm} {v : Tree} (he : EvalTm m v)
    {k : Nat} {H : Net treeSig} (hs : Steps eagerTable (compileTm m) k H)
    (hn : Normal eagerTable H) {l : Nat} {G : Net treeSig}
    (ht : Steps eagerTable (Comonoid.duplicateTm m) l G) (hg : Normal eagerTable G) :
    l = k + v.size := by
  obtain ⟨n, hc⟩ := evalTm_has_cost he
  have hk := hc.every_finishing_run hs hn
  obtain ⟨C, D, us, ws, _, _, _, _, _, _, _, hu⟩ := duplicateTm_every_run_n hc
  have hl := (hu l G ht hg).1
  omega

end TreeCalculus.Ix.TC.Cost
