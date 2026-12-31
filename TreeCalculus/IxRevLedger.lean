/-
# Signed footprint on finite nets and its firing ledger

`footprint N h` sums auxiliary arity minus one over the finite agent store
of a well-formed net. **`footprint_eq_sum`** proves independence from the
chosen duplicate-free enumeration. **`fire_footprint`** proves the exact
change `deltaPhi r` directly from the firing store, without a generic weighted
ledger. **`steps_footprint`** gives exact run ledgers and **`steps_nondecreasing`**
lifts the connected-rule bound to runs. `steps_history_bound` states the
additional component-charging assumption needed for a history-size reading.

Not proved here. This is a signed potential, not the number of retained
history records. No minimal reversible-history theorem is claimed.
-/
import TreeCalculus.IxRevFootprint
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Rev

/-- A small finite sum, allowing elementary permutation proofs in core Lean. -/
def sumWeight {A : Type} (f : A → Int) : List A → Int
  | [] => 0
  | x :: xs => f x + sumWeight f xs

private theorem sumWeight_perm {A : Type} (f : A → Int) {xs ys : List A}
    (h : xs.Perm ys) : sumWeight f xs = sumWeight f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumWeight, ih]
  | swap a b xs => simp only [sumWeight]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem sumWeight_append {A : Type} (f : A → Int) (xs ys : List A) :
    sumWeight f (xs ++ ys) = sumWeight f xs + sumWeight f ys := by
  induction xs with
  | nil => simp [sumWeight]
  | cons x xs ih => simp only [List.cons_append, sumWeight, ih]; omega

private theorem sumWeight_congr {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ x ∈ xs, f x = g x) : sumWeight f xs = sumWeight g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumWeight, sumWeight, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem sumWeight_map {A B : Type} (f : B → Int) (g : A → B) (xs : List A) :
    sumWeight f (xs.map g) = sumWeight (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumWeight, ih]

/-- Duplicate removal without changing the finite support. -/
def uniqueNames : List Name → List Name
  | [] => []
  | x :: xs => if x ∈ xs then uniqueNames xs else x :: uniqueNames xs

private theorem uniqueNames_spec (xs : List Name) :
    (uniqueNames xs).Nodup ∧ ∀ x, x ∈ uniqueNames xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueNames]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simp only [uniqueNames, ite_eq_left ha]
      refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2]
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ ha) id⟩
    · simp [uniqueNames, ha, List.nodup_cons, ih.1, ih.2]

/-- A duplicate-free enumeration of exactly the present agents. -/
def Support {S : Signature} (N : Net S) (ns : List Name) : Prop :=
  ns.Nodup ∧ ∀ n, (N.agents n).isSome ↔ n ∈ ns

/-- A particular finite support chosen from well-formedness. -/
noncomputable def supportNames {S : Signature} {N : Net S} (h : WF N) : List Name :=
  uniqueNames (Classical.choose h.finite)

private theorem supportNames_spec {S : Signature} {N : Net S} (h : WF N) :
    Support N (supportNames h) := by
  refine ⟨(uniqueNames_spec _).1, fun n => ?_⟩
  exact (Classical.choose_spec h.finite n).trans ((uniqueNames_spec _).2 n).symm

/-- Missing names contribute zero; a present cell contributes arity minus one. -/
def agentWeight {S : Signature} (N : Net S) (n : Name) : Int :=
  match N.agents n with
  | none => 0
  | some a => (S.arity a : Int) - 1

/-- Signed potential of a well-formed finite function-store net. -/
noncomputable def footprint {S : Signature} (N : Net S) (h : WF N) : Int :=
  sumWeight (agentWeight N) (supportNames h)

/-- **The potential is independent of the chosen finite support.** -/
theorem footprint_eq_sum {S : Signature} {N : Net S} (h : WF N)
    {ns : List Name} (hn : Support N ns) :
    footprint N h = sumWeight (agentWeight N) ns := by
  apply sumWeight_perm
  apply (List.perm_ext_iff_of_nodup (supportNames_spec h).1 hn.1).mpr
  intro n
  exact ((supportNames_spec h).2 n).symm.trans (hn.2 n)

private theorem created_sum {S : Signature} (N : Net S) (r : Rule S) (a b : Name) :
    sumWeight (agentWeight (fire N r a b))
      ((List.range r.rhs.kinds.length).map (Name.made a b)) = kindPhi r.rhs.kinds := by
  rw [sumWeight_map]
  have pointwise : ∀ k, agentWeight (fire N r a b) (.made a b k) =
      match r.rhs.kinds[k]? with | none => 0 | some t => (S.arity t : Int) - 1 := by
    intro k
    unfold agentWeight
    rw [fire_agents_created]
  rw [sumWeight_congr _ _ _ (fun k _ => pointwise k)]
  generalize r.rhs.kinds = ks
  induction ks with
  | nil => rfl
  | cons t ks ih =>
    simp only [List.length_cons, List.range_succ_eq_map, sumWeight,
      List.getElem?_cons_zero]
    rw [sumWeight_map]
    simp only [List.getElem?_cons_succ]
    rw [ih]
    simp only [kindPhi, auxSum, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    have algebra (x y z : Int) : (x - 1) + (y - z) = (x + y) - (z + 1) := by omega
    exact algebra (S.arity t) ((ks.map S.arity).sum) ks.length

/-- The exact support after removing the pair and inserting canonical cells. -/
theorem fire_support {S : Signature} {N : Net S} (h : WF N) {r : Rule S}
    {a b : Name} (ha : (N.agents a).isSome) (_hb : (N.agents b).isSome)
    (_hab : a ≠ b) {ns : List Name} (hn : Support N ns) :
    Support (fire N r a b) ((ns.erase a).erase b ++
      (List.range r.rhs.kinds.length).map (Name.made a b)) := by
  have hd := List.Nodup.erase b (List.Nodup.erase a hn.1)
  have oldmem (n : Name) : n ∈ (ns.erase a).erase b ↔
      n ≠ b ∧ n ≠ a ∧ (N.agents n).isSome := by
    rw [List.Nodup.mem_erase_iff (List.Nodup.erase a hn.1),
      List.Nodup.mem_erase_iff hn.1, ← hn.2]
  constructor
  · apply List.nodup_append.mpr
    refine ⟨hd, ?_, ?_⟩
    · apply List.Pairwise.map _ _ List.nodup_range
      intro i j hij he
      exact hij (Name.made.inj he).2.2
    · intro x hx y hy he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      have hp := ((oldmem x).1 hx).2.2
      rw [he, h.fresh ha k] at hp
      cases hp
  · intro n
    rw [List.mem_append]
    constructor
    · intro hp
      rcases fire_present_cases hp with ⟨hna, hnb, hold⟩ | ⟨k, rfl, hk⟩
      · exact .inl ((oldmem n).2 ⟨hnb, hna, hold⟩)
      · apply Or.inr
        apply List.mem_map.mpr
        refine ⟨k, List.mem_range.mpr ?_, rfl⟩
        by_cases hlt : k < r.rhs.kinds.length
        · exact hlt
        · rw [List.getElem?_eq_none (by omega)] at hk
          cases hk
    · intro hp
      rcases hp with hp | hp
      · obtain ⟨hnb, hna, hold⟩ := (oldmem n).1 hp
        rw [fire_agents_old h ha hold hna hnb]
        exact hold
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        rw [fire_agents_created, List.getElem?_eq_getElem (List.mem_range.mp hk)]
        rfl

/-- **The direct signed footprint ledger for an actual well-formed firing.** -/
theorem fire_footprint {S : Signature} {N : Net S} (h : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (ha : N.agents a = some r.left)
    (hb : N.agents b = some r.right)
    (hw : N.wire (.principal a) = some (.principal b)) :
    footprint (fire N r a b) (fire_wf h hr ha hb hw) = footprint N h + deltaPhi r := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hab := (ActivePair.ne h.wiring (⟨hpa, hpb, hw⟩ : ActivePair N a b))
  let ns := supportNames h
  have hn : Support N ns := supportNames_spec h
  have hsa := (hn.2 a).1 hpa
  have hsb : b ∈ ns.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 ((hn.2 b).1 hpb)
  have hp : ns.Perm (a :: b :: (ns.erase a).erase b) :=
    (List.perm_cons_erase hsa).trans ((List.perm_cons_erase hsb).cons a)
  have he := sumWeight_perm (agentWeight N) hp
  rw [footprint_eq_sum _ (fire_support h hpa hpb hab hn), sumWeight_append, created_sum]
  have old : sumWeight (agentWeight (fire N r a b)) ((ns.erase a).erase b) =
      sumWeight (agentWeight N) ((ns.erase a).erase b) := by
    apply sumWeight_congr
    intro n hm
    have hm' := (List.Nodup.mem_erase_iff (List.Nodup.erase a hn.1)).1 hm
    have hm'' := (List.Nodup.mem_erase_iff hn.1).1 hm'.2
    unfold agentWeight
    rw [fire_agents_old h hpa ((hn.2 n).2 hm''.2) hm''.1 hm'.1]
  rw [old, footprint_eq_sum h hn]
  simp only [sumWeight, agentWeight, ha, hb] at he
  unfold deltaPhi
  omega

/-- An actual table step selects a rule with precisely this footprint change. -/
theorem step_footprint {S : Signature} {T : Table S} (ht : WellFormed T)
    {N M : Net S} (h : WF N) (s : Step T N M) :
    ∃ r ∈ T, footprint M (s.wf ht h) = footprint N h + deltaPhi r := by
  cases s with
  | fire hr ha hb hw ho => exact ⟨_, hr, fire_footprint h (ht _ hr) ha hb hw⟩

/-- **Every run admits its ordered rule trace and an exact potential ledger.** -/
theorem steps_footprint {S : Signature} {T : Table S} (ht : WellFormed T)
    {N M : Net S} {k : Nat} (h : WF N) (ss : Steps T N k M) :
    ∃ rs : List (Rule S), rs.length = k ∧ (∀ r ∈ rs, r ∈ T) ∧
      footprint M (ss.wf ht h) = footprint N h + sumWeight deltaPhi rs := by
  induction ss with
  | refl => exact ⟨[], rfl, by simp, by simp [sumWeight]⟩
  | step s rest ih =>
    obtain ⟨r, hr, he⟩ := step_footprint ht h s
    obtain ⟨rs, hl, hm, hp⟩ := ih (s.wf ht h)
    refine ⟨r :: rs, by simp [hl], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hr
      · exact hm q hq
    · simp only [sumWeight]
      omega

/-- The local bound summed over any checked sequence of rules. -/
theorem rule_trace_bound {S : Signature} {T : Table S} (ht : WellFormed T)
    (cost : Rule S → Nat) (hc : ∀ r ∈ T, components r ≤ cost r)
    (rs : List (Rule S)) (hm : ∀ r ∈ rs, r ∈ T) :
    2 * (rs.length : Int) ≤ sumWeight deltaPhi rs +
      2 * sumWeight (fun r => (cost r : Int)) rs := by
  induction rs with
  | nil => simp [sumWeight]
  | cons r rs ih =>
    have hr := hm r (by simp)
    have hd := footprint_bound (ht r hr)
    have hh := hc r hr
    have hi := ih (fun q hq => hm q (by simp [hq]))
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, sumWeight]
    omega

/-- **A precise conditional history-footprint law** [disp, section 3.6].
If a rule's marker charge is at least its component count, twice the charged
markers dominate twice the step count plus the drop in signed potential.
No claim is made that an arbitrary reversible implementation uses this charge. -/
theorem steps_history_bound {S : Signature} {T : Table S} (ht : WellFormed T)
    (cost : Rule S → Nat) (hc : ∀ r ∈ T, components r ≤ cost r)
    {N M : Net S} {k : Nat} (h : WF N) (ss : Steps T N k M) :
    ∃ rs : List (Rule S), rs.length = k ∧ (∀ r ∈ rs, r ∈ T) ∧
      2 * (k : Int) + footprint N h - footprint M (ss.wf ht h) ≤
        2 * sumWeight (fun r => (cost r : Int)) rs := by
  obtain ⟨rs, hl, hm, hp⟩ := steps_footprint ht h ss
  have hb := rule_trace_bound ht cost hc rs hm
  refine ⟨rs, hl, hm, ?_⟩
  rw [hl] at hb
  omega

/-- Number of present agents, independent of the support enumeration by
`footprint_eq_sum`'s permutation argument. -/
noncomputable def agentCount {S : Signature} {N : Net S} (h : WF N) : Nat :=
  (supportNames h).length

private theorem sumWeight_one (ns : List Name) :
    sumWeight (fun _ => (1 : Int)) ns = (ns.length : Int) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [sumWeight, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]; omega

/-- For binary agents the signed potential is exactly the agent count. -/
theorem binary_footprint {S : Signature} {N : Net S} (h : WF N)
    (hb : ∀ n t, N.agents n = some t → S.arity t = 2) :
    footprint N h = (agentCount h : Int) := by
  unfold footprint agentCount
  rw [← sumWeight_one]
  apply sumWeight_congr
  intro n hn
  have hp := ((supportNames_spec h).2 n).2 hn
  cases he : N.agents n with
  | none => simp [he] at hp
  | some t => simp [agentWeight, he, hb n t he]

/-- **Steps plus half the cell shrinkage**, under explicit marker accounting
and binary endpoint hypotheses. This is a conditional interpretation of the
[disp] slogan, not a necessity theorem for arbitrary history encodings. -/
theorem binary_steps_history_bound {S : Signature} {T : Table S}
    (ht : WellFormed T) (cost : Rule S → Nat)
    (hc : ∀ r ∈ T, components r ≤ cost r)
    {N M : Net S} {k : Nat} (h : WF N) (ss : Steps T N k M)
    (hN : ∀ n t, N.agents n = some t → S.arity t = 2)
    (hM : ∀ n t, M.agents n = some t → S.arity t = 2) :
    ∃ rs : List (Rule S), rs.length = k ∧ (∀ r ∈ rs, r ∈ T) ∧
      2 * (k : Int) + (agentCount h : Int) - (agentCount (ss.wf ht h) : Int) ≤
        2 * sumWeight (fun r => (cost r : Int)) rs := by
  simpa only [binary_footprint h hN, binary_footprint (ss.wf ht h) hM] using
    steps_history_bound ht cost hc h ss

/-- **Connected-rule runs cannot lower the signed footprint.** -/
theorem steps_nondecreasing {S : Signature} {T : Table S} (ht : WellFormed T)
    (hc : ∀ r ∈ T, Connected r) {N M : Net S} {k : Nat}
    (h : WF N) (ss : Steps T N k M) :
    footprint N h ≤ footprint M (ss.wf ht h) := by
  induction ss with
  | refl => exact Int.le_refl _
  | step s rest ih =>
    obtain ⟨r, hr, he⟩ := step_footprint ht h s
    have hd := connected_nondecreasing (ht r hr) (hc r hr)
    have hi := ih (s.wf ht h)
    omega

end TreeCalculus.Ix.Rev
