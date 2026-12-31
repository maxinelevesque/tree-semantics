/-
# Weighted ledgers for a general interaction-net firing

**`fire_count`** says that firing removes exactly the two active-agent
weights and adds the sum of the RHS weights. It uses only well-formedness of
the source, present distinct parents, and the finite rule body; the RHS need
not be a checked rule. **`step_count`** exposes the fired table entry and its
increment for any actual step. **`fire_loops`** keeps explicit the loops made
by socket composition, and **`fire_loop_bound`** bounds this additional term
by the number of eliminated auxiliary slots.

Not proved here. Run summation and uniform burn are in `IxLedgerRun`.
Neither loop creation nor its bound is determined by the rule alone: it also
depends on outside wiring. Connected components and their footprint law are
not studied here.
-/
import TreeCalculus.IxLedger

namespace TreeCalculus.Ix.Ledger

/-- Integer change contributed by a rule, independent of its firing context. -/
def increment {S : Signature} (w : S.Kind → Int) (r : Rule S) : Int :=
  (r.rhs.kinds.map w).sum - w r.left - w r.right

private theorem filter_nodup (ns : List Name) (p : Name → Bool) (h : ns.Nodup) :
    (ns.filter p).Nodup := h.sublist (List.filter_sublist)

private theorem made_nodup (a b : Name) (xs : List Nat) (h : xs.Nodup) :
    (xs.map (Name.made a b)).Nodup := by
  apply List.Pairwise.map _ (fun i j hij he => hij (Name.made.inj he).2.2) h

private def surviving (ns : List Name) (a b : Name) : List Name :=
  (ns.filter (fun n => decide (n ≠ a))).filter (fun n => decide (n ≠ b))

private theorem surviving_mem (ns : List Name) (a b n : Name) :
    n ∈ surviving ns a b ↔ n ∈ ns ∧ n ≠ a ∧ n ≠ b := by
  simp [surviving, and_comm, and_assoc]

private theorem fire_support {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} {a b : Name} (ha : (N.agents a).isSome)
    {ns : List Name} (hn : Support N ns) :
    Support (fire N r a b) (surviving ns a b ++
      (List.range r.rhs.kinds.length).map (Name.made a b)) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨filter_nodup _ _ (filter_nodup _ _ hn.1),
      made_nodup a b _ List.nodup_range, ?_⟩
    intro n hns m hms he
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hms
    subst n
    have hp := (hn.2 _).mpr ((surviving_mem _ _ _ _).mp hns).1
    rw [h.fresh ha k] at hp
    cases hp
  · intro n
    constructor
    · intro hp
      rcases fire_present_cases hp with ⟨hna, hnb, hp⟩ | ⟨k, rfl, hk⟩
      · exact List.mem_append_left _ ((surviving_mem _ _ _ _).mpr
          ⟨(hn.2 n).mp hp, hna, hnb⟩)
      · apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨k, List.mem_range.mpr ?_, rfl⟩
        by_cases hlt : k < r.rhs.kinds.length
        · exact hlt
        · rw [List.getElem?_eq_none (by omega)] at hk
          cases hk
    · intro hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨hns, hna, hnb⟩ := (surviving_mem _ _ _ _).mp hp
        have ho := (hn.2 _).mpr hns
        rw [fire_agents_old h ha ho hna hnb]
        exact ho
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        rw [fire_agents_created, List.getElem?_eq_getElem (List.mem_range.mp hk)]
        rfl

private theorem sum_remove (f : Name → Int) (ns : List Name) (a : Name)
    (hd : ns.Nodup) (ha : a ∈ ns) :
    ((ns.filter (fun n => decide (n ≠ a))).map f).sum = (ns.map f).sum - f a := by
  induction ns with
  | nil => cases ha
  | cons x ns ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    by_cases hxa : x = a
    · subst x
      have hf : ns.filter (fun n => decide (n ≠ a)) = ns := by
        apply List.filter_eq_self.mpr
        intro n hn
        simp only [decide_eq_true_eq]
        intro he; exact hx (he ▸ hn)
      have he : decide (a ≠ a) = false := by simp
      rw [List.filter_cons, he]
      simp only [Bool.false_eq_true, ite_false, hf, List.map_cons, List.sum_cons]
      omega
    · have ha' : a ∈ ns := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hi := ih hd ha'
      have he : decide (x ≠ a) = true := by simp [hxa]
      rw [List.filter_cons, he]
      simp only [ite_true, List.map_cons, List.sum_cons]
      omega

private theorem rhs_sum {K : Type} (w : K → Int) (ks : List K) :
    ((List.range ks.length).map (fun k => cellWeight w ks[k]?)).sum = (ks.map w).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simpa [List.range_succ_eq_map, List.map_map, Function.comp_def, cellWeight] using
      congrArg (fun z => w k + z) ih

/-- Exact weighted count after surgery, including every created cell once. -/
theorem fire_count {S : Signature} (w : S.Kind → Int) {N : Net S} (h : WF N)
    {r : Rule S} {a b : Name} (ha : N.agents a = some r.left)
    (hb : N.agents b = some r.right) (hab : a ≠ b) :
    count w (fire N r a b) = count w N - w r.left - w r.right + (r.rhs.kinds.map w).sum := by
  obtain ⟨ns, hn⟩ := support_exists h
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  rw [count_eq w (fire_support h hpa hn), count_eq w hn]
  have hs : ((surviving ns a b).map (fun n => cellWeight w ((fire N r a b).agents n))).sum =
      ((surviving ns a b).map (fun n => cellWeight w (N.agents n))).sum := by
    congr 1
    apply List.map_congr_left
    intro n hns
    obtain ⟨hns, hna, hnb⟩ := (surviving_mem _ _ _ _).mp hns
    rw [fire_agents_old h hpa ((hn.2 n).mpr hns) hna hnb]
  have hb' : b ∈ ns.filter (fun n => decide (n ≠ a)) :=
    List.mem_filter.mpr ⟨(hn.2 b).mp hpb, by simp [Ne.symm hab]⟩
  have h₁ := sum_remove (fun n => cellWeight w (N.agents n)) ns a hn.1 ((hn.2 a).mp hpa)
  have h₂ := sum_remove (fun n => cellWeight w (N.agents n)) _ b
    (filter_nodup _ _ hn.1) hb'
  simp only [total, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [hs]
  have hr : ((List.range r.rhs.kinds.length).map
      (fun k => cellWeight w ((fire N r a b).agents (.made a b k)))).sum =
      (r.rhs.kinds.map w).sum := by
    simp only [fire_agents_created]
    exact rhs_sum w r.rhs.kinds
  rw [hr]
  simp only [ha, hb, cellWeight] at h₁ h₂
  unfold surviving at *
  simp only [cellWeight] at *
  omega

/-- Every actual step exposes a table entry with exactly this count change. -/
theorem step_count {S : Signature} {T : Table S} (w : S.Kind → Int)
    {N M : Net S} (h : WF N) (hs : Step T N M) :
    ∃ r ∈ T, count w M = count w N + increment w r := by
  cases hs with
  | fire hr ha hb hj _ =>
    refine ⟨_, hr, ?_⟩
    have hab := (ActivePair.ne h.wiring ⟨by simp [ha], by simp [hb], hj⟩)
    have hc := fire_count w h ha hb hab
    unfold increment
    omega

/-- The loop increment includes RHS loops and context-dependent socket loops. -/
theorem fire_loops {S : Signature} (N : Net S) (r : Rule S) (a b : Name) :
    (fire N r a b).loops = N.loops + r.rhs.loops +
      (Wire.compose (initialWire N r a b) (r.joins a b)).2 := rfl

/-- Each eliminated auxiliary slot contributes at most one additional loop. -/
theorem fire_loop_bound {S : Signature} (N : Net S) (r : Rule S) (a b : Name) :
    (fire N r a b).loops ≤ N.loops + r.rhs.loops + S.arity r.left + S.arity r.right := by
  have h := Wire.compose_loop_bound (initialWire N r a b) (r.joins a b)
  have hlen : (r.joins a b).length = S.arity r.left + S.arity r.right := by
    simp only [Rule.joins, List.length_map, List.length_range]
  rw [hlen] at h
  rw [fire_loops]
  omega

end TreeCalculus.Ix.Ledger
