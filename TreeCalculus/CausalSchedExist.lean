/-
# Greedy schedules exist on every finite causal order

**`greedy_exists`** constructs, noncomputably, a greedy plan for every
positive processor count. It minimizes the sum of event stages among all
plans (using `serialPlan` as an existence witness). Moving a ready event
into an earlier free slot strictly decreases this sum, so a minimum cannot
leave a ready event waiting. Trimming the horizon then removes trailing
empty rounds; well-foundedness proves every remaining round is active.

**`exists_graham`** combines existence with the integer Graham bound. The
policy allows arbitrary ties among ready events and does not assume the
bound as a premise or as a structure field.

Not proved here. The existence construction does not give an executable
ready-list implementation or a particular tie-breaking policy. No
series-parallel graph translation or interaction-net run instance is built.
-/
import TreeCalculus.CausalSchedSerial

namespace TreeCalculus.Causal.Sched

universe u

variable {E : Type u} {T : Time E}

/-- Sum a natural-number weight over the event list. -/
def totalWeight (w : E → Nat) : List E → Nat
  | [] => 0
  | e :: es => w e + totalWeight w es

theorem totalWeight_congr (f g : E → Nat) (es : List E)
    (h : ∀ e, e ∈ es → f e = g e) : totalWeight f es = totalWeight g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [totalWeight]
    rw [h e (by simp), ih (fun d hd => h d (by simp [hd]))]

/-- Replacing one event's weight changes the total by exactly that weight. -/
theorem totalWeight_replace (f g : E → Nat) (es : List E) (e : E)
    (hn : es.Nodup) (he : e ∈ es) (h : ∀ d, d ≠ e → g d = f d) :
    totalWeight g es + f e = totalWeight f es + g e := by
  induction es with
  | nil => cases he
  | cons a es ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases ha : a = e
    · subst a
      have hs : totalWeight g es = totalWeight f es := totalWeight_congr g f es (by
        intro d hd
        exact h d (fun heq => hnd.1 (heq ▸ hd)))
      simp only [totalWeight, hs]
      omega
    · have hm : e ∈ es := (List.mem_cons.mp he).resolve_left (Ne.symm ha)
      have hb := ih hnd.2 hm
      simp only [totalWeight, h a ha]
      omega

/-- Load is the sum of the indicators for a round. -/
theorem load_eq_totalWeight (stage : E → Nat) (t : Nat) (es : List E) :
    load stage t es = totalWeight (fun e => if stage e = t then 1 else 0) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [load, totalWeight, ih]

variable {F : FiniteOrder T} {p : Nat}

/-- Move precisely one event to a specified round. -/
noncomputable def movedStage (s : Plan F p) (e : E) (t : Nat) (d : E) : Nat := by
  classical
  exact if d = e then t else s.layering.stage d

/-- The changed event is scheduled at the requested time. -/
theorem movedStage_self (s : Plan F p) (e : E) (t : Nat) : movedStage s e t e = t := by
  classical
  simp [movedStage]

/-- All other event times are unchanged. -/
theorem movedStage_other (s : Plan F p) (e : E) (t : Nat) (d : E) (h : d ≠ e) :
    movedStage s e t d = s.layering.stage d := by
  classical
  simp [movedStage, h]

/-- Exact load accounting for moving one event. -/
theorem load_moved (s : Plan F p) (e : E) (t q : Nat) :
    load (movedStage s e t) q F.events + (if s.layering.stage e = q then 1 else 0) =
      s.load q + (if t = q then 1 else 0) := by
  have h := totalWeight_replace
    (fun d => if s.layering.stage d = q then 1 else 0)
    (fun d => if movedStage s e t d = q then 1 else 0)
    F.events e F.nodup (F.complete e) (by
      intro d hd
      rw [movedStage_other s e t d hd])
  simpa only [← load_eq_totalWeight, movedStage_self, Plan.load] using h

/-- Moving a ready event earlier preserves strict causality. -/
noncomputable def movedLayering (s : Plan F p) (e : E) (t : Nat)
    (he : t < s.layering.stage e) (hr : Ready s t e) : Schedule T where
  stage := movedStage s e t
  strict := by
    intro d c hdc
    by_cases hd : d = e
    · subst d
      have hc : c ≠ e := fun hce => T.irrefl e (hce ▸ hdc)
      rw [movedStage_self, movedStage_other s e t c hc]
      have := s.layering.strict hdc
      omega
    · by_cases hc : c = e
      · subst c
        rw [movedStage_other s e t d hd, movedStage_self]
        exact hr d hdc
      · rw [movedStage_other s e t d hd, movedStage_other s e t c hc]
        exact s.layering.strict hdc

/-- A ready event can safely be moved to an earlier free processor slot. -/
noncomputable def moveEarlier (s : Plan F p) (e : E) (t : Nat)
    (he : t < s.layering.stage e) (hr : Ready s t e) (hl : s.load t < p) : Plan F p where
  layering := movedLayering s e t he hr
  rounds := s.rounds
  fits d := by
    change movedStage s e t d < s.rounds
    by_cases hd : d = e
    · subst d
      rw [movedStage_self]
      exact Nat.lt_trans he (s.fits e)
    · rw [movedStage_other s e t d hd]
      exact s.fits d
  capacity q hq := by
    change load (movedStage s e t) q F.events ≤ p
    have hb := load_moved s e t q
    have hc := s.capacity q hq
    change s.load q ≤ p at hc
    by_cases hqt : t = q
    · subst q
      have hne : s.layering.stage e ≠ t := by omega
      simp only [hne, ite_false, ite_true, Nat.add_zero] at hb
      omega
    · simp only [hqt, ite_false, Nat.add_zero] at hb
      split at hb <;> omega

/-- Moving an event earlier strictly decreases the sum of event stages. -/
theorem moveEarlier_decreases (s : Plan F p) (e : E) (t : Nat)
    (he : t < s.layering.stage e) (hr : Ready s t e) (hl : s.load t < p) :
    totalWeight (moveEarlier s e t he hr hl).layering.stage F.events <
      totalWeight s.layering.stage F.events := by
  have h := totalWeight_replace s.layering.stage (movedStage s e t) F.events e
    F.nodup (F.complete e) (movedStage_other s e t)
  rw [movedStage_self] at h
  change totalWeight (movedStage s e t) F.events < totalWeight s.layering.stage F.events
  omega

/-- Every inhabited set of natural numbers has a least element. -/
theorem least_weight (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := hex
  have go : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases hs : ∃ m, m < n ∧ P m
      · obtain ⟨m, hm, hp⟩ := hs
        exact ih m hm hp
      · refine ⟨n, hn, ?_⟩
        intro m hm
        by_cases hle : n ≤ m
        · exact hle
        · exact False.elim (hs ⟨m, by omega, hm⟩)
  exact go n hn

/-- There is a plan which never leaves an earlier ready free slot unused. -/
theorem no_delay_exists (F : FiniteOrder T) (p : Nat) (hp : 0 < p) :
    ∃ s : Plan F p, ∀ t e, s.load t < p → Ready s t e → s.layering.stage e ≤ t := by
  classical
  let P (n : Nat) := ∃ s : Plan F p, totalWeight s.layering.stage F.events = n
  obtain ⟨n, ⟨s, hs⟩, hmin⟩ := least_weight P
    ⟨totalWeight (serialPlan F p hp).layering.stage F.events, serialPlan F p hp, rfl⟩
  refine ⟨s, ?_⟩
  intro t e hl hr
  by_cases he : s.layering.stage e ≤ t
  · exact he
  · have he' : t < s.layering.stage e := by omega
    let s' := moveEarlier s e t he' hr hl
    have hlt := moveEarlier_decreases s e t he' hr hl
    have hle := hmin (totalWeight s'.layering.stage F.events) ⟨s', rfl⟩
    dsimp only [s'] at hle
    change totalWeight s.layering.stage F.events = n at hs
    omega

/-- A plan with its horizon trimmed to the last event, or zero for no events. -/
noncomputable def trim (s : Plan F p) : Plan F p where
  layering := s.layering
  rounds := maxWeight (fun e => s.layering.stage e + 1) F.events
  fits e := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (weight_le_max (fun a => s.layering.stage a + 1) (F.complete e))
  capacity t ht := s.capacity t (Nat.lt_of_lt_of_le ht
    (maxWeight_le _ _ _ (fun e _ => s.fits e)))

/-- A time in the trimmed horizon still has an unexecuted event. -/
theorem trim_remaining (s : Plan F p) (t : Nat) (ht : t < (trim s).rounds) :
    ∃ e, t ≤ (trim s).layering.stage e := by
  classical
  apply Classical.byContradiction
  intro hn
  have hm : (trim s).rounds ≤ t := maxWeight_le _ _ _ (by
    intro e _
    have hnot : ¬ t ≤ s.layering.stage e := fun h => hn ⟨e, h⟩
    omega)
  omega

/-- Among the remaining events there is a ready one, by causal well-foundedness. -/
theorem ready_remaining (s : Plan F p) (t : Nat) (hex : ∃ e, t ≤ s.layering.stage e) :
    ∃ e, t ≤ s.layering.stage e ∧ Ready s t e := by
  classical
  have go : ∀ e, t ≤ s.layering.stage e → ∃ d, t ≤ s.layering.stage d ∧ Ready s t d := by
    intro e
    induction e using T.wf.induction with
    | h e ih =>
      intro he
      by_cases hr : Ready s t e
      · exact ⟨e, he, hr⟩
      · have hex' : ∃ d, T.lt d e ∧ t ≤ s.layering.stage d := by
          apply Classical.byContradiction
          intro hn
          apply hr
          intro d hd
          have hnot : ¬ t ≤ s.layering.stage d := fun h => hn ⟨d, hd, h⟩
          omega
        obtain ⟨d, hd, ht⟩ := hex'
        exact ih d hd ht
  obtain ⟨e, he⟩ := hex
  exact go e he

/-- A listed event makes its assigned round nonempty. -/
theorem load_pos_of_mem (stage : E → Nat) (t : Nat) (es : List E)
    {e : E} (he : e ∈ es) (ht : stage e = t) : 0 < load stage t es := by
  induction es with
  | nil => cases he
  | cons d es ih =>
    rcases List.mem_cons.mp he with h | h
    · subst d
      simp only [load, ht, ite_true]
      omega
    · have hb := ih h
      simp only [load]
      split <;> omega

/-- Every finite causal order has a greedy schedule on every positive capacity. -/
theorem greedy_exists (F : FiniteOrder T) (p : Nat) (hp : 0 < p) :
    ∃ s : Plan F p, Greedy s := by
  classical
  obtain ⟨s, hs⟩ := no_delay_exists F p hp
  refine ⟨trim s, ?_⟩
  have hnd : ∀ t e, (trim s).load t < p → Ready (trim s) t e →
      (trim s).layering.stage e ≤ t := hs
  refine ⟨?_, hnd⟩
  intro t ht
  by_cases hl : (trim s).load t < p
  · obtain ⟨e, he, hr⟩ := ready_remaining (trim s) t (trim_remaining s t ht)
    have hb := hnd t e hl hr
    exact load_pos_of_mem _ _ _ (F.complete e) (by omega)
  · omega

/-- A greedy plan exists and satisfies Graham's integer bound. -/
theorem exists_graham (F : FiniteOrder T) (p : Nat) (hp : 0 < p) :
    ∃ s : Plan F p, Greedy s ∧ p * s.rounds ≤ F.work + (p - 1) * F.span := by
  obtain ⟨s, hg⟩ := greedy_exists F p hp
  exact ⟨s, hg, greedy_graham hg hp⟩

end TreeCalculus.Causal.Sched
