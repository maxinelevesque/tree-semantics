/-
# Processor schedules on finite causal orders

`FiniteOrder` supplies an exhaustive duplicate-free event list and W1's
finite predecessor enumeration. `Plan` assigns a causal stage to every
event, bounds stages by `rounds`, and bounds each round's `load` by the
processor count. **`Plan.lower`** proves both `span ≤ rounds` and
`work ≤ processors * rounds` for every plan.

`Greedy` states that every occupied time horizon round runs something and
that an underfull round leaves no ready event waiting. **`greedy_graham`**
proves the sharper integer Graham bound
`p * rounds ≤ work + (p - 1) * span`, for positive `p`.
**`greedy_two_competitive`** compares a greedy plan with every plan on the
same number of processors. The proof counts underfull rounds and bounds
them by causal depth, without assuming the numerical bound as an invariant.
The attribution to Graham (1966/1969) and Brent (1974) is from memory,
unchecked; the mathematical statements here are proved independently.

Not proved here. An executable list-scheduling algorithm, a translation
from series-parallel graphs and `SP.Sched`, and an interaction-net run
instance are not constructed in this module.
-/
import TreeCalculus.CausalLob

namespace TreeCalculus.Causal.Sched

universe u

variable {E : Type u} {T : Time E}

/-- A finite causal order with each event counted exactly once. -/
structure FiniteOrder (T : Time E) where
  events : List E
  nodup : events.Nodup
  complete : ∀ e, e ∈ events
  past : FinitePast T

/-- Unit-event work, independent of a schedule. -/
def FiniteOrder.work (F : FiniteOrder T) : Nat := F.events.length

/-- Span is exactly W1's predecessor-depth span. -/
noncomputable def FiniteOrder.span (F : FiniteOrder T) : Nat := Causal.span F.past F.events

/-- Count events assigned to one round, without needing decidable event equality. -/
def load (stage : E → Nat) (t : Nat) : List E → Nat
  | [] => 0
  | e :: es => (if stage e = t then 1 else 0) + load stage t es

/-- Count events completed strictly before a round. -/
def completed (stage : E → Nat) (t : Nat) : List E → Nat
  | [] => 0
  | e :: es => (if stage e < t then 1 else 0) + completed stage t es

/-- A bounded-capacity causal assignment; trailing empty rounds are allowed. -/
structure Plan (F : FiniteOrder T) (p : Nat) where
  layering : Schedule T
  rounds : Nat
  fits : ∀ e, layering.stage e < rounds
  capacity : ∀ t, t < rounds → load layering.stage t F.events ≤ p

variable {F : FiniteOrder T} {p : Nat}

/-- Number of events executed in round t. -/
def Plan.load (s : Plan F p) (t : Nat) : Nat := TreeCalculus.Causal.Sched.load s.layering.stage t F.events

/-- Work executed in the first n rounds. -/
def Plan.spent (s : Plan F p) : Nat → Nat
  | 0 => 0
  | n + 1 => s.spent n + s.load n

/-- Counting a successor prefix adds exactly the next round. -/
theorem completed_succ (stage : E → Nat) (t : Nat) (es : List E) :
    completed stage (t + 1) es = completed stage t es + load stage t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [completed, load, ih]
    by_cases he : stage e = t
    · simp only [he, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]
      omega
    · by_cases hl : stage e < t
      · have hs : stage e < t + 1 := by omega
        simp only [hl, hs, he, ite_true, ite_false]
        omega
      · have hs : ¬ stage e < t + 1 := by omega
        simp only [hl, hs, he, ite_false]
        omega

/-- A fitting assignment executes all listed events. -/
theorem completed_all (stage : E → Nat) (t : Nat) (es : List E)
    (h : ∀ e, e ∈ es → stage e < t) : completed stage t es = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [completed, ite_eq_left (h e (by simp)), List.length_cons]
    rw [ih (fun a ha => h a (by simp [ha]))]
    omega

/-- Prefix work agrees with direct counting of assigned stages. -/
theorem Plan.spent_eq_completed (s : Plan F p) (n : Nat) :
    s.spent n = completed s.layering.stage n F.events := by
  induction n with
  | zero =>
    have hz : ∀ es : List E, completed s.layering.stage 0 es = 0 := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih => simp [completed, ih]
    exact (hz F.events).symm
  | succ n ih =>
    rw [Plan.spent, ih, completed_succ]
    rfl

/-- Total executed work is the cardinality of the event list. -/
theorem Plan.spent_all (s : Plan F p) : s.spent s.rounds = F.work := by
  rw [s.spent_eq_completed]
  exact completed_all _ _ _ (fun e _ => s.fits e)

/-- Capacity bounds the work in every prefix of a plan. -/
theorem Plan.spent_le (s : Plan F p) : ∀ n, n ≤ s.rounds → s.spent n ≤ p * n := by
  intro n
  induction n with
  | zero => simp [Plan.spent]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hcap := s.capacity n (by omega)
    change s.load n ≤ p at hcap
    rw [Plan.spent, Nat.mul_succ]
    omega

/-- Every processor schedule obeys the work and span lower bounds. -/
theorem Plan.lower (s : Plan F p) : F.span ≤ s.rounds ∧ F.work ≤ p * s.rounds := by
  constructor
  · exact span_le_rounds F.past F.events s.layering s.rounds (fun e _ => s.fits e)
  · rw [← s.spent_all]
    exact s.spent_le s.rounds (Nat.le_refl _)

/-- Readiness at the start of a round means every cause has already run. -/
def Ready (s : Plan F p) (t : Nat) (e : E) : Prop :=
  ∀ d, T.lt d e → s.layering.stage d < t

/-- A list-scheduling policy: no empty horizon rounds, and fill every ready slot.
Tie-breaking between ready events is unrestricted. -/
structure Greedy (s : Plan F p) : Prop where
  active : ∀ t, t < s.rounds → 0 < s.load t
  no_delay : ∀ t e, s.load t < p → Ready s t e → s.layering.stage e ≤ t

/-- Underfull rounds before a given time. -/
def Plan.underfull (s : Plan F p) : Nat → Nat
  | 0 => 0
  | n + 1 => s.underfull n + if s.load n < p then 1 else 0

/-- A waiting event in an underfull greedy round has a waiting predecessor. -/
theorem Greedy.blocked {s : Plan F p} (g : Greedy s) {t : Nat} {e : E}
    (he : t < s.layering.stage e) (hl : s.load t < p) :
    ∃ d, T.lt d e ∧ t ≤ s.layering.stage d := by
  classical
  apply Classical.byContradiction
  intro hn
  have hr : Ready s t e := by
    intro d hd
    have hnot : ¬ t ≤ s.layering.stage d := fun h => hn ⟨d, hd, h⟩
    omega
  have := g.no_delay t e hl hr
  omega

/-- At each time, the number of prior underfull rounds is bounded by the
causal depth of every event which has not run yet. -/
theorem Greedy.underfull_before {s : Plan F p} (g : Greedy s) :
    ∀ t e, t ≤ s.layering.stage e → s.underfull t ≤ depth F.past e := by
  intro t
  induction t with
  | zero => intro e _; exact Nat.zero_le _
  | succ t ih =>
    intro e he
    by_cases hl : s.load t < p
    · obtain ⟨d, hd, hwait⟩ := g.blocked (e := e) (by omega) hl
      have hb := ih d hwait
      have hs := depth_strict F.past hd
      rw [Plan.underfull, ite_eq_left hl]
      omega
    · rw [Plan.underfull, ite_eq_right hl]
      exact ih e (by omega)

/-- A positive round count witnesses an event in that round. -/
theorem load_pos_event (stage : E → Nat) (t : Nat) (es : List E)
    (h : 0 < load stage t es) : ∃ e, e ∈ es ∧ stage e = t := by
  induction es with
  | nil => simp [load] at h
  | cons e es ih =>
    by_cases he : stage e = t
    · exact ⟨e, by simp, he⟩
    · have ht : 0 < load stage t es := by simpa [load, he] using h
      obtain ⟨d, hd, hs⟩ := ih ht
      exact ⟨d, by simp [hd], hs⟩

/-- At most span many rounds of a greedy schedule are underfull. -/
theorem Greedy.underfull_le_span {s : Plan F p} (g : Greedy s) :
    s.underfull s.rounds ≤ F.span := by
  cases hr : s.rounds with
  | zero => simp [Plan.underfull]
  | succ n =>
    obtain ⟨e, he, hs⟩ := load_pos_event s.layering.stage n F.events
      (g.active n (by omega))
    have hb := g.underfull_before n e (by omega)
    have hd := weight_le_max (fun d => depth F.past d + 1) he
    change depth F.past e + 1 ≤ F.span at hd
    by_cases hl : s.load n < p
    · rw [Plan.underfull, ite_eq_left hl]
      omega
    · rw [Plan.underfull, ite_eq_right hl]
      omega

/-- Charging p units to full rounds and at most p-1 lost units to each
underfull round gives the exact accounting inequality. -/
theorem Greedy.accounting {s : Plan F p} (g : Greedy s) (hp : 0 < p) :
    ∀ n, n ≤ s.rounds → p * n ≤ s.spent n + (p - 1) * s.underfull n := by
  intro n
  induction n with
  | zero => simp [Plan.spent, Plan.underfull]
  | succ n ih =>
    intro hn
    have hb := ih (by omega)
    have ha := g.active n (by omega)
    by_cases hl : s.load n < p
    · rw [Plan.spent, Plan.underfull, ite_eq_left hl, Nat.mul_succ, Nat.mul_add, Nat.mul_one]
      omega
    · have hf : p ≤ s.load n := by omega
      simp only [Plan.spent, Plan.underfull, hl, ite_false, Nat.add_zero, Nat.mul_succ]
      omega

/-- Graham's integer bound for arbitrary finite causal orders and any tie-breaking. -/
theorem greedy_graham {s : Plan F p} (g : Greedy s) (hp : 0 < p) :
    p * s.rounds ≤ F.work + (p - 1) * F.span := by
  have hb := g.accounting hp s.rounds (Nat.le_refl _)
  rw [s.spent_all] at hb
  have hm := Nat.mul_le_mul_left (p - 1) g.underfull_le_span
  omega

/-- A greedy schedule takes at most twice as many rounds as every competitor. -/
theorem greedy_two_competitive {s : Plan F p} (g : Greedy s) (hp : 0 < p)
    (other : Plan F p) : s.rounds ≤ 2 * other.rounds := by
  obtain ⟨hs, hw⟩ := other.lower
  have hb := greedy_graham g hp
  have hm := Nat.mul_le_mul_left (p - 1) hs
  have hp' := Nat.mul_le_mul_right other.rounds (Nat.sub_le p 1)
  have he : p * (2 * other.rounds) = p * other.rounds + p * other.rounds := by
    rw [Nat.two_mul, Nat.mul_add]
  have hmul : p * s.rounds ≤ p * (2 * other.rounds) := by omega
  exact Nat.le_of_mul_le_mul_left hmul hp

end TreeCalculus.Causal.Sched
