/-
# Agent presence survives wire subdivision

**`avoidsTerm_rename`** preserves absence of an agent kind under every name
map, without a free-name restriction. **`avoids_indirection`** proves that
indirection cannot create or delete the presence of a kind: its removed
term is substituted at an actual other occurrence. **`Equivalent.avoids`**
lifts the invariant through the net equivalence of `IxRevSalNetSyntax`.
**`produces_no_incoming`** says that if every rule produces a kind, no
class lacking that kind has an interaction predecessor. It is a general
obstruction criterion, including arbitrary representatives and contexts.

Not proved here. Multiplicities of agents, a port-graph interpretation,
and any general upward diamond are not established. Presence alone suffices
for the companion example; no assumption about normalization is needed.
-/
import TreeCalculus.IxRevSalNetSyntax

namespace TreeCalculus.Ix.Rev.Sal.Net

/-- Absence of a kind throughout a term, including nested agents. -/
def avoidsTerm (k : K) : Term K → Prop
  | .name _ => True
  | .agent a ts => a ≠ k ∧ ∀ t ∈ ts, avoidsTerm k t

theorem avoidsTerm_agent (k a : K) (ts : List (Term K)) :
    avoidsTerm k (.agent a ts) ↔ a ≠ k ∧ ∀ t ∈ ts, avoidsTerm k t :=
  Iff.of_eq (avoidsTerm.eq_2 k a ts)

/-- Names do not carry agent kinds, even when free names are renamed. -/
theorem avoidsTerm_rename (k : K) (f : Nat → Nat) (t : Term K) :
    avoidsTerm k (t.rename f) ↔ avoidsTerm k t := by
  cases t with
  | name n => simp only [Term.rename, avoidsTerm]
  | agent a ts =>
    rw [Term.rename, avoidsTerm_agent, avoidsTerm_agent]
    constructor
    · rintro ⟨ha, ht⟩
      exact ⟨ha, fun t hm => (avoidsTerm_rename k f t).mp
        (ht _ (List.mem_map.mpr ⟨t, hm, rfl⟩))⟩
    · rintro ⟨ha, ht⟩
      refine ⟨ha, ?_⟩
      intro u hu
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hu
      exact (avoidsTerm_rename k f t).mpr (ht t hm)
termination_by t

/-- Substitution retains all old agents, and inserts the replacement
exactly where the substituted name occurs. -/
theorem avoidsTerm_subst (k : K) (x : Nat) (u t : Term K) :
    avoidsTerm k (Term.subst x u t) ↔
      avoidsTerm k t ∧ (x ∈ t.names → avoidsTerm k u) := by
  cases t with
  | name n =>
    by_cases h : n = x
    · subst n
      simp [Term.subst, avoidsTerm, Term.names]
    · simp [Term.subst, avoidsTerm, Term.names, h, Ne.symm h]
  | agent a ts =>
    rw [Term.subst_agent, avoidsTerm_agent, avoidsTerm_agent, Term.names_agent]
    constructor
    · rintro ⟨ha, ht⟩
      have hh (t : Term K) (hm : t ∈ ts) :=
        (avoidsTerm_subst k x u t).mp (ht _ (List.mem_map.mpr ⟨t, hm, rfl⟩))
      refine ⟨⟨ha, fun t hm => (hh t hm).1⟩, ?_⟩
      intro hx
      obtain ⟨t, hm, hx⟩ := List.mem_flatMap.mp hx
      exact (hh t hm).2 hx
    · rintro ⟨⟨ha, ht⟩, hx⟩
      refine ⟨ha, ?_⟩
      intro v hv
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hv
      exact (avoidsTerm_subst k x u t).mpr ⟨ht t hm,
        fun hn => hx (List.mem_flatMap.mpr ⟨t, hm, hn⟩)⟩
termination_by t

/-- Absence is independent of equation orientation. -/
def avoidsEquation (k : K) : Equation K → Prop :=
  Quotient.lift (fun p => avoidsTerm k p.1 ∧ avoidsTerm k p.2) (by
    intro p q h
    apply propext
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, and_comm])

@[simp] theorem avoidsEquation_mk (k : K) (u v : Term K) :
    avoidsEquation k (Equation.mk u v) ↔ avoidsTerm k u ∧ avoidsTerm k v := Iff.rfl

theorem avoidsEquation_rename (k : K) (f : Nat → Nat) (e : Equation K) :
    avoidsEquation k (e.rename f) ↔ avoidsEquation k e := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (avoidsTerm k (p.1.rename f) ∧ avoidsTerm k (p.2.rename f)) ↔
      (avoidsTerm k p.1 ∧ avoidsTerm k p.2)
    exact and_congr (avoidsTerm_rename k f p.1) (avoidsTerm_rename k f p.2)

theorem avoidsEquation_subst (k : K) (x : Nat) (u : Term K) (e : Equation K) :
    avoidsEquation k (Equation.subst x u e) ↔
      avoidsEquation k e ∧ (e.Occurs x → avoidsTerm k u) := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (avoidsTerm k (Term.subst x u p.1) ∧
      avoidsTerm k (Term.subst x u p.2)) ↔
        (avoidsTerm k p.1 ∧ avoidsTerm k p.2) ∧
          ((x ∈ p.1.names ∨ x ∈ p.2.names) → avoidsTerm k u)
    rw [avoidsTerm_subst, avoidsTerm_subst]
    constructor
    · rintro ⟨⟨ha, hax⟩, ⟨hb, hbx⟩⟩
      exact ⟨⟨ha, hb⟩, fun h => h.elim hax hbx⟩
    · rintro ⟨⟨ha, hb⟩, hx⟩
      exact ⟨⟨ha, fun h => hx (.inl h)⟩, ⟨hb, fun h => hx (.inr h)⟩⟩

/-- Absence throughout the interface and the equation multiset. -/
def Avoids (k : S.Kind) (c : Configuration S) : Prop :=
  (∀ t ∈ c.interface, avoidsTerm k t) ∧ ∀ e ∈ c.equations, avoidsEquation k e

theorem avoids_equiv {c d : Configuration S} (k : S.Kind) (h : c.Equiv d) :
    Avoids k c ↔ Avoids k d := by
  unfold Avoids
  rw [h.1]
  exact and_congr_right (fun _ => ⟨fun ht e he => ht e (h.2.mem_iff.mpr he),
    fun ht e he => ht e (h.2.mem_iff.mp he)⟩)

/-- This holds for arbitrary maps, so the later obstruction does not depend
on W3's convention of fixing free names. -/
theorem avoids_rename (k : S.Kind) (f : Nat → Nat) (c : Configuration S) :
    Avoids k (c.rename f) ↔ Avoids k c := by
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨fun t ht => (avoidsTerm_rename k f t).mp
      (hi _ (List.mem_map.mpr ⟨t, ht, rfl⟩)),
      fun e hm => (avoidsEquation_rename k f e).mp
        (he _ (List.mem_map.mpr ⟨e, hm, rfl⟩))⟩
  · rintro ⟨hi, he⟩
    constructor
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact (avoidsTerm_rename k f u).mpr (hi u hu)
    · intro e hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact (avoidsEquation_rename k f u).mpr (he u hu)

theorem avoids_alpha (k : S.Kind) {c d : Configuration S} (h : c.Alpha d) :
    Avoids k c ↔ Avoids k d := by
  obtain ⟨π, _, he⟩ := h
  exact (avoids_rename k π.toFun c).symm.trans (avoids_equiv k he)

/-- Resolving a wire does not change the presence of an agent kind. -/
theorem avoids_indirection (k : S.Kind) {c d : Configuration S}
    (h : Indirection c d) : Avoids k c ↔ Avoids k d := by
  obtain ⟨x, u, rest, _, hx, _, _, hp, hi, he⟩ := h
  constructor
  · rintro ⟨hci, hce⟩
    have hu : avoidsTerm k u := (hce _ (hp.mem_iff.mpr List.mem_cons_self)).2
    constructor
    · intro v hv
      rw [hi] at hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact (avoidsTerm_subst k x u t).mpr ⟨hci t ht, fun _ => hu⟩
    · intro e hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (he.mem_iff.mp hm)
      exact (avoidsEquation_subst k x u f).mpr
        ⟨hce f (hp.mem_iff.mpr (List.mem_cons_of_mem _ hf)), fun _ => hu⟩
  · rintro ⟨hdi, hde⟩
    have hci (t : Term S.Kind) (ht : t ∈ c.interface) :
        avoidsTerm k t ∧ (x ∈ t.names → avoidsTerm k u) :=
      (avoidsTerm_subst k x u t).mp (hdi _ (by
        rw [hi]
        exact List.mem_map.mpr ⟨t, ht, rfl⟩))
    have hrest (e : Equation S.Kind) (hm : e ∈ rest) :
        avoidsEquation k e ∧ (e.Occurs x → avoidsTerm k u) :=
      (avoidsEquation_subst k x u e).mp
        (hde _ (he.mem_iff.mpr (List.mem_map.mpr ⟨e, hm, rfl⟩)))
    have hu : avoidsTerm k u := by
      rcases hx with hx | ⟨e, hm, hn⟩
      · obtain ⟨t, ht, hn⟩ := List.mem_flatMap.mp hx
        exact (hci t ht).2 hn
      · exact (hrest e hm).2 hn
    refine ⟨fun t ht => (hci t ht).1, ?_⟩
    intro e hm
    rcases List.mem_cons.mp (hp.mem_iff.mp hm) with rfl | hm
    · exact ⟨by simp only [avoidsTerm], hu⟩
    · exact (hrest e hm).1

/-- The invariant applies through both directions of every generator. -/
theorem Equivalent.avoids {c d : Configuration S} (h : Equivalent c d) (k : S.Kind) :
    Avoids k c ↔ Avoids k d := by
  induction h with
  | refl => exact Iff.rfl
  | alpha h => exact avoids_alpha k h
  | indirection h => exact avoids_indirection k h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem support_zip_avoids (k : K) (as bs : List (Term K))
    (hl : as.length = bs.length)
    (h : ∀ e ∈ List.zipWith Equation.mk as bs, avoidsEquation k e) :
    ∀ t ∈ bs, avoidsTerm k t := by
  induction as generalizing bs with
  | nil =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst bs
    simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hhead := (h _ List.mem_cons_self).2
      have htail := ih bs (by simpa using hl)
        (fun e he => h e (List.mem_cons_of_mem _ he))
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hhead
      · exact htail t ht

/-- Each rule has a pattern containing the specified kind. -/
def Produces (T : List (Rule S)) (k : S.Kind) : Prop :=
  ∀ r ∈ T, ∃ t ∈ r.patterns, ¬ avoidsTerm k t

/-- Every interaction of such a table has the kind in its result, including
interactions using any fresh injectively renamed variant. -/
theorem produces_interaction {T : List (Rule S)} {k : S.Kind}
    (hT : Produces T k) {c d : Configuration S} (h : Interaction T c d) :
    ¬ Avoids k d := by
  rintro ⟨_, hd⟩
  obtain ⟨r, hr, s, hrs, hs, p, rest, _, _, _, _, _, ho⟩ := h
  obtain ⟨t, ht, htk⟩ := hT r hr
  obtain ⟨f, _, _, _, hpatterns⟩ := hrs
  have hpat := support_zip_avoids k p.args s.patterns
    (p.length_eq.trans hs.1.symm)
    (fun e he => hd e (ho.mem_iff.mpr (List.mem_append_left _ he)))
  have ht' : t.rename f ∈ s.patterns := by
    rw [hpatterns]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  exact htk ((avoidsTerm_rename k f t).mp
    (hpat (t.rename f) ht'))

/-- A class lacking a kind that every rule produces has no incoming net step. -/
theorem produces_no_incoming {T : List (Rule S)} {k : S.Kind}
    (hT : Produces T k) {d : Configuration S} (hd : d.WF) (hk : Avoids k d) :
    ∀ N : Object S, ¬ Step T N (of d hd) := by
  rintro N ⟨c, b, _, hb, _, he, hi⟩
  exact produces_interaction hT hi
    ((((of_eq_iff hb hd).mp he).avoids k).mpr hk)

end TreeCalculus.Ix.Rev.Sal.Net
