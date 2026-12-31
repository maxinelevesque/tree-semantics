/-
# Name linearity of right-hand event names

**`right_names_nodup`** strengthens F3's event nonrepetition: in any finite
run from a well-formed net, even the right-hand consumed names are distinct.
It uses canonical ancestry and `Event.Gone`, rather than termination or a
particular strategy. **`Need.consumed_at_most_once`** and **`Need.compiled_consumed_at_most_once`**
therefore bound consumption of each suspension name by one in every run prefix.
The count includes erasure, so it also bounds forcing without assuming that
each encountered suspension is forced. `Need.initial_forcing` exhibits a real
forcing event of the compiler. `Need.cost` exports actual event work and
`Need.cost_eq_finishing_steps` makes it independent of finishing schedules.

[disp] Theorem 6 in `disp-ic.md` §6.1, item 3 records a dispatch bound.
The generic name-occurrence result here does not establish the sharing-cost
part of that claim: a table copying P syntax also has name linearity.

Not proved here. Distinct suspension names may store equal applications;
this is not memoization by application key. No bound on the number of fresh
suspensions, family-optimality, or call-by-need evaluation soundness follows
from name nonrepetition. Infinite runs are covered only through all their
finite prefixes, and no termination of the new-dispatcher compiler is assumed.
-/
import TreeCalculus.IxLazyNeed
import TreeCalculus.IxEventPerm

namespace TreeCalculus.Ix.Lazy

/-- Right-hand consumption also makes every ancestor of that name disappear. -/
theorem gone_right {S : Signature} {T : Table S} {N M : Net S} {e : Event.Label}
    (hw : WF N) (hs : Event.LStep T N e M) : Event.Gone M e.2 := by
  cases hs with
  | @fire r a b hr he =>
    intro n hn ha
    rcases fire_present_cases hn with ⟨_, hnb, hn⟩ | ⟨k, rfl, _⟩
    · exact hnb (hw.tidy n b hn he.active.right ha)
    · have hh := Name.weight_le_of_ancestor ha
      simp only [Name.weight] at hh
      omega

/-- A dead name cannot be a right-hand event name in any later run. -/
theorem no_right_of_gone {S : Signature} {T : Table S} {N G : Net S} {p : Name}
    (hg : Event.Gone N p) {es : List Event.Label} (h : Event.Run T N es G) :
    p ∉ es.map Prod.snd := by
  induction h with
  | nil => simp
  | @cons N M G e es hs rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or]
    constructor
    · intro heq
      have hp : (N.agents e.2).isSome := by
        cases hs with
        | fire hr he => exact he.active.right
      rw [← heq] at hp
      exact hg p hp (Name.self_mem_ancestors p)
    · exact ih (hg.step hs.step)

/-- A consumed right-hand name never appears in a later event, even with a
different left partner. This applies to nonterminating computations' prefixes. -/
theorem right_names_nodup {S : Signature} {T : Table S} {N G : Net S}
    (ht : WellFormed T) (hw : WF N) {es : List Event.Label} (h : Event.Run T N es G) :
    (es.map Prod.snd).Nodup := by
  induction h with
  | nil => exact .nil
  | cons hs rest ih =>
    exact List.nodup_cons.mpr
      ⟨no_right_of_gone (gone_right hw hs) rest, ih (hs.wf ht hw)⟩

namespace Need

/-- All events consuming the named right-hand agent, including erasure.
For P this is an upper bound on its forcing events. -/
def consumptionCount (p : Name) (es : List Event.Label) : Nat :=
  (es.map Prod.snd).count p

/-- Generic name linearity: every finite run consumes each right-hand name
at most once. This holds independently of sharing or the kind of that agent. -/
theorem consumed_at_most_once {N G : Net needSig} (hw : WF N) {es : List Event.Label}
    (h : Event.Run needTable N es G) (p : Name) : consumptionCount p es ≤ 1 :=
  List.nodup_iff_count.mp (right_names_nodup needTable_wellFormed hw h) p

/-- The name-occurrence bound holds for every prefix from compiled inputs,
without an evaluation or termination hypothesis. -/
theorem compiled_consumed_at_most_once {f x : Tree} {G : Net needSig} {es : List Event.Label}
    (h : Event.Run needTable (compile f x) es G) (p : Name) :
    consumptionCount p es ≤ 1 := consumed_at_most_once (compile_wf f x) h p

/-- A compiled program really does fire D/P, with the original P name base two. -/
theorem initial_forcing (f x : Tree) :
    Event.LStep needTable (compile f x) (.base 0, .base 2)
      (dispatchTranslation.net (Lazy.eagerEmbedding.toMorphism.net (Demand.opened f x))) := by
  have eq := congrArg dispatchTranslation.net
    (Demand.open_fire (Demand.surrogate f x) (.base 0) (.base 2))
  rw [dispatchTranslation.fire_map] at eq
  change fire (compile f x) (dispatchTranslation.rule (forceRule (.old .D)))
    (.base 0) (.base 2) =
      dispatchTranslation.net (Lazy.eagerEmbedding.toMorphism.net (Demand.opened f x)) at eq
  rw [← eq]
  exact .fire (by decide) ⟨rfl, rfl, (Demand.enabled f x).joined, .inl (by decide)⟩

/-- Actual interaction work, exposed for the next sharing-comparison item. -/
def cost (es : List Event.Label) : Nat := Event.work es

/-- Sequential execution adds actual interaction costs. -/
theorem cost_append (es fs : List Event.Label) : cost (es ++ fs) = cost es + cost fs := by
  simp [cost, Event.work]

/-- Every finishing schedule has this same actual event cost. -/
theorem cost_eq_finishing_steps {N G H : Net needSig} {es : List Event.Label} {n : Nat}
    (hw : WF N) (h : Event.Run needTable N es G) (hg : Normal needTable G)
    (g : Steps needTable N n H) (hh : Normal needTable H) : cost es = n :=
  Event.work_eq_length needTable_wellFormed needTable_deterministic hw h hg g hh

end Need

end TreeCalculus.Ix.Lazy
