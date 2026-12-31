/-
# Transporting syntax occurrences to propagated consumer roots

**`kids_child_eq`** identifies the input at each new consumer with the
corresponding old child, using the textual ancestry antichain. The
**`occurrence_fireEra_origin`** and **`occurrence_relocateDup_origin`**
equivalences give the exact old root and syntax path of every new occurrence
before duplicator substitution. **`childRootOrigin_injective`** proves that
this transport does not identify surviving sites.

Not proved here. These are occurrence-transport lemmas, not a graph
simulation. New consumers still need canonical creation names; duplicator
head substitution and the wire surgery at the active pair remain separate
obligations.
-/
import TreeCalculus.IxPolarSimUnique

namespace TreeCalculus.Ix.Polar

/-- At an immediate child name the propagated input is exactly that child. -/
theorem kids_child_eq {S : INet.Store} (ha : INet.Anti S)
    {n : INet.Name} {t : INet.W} (hn : S n = some t) (b : Bool) :
    INet.kids n t S (n ++ [b]) = t.child b := by
  have fresh := ha.below_none (show (S n).isSome from by simp [hn])
  have hself := INet.child_ne_self n b
  cases b <;> simp [INet.kids, INet.W.childAt, hself,
    fresh _ (INet.below_child n false), fresh _ (INet.below_child n true)]

/-- Away from the consumed name and its children the store is unchanged. -/
theorem kids_other_eq (S : INet.Store) (n : INet.Name) (t : INet.W)
    {x : INet.Name} (hx : x ≠ n) (h₀ : x ≠ n ++ [false]) (h₁ : x ≠ n ++ [true]) :
    INet.kids n t S x = S x := by
  simp [INet.kids, INet.W.childAt, hx, h₀, h₁]

/-- The two consumer stores have separate root spaces. -/
inductive ConsumerStore where
  | dup | era
  deriving DecidableEq

def ConsumerStore.root : ConsumerStore → INet.Name → TextRoot
  | .dup => TextRoot.dup
  | .era => TextRoot.era

def ConsumerStore.store : ConsumerStore → INet.Net → INet.Store
  | .dup, N => N.dup
  | .era, N => N.era

/-- Propagate one consumer to its children, without substituting its outputs. -/
def ConsumerStore.propagate : ConsumerStore → INet.Net → INet.Name → INet.W → INet.Net
  | .dup, N, n, t => relocateDup N n t
  | .era, N, n, t => INet.fireEra N n t

private theorem consumerRoot_injective (s : ConsumerStore) (n m : INet.Name) :
    s.root n = s.root m ↔ n = m := by
  cases s <;> simp [ConsumerStore.root]

private theorem propagated_root {N : INet.Net} (s : ConsumerStore)
    {n : INet.Name} {t : INet.W} (ha : INet.Anti (s.store N))
    (hn : s.store N n = some t) (b : Bool) :
    rootWire (s.propagate N n t) (s.root (n ++ [b])) = t.child b := by
  cases s with
  | dup => exact kids_child_eq ha hn b
  | era => exact kids_child_eq ha hn b

private theorem propagated_root_self (N : INet.Net) (s : ConsumerStore)
    (n : INet.Name) (t : INet.W) : rootWire (s.propagate N n t) (s.root n) = none := by
  cases s <;> simp [ConsumerStore.propagate, ConsumerStore.root, relocateDup,
    rootWire, INet.fireEra, INet.kids]

private theorem propagated_root_other (N : INet.Net) (s : ConsumerStore)
    (n : INet.Name) (t : INet.W) (r : TextRoot)
    (hr : r ≠ s.root n) (h₀ : r ≠ s.root (n ++ [false])) (h₁ : r ≠ s.root (n ++ [true])) :
    rootWire (s.propagate N n t) r = rootWire N r := by
  cases s <;> cases r <;>
    simp_all [ConsumerStore.propagate, ConsumerStore.root, relocateDup, rootWire,
      INet.fireEra, INet.kids, INet.W.childAt]

private theorem occurrence_at_new_root {N : INet.Net} (s : ConsumerStore)
    {n : INet.Name} {t : INet.W} (ha : INet.Anti (s.store N))
    (hn : s.store N n = some t) (b : Bool) (pos : List Bool) (w : INet.W) :
    Occurrence (s.propagate N n t) (s.root (n ++ [b])) pos w ↔
      Occurrence N (s.root n) (b :: pos) w := by
  have hr : rootWire N (s.root n) = some t := by cases s <;> exact hn
  constructor
  · rintro ⟨v, hv, hp⟩
    have hv' : t.child b = some v := (propagated_root s ha hn b).symm.trans hv
    exact ⟨t, hr, by change (t.child b).bind _ = some w; rw [hv']; exact hp⟩
  · rintro ⟨v, hv, hp⟩
    have hvt : v = t := Option.some.inj (hv.symm.trans hr)
    subst v
    obtain ⟨u, hu, hup⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨u, (propagated_root s ha hn b).trans hu, hup⟩

/-- The old site of an occurrence after propagation. New child roots retain
the child's leading syntax edge in the old consumer root. -/
def childRootOrigin (s : ConsumerStore) (n : INet.Name) (r : TextRoot) (pos : List Bool) :
    TextRoot × List Bool :=
  if r = s.root (n ++ [false]) then (s.root n, false :: pos)
  else if r = s.root (n ++ [true]) then (s.root n, true :: pos)
  else (r, pos)

private def childRootDestination (s : ConsumerStore) (n : INet.Name)
    (site : TextRoot × List Bool) : Option (TextRoot × List Bool) :=
  if site.1 = s.root n then
    match site.2 with
    | [] => none
    | b :: pos => some (s.root (n ++ [b]), pos)
  else some site

private theorem childRootDestination_origin (s : ConsumerStore) (n : INet.Name)
    (r : TextRoot) (pos : List Bool) (hr : r ≠ s.root n) :
    childRootDestination s n (childRootOrigin s n r pos) = some (r, pos) := by
  by_cases h₀ : r = s.root (n ++ [false])
  · subst r
    simp [childRootOrigin, childRootDestination]
  · by_cases h₁ : r = s.root (n ++ [true])
    · subst r
      simp [childRootOrigin, childRootDestination, h₀]
    · simp [childRootOrigin, childRootDestination, h₀, h₁, hr]

/-- Distinct surviving roots and positions have distinct old sites. -/
theorem childRootOrigin_injective (s : ConsumerStore) (n : INet.Name)
    {r r' : TextRoot} {pos pos' : List Bool}
    (hr : r ≠ s.root n) (hr' : r' ≠ s.root n)
    (he : childRootOrigin s n r pos = childRootOrigin s n r' pos') :
    r = r' ∧ pos = pos' := by
  have he' := congrArg (childRootDestination s n) he
  rw [childRootDestination_origin s n r pos hr,
    childRootDestination_origin s n r' pos' hr'] at he'
  exact Prod.mk.inj (Option.some.inj he')

/-- Every propagated occurrence has exactly the old root and path described
by `childRootOrigin`; the consumed root has no remaining syntax. -/
theorem occurrence_propagate_origin {N : INet.Net} (s : ConsumerStore)
    {n : INet.Name} {t : INet.W} (ha : INet.Anti (s.store N))
    (hn : s.store N n = some t) (r : TextRoot) (pos : List Bool) (w : INet.W) :
    Occurrence (s.propagate N n t) r pos w ↔
      r ≠ s.root n ∧ Occurrence N (childRootOrigin s n r pos).1
        (childRootOrigin s n r pos).2 w := by
  by_cases h₀ : r = s.root (n ++ [false])
  · subst r
    have hne : s.root (n ++ [false]) ≠ s.root n := by
      intro he
      exact INet.child_ne_self n false ((consumerRoot_injective s _ _).1 he)
    simp only [childRootOrigin, ite_true]
    constructor
    · intro ho
      exact ⟨hne, (occurrence_at_new_root s ha hn false pos w).1 ho⟩
    · intro ho
      exact (occurrence_at_new_root s ha hn false pos w).2 ho.2
  · by_cases h₁ : r = s.root (n ++ [true])
    · subst r
      have hne : s.root (n ++ [true]) ≠ s.root n := by
        intro he
        exact INet.child_ne_self n true ((consumerRoot_injective s _ _).1 he)
      simp only [childRootOrigin, h₀, ite_false, ite_true]
      constructor
      · intro ho
        exact ⟨hne, (occurrence_at_new_root s ha hn true pos w).1 ho⟩
      · intro ho
        exact (occurrence_at_new_root s ha hn true pos w).2 ho.2
    · simp only [childRootOrigin, h₀, h₁, ite_false]
      by_cases hr : r = s.root n
      · subst r
        simp [Occurrence, propagated_root_self]
      · rw [and_iff_right hr]
        simp only [Occurrence, propagated_root_other N s n t r hr h₀ h₁]

/-- Exact root/path transport for eraser propagation. -/
theorem occurrence_fireEra_origin {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    (r : TextRoot) (pos : List Bool) (w : INet.W) :
    Occurrence (INet.fireEra N n t) r pos w ↔
      r ≠ .era n ∧ Occurrence N (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2 w :=
  occurrence_propagate_origin .era hw.2 hn r pos w

/-- Exact root/path transport for duplicator propagation before substitution. -/
theorem occurrence_relocateDup_origin {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t)
    (r : TextRoot) (pos : List Bool) (w : INet.W) :
    Occurrence (relocateDup N n t) r pos w ↔
      r ≠ .dup n ∧ Occurrence N (childRootOrigin .dup n r pos).1
        (childRootOrigin .dup n r pos).2 w :=
  occurrence_propagate_origin .dup hw.1 hn r pos w

end TreeCalculus.Ix.Polar
