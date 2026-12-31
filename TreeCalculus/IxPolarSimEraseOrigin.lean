/-
# Residual origins for eraser interactions

`eraseOrigin` relocates surviving constructor occurrences to their old
child paths and assigns propagated erasers to RHS indices zero and one.
**`eraseOrigin_compatible`**, **`eraseOrigin_injective`**, and the two
coverage lemmas verify the residual agent data for all three eraser rules.

Not proved here. Agent origins alone do not establish a wire correspondence
or a forward or backward eraser simulation.
-/
import TreeCalculus.IxPolarSimResidual
import TreeCalculus.IxPolarSimRelocate

namespace TreeCalculus.Ix.Polar

/-- Epsilon creations follow child order; constructors retain their old site. -/
def eraseOrigin (n : INet.Name) : TextAgent → AgentOrigin
  | .dup m => .old (.dup m)
  | .era m => if m = n ++ [false] then .created 0
      else if m = n ++ [true] then .created 1 else .old (.era m)
  | .cons r pos => .old (.cons (childRootOrigin .era n r pos).1
      (childRootOrigin .era n r pos).2)

/-- Constructor kinds after erasure are exactly their relocated old kinds. -/
theorem erase_cons_kind {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    (r : TextRoot) (pos : List Bool) (k : NetsKind) :
    TextKind (INet.fireEra N n t) (.cons r pos) k ↔ r ≠ .era n ∧
      TextKind N (.cons (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2) k := by
  constructor
  · rintro ⟨w, ho, hk⟩
    obtain ⟨hr, ho⟩ := (occurrence_fireEra_origin hw hn r pos w).1 ho
    exact ⟨hr, w, ho, hk⟩
  · rintro ⟨hr, w, ho, hk⟩
    exact ⟨w, (occurrence_fireEra_origin hw hn r pos w).2 ⟨hr, ho⟩, hk⟩

/-- A live old eraser root cannot be a child root of the firing eraser. -/
theorem era_root_ne_child {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    {r : TextRoot} {w : INet.W} (hr : rootWire N r = some w) (b : Bool) :
    r ≠ .era (n ++ [b]) := by
  intro he
  subst r
  have fresh := hw.2.below_none (show (N.era n).isSome from by simp [hn])
  change N.era (n ++ [b]) = some w at hr
  rw [fresh _ (INet.below_child n b)] at hr
  cases hr

/-- At any old live root other than the fired root, relocation is identity. -/
theorem childRootOrigin_era_old {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    childRootOrigin .era n r pos = (r, pos) := by
  obtain ⟨v, hv, _⟩ := ho
  simp [childRootOrigin, ConsumerStore.root, era_root_ne_child hw hn hv false,
    era_root_ne_child hw hn hv true]

private theorem erase_origin_old {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    {x y : TextAgent} {k : NetsKind} (hx : TextKind (INet.fireEra N n t) x k)
    (he : eraseOrigin n x = .old y) :
    TextKind N y k ∧ y ≠ .era n ∧ y ≠ .cons (.era n) [] := by
  cases x with
  | dup m =>
    have ey : TextAgent.dup m = y := AgentOrigin.old.inj he
    subst y
    exact ⟨hx, by simp, by simp⟩
  | era m =>
    have hm : m ≠ n := (INet.kids_isSome hx.1).1
    by_cases h₀ : m = n ++ [false]
    · simp [eraseOrigin, h₀] at he
    by_cases h₁ : m = n ++ [true]
    · simp [eraseOrigin, h₁] at he
    have ey : TextAgent.era m = y := by simpa [eraseOrigin, h₀, h₁] using he
    subst y
    have hold : (N.era m).isSome := by
      have hp : (INet.kids n t N.era m).isSome := hx.1
      simpa [kids_other_eq N.era n t hm h₀ h₁] using hp
    exact ⟨⟨hold, hx.2⟩, by simpa using hm, by simp⟩
  | cons r pos =>
    obtain ⟨hr, hk⟩ := (erase_cons_kind hw hn r pos k).1 hx
    have ey : TextAgent.cons (childRootOrigin .era n r pos).1
        (childRootOrigin .era n r pos).2 = y := AgentOrigin.old.inj he
    subst y
    refine ⟨hk, by simp, ?_⟩
    intro heq
    have hsite := TextAgent.cons.inj heq
    by_cases h₀ : r = .era (n ++ [false])
    · simp [childRootOrigin, ConsumerStore.root, h₀] at hsite
    by_cases h₁ : r = .era (n ++ [true])
    · simp [childRootOrigin, ConsumerStore.root, h₁] at hsite
    have er : r = .era n := by simpa [childRootOrigin, ConsumerStore.root, h₀, h₁] using hsite.1
    exact hr er

/-- Residual eraser origins have the correct kind and exclude both removed names. -/
theorem eraseOrigin_compatible {N : INet.Net} (hw : INet.WF N)
    (ν : AgentNaming N) {n : INet.Name} {t : INet.W}
    (hn : N.era n = some t) (ht : t.isCons = true) :
    OriginCompatible N (INet.fireEra N n t) ν.name (epsilonRule t)
      (ν.name (.era n)) (ν.name (.cons (.era n) [])) (eraseOrigin n) := by
  intro x k hx
  have he : TextKind N (.era n) .epsilon := ⟨by simp [hn], rfl⟩
  have hc : TextKind N (.cons (.era n) []) (epsilonRule t).right :=
    ⟨t, ⟨t, hn, rfl⟩, epsilonRule_right ht⟩
  cases ho : eraseOrigin n x with
  | old y =>
    obtain ⟨hy, hye, hyc⟩ := erase_origin_old hw hn hx ho
    exact ⟨hy, fun h => hye (ν.injective _ _ _ _ hy he h),
      fun h => hyc (ν.injective _ _ _ _ hy hc h)⟩
  | created i =>
    cases x with
    | dup m => cases ho
    | cons r pos => cases ho
    | era m =>
      have hk := hx.2
      subst k
      by_cases h₀ : m = n ++ [false]
      · subst m
        have ei : i = 0 := by simpa [eraseOrigin] using ho.symm
        subst i
        have hchild : (t.child false).isSome := by
          simpa only [INet.fireEra, kids_child_eq hw.2 hn false] using hx.1
        cases t <;> simp_all [epsilonRule, netsEpsilonLeaf, netsEpsilonStem,
          netsEpsilonFork, INet.W.child, INet.W.isCons] <;> rfl
      · have h₁ : m = n ++ [true] := by
          by_cases h₁ : m = n ++ [true]
          · exact h₁
          · simp [eraseOrigin, h₀, h₁] at ho
        subst m
        have ei : i = 1 := by simpa [eraseOrigin] using ho.symm
        subst i
        have hchild : (t.child true).isSome := by
          simpa only [INet.fireEra, kids_child_eq hw.2 hn true] using hx.1
        cases t <;> simp_all [epsilonRule, netsEpsilonLeaf, netsEpsilonStem,
          netsEpsilonFork, INet.W.child, INet.W.isCons] <;> rfl

/-- Distinct live reduct agents have distinct erasure origins. -/
theorem eraseOrigin_injective {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    (x y : TextAgent) (k l : NetsKind)
    (hx : TextKind (INet.fireEra N n t) x k)
    (hy : TextKind (INet.fireEra N n t) y l)
    (he : eraseOrigin n x = eraseOrigin n y) : x = y := by
  cases x with
  | dup m =>
    cases y with
    | dup j => simpa [eraseOrigin] using he
    | cons r pos => cases he
    | era j =>
      by_cases h₀ : j = n ++ [false] <;> by_cases h₁ : j = n ++ [true] <;>
        simp [eraseOrigin, h₀, h₁] at he
  | era m =>
    cases y with
    | dup j =>
      by_cases h₀ : m = n ++ [false] <;> by_cases h₁ : m = n ++ [true] <;>
        simp [eraseOrigin, h₀, h₁] at he
    | cons r pos =>
      by_cases h₀ : m = n ++ [false] <;> by_cases h₁ : m = n ++ [true] <;>
        simp [eraseOrigin, h₀, h₁] at he
    | era j =>
      by_cases hm₀ : m = n ++ [false] <;> by_cases hm₁ : m = n ++ [true] <;>
        by_cases hj₀ : j = n ++ [false] <;> by_cases hj₁ : j = n ++ [true] <;>
        simp_all [eraseOrigin]
  | cons r pos =>
    cases y with
    | dup j => cases he
    | era j =>
      by_cases h₀ : j = n ++ [false] <;> by_cases h₁ : j = n ++ [true] <;>
        simp [eraseOrigin, h₀, h₁] at he
    | cons s path =>
      have hr := ((erase_cons_kind hw hn r pos k).1 hx).1
      have hs := ((erase_cons_kind hw hn s path l).1 hy).1
      have hsite : childRootOrigin .era n r pos = childRootOrigin .era n s path := by
        have he' := TextAgent.cons.inj (AgentOrigin.old.inj he)
        exact Prod.ext he'.1 he'.2
      obtain ⟨rfl, rfl⟩ := childRootOrigin_injective .era n hr hs hsite
      rfl

/-- Every surviving old agent occurs in the textual erasure reduct. -/
theorem eraseOrigin_old_covered {N : INet.Net} (hw : INet.WF N)
    (ν : AgentNaming N) {n : INet.Name} {t : INet.W} (hn : N.era n = some t)
    (y : TextAgent) (k : NetsKind) (hy : TextKind N y k)
    (hye : ν.name y ≠ ν.name (.era n))
    (hyc : ν.name y ≠ ν.name (.cons (.era n) [])) :
    ∃ x, TextKind (INet.fireEra N n t) x k ∧ eraseOrigin n x = .old y := by
  cases y with
  | dup m => exact ⟨.dup m, hy, rfl⟩
  | era m =>
    have hm : m ≠ n := fun e => hye (by simp [e])
    have h₀ := hw.2.ne_child (show (N.era n).isSome from by simp [hn]) hy.1 false
    have h₁ := hw.2.ne_child (show (N.era n).isSome from by simp [hn]) hy.1 true
    exact ⟨.era m, ⟨by simpa [INet.fireEra, kids_other_eq N.era n t hm h₀ h₁] using hy.1,
      hy.2⟩, by simp [eraseOrigin, h₀, h₁]⟩
  | cons r pos =>
    obtain ⟨w, ho, hk⟩ := hy
    by_cases hr : r = .era n
    · subst r
      cases pos with
      | nil => exact False.elim (hyc rfl)
      | cons b bs =>
        let r' := TextRoot.era (n ++ [b])
        have hsite : childRootOrigin .era n r' bs = (.era n, b :: bs) := by
          cases b <;> simp [r', childRootOrigin, ConsumerStore.root]
        have hr' : r' ≠ .era n := fun h => INet.child_ne_self n b (TextRoot.era.inj h)
        refine ⟨.cons r' bs, ?_, ?_⟩
        · exact (erase_cons_kind hw hn r' bs k).2 ⟨hr', by simpa [hsite] using ⟨w, ho, hk⟩⟩
        · simp [eraseOrigin, hsite]
    · have hs := childRootOrigin_era_old hw hn ho
      exact ⟨.cons r pos, (erase_cons_kind hw hn r pos k).2 ⟨hr, by simpa [hs] using ⟨w, ho, hk⟩⟩,
        by simp [eraseOrigin, hs]⟩

/-- Every RHS eraser index has its textual child consumer. -/
theorem eraseOrigin_created_covered {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true)
    (i : Nat) (k : NetsKind) (hi : (epsilonRule t).rhs.kinds[i]? = some k) :
    ∃ x, TextKind (INet.fireEra N n t) x k ∧ eraseOrigin n x = .created i := by
  have make : ∀ b : Bool, (t.child b).isSome →
      ∃ x, TextKind (INet.fireEra N n t) x .epsilon ∧
        eraseOrigin n x = .created (if b then 1 else 0) := by
    intro b hb
    refine ⟨.era (n ++ [b]), ⟨?_, rfl⟩, ?_⟩
    · simpa only [INet.fireEra, kids_child_eq hw.2 hn b] using hb
    · cases b <;> simp [eraseOrigin]
  cases t with
  | leaf => simp [epsilonRule, netsEpsilonLeaf] at hi
  | port m b => cases ht
  | stem w =>
    cases i with
    | zero => have hk : k = .epsilon := (Option.some.inj hi).symm; subst k; exact make false rfl
    | succ i => change (none : Option NetsKind) = some k at hi; cases hi
  | fork u v =>
    cases i with
    | zero => have hk : k = .epsilon := (Option.some.inj hi).symm; subst k; exact make false rfl
    | succ i => cases i with
      | zero => have hk : k = .epsilon := (Option.some.inj hi).symm; subst k; exact make true rfl
      | succ i => change (none : Option NetsKind) = some k at hi; cases hi

end TreeCalculus.Ix.Polar
