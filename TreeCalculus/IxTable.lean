/-
# Decidable finite interaction-rule tables

`Rule.WellFormed` checks exact, linear coverage of all RHS ports.
**`Rule.WellFormed.wiring`** proves that its wire lookup is a fixed-point-free
partial involution covering exactly those ports. `Deterministic` excludes two
entries for the same unordered kind pair; **`deterministic_unique`** proves
uniqueness of matching entries. `SelfSymmetric` checks a supplied involutive
cell renaming and the induced boundary swap. `Polarized` checks opposite
polarities. All four predicates have executable decision procedures and
reflection soundness theorems.

**`combTable`** is Lafont's six-rule gamma/delta/epsilon table, with twisted
gamma annihilation and untwisted delta annihilation, as described in
`docs/interaction-nets/lit-core.md` section 1.5. Kernel decisions check the
table predicates and concrete annihilation examples producing closed loops.

Not proved here. An equivalence between swapped named RHS embeddings is
not established. Canonical orientation is used by `IxConfluence` instead;
`IxConfluence` proves confluence for the canonically oriented relation using
well-formedness and determinism. Universality,
polarized translations, and tree-calculus rules are later work.
-/
import TreeCalculus.IxCore

namespace TreeCalculus.Ix

theorem wireOf_support {P : Type} [DecidableEq P] (es : List (P × P)) (p : P) :
    (wireOf es p).isSome ↔ p ∈ wireEnds es := by
  induction es with
  | nil => simp [wireOf, wireEnds]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    by_cases ha : p = a
    · subst p; simp [wireOf, wireEnds, Option.isSome_some]
    · by_cases hb : p = b
      · subst p; simp [wireOf, wireEnds, ha, Option.isSome_some]
      · simpa [wireOf, ha, hb, wireEnds] using ih

theorem wireOf_none {P : Type} [DecidableEq P] {es : List (P × P)} {p : P}
    (hp : p ∉ wireEnds es) : wireOf es p = none := by
  cases hw : wireOf es p with
  | none => rfl
  | some q => exact False.elim (hp ((wireOf_support es p).1 (by simp [hw])))

/-- A linear wire list denotes an actual partial involution. -/
theorem wireOf_valid {P : Type} [DecidableEq P] {es : List (P × P)}
    (h : (wireEnds es).Nodup) : Wire.Valid (wireOf es) := by
  induction es with
  | nil =>
    constructor
    · intro p q h; cases h
    · intro p h; cases h
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [wireEnds, List.nodup_cons, List.mem_cons, not_or] at h
    have hab : a ≠ b := h.1.1
    have ha := wireOf_none h.1.2
    have hb := wireOf_none h.2.1
    have hi := ih h.2.2
    constructor
    · intro p q hpq
      by_cases hpa : p = a
      · subst p
        simp [wireOf] at hpq
        subst q
        simp [wireOf, Ne.symm hab]
      by_cases hpb : p = b
      · subst p
        simp [wireOf, Ne.symm hab] at hpq
        subst q
        simp [wireOf]
      have hr : wireOf es p = some q := by simpa [wireOf, hpa, hpb] using hpq
      have hqr := hi.reverse hr
      have hqa : q ≠ a := by intro e; subst q; rw [ha] at hqr; cases hqr
      have hqb : q ≠ b := by intro e; subst q; rw [hb] at hqr; cases hqr
      simpa [wireOf, hqa, hqb] using hqr
    · intro p hp
      by_cases hpa : p = a
      · subst p
        simp [wireOf, Ne.symm hab] at hp
      by_cases hpb : p = b
      · subst p
        simp [wireOf, Ne.symm hab, hab] at hp
      exact hi.no_fixed (by simpa [wireOf, hpa, hpb] using hp)

/-- Enumerate every permitted RHS port once. -/
def Rule.ports {S : Signature} (r : Rule S) : List RPort :=
  (List.range (S.arity r.left + S.arity r.right)).map RPort.boundary ++
  (List.range r.rhs.kinds.length).flatMap (fun k =>
    match r.rhs.kinds[k]? with
    | none => []
    | some α => (List.range (S.arity α + 1)).map (RPort.cell k))

/-- Linear coverage: every described endpoint is valid, every valid port is
covered, and no endpoint occurs twice, including the two ends of one wire. -/
def Rule.WellFormed {S : Signature} (r : Rule S) : Prop :=
  (wireEnds r.rhs.links).Nodup ∧
  (∀ p ∈ wireEnds r.rhs.links, p ∈ r.ports) ∧
  (∀ p ∈ r.ports, p ∈ wireEnds r.rhs.links)

instance {S : Signature} (r : Rule S) : Decidable r.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The finite check implies the semantic wiring axioms and exact coverage.** -/
theorem Rule.WellFormed.wiring {S : Signature} {r : Rule S} (h : r.WellFormed) :
    Wire.Valid (wireOf r.rhs.links) ∧
      ∀ p, (wireOf r.rhs.links p).isSome ↔ p ∈ r.ports := by
  refine ⟨wireOf_valid h.1, fun p => ?_⟩
  exact (wireOf_support _ _).trans ⟨h.2.1 p, h.2.2 p⟩

/-- Same unordered pair of kinds, independent of the rule's chosen orientation. -/
def SameKinds {S : Signature} (r s : Rule S) : Prop :=
  (r.left = s.left ∧ r.right = s.right) ∨ (r.left = s.right ∧ r.right = s.left)

instance {S : Signature} (r s : Rule S) : Decidable (SameKinds r s) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- No two table entries cover the same unordered kind pair. -/
def Deterministic {S : Signature} : Table S → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, ¬ SameKinds r s) ∧ Deterministic rs

instance {S : Signature} : (T : Table S) → Decidable (Deterministic T)
  | [] => isTrue True.intro
  | r :: rs =>
    letI : Decidable (Deterministic rs) := instDecidableDeterministic rs
    inferInstanceAs (Decidable ((∀ s ∈ rs, ¬ SameKinds r s) ∧ Deterministic rs))

/-- **Determinism gives uniqueness of the matching table entry.** -/
theorem deterministic_unique {S : Signature} {T : Table S} (h : Deterministic T)
    {r s : Rule S} (hr : r ∈ T) (hs : s ∈ T) (hp : SameKinds r s) : r = s := by
  induction T with
  | nil => cases hr
  | cons t ts ih =>
    rcases List.mem_cons.1 hr with e | hr
    · subst r
      rcases List.mem_cons.1 hs with e | hs
      · exact e.symm
      · exact False.elim (h.1 s hs hp)
    · rcases List.mem_cons.1 hs with e | hs
      · subst s
        have hp' : SameKinds t r := by
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨h1.symm, h2.symm⟩
          · exact .inr ⟨h2.symm, h1.symm⟩
        exact False.elim (h.1 r hr hp')
      · exact ih h.2 hr hs

/-- Read the supplied finite mirror permutation; out-of-range entries are
rejected by the symmetry predicate rather than trusted. -/
def Rule.mirrorIndex {S : Signature} (r : Rule S) (k : Nat) : Nat :=
  (r.mirror[k]?).getD k

def Rule.swapPort {S : Signature} (r : Rule S) : RPort → RPort
  | .cell k j => .cell (r.mirrorIndex k) j
  | .boundary i => .boundary (if i < S.arity r.left then S.arity r.left + i
      else i - S.arity r.left)

/-- A supplied cell permutation witnesses invariance under exchanging the two
halves of a self-rule. The permutation may rename created cells. -/
def Rule.SelfSymmetric {S : Signature} (r : Rule S) : Prop :=
  r.left = r.right →
    r.mirror.length = r.rhs.kinds.length ∧
    (∀ k ∈ List.range r.rhs.kinds.length,
      r.mirrorIndex k < r.rhs.kinds.length ∧
      r.mirrorIndex (r.mirrorIndex k) = k ∧
      r.rhs.kinds[r.mirrorIndex k]? = r.rhs.kinds[k]?) ∧
    (∀ p ∈ r.ports,
      wireOf r.rhs.links (r.swapPort p) = (wireOf r.rhs.links p).map r.swapPort)

instance {S : Signature} (r : Rule S) : Decidable r.SelfSymmetric :=
  inferInstanceAs (Decidable (_ → _ ∧ _ ∧ _))

/-- All rule bodies are valid. -/
def WellFormed {S : Signature} (T : Table S) : Prop := ∀ r ∈ T, r.WellFormed

/-- All same-kind rule bodies have the checked symmetry. -/
def SelfSymmetric {S : Signature} (T : Table S) : Prop := ∀ r ∈ T, r.SelfSymmetric

/-- Every rule joins opposite polarities. Self-rules therefore preclude polarity. -/
def Polarized {S : Signature} (T : Table S) (polarity : S.Kind → Bool) : Prop :=
  ∀ r ∈ T, polarity r.left ≠ polarity r.right

instance {S : Signature} (T : Table S) : Decidable (WellFormed T) :=
  inferInstanceAs (Decidable (∀ r ∈ T, r.WellFormed))

instance {S : Signature} (T : Table S) : Decidable (SelfSymmetric T) :=
  inferInstanceAs (Decidable (∀ r ∈ T, r.SelfSymmetric))

instance {S : Signature} (T : Table S) (p : S.Kind → Bool) : Decidable (Polarized T p) :=
  inferInstanceAs (Decidable (∀ r ∈ T, p r.left ≠ p r.right))

def wellFormedCheck {S : Signature} (T : Table S) : Bool := decide (WellFormed T)
def deterministicCheck {S : Signature} (T : Table S) : Bool := decide (Deterministic T)
def selfSymmetricCheck {S : Signature} (T : Table S) : Bool := decide (SelfSymmetric T)
def polarityCheck {S : Signature} (T : Table S) (p : S.Kind → Bool) : Bool := decide (Polarized T p)

theorem wellFormedCheck_sound {S : Signature} {T : Table S}
    (h : wellFormedCheck T = true) : WellFormed T := of_decide_eq_true h
theorem deterministicCheck_sound {S : Signature} {T : Table S}
    (h : deterministicCheck T = true) : Deterministic T := of_decide_eq_true h
theorem selfSymmetricCheck_sound {S : Signature} {T : Table S}
    (h : selfSymmetricCheck T = true) : SelfSymmetric T := of_decide_eq_true h
theorem polarityCheck_sound {S : Signature} {T : Table S} {p : S.Kind → Bool}
    (h : polarityCheck T p = true) : Polarized T p := of_decide_eq_true h

/-- Lafont's three agent kinds. -/
inductive CombKind where
  | gamma | delta | epsilon
  deriving DecidableEq, Repr

def combSignature : Signature where
  Kind := CombKind
  arity := fun | .gamma => 2 | .delta => 2 | .epsilon => 0
  kindDecEq := inferInstance

/-- Gamma annihilation exchanges the two auxiliary wires. -/
def combGammaGamma : Rule combSignature where
  left := .gamma
  right := .gamma
  rhs := ⟨[], [(.boundary 0, .boundary 3), (.boundary 1, .boundary 2)], 0⟩

/-- Delta annihilation preserves auxiliary wire order. -/
def combDeltaDelta : Rule combSignature where
  left := .delta
  right := .delta
  rhs := ⟨[], [(.boundary 0, .boundary 2), (.boundary 1, .boundary 3)], 0⟩

def combEpsilonEpsilon : Rule combSignature where
  left := .epsilon
  right := .epsilon
  rhs := ⟨[], [], 0⟩

/-- The gamma/delta commutation square: two deltas face the left interface,
two gammas face the right interface, with all four auxiliary cross-wires. -/
def combGammaDelta : Rule combSignature where
  left := .gamma
  right := .delta
  rhs := ⟨[.delta, .delta, .gamma, .gamma],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0),
     (.boundary 2, .cell 2 0), (.boundary 3, .cell 3 0),
     (.cell 0 1, .cell 2 1), (.cell 0 2, .cell 3 1),
     (.cell 1 1, .cell 2 2), (.cell 1 2, .cell 3 2)], 0⟩

def combGammaEpsilon : Rule combSignature where
  left := .gamma
  right := .epsilon
  rhs := ⟨[.epsilon, .epsilon],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0)], 0⟩

def combDeltaEpsilon : Rule combSignature where
  left := .delta
  right := .epsilon
  rhs := ⟨[.epsilon, .epsilon],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0)], 0⟩

/-- The six unordered pairs of interaction combinators. -/
def combTable : Table combSignature :=
  [combGammaGamma, combDeltaDelta, combEpsilonEpsilon,
    combGammaDelta, combGammaEpsilon, combDeltaEpsilon]

theorem combTable_wellFormed : WellFormed combTable := by decide
theorem combTable_deterministic : Deterministic combTable := by decide
theorem combTable_selfSymmetric : SelfSymmetric combTable := by decide

theorem combTable_not_polarized (p : CombKind → Bool) : ¬ Polarized combTable p := by
  intro h
  exact h combEpsilonEpsilon (by simp [combTable]) rfl

example : wellFormedCheck combTable = true := by decide
example : deterministicCheck combTable = true := by decide
example : selfSymmetricCheck combTable = true := by decide
example : polarityCheck combTable (fun k => k == .gamma) = false := by decide

/-- A gamma pair whose auxiliaries follow the annihilation's crossed matching.
The principal wire and the two auxiliary wires are all internal. -/
def combLoopNet : Net combSignature where
  agents := fun n => if n = .base 0 ∨ n = .base 1 then some .gamma else none
  wire := wireOf [(.principal (.base 0), .principal (.base 1)),
    (.auxiliary (.base 0) 0, .auxiliary (.base 1) 1),
    (.auxiliary (.base 0) 1, .auxiliary (.base 1) 0)]
  interface := 0
  loops := 0

/-- The cyclic annihilation example satisfies all net invariants. -/
theorem combLoopNet_wf : WF combLoopNet := by
  constructor
  · refine ⟨[.base 0, .base 1], fun n => ?_⟩
    by_cases h : n = .base 0 ∨ n = .base 1 <;> simp [combLoopNet, h] <;> rfl
  · exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [combLoopNet, HasPort, wireOf_support, wireEnds, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [combLoopNet, HasPort, wireOf_support, wireEnds, h0, h1, combSignature] <;> omega
    | free i => simp [combLoopNet, HasPort, wireOf_support, wireEnds]
  · intro a b ha hb hab
    have present : ∀ n, (combLoopNet.agents n).isSome → n = .base 0 ∨ n = .base 1 := by
      intro n hn
      by_cases h : n = .base 0 ∨ n = .base 1
      · exact h
      · simp [combLoopNet, h] at hn
    rcases present a ha with rfl | rfl <;> rcases present b hb with rfl | rfl <;>
      simp_all [Name.ancestors]

/-- The example is an actual enabled table step, not merely a raw `fire` call. -/
theorem combLoopNet_step : Step combTable combLoopNet
    (fire combLoopNet combGammaGamma (.base 0) (.base 1)) :=
  .fire (by decide) (by decide) (by decide) (by decide) (by exact Or.inr (by decide))

/-- Annihilation retains two closed loops, rather than identifying them with
the empty net. This exercises old auxiliary-to-auxiliary connections. -/
theorem combGammaGamma_two_loops :
    (fire combLoopNet combGammaGamma (.base 0) (.base 1)).loops = 2 := by decide

/-- With untwisted delta annihilation, the same crossed outside matching
forms one longer alternating cycle through all four boundary slots. -/
theorem combDeltaDelta_one_loop :
    (fire { combLoopNet with agents := fun n =>
      if (n = Name.base 0 ∨ n = Name.base 1) then some CombKind.delta else none }
      combDeltaDelta (.base 0) (.base 1)).loops = 1 := by decide

end TreeCalculus.Ix
