/-
# Decidable rule-local body criteria modulo renaming

`Iso` checks whole-RHS isomorphism by finite cell and boundary permutations.
**`BodyClash`** also requires different complete LHS placements, modulo
kind-preserving exchange of the unordered pair, and positive boundary size.
For well-formed rules its free-interface witnesses cover the whole RHS;
this is expected sufficient for Salikhmetov's textual clash, but unproved.
**`BodyReversible`** is only a decidable rule-local surrogate combining
absence of `BodyClash` with `SalConnected`; passing it proves no reversibility
claim. `SalConnected` allows zero graph components, following the empty-equation
convention recorded for [Sal18, Definition 4]; scalar loops are excluded.

**`unaryWireRule_no_bodyClash`** excludes exchanging identical unary agents
as a second placement. The unary wire rule is connected and expected reversible
in Salikhmetov's sense. **`comb_not_salConnected`** proves that not every
combinator rule is connected, an independent obstruction to his reversibility.
The graph and footprint modules are unchanged.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence
(including the expected sufficiency of `BodyClash`), Propositions 6 and 7,
and reversible iff strongly upward confluent are planned for W3. Neither
soundness nor completeness for his textual notion is asserted.
-/
import TreeCalculus.IxRevGraph

namespace TreeCalculus.Ix.Rev

/-- All length-n lists whose entries are below m. -/
def maps (n m : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | n + 1 => (List.range m).flatMap (fun x => (maps n m).map (x :: ·))

/-- The finite function search is exhaustive. -/
theorem mem_maps (n m : Nat) (p : List Nat) :
    p ∈ maps n m ↔ p.length = n ∧ ∀ x ∈ p, x < m := by
  induction n generalizing p with
  | zero => cases p <;> simp [maps]
  | succ n ih =>
    cases p with
    | nil => simp [maps]
    | cons x xs =>
      constructor
      · intro h
        obtain ⟨y, hy, hrest⟩ := List.mem_flatMap.mp h
        obtain ⟨ys, hys, he⟩ := List.mem_map.mp hrest
        have he' := List.cons.inj he
        have hyx : x < m := he'.1 ▸ List.mem_range.mp hy
        have ht := (ih ys).mp hys
        rw [he'.2] at ht
        refine ⟨by simp [ht.1], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hyx
        · exact ht.2 z hz
      · rintro ⟨hl, hs⟩
        apply List.mem_flatMap.mpr
        refine ⟨x, List.mem_range.mpr (hs x (by simp)), ?_⟩
        apply List.mem_map.mpr
        refine ⟨xs, (ih xs).mpr ⟨by simpa using hl, ?_⟩, rfl⟩
        intro z hz
        exact hs z (by simp [hz])

/-- Lookup of a supplied permutation, extended harmlessly outside its range. -/
def index (p : List Nat) (i : Nat) : Nat := (p[i]?).getD i

/-- Rename cells and boundary slots independently, retaining local port slots. -/
def renamePort (sigma tau : List Nat) : RPort → RPort
  | .boundary i => .boundary (index sigma i)
  | .cell k j => .cell (index tau k) j

/-- Boundary size of an active pair. -/
def boundarySize {S : Signature} (r : Rule S) : Nat := S.arity r.left + S.arity r.right

/-- A fully checked finite RHS isomorphism. Link ordering and orientation
are immaterial because the test compares the denoted wire involutions. -/
def Iso {S : Signature} (r s : Rule S) (sigma tau : List Nat) : Prop :=
  boundarySize r = boundarySize s ∧
  r.rhs.kinds.length = s.rhs.kinds.length ∧
  sigma.Perm (List.range (boundarySize r)) ∧
  tau.Perm (List.range r.rhs.kinds.length) ∧
  r.rhs.loops = s.rhs.loops ∧
  (∀ k ∈ List.range r.rhs.kinds.length,
    s.rhs.kinds[index tau k]? = r.rhs.kinds[k]?) ∧
  (∀ p ∈ r.ports, wireOf s.rhs.links (renamePort sigma tau p) =
    (wireOf r.rhs.links p).map (renamePort sigma tau))

instance {S : Signature} (r s : Rule S) (sigma tau : List Nat) :
    Decidable (Iso r s sigma tau) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Complete LHS placements agree either directly, or by a kind-preserving
exchange of the two agents with its induced auxiliary-slot renumbering. -/
def SamePlacement {S : Signature} (r s : Rule S) (sigma : List Nat) : Prop :=
  (r.left = s.left ∧ r.right = s.right ∧
    ∀ i ∈ List.range (boundarySize r), index sigma i = i) ∨
  (r.left = s.right ∧ r.right = s.left ∧
    ∀ i ∈ List.range (boundarySize r), index sigma i =
      if i < S.arity r.left then S.arity s.left + i else i - S.arity r.left)

instance {S : Signature} (r s : Rule S) (sigma : List Nat) :
    Decidable (SamePlacement r s sigma) := inferInstanceAs (Decidable (_ ∨ _))

/-- Excludes exchange of the same unordered pair, including unary self-pairs. -/
def DifferentPlacement {S : Signature} (r s : Rule S) (sigma : List Nat) : Prop :=
  ¬ SamePlacement r s sigma

instance {S : Signature} (r s : Rule S) (sigma : List Nat) :
    Decidable (DifferentPlacement r s sigma) := inferInstanceAs (Decidable (¬ _))

/-- Decidable rule-local criterion: whole-RHS isomorphism with a different
complete unordered LHS placement and a positive boundary. For well-formed rules,
its free-interface witnesses cover the whole RHS, so it is expected sufficient
for Salikhmetov's textual clash. That correspondence is not proved here. -/
def BodyClash {S : Signature} (r s : Rule S) : Prop :=
  0 < boundarySize r ∧
  ∃ sigma ∈ maps (boundarySize r) (boundarySize r),
    ∃ tau ∈ maps r.rhs.kinds.length r.rhs.kinds.length,
      Iso r s sigma tau ∧ DifferentPlacement r s sigma

instance {S : Signature} (r s : Rule S) : Decidable (BodyClash r s) :=
  inferInstanceAs (Decidable (_ ∧ ∃ sigma ∈ _, ∃ tau ∈ _, _ ∧ _))

private theorem perm_mem_maps {p : List Nat} {n : Nat} (h : p.Perm (List.range n)) :
    p ∈ maps n n := by
  apply (mem_maps n n p).mpr
  refine ⟨by simpa using h.length_eq, ?_⟩
  intro x hx
  exact List.mem_range.mp ((h.mem_iff).mp hx)

/-- **Bounded search is equivalent to the unbounded finite witness statement.** -/
theorem bodyClash_iff_witness {S : Signature} (r s : Rule S) :
    BodyClash r s ↔ 0 < boundarySize r ∧
      ∃ sigma tau, Iso r s sigma tau ∧ DifferentPlacement r s sigma := by
  constructor
  · rintro ⟨hm, sigma, hs, tau, ht, hi, hd⟩
    exact ⟨hm, sigma, tau, hi, hd⟩
  · rintro ⟨hm, sigma, tau, hi, hd⟩
    exact ⟨hm, sigma, perm_mem_maps hi.2.2.1,
      tau, perm_mem_maps hi.2.2.2.1, hi, hd⟩

/-- **Every local clash witness transports all its actual RHS wires.** -/
theorem bodyClash_wire_sound {S : Signature} {r s : Rule S} (h : BodyClash r s) :
    ∃ sigma tau, Iso r s sigma tau ∧ DifferentPlacement r s sigma ∧
      ∀ p ∈ r.ports, ∀ q, wireOf r.rhs.links p = some q →
        wireOf s.rhs.links (renamePort sigma tau p) = some (renamePort sigma tau q) := by
  obtain ⟨hm, sigma, tau, hi, hd⟩ := (bodyClash_iff_witness r s).mp h
  refine ⟨sigma, tau, hi, hd, ?_⟩
  intro p hp q hw
  rw [hi.2.2.2.2.2.2 p hp, hw]
  rfl

/-- [Sal18] treats the empty equation multiset as connected. Scalar loops
are excluded here, as in the graph convention of the brief. -/
def SalConnected {S : Signature} (r : Rule S) : Prop := components r ≤ 1

instance {S : Signature} (r : Rule S) : Decidable (SalConnected r) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Decidable rule-local surrogate: `SalConnected` rules with no `BodyClash`.
The body test is expected sufficient for textual clashes, but neither that
correspondence nor equivalence of this wrapper to Salikhmetov's reversibility
is proved here. In particular, passing this test is not a reversibility theorem. -/
def BodyReversible {S : Signature} (T : Table S) : Prop :=
  (∀ r ∈ T, SalConnected r) ∧ ∀ r ∈ T, ∀ s ∈ T, ¬ BodyClash r s

/-- Variant of the finite surrogate using exactly one graph component. -/
def StrictBodyReversible {S : Signature} (T : Table S) : Prop :=
  (∀ r ∈ T, Connected r) ∧ ∀ r ∈ T, ∀ s ∈ T, ¬ BodyClash r s

instance {S : Signature} (T : Table S) : Decidable (BodyReversible T) :=
  inferInstanceAs (Decidable ((_ ∧ _)))
instance {S : Signature} (T : Table S) : Decidable (StrictBodyReversible T) :=
  inferInstanceAs (Decidable ((_ ∧ _)))

/-- The two annihilations satisfy `BodyClash` after permuting boundary slots. -/
theorem comb_annihilations_bodyClash : BodyClash combGammaGamma combDeltaDelta := by decide

/-- Erasing a gamma and erasing a delta have the same kind-labelled RHS. -/
theorem comb_erasures_bodyClash : BodyClash combGammaEpsilon combDeltaEpsilon := by decide

/-- Gamma annihilation satisfies `BodyClash` via a different boundary placement. -/
theorem comb_gamma_self_bodyClash : BodyClash combGammaGamma combGammaGamma := by decide

/-- Simultaneously exchanging both auxiliary indices preserves delta's body
but is not the kind-preserving exchange of its two agents. -/
theorem comb_delta_self_bodyClash : BodyClash combDeltaDelta combDeltaDelta := by
  apply (bodyClash_iff_witness _ _).mpr
  exact ⟨by decide, [1, 0, 3, 2], [], by decide, by decide⟩

/-- Erasure forgets the order in which the two epsilon cells were attached. -/
theorem comb_gammaErasure_self_bodyClash : BodyClash combGammaEpsilon combGammaEpsilon := by
  apply (bodyClash_iff_witness _ _).mpr
  exact ⟨by decide, [1, 0], [1, 0], by decide, by decide⟩

theorem comb_deltaErasure_self_bodyClash : BodyClash combDeltaEpsilon combDeltaEpsilon := by
  apply (bodyClash_iff_witness _ _).mpr
  exact ⟨by decide, [1, 0], [1, 0], by decide, by decide⟩

/-- Empty epsilon annihilation is excluded from `BodyClash` with every rule. -/
theorem comb_epsilon_no_bodyClash (r : Rule combSignature) :
    ¬ BodyClash combEpsilonEpsilon r := by
  intro h
  have := h.1
  change 0 < 0 at this
  omega

/-- Exact connectedness classification, retaining the [Sal18] empty case. -/
theorem comb_salConnected : combTable.map (fun r => decide (SalConnected r)) =
    [false, false, true, true, false, false] := by decide

/-- Exact classification for the brief's nonempty connectedness convention. -/
theorem comb_strictConnected : combTable.map (fun r => decide (Connected r)) =
    [false, false, false, true, false, false] := by decide

/-- The finite absence-of-`BodyClash` condition fails for the combinator table. -/
theorem comb_has_bodyClash : ∃ r ∈ combTable, ∃ s ∈ combTable, BodyClash r s :=
  ⟨combGammaGamma, by decide, combDeltaDelta, by decide, comb_annihilations_bodyClash⟩

/-- Not every combinator rule is `SalConnected`: gamma annihilation has two
components (as does delta annihilation). Salikhmetov's reversibility requires
every rule to be connected, so this suffices for non-reversibility in his sense
without any clash criterion. His full reversibility predicate is not formalized. -/
theorem comb_not_salConnected : ¬ (∀ r ∈ combTable, SalConnected r) := by
  intro h
  have hc := h combGammaGamma (by decide)
  change 2 ≤ 1 at hc
  omega

/-- Disconnectedness already refutes this narrower decidable wrapper. -/
theorem comb_not_bodyReversible : ¬ BodyReversible combTable := by
  intro h
  have hc := h.1 combGammaGamma (by decide)
  change 2 ≤ 1 at hc
  omega

/-- Regression: exchanging two indistinguishable unary agents is one placement. -/
def unarySignature : Signature := ⟨Unit, fun _ => 1, inferInstance⟩

/-- `A ⋈ A` contracts to a wire. It is connected and expected reversible in
Salikhmetov's textual sense; `unary_collision` demonstrates why whole-net
predecessor uniqueness is a different requirement. -/
def unaryWireRule : Rule unarySignature :=
  ⟨(), (), ⟨[], [(.boundary 0, .boundary 1)], 0⟩, []⟩

theorem unaryWireRule_wellFormed : unaryWireRule.WellFormed := by decide
theorem unaryWireRule_connected : Connected unaryWireRule := by decide
theorem unaryWireRule_no_bodyClash : ¬ BodyClash unaryWireRule unaryWireRule := by decide

set_option maxRecDepth 2048 in
/-- The annihilation/commutation pair fails the whole-body isomorphism criterion. -/
theorem comb_annihilation_commutation_no_bodyClash :
    ¬ BodyClash combGammaGamma combGammaDelta := by decide

end TreeCalculus.Ix.Rev
