/-
# Cross-gluing collisions in a completed commuting diamond

`crossNet r s` places two principal pairs back to back, joining equally
numbered auxiliary slots. **`gluing_collision`** gives nonisomorphic
single-redex sources for different unordered kind pairs of equal positive
boundary size. **`BoundaryPrincipals`** requires each created principal to
face a boundary; `fire_only_old_pair` then excludes extra active pairs.
The sources are `fire (crossNet r s) s` and `fire (crossNet r s) r` at their
respective pairs. **`crossNet_fire_commute`** gives equal final reducts,
including scalar loops. The seed is a common predecessor, so this completes
a commuting diamond and proves no obstruction to upward confluence.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. This graph collision theorem is not Proposition 7. Weakening
`BoundaryPrincipals` to absence of internal active pairs is also open.
-/
import TreeCalculus.IxRevSemantic
import TreeCalculus.IxRevBridge
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ix.Rev

/-- Four base-named agents, with the two pairs' auxiliaries glued in order. -/
def crossNet {S : Signature} (r s : Rule S) : Net S where
  agents := fun n =>
    if n = .base 0 then some r.left else if n = .base 1 then some r.right else
    if n = .base 2 then some s.left else if n = .base 3 then some s.right else none
  wire := fun p => match p with
    | .principal n =>
      if n = .base 0 then some (.principal (.base 1)) else
      if n = .base 1 then some (.principal (.base 0)) else
      if n = .base 2 then some (.principal (.base 3)) else
      if n = .base 3 then some (.principal (.base 2)) else none
    | .auxiliary n i =>
      if n = .base 0 ∧ i < S.arity r.left then some (s.oldAux (.base 2) (.base 3) i) else
      if n = .base 1 ∧ i < S.arity r.right then
        some (s.oldAux (.base 2) (.base 3) (S.arity r.left + i)) else
      if n = .base 2 ∧ i < S.arity s.left then some (r.oldAux (.base 0) (.base 1) i) else
      if n = .base 3 ∧ i < S.arity s.right then
        some (r.oldAux (.base 0) (.base 1) (S.arity s.left + i)) else none
    | .free _ => none
  interface := 0
  loops := 0

private theorem cross_present {S : Signature} (r s : Rule S) (n : Name) :
    ((crossNet r s).agents n).isSome ↔ n ∈ [.base 0, .base 1, .base 2, .base 3] := by
  by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
    by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
    simp [crossNet, h0, h1, h2, h3]

private theorem cross_aux_left {S : Signature} (r s : Rule S) {i : Nat}
    (hi : i < boundarySize r) :
    (crossNet r s).wire (r.oldAux (.base 0) (.base 1) i) =
      some (s.oldAux (.base 2) (.base 3) i) := by
  unfold Rule.oldAux
  by_cases h : i < S.arity r.left
  · simp [crossNet, Rule.oldAux, h]
  · have hright : i - S.arity r.left < S.arity r.right := by
      unfold boundarySize at hi
      omega
    have he : S.arity r.left + (i - S.arity r.left) = i := by omega
    simp [crossNet, Rule.oldAux, h, hright, he]

private theorem cross_aux_right {S : Signature} (r s : Rule S) {i : Nat}
    (hi : i < boundarySize s) :
    (crossNet r s).wire (s.oldAux (.base 2) (.base 3) i) =
      some (r.oldAux (.base 0) (.base 1) i) := by
  unfold Rule.oldAux
  by_cases h : i < S.arity s.left
  · simp [crossNet, Rule.oldAux, h]
  · have hright : i - S.arity s.left < S.arity s.right := by
      unfold boundarySize at hi
      omega
    have he : S.arity s.left + (i - S.arity s.left) = i := by omega
    simp [crossNet, Rule.oldAux, h, hright, he]

/-- The cross-glued seed is a well-formed net for any equal boundary sizes. -/
theorem crossNet_wf {S : Signature} (r s : Rule S)
    (hsize : boundarySize r = boundarySize s) : WF (crossNet r s) := by
  have size : S.arity r.left + S.arity r.right = S.arity s.left + S.arity s.right := hsize
  constructor
  · exact ⟨[.base 0, .base 1, .base 2, .base 3], cross_present r s⟩
  · constructor
    · intro p q hpq
      cases p with
      | free i => simp [crossNet] at hpq
      | principal n =>
        by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
          by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
          simp [crossNet, h0, h1, h2, h3] at hpq <;> subst q <;>
          simp_all [crossNet]
      | auxiliary n i =>
        simp only [crossNet] at hpq
        split at hpq <;> rename_i h0
        · obtain ⟨rfl, hi⟩ := h0
          cases hpq
          have bound : i < boundarySize s := by unfold boundarySize; omega
          simpa [Rule.oldAux, hi] using cross_aux_right r s bound
        · split at hpq <;> rename_i h1
          · obtain ⟨rfl, hi⟩ := h1
            cases hpq
            have bound : S.arity r.left + i < boundarySize s := by unfold boundarySize; omega
            have hnot : ¬ S.arity r.left + i < S.arity r.left := by omega
            simpa [Rule.oldAux, hnot] using cross_aux_right r s bound
          · split at hpq <;> rename_i h2
            · obtain ⟨rfl, hi⟩ := h2
              cases hpq
              have bound : i < boundarySize r := by unfold boundarySize; omega
              simpa [Rule.oldAux, hi] using cross_aux_left r s bound
            · split at hpq <;> rename_i h3
              · obtain ⟨rfl, hi⟩ := h3
                cases hpq
                have bound : S.arity s.left + i < boundarySize r := by unfold boundarySize; omega
                have hnot : ¬ S.arity s.left + i < S.arity s.left := by omega
                simpa [Rule.oldAux, hnot] using cross_aux_left r s bound
              · cases hpq
    · intro p hp
      cases p with
      | free i => cases hp
      | principal n =>
        by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
          by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
          simp [crossNet, h0, h1, h2, h3] at hp <;> simp_all
      | auxiliary n i =>
        simp only [crossNet] at hp
        split at hp <;> rename_i h0
        · obtain ⟨rfl, hi⟩ := h0
          simp only [Rule.oldAux] at hp
          split at hp <;> simp_all
        · split at hp <;> rename_i h1
          · obtain ⟨rfl, hi⟩ := h1
            simp only [Rule.oldAux] at hp
            split at hp <;> simp_all
          · split at hp <;> rename_i h2
            · obtain ⟨rfl, hi⟩ := h2
              simp only [Rule.oldAux] at hp
              split at hp <;> simp_all
            · split at hp <;> rename_i h3
              · obtain ⟨rfl, hi⟩ := h3
                simp only [Rule.oldAux] at hp
                split at hp <;> simp_all
              · cases hp
  · intro p
    cases p with
    | free i => simp [crossNet, HasPort]
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
        simp [crossNet, HasPort, h0, h1, h2, h3]
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        by_cases h2 : n = .base 2 <;> by_cases h3 : n = .base 3 <;>
        simp [crossNet, HasPort, h0, h1, h2, h3]
  · intro a b ha hb hab
    have ha' := (cross_present r s a).mp ha
    have hb' := (cross_present r s b).mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
    rcases ha' with rfl | rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl | rfl <;> simp_all [Name.ancestors]

theorem crossNet_left_enabled {S : Signature} (r s : Rule S) :
    Enabled (crossNet r s) r (.base 0) (.base 1) :=
  ⟨by simp [crossNet], by simp [crossNet], by simp [crossNet], .inr (by decide)⟩

theorem crossNet_right_enabled {S : Signature} (r s : Rule S) :
    Enabled (crossNet r s) s (.base 2) (.base 3) :=
  ⟨by simp [crossNet], by simp [crossNet], by simp [crossNet], .inr (by decide)⟩

/-- The exact common reduct of the two cross-gluing sources, including loops. -/
theorem crossNet_fire_commute {S : Signature} {r s : Rule S}
    (hr : r.WellFormed) (hs : s.WellFormed) (hm : boundarySize r = boundarySize s) :
    fire (fire (crossNet r s) r (.base 0) (.base 1)) s (.base 2) (.base 3) =
      fire (fire (crossNet r s) s (.base 2) (.base 3)) r (.base 0) (.base 1) := by
  have a := crossNet_left_enabled r s
  have b := crossNet_right_enabled r s
  exact fire_commute (crossNet_wf r s hm) hr hs a.left a.right b.left b.right
    a.joined b.joined (by decide) (by decide) (by decide) (by decide)

/-- An explicit sufficient normal-context hypothesis: every created principal
port is directly attached to a boundary. Stronger than absence of internal
active pairs; it is satisfied by all six Lafont rule bodies. -/
def BoundaryPrincipals {S : Signature} (r : Rule S) : Prop :=
  ∀ k ∈ List.range r.rhs.kinds.length,
    ∃ i ∈ List.range (boundarySize r),
      wireOf r.rhs.links (.boundary i) = some (.cell k 0)

instance {S : Signature} (r : Rule S) : Decidable (BoundaryPrincipals r) :=
  inferInstanceAs (Decidable (∀ k ∈ _, ∃ i ∈ _, _))

/-- Exposed RHS principals cannot produce a second active pair when each
old auxiliary leads to an outside auxiliary. -/
theorem fire_only_old_pair {S : Signature} {N : Net S} (hn : WF N)
    {r s : Rule S} (hr : r.WellFormed) (hp : BoundaryPrincipals r)
    {a b c d : Name} (er : Enabled N r a b) (es : Enabled N s c d)
    (apart : PairApart a b c d)
    (support : ∀ n, (N.agents n).isSome → n = a ∨ n = b ∨ n = c ∨ n = d)
    (aux : ∀ i, i < boundarySize r → ∃ n j,
      N.wire (r.oldAux a b i) = some (.auxiliary n j) ∧ n ≠ a ∧ n ≠ b) :
    ∀ u v, ActivePair (fire N r a b) u v →
      (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
  have residual := er.residual hn hr es apart
  intro u v huv
  rcases fire_present_cases huv.left with ⟨hua, hub, hu⟩ | ⟨k, rfl, hk⟩
  · rcases support u hu with he | he | rfl | rfl
    · exact False.elim (hua he)
    · exact False.elim (hub he)
    · have eq := Option.some.inj (huv.joined.symm.trans residual.joined)
      exact .inl ⟨rfl, Port.principal.inj eq⟩
    · have rev := (residual.active.reverse (fire_wf hn hr er.left er.right er.joined).wiring).joined
      have eq := Option.some.inj (huv.joined.symm.trans rev)
      exact .inr ⟨rfl, Port.principal.inj eq⟩
  · have hlt : k < r.rhs.kinds.length := by
      by_cases hlt : k < r.rhs.kinds.length
      · exact hlt
      · rw [List.getElem?_eq_none (by omega)] at hk
        cases hk
    obtain ⟨i, hi, hb⟩ := hp k (List.mem_range.mpr hlt)
    obtain ⟨n, j, hold, hna, hnb⟩ := aux i (List.mem_range.mp hi)
    have edge := fire_boundary_wire hn hr er.left er.right er.joined
      (List.mem_range.mp hi) hb hold
      (by simpa [Port.owner] using And.intro hna hnb)
    have eq := Option.some.inj (huv.joined.symm.trans edge)
    cases eq

/-- **Cross-gluing gives a single-redex collision** for different unordered
kind pairs of equal positive boundary size under `BoundaryPrincipals`.
The sources are the two one-step reducts of `crossNet r s`, and
`crossNet_fire_commute` completes their commuting diamond. Thus the construction
supplies a common predecessor, not an obstruction to upward confluence.
This is not Salikhmetov's Proposition 7 about textual equation contributions. -/
theorem gluing_collision {S : Signature} {T : Table S} {r s : Rule S}
    (hrT : r ∈ T) (hsT : s ∈ T) (hr : r.WellFormed) (hs : s.WellFormed)
    (hm : boundarySize r = boundarySize s) (_positive : 0 < boundarySize r)
    (different : ¬ SameKinds r s) (pr : BoundaryPrincipals r) (ps : BoundaryPrincipals s) :
    SingleRedexCollision T r s := by
  let N := crossNet r s
  have hn := crossNet_wf r s hm
  have er := crossNet_left_enabled r s
  have es := crossNet_right_enabled r s
  have support : ∀ n, (N.agents n).isSome →
      n = .base 0 ∨ n = .base 1 ∨ n = .base 2 ∨ n = .base 3 := by
    intro n h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using (cross_present r s n).mp h
  have leftAux : ∀ i, i < boundarySize r → ∃ n j,
      N.wire (r.oldAux (.base 0) (.base 1) i) = some (.auxiliary n j) ∧
      n ≠ .base 0 ∧ n ≠ .base 1 := by
    intro i hi
    have edge := cross_aux_left r s hi
    by_cases h : i < S.arity s.left
    · exact ⟨.base 2, i, by simpa only [show (s.oldAux (.base 2) (.base 3) i) = .auxiliary (.base 2) i from by simp [Rule.oldAux, h]] using edge, by decide, by decide⟩
    · exact ⟨.base 3, _, by simpa only [show (s.oldAux (.base 2) (.base 3) i) = .auxiliary (.base 3) (i - S.arity s.left) from by simp [Rule.oldAux, h]] using edge, by decide, by decide⟩
  have rightAux : ∀ i, i < boundarySize s → ∃ n j,
      N.wire (s.oldAux (.base 2) (.base 3) i) = some (.auxiliary n j) ∧
      n ≠ .base 2 ∧ n ≠ .base 3 := by
    intro i hi
    have edge := cross_aux_right r s hi
    by_cases h : i < S.arity r.left
    · exact ⟨.base 0, i, by simpa only [show (r.oldAux (.base 0) (.base 1) i) = .auxiliary (.base 0) i from by simp [Rule.oldAux, h]] using edge, by decide, by decide⟩
    · exact ⟨.base 1, _, by simpa only [show (r.oldAux (.base 0) (.base 1) i) = .auxiliary (.base 1) (i - S.arity r.left) from by simp [Rule.oldAux, h]] using edge, by decide, by decide⟩
  have lr := er.residual hn hr es (by unfold PairApart; decide)
  have rl := es.residual hn hs er (by unfold PairApart; decide)
  have sr : SingleRedex T r (fire N s (.base 2) (.base 3)) (.base 0) (.base 1) :=
    ⟨hrT, rl.left, rl.right, rl.joined, rl.oriented,
      fire_only_old_pair hn hs ps es er (by unfold PairApart; decide)
        (fun n h => by rcases support n h with h | h | h | h <;> simp_all) rightAux⟩
  have ss : SingleRedex T s (fire N r (.base 0) (.base 1)) (.base 2) (.base 3) :=
    ⟨hsT, lr.left, lr.right, lr.joined, lr.oriented,
      fire_only_old_pair hn hr pr er es (by unfold PairApart; decide) support leftAux⟩
  refine ⟨_, _, _, _, _, _, fire_wf hn hs es.left es.right es.joined,
    fire_wf hn hr er.left er.right er.joined, sr, ss,
    singleRedex_not_iso sr ss different, ?_⟩
  rw [crossNet_fire_commute hr hs hm]
  exact NetIso.refl _

/-- Cross-gluing realizes the exposed-principal, different-kind fragment
of `BodyClash` as a collision. The unrestricted realization, including
self-witnesses and internal RHS redexes, is `bodyClash_collision`. -/
theorem bodyClash_collision_of_boundaryPrincipals {S : Signature} {T : Table S}
    {r s : Rule S} (hrT : r ∈ T) (hsT : s ∈ T)
    (hr : r.WellFormed) (hs : s.WellFormed) (h : BodyClash r s)
    (hd : ¬ SameKinds r s) (pr : BoundaryPrincipals r) (ps : BoundaryPrincipals s) :
    SingleRedexCollision T r s := by
  obtain ⟨hpos, sigma, tau, hi, _⟩ := (bodyClash_iff_witness r s).mp h
  exact gluing_collision hrT hsT hr hs hi.1 hpos hd pr ps

end TreeCalculus.Ix.Rev
