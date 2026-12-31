/-
# Completing structural correspondence from textual edge preservation

**`named_hasPort_edge`** derives port coverage from the textual fragment,
and exact agent naming.
**`relation_of_edges`** completes the reverse wire implication using a
well-formed target's functional wiring. Thus a simulation needs only prove
that every reduct textual edge is an actual target edge.

Not proved here. These lemmas do not choose residual names or verify any
particular interaction's edge preservation.
-/
import TreeCalculus.IxPolarSimUnique

namespace TreeCalculus.Ix.Polar

private theorem sim_constructor_aux_edge {N : INet.Net} (ν : TextAgent → Name)
    {r : TextRoot} {pos : List Bool} {k : NetsKind} (hk : TextKind N (.cons r pos) k)
    {i : Nat} (hi : i < netsSignature.arity k) :
    ∃ p, TextEdge N ν p (.auxiliary (ν (.cons r pos)) i) := by
  obtain ⟨w, ho, hw⟩ := hk
  cases w with
  | leaf => have he : k = .leaf := (Option.some.inj hw).symm; subst k; cases hi
  | stem v =>
    have he : k = .stem := (Option.some.inj hw).symm
    subst k
    have ei : i = 0 := by change i < 1 at hi; omega
    subst i
    exact ⟨_, r, pos ++ [false], v, occurrence_child ho rfl, .child false ho rfl, rfl⟩
  | fork u v =>
    have he : k = .fork := (Option.some.inj hw).symm
    subst k
    have ei : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    rcases ei with rfl | rfl
    · exact ⟨_, r, pos ++ [false], u, occurrence_child ho rfl, .child false ho rfl, rfl⟩
    · exact ⟨_, r, pos ++ [true], v, occurrence_child ho rfl, .child true ho rfl, rfl⟩
  | port _ _ => cases hw

private theorem sim_root_occurrence {N : INet.Net} {r : TextRoot} {w : INet.W}
    (h : rootWire N r = some w) : Occurrence N r [] w := ⟨w, h, rfl⟩

/-- Exact agent coverage supplies a directed textual edge at every live port. -/
theorem named_hasPort_edge {N : INet.Net} {M : Net netsSignature}
    (hf : Fragment N) (ν : TextAgent → Name)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν x = a)
    (hi : M.interface = N.out.length)
    {p : Port} (hp : HasPort M p) :
    ∃ q, TextEdge N ν p q ∨ TextEdge N ν q p := by
  have toWire : ∀ p q, TextEdge N ν p q → TextEdge N ν p q ∨ TextEdge N ν q p :=
    fun p q he => .inl he
  have fromWire : ∀ p q, TextEdge N ν p q → TextEdge N ν q p ∨ TextEdge N ν p q :=
    fun p q he => .inr he
  cases p with
  | principal a =>
    cases hea : M.agents a with
    | none => simp [HasPort, hea] at hp
    | some k =>
      obtain ⟨x, hx, rfl⟩ := (ha a k).1 hea
      cases x with
      | dup n =>
        have hn := hx.1
        cases hen : N.dup n with
        | none => simp [hen] at hn
        | some w =>
          exact ⟨_, fromWire _ _ ⟨.dup n, [], w,
            sim_root_occurrence hen, .dup n hn, rfl⟩⟩
      | era n =>
        have hn := hx.1
        cases hen : N.era n with
        | none => simp [hen] at hn
        | some w =>
          exact ⟨_, fromWire _ _ ⟨.era n, [], w,
            sim_root_occurrence hen, .era n hn, rfl⟩⟩
      | cons r pos =>
        obtain ⟨w, ho, hk⟩ := hx
        obtain ⟨q, hq⟩ := occurrence_sink ν ho
        cases w with
        | leaf => exact ⟨q, toWire _ _ ⟨r, pos, .leaf, ho, hq, rfl⟩⟩
        | stem v => exact ⟨q, toWire _ _ ⟨r, pos, .stem v, ho, hq, rfl⟩⟩
        | fork u v => exact ⟨q, toWire _ _ ⟨r, pos, .fork u v, ho, hq, rfl⟩⟩
        | port _ _ => cases hk
  | auxiliary a i =>
    obtain ⟨k, hea, hik⟩ := hp
    obtain ⟨x, hx, rfl⟩ := (ha a k).1 hea
    cases x with
    | dup n =>
      have hn := hx.1
      have hk := hx.2
      subst k
      have ei : i = 0 ∨ i = 1 := by change i < 2 at hik; omega
      have output : ∀ b : Bool, ∃ q,
          TextEdge N ν (.auxiliary (ν (.dup n)) (if b then 1 else 0)) q ∨
          TextEdge N ν q (.auxiliary (ν (.dup n)) (if b then 1 else 0)) := by
        intro b
        obtain ⟨s, hs, _⟩ := hf.linear n b hn
        obtain ⟨pos, ho⟩ := uses_occurrence hs
        obtain ⟨q, hq⟩ := occurrence_sink ν ho
        exact ⟨q, toWire _ _ ⟨s.1, pos, .port n b, ho, hq, rfl⟩⟩
      rcases ei with rfl | rfl
      · exact output false
      · exact output true
    | era n => have hk := hx.2; subst k; cases hik
    | cons r pos =>
      obtain ⟨q, hq⟩ := sim_constructor_aux_edge ν hx hik
      exact ⟨q, fromWire _ _ hq⟩
  | free i =>
    have hil : i < N.out.length := by simpa [HasPort, hi] using hp
    cases he : N.out[i]? with
    | none => have := List.getElem?_eq_none_iff.mp he; omega
    | some w =>
      exact ⟨_, fromWire _ _ ⟨.output i, [], w,
        sim_root_occurrence he, .output i hil, rfl⟩⟩

/-- Functional target wiring and coverage turn edge inclusion into exact `R`. -/
theorem relation_of_edges {N : INet.Net} {M : Net netsSignature}
    (hf : Fragment N) (ν : AgentNaming N) (hm : WF M)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hi : M.interface = N.out.length) (hl : M.loops = 0)
    (hedge : ∀ p q, TextEdge N ν.name p q → M.wire p = some q) : R N M := by
  refine ⟨hf, ν, ha, ?_, hi, hl⟩
  intro p q
  constructor
  · intro hpq
    have hp : HasPort M p := (hm.coverage p).1 (by simp [hpq])
    obtain ⟨v, hv⟩ := named_hasPort_edge hf ν.name ha hi hp
    have hpv : M.wire p = some v := hv.elim (hedge _ _) (fun h => hm.wiring.reverse (hedge _ _ h))
    have eq : v = q := Option.some.inj (hpv.symm.trans hpq)
    exact eq ▸ hv
  · intro h
    exact h.elim (hedge _ _) (fun h => hm.wiring.reverse (hedge _ _ h))

end TreeCalculus.Ix.Polar
