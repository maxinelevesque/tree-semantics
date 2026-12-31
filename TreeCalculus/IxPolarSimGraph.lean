/-
# Graph invariants forced by structural textual representation

**`R.wf`** derives all four W1 invariants from the structural naming relation:
finite support, fixed-point-free involution, exact port coverage and tidiness.
Coverage uses unique global textual output occurrences for the duplicator
auxiliaries, and valid constructor-child positions for all other ports.

Not proved here. This module does not construct representatives, prove their
existence for arbitrary fragment nets, or commute textual interactions with
Ix firing. Those are stronger than well-formedness of an existing representative.
-/
import TreeCalculus.IxPolarSimEncode

namespace TreeCalculus.Ix.Polar

/-- Splitting a syntax path factors lookup through the intermediate subtree. -/
theorem atPosition_append (w : INet.W) (as bs : List Bool) :
    atPosition w (as ++ bs) = (atPosition w as).bind (fun v => atPosition v bs) := by
  induction as generalizing w with
  | nil => rfl
  | cons b as ih =>
    simp only [List.cons_append, atPosition]
    cases hc : w.child b <;> simp [ih]

/-- Appending one valid child extends an occurrence by exactly one syntax edge. -/
theorem occurrence_child {N : INet.Net} {r : TextRoot} {pos : List Bool} {t w : INet.W}
    (ho : Occurrence N r pos t) {b : Bool} (hc : t.child b = some w) :
    Occurrence N r (pos ++ [b]) w := by
  obtain ⟨v, hv, hp⟩ := ho
  exact ⟨v, hv, by simp [atPosition_append, hp, atPosition, hc]⟩

/-- Every syntax occurrence has its structural consumer port. -/
theorem occurrence_sink {N : INet.Net} (ν : TextAgent → Name)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    ∃ p, SinkAt N ν r pos p := by
  obtain ⟨v, hv, hp⟩ := ho
  rcases List.eq_nil_or_concat pos with he | ⟨pre, b, he⟩
  · subst pos
    cases r with
    | dup n => exact ⟨_, .dup n (by simp [rootWire] at hv; simp [hv])⟩
    | era n => exact ⟨_, .era n (by simp [rootWire] at hv; simp [hv])⟩
    | output i =>
      have hi : i < N.out.length := (List.getElem?_eq_some_iff.mp hv).1
      exact ⟨_, .output i hi⟩
  · subst pos
    rw [List.concat_eq_append, atPosition_append] at hp
    obtain ⟨t, ht, hw⟩ := Option.bind_eq_some_iff.mp hp
    have hc : t.child b = some w := by simpa [atPosition] using hw
    simpa only [List.concat_eq_append] using
      (show ∃ p, SinkAt N ν r (pre ++ [b]) p from ⟨_, .child b ⟨v, hv, ht⟩ hc⟩)

private theorem reference_position (v : INet.W) (n : INet.Name) (b : Bool)
    (h : (n, b) ∈ references v) : ∃ pos, atPosition v pos = some (.port n b) := by
  induction v with
  | leaf => cases h
  | stem v ih =>
    obtain ⟨pos, hp⟩ := ih h
    exact ⟨false :: pos, hp⟩
  | fork u v ihu ihv =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨pos, hp⟩ := ihu h; exact ⟨false :: pos, hp⟩
    · obtain ⟨pos, hp⟩ := ihv h; exact ⟨true :: pos, hp⟩
  | port m c =>
    have he : (n, b) = (m, c) := List.mem_singleton.mp h
    cases he
    exact ⟨[], rfl⟩

/-- Frozen root/list-position uses identify actual syntax occurrences of ports. -/
theorem uses_occurrence {N : INet.Net} {n : INet.Name} {b : Bool} {s : TextRoot × Nat}
    (hu : Uses N n b s) : ∃ pos, Occurrence N s.1 pos (.port n b) := by
  have hr : rootReferences N s.1 = ((rootWire N s.1).map references).getD [] := by
    cases s.1 <;> rfl
  rw [Uses, hr] at hu
  cases hw : rootWire N s.1 with
  | none => simp [hw] at hu
  | some w =>
    have hm : (n, b) ∈ references w := List.mem_of_getElem? (by simpa [hw] using hu)
    obtain ⟨pos, hp⟩ := reference_position w n b hm
    exact ⟨pos, w, hw, hp⟩

/-- Finite constructor sites, retaining roots and full syntax paths. -/
def constructorSites (r : TextRoot) (pos : List Bool) : INet.W → List TextAgent
  | .leaf => [.cons r pos]
  | .stem w => .cons r pos :: constructorSites r (pos ++ [false]) w
  | .fork u v => .cons r pos ::
      (constructorSites r (pos ++ [false]) u ++ constructorSites r (pos ++ [true]) v)
  | .port _ _ => []

private theorem constructorSites_mem (r : TextRoot) (v : INet.W) :
    ∀ (pre pos : List Bool) (w : INet.W) (k : NetsKind),
    atPosition v pos = some w → headKind w = some k →
    TextAgent.cons r (pre ++ pos) ∈ constructorSites r pre v := by
  induction v with
  | leaf =>
    intro pre pos w k hp hk
    cases pos with
    | nil => have he : INet.W.leaf = w := Option.some.inj hp; subst w; simp [constructorSites]
    | cons b bs => cases b <;> simp [atPosition, INet.W.child] at hp
  | stem v ih =>
    intro pre pos w k hp hk
    cases pos with
    | nil => have he : INet.W.stem v = w := Option.some.inj hp; subst w; simp [constructorSites]
    | cons b bs =>
      cases b with
      | false =>
        have hm := ih (pre ++ [false]) bs w k hp hk
        simpa [constructorSites, List.append_assoc] using List.mem_cons_of_mem (.cons r pre) hm
      | true => simp [atPosition, INet.W.child] at hp
  | fork u v ihu ihv =>
    intro pre pos w k hp hk
    cases pos with
    | nil => have he : INet.W.fork u v = w := Option.some.inj hp; subst w; simp [constructorSites]
    | cons b bs =>
      cases b with
      | false =>
        have hm := ihu (pre ++ [false]) bs w k hp hk
        simp only [constructorSites, List.mem_cons, List.mem_append]
        exact .inr (.inl (by simpa [List.append_assoc] using hm))
      | true =>
        have hm := ihv (pre ++ [true]) bs w k hp hk
        simp only [constructorSites, List.mem_cons, List.mem_append]
        exact .inr (.inr (by simpa [List.append_assoc] using hm))
  | port n b =>
    intro pre pos w k hp hk
    cases pos with
    | nil => have he : INet.W.port n b = w := Option.some.inj hp; subst w; cases hk
    | cons c cs => simp [atPosition, INet.W.child] at hp

/-- Finite textual consumer support also bounds all unnamed constructor agents. -/
theorem textKind_finite {N : INet.Net} (hf : FiniteSupport N) :
    ∃ xs : List TextAgent, ∀ x k, TextKind N x k → x ∈ xs := by
  obtain ⟨ds, hd⟩ := hf.1
  obtain ⟨es, he⟩ := hf.2
  let rs := ds.map TextRoot.dup ++ es.map TextRoot.era ++ (List.range N.out.length).map TextRoot.output
  have roots : ∀ r v, rootWire N r = some v → r ∈ rs := by
    intro r v hv
    cases r with
    | dup n =>
      have hnv : N.dup n = some v := hv
      have hn := hd n (by simp [hnv])
      simp [rs, hn]
    | era n =>
      have hnv : N.era n = some v := hv
      have hn := he n (by simp [hnv])
      simp [rs, hn]
    | output i => have hi := (List.getElem?_eq_some_iff.mp hv).1; simp [rs, hi]
  refine ⟨ds.map TextAgent.dup ++ es.map TextAgent.era ++
    rs.flatMap (fun r => ((rootWire N r).map (constructorSites r [])).getD []), ?_⟩
  intro x k hx
  cases x with
  | dup n => simp [hd n hx.1]
  | era n => simp [he n hx.1]
  | cons r pos =>
    obtain ⟨w, ⟨v, hv, hp⟩, hk⟩ := hx
    have hm := constructorSites_mem r v [] pos w k hp hk
    apply List.mem_append.mpr; right
    apply List.mem_flatMap.mpr
    exact ⟨r, roots r v hv, by simpa [hv] using hm⟩

/-- Representatives have finite agent support, even though stores are functions. -/
theorem R.finite {N : INet.Net} {M : Net netsSignature} (h : R N M) :
    ∃ ns : List Name, ∀ a, (M.agents a).isSome ↔ a ∈ ns := by
  obtain ⟨ν, ha, _⟩ := h.named
  obtain ⟨xs, hx⟩ := textKind_finite h.fragment.finite
  let ns := xs.map ν.name
  refine ⟨ns.filter (fun a => (M.agents a).isSome), fun a => ?_⟩
  constructor
  · intro hap
    cases he : M.agents a with
    | none => simp [he] at hap
    | some k =>
      obtain ⟨x, hkind, rfl⟩ := (ha a k).1 he
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx x k hkind, rfl⟩, hap⟩
  · intro hm; exact (List.mem_filter.mp hm).2

private theorem root_occurrence {N : INet.Net} {r : TextRoot} {w : INet.W}
    (h : rootWire N r = some w) : Occurrence N r [] w := ⟨w, h, rfl⟩

private theorem source_hasPort {N : INet.Net} {M : Net netsSignature}
    (hv : INet.Valid N) (ν : TextAgent → Name)
    (ha : ∀ x k, TextKind N x k → M.agents (ν x) = some k)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    HasPort M (producerPort ν r pos w) := by
  cases w with
  | leaf => exact (show (M.agents (ν (.cons r pos))).isSome from by
      simp [ha (.cons r pos) .leaf ⟨.leaf, ho, rfl⟩] <;> rfl)
  | stem v => exact (show (M.agents (ν (.cons r pos))).isSome from by
      simp [ha (.cons r pos) .stem ⟨.stem v, ho, rfl⟩] <;> rfl)
  | fork u v => exact (show (M.agents (ν (.cons r pos))).isSome from by
      simp [ha (.cons r pos) .fork ⟨.fork u v, ho, rfl⟩] <;> rfl)
  | port n b =>
    have hf := occurrence_free hv ho
    have hp : (N.dup n).isSome := by
      cases hn : N.dup n with
      | none => exact False.elim (hf hn)
      | some v => rfl
    exact ⟨.delta, ha (.dup n) .delta ⟨hp, rfl⟩, by cases b <;> decide⟩

private theorem sink_hasPort {N : INet.Net} {M : Net netsSignature}
    (hi : M.interface = N.out.length) (ν : TextAgent → Name)
    (ha : ∀ x k, TextKind N x k → M.agents (ν x) = some k)
    {r : TextRoot} {pos : List Bool} {p : Port} (hs : SinkAt N ν r pos p) : HasPort M p := by
  cases hs with
  | dup n hn => simp [HasPort, ha (.dup n) .delta ⟨hn, rfl⟩] <;> rfl
  | era n hn => simp [HasPort, ha (.era n) .epsilon ⟨hn, rfl⟩] <;> rfl
  | output i hn => simpa [HasPort, hi] using hn
  | @child r pos t w b ho hc =>
    cases t <;> cases b <;> simp [INet.W.child] at hc
    · exact ⟨.stem, ha (.cons r pos) .stem ⟨_, ho, rfl⟩, by decide⟩
    · exact ⟨.fork, ha (.cons r pos) .fork ⟨_, ho, rfl⟩, by decide⟩
    · exact ⟨.fork, ha (.cons r pos) .fork ⟨_, ho, rfl⟩, by decide⟩

/-- Every represented wire uses valid ports. -/
theorem R.wire_hasPort {N : INet.Net} {M : Net netsSignature} (h : R N M)
    {p q : Port} (hpq : M.wire p = some q) : HasPort M p ∧ HasPort M q := by
  obtain ⟨ν, ha, hw, hi, _⟩ := h.named
  have hagent : ∀ x k, TextKind N x k → M.agents (ν.name x) = some k :=
    fun x k hx => (ha _ _).2 ⟨x, hx, rfl⟩
  have edge : ∀ p q, TextEdge N ν.name p q → HasPort M p ∧ HasPort M q := by
    rintro p q ⟨r, pos, w, ho, hs, rfl⟩
    exact ⟨source_hasPort h.fragment.valid ν.name hagent ho, sink_hasPort hi ν.name hagent hs⟩
  rcases (hw p q).1 hpq with he | he
  · exact edge p q he
  · exact (edge q p he).symm

private theorem constructor_aux_edge {N : INet.Net} (ν : TextAgent → Name)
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

/-- Every valid represented port has a wire; no live output is silently dropped. -/
theorem R.hasPort_wired {N : INet.Net} {M : Net netsSignature} (h : R N M)
    {p : Port} (hp : HasPort M p) : ∃ q, M.wire p = some q := by
  obtain ⟨ν, ha, hw, hi, _⟩ := h.named
  have toWire : ∀ p q, TextEdge N ν.name p q → M.wire p = some q :=
    fun p q he => (hw p q).2 (.inl he)
  have fromWire : ∀ p q, TextEdge N ν.name p q → M.wire q = some p :=
    fun p q he => (hw q p).2 (.inr he)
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
            root_occurrence hen, .dup n hn, rfl⟩⟩
      | era n =>
        have hn := hx.1
        cases hen : N.era n with
        | none => simp [hen] at hn
        | some w =>
          exact ⟨_, fromWire _ _ ⟨.era n, [], w,
            root_occurrence hen, .era n hn, rfl⟩⟩
      | cons r pos =>
        obtain ⟨w, ho, hk⟩ := hx
        obtain ⟨q, hq⟩ := occurrence_sink ν.name ho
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
          M.wire (.auxiliary (ν.name (.dup n)) (if b then 1 else 0)) = some q := by
        intro b
        obtain ⟨s, hs, _⟩ := h.fragment.linear n b hn
        obtain ⟨pos, ho⟩ := uses_occurrence hs
        obtain ⟨q, hq⟩ := occurrence_sink ν.name ho
        exact ⟨q, toWire _ _ ⟨s.1, pos, .port n b, ho, hq, rfl⟩⟩
      rcases ei with rfl | rfl
      · exact output false
      · exact output true
    | era n => have hk := hx.2; subst k; cases hik
    | cons r pos =>
      obtain ⟨q, hq⟩ := constructor_aux_edge ν.name hx hik
      exact ⟨q, fromWire _ _ hq⟩
  | free i =>
    have hil : i < N.out.length := by simpa [HasPort, hi] using hp
    cases he : N.out[i]? with
    | none => have := List.getElem?_eq_none_iff.mp he; omega
    | some w =>
      exact ⟨_, fromWire _ _ ⟨.output i, [], w,
        root_occurrence he, .output i hil, rfl⟩⟩

/-- Exact wire correspondence gives involution; polarity excludes self-wires. -/
theorem R.wiring {N : INet.Net} {M : Net netsSignature} (h : R N M) : Wire.Valid M.wire := by
  obtain ⟨ν, _, hw, _⟩ := h.named
  constructor
  · intro p q hpq
    rcases (hw p q).1 hpq with he | he
    · exact (hw q p).2 (.inr he)
    · exact (hw q p).2 (.inl he)
  · intro p hpp
    exact h.invariant p p hpp rfl

/-- Existing structural representatives satisfy all W1 net invariants. -/
theorem R.wf {N : INet.Net} {M : Net netsSignature} (h : R N M) : WF M := by
  refine ⟨h.finite, h.wiring, ?_, h.tidy⟩
  intro p
  constructor
  · intro hp
    cases he : M.wire p with
    | none => simp [he] at hp
    | some q => exact (h.wire_hasPort he).1
  · intro hp
    obtain ⟨q, hq⟩ := h.hasPort_wired hp
    simp [hq]

end TreeCalculus.Ix.Polar
