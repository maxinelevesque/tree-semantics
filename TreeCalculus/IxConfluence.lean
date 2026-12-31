/-
# Strong confluence of general interaction nets with visible loops

**`strong_confluence`** proves that two steps from a well-formed net either
have equal reducts or close in one further step each, for every well-formed
deterministic table. No polarity or non-adjacency hypothesis is required.
Canonical orientation handles self-pairs; a separate self-symmetry premise is
unnecessary for this oriented reduction relation.

**`disjointCommutation`** discharges the complete wiring-and-loop obligation
for every table, using `fire_commute` from `IxCommutation`. `Enabled.residual`
retains every disjoint redex, and `same_pair_reduct` handles coincident pairs.
**`wfStep_diamond`** packages the source-restricted diamond. **`Steps.unique`**
gives both the unique normal form and the exact finishing length;
**`Steps.bound`** bounds every run by any finishing run, and
**`no_infinite_run`** makes weak normalization imply strong normalization.
The older conditional and explicit-diamond interfaces remain available.

Not proved here. Polarized translations, tree-calculus compilation, event
causality, ledgers, and reversibility are later work. Self-rule symmetry under
arbitrary reorientation is not asserted; `Step` uses canonical orientation by
name order. The diamond is therefore a theorem about this named, oriented
relation: invariance of reducts under renaming agents is not proved, and is
false in general for self-rules that are not symmetric under swapping sides.
-/
import TreeCalculus.IxFiring
import TreeCalculus.IxCommutation

namespace TreeCalculus.Ix

/-- The premises of one particular oriented firing. -/
structure Enabled {S : Signature} (N : Net S) (r : Rule S) (a b : Name) : Prop where
  left : N.agents a = some r.left
  right : N.agents b = some r.right
  joined : N.wire (.principal a) = some (.principal b)
  oriented : Oriented r a b

theorem Enabled.active {S : Signature} {N : Net S} {r : Rule S} {a b : Name}
    (h : Enabled N r a b) : ActivePair N a b :=
  ⟨by simp [h.left], by simp [h.right], h.joined⟩

theorem Enabled.step {S : Signature} {T : Table S} {N : Net S} {r : Rule S}
    {a b : Name} (h : Enabled N r a b) (hr : r ∈ T) : Step T N (fire N r a b) :=
  .fire hr h.left h.right h.joined h.oriented

/-- **Two firings of the same unordered pair are identical** for a
deterministic table. This uses canonical orientation, not polarity. -/
theorem same_pair_reduct {S : Signature} {T : Table S} (ht : Deterministic T)
    {N : Net S} {r s : Rule S} {a b c d : Name} (hr : r ∈ T) (hs : s ∈ T)
    (h : Enabled N r a b) (g : Enabled N s c d)
    (he : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    fire N r a b = fire N s c d := by
  rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst c d
    have hl : r.left = s.left := Option.some.inj (h.left.symm.trans g.left)
    have hr' : r.right = s.right := Option.some.inj (h.right.symm.trans g.right)
    have ers := deterministic_unique ht hr hs (.inl ⟨hl, hr'⟩)
    subst s
    rfl
  · subst d c
    have hl : r.left = s.right := Option.some.inj (h.left.symm.trans g.right)
    have hr' : r.right = s.left := Option.some.inj (h.right.symm.trans g.left)
    have ers := deterministic_unique ht hr hs (.inr ⟨hl, hr'⟩)
    subst s
    have hsame : r.left = r.right := hl
    have hab : a.before b = true := h.oriented.resolve_left (by simp [hsame])
    have hba : b.before a = true := g.oriented.resolve_left (by simp [hsame])
    have hf := Name.before_asymm a b hab
    rw [hf] at hba
    cases hba

/-- Four distinct agent names, grouped as two active pairs. -/
def PairApart (a b c d : Name) : Prop := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- **Every disjoint active pair remains enabled after firing**, including
when the pairs have directly adjacent auxiliary ports. -/
theorem Enabled.residual {S : Signature} {N : Net S} (hw : WF N)
    {r s : Rule S} (hr : r.WellFormed) {a b c d : Name}
    (h : Enabled N r a b) (g : Enabled N s c d) (hp : PairApart a b c d) :
    Enabled (fire N r a b) s c d := by
  have hpa := h.active.left
  have hpc := g.active.left
  have hpd := g.active.right
  refine ⟨?_, ?_, ?_, g.oriented⟩
  · rw [fire_agents_old hw hpa hpc (Ne.symm hp.1) (Ne.symm hp.2.2.1)]
    exact g.left
  · rw [fire_agents_old hw hpa hpd (Ne.symm hp.2.1) (Ne.symm hp.2.2.2)]
    exact g.right
  · apply fire_preserves_old_wire hw hr hpa g.joined
    · simpa [Port.owner] using And.intro (Ne.symm hp.1) (Ne.symm hp.2.2.1)
    · simpa [Port.owner] using And.intro (Ne.symm hp.2.1) (Ne.symm hp.2.2.2)

/-- An auxiliary port owned by one of the two agents. -/
def PairAux (a b : Name) (p : Port) : Prop :=
  ∃ n i, (n = a ∨ n = b) ∧ p = .auxiliary n i

/-- No direct auxiliary wire joins the two pairs. Internal wires within either
pair remain allowed, so this condition does not prohibit scalar loops. -/
def NonAdjacent {S : Signature} (N : Net S) (a b c d : Name) : Prop :=
  ∀ p q, PairAux a b p → PairAux c d q → N.wire p ≠ some q

/-- The complete commutation conclusion: each old redex survives,
and firing the two events in either order gives equal nets, including loops. -/
def CommutesAt {S : Signature} (N : Net S) (r s : Rule S) (a b c d : Name) : Prop :=
  Enabled (fire N r a b) s c d ∧ Enabled (fire N s c d) r a b ∧
    fire (fire N r a b) s c d = fire (fire N s c d) r a b

/-- With survival and agent-store commutation proved, the exact
net-commutation obligations are pointwise wiring equality and scalar equality. -/
theorem commutesAt_iff_wiring_loops {S : Signature} {N : Net S} (hw : WF N)
    {r s : Rule S} (hr : r.WellFormed) (hs : s.WellFormed) {a b c d : Name}
    (h : Enabled N r a b) (g : Enabled N s c d) (hp : PairApart a b c d) :
    CommutesAt N r s a b c d ↔
      (∀ p, (fire (fire N r a b) s c d).wire p = (fire (fire N s c d) r a b).wire p) ∧
      (fire (fire N r a b) s c d).loops = (fire (fire N s c d) r a b).loops := by
  constructor
  · intro hc
    exact ⟨fun p => congrArg (fun M => M.wire p) hc.2.2,
      congrArg Net.loops hc.2.2⟩
  · rintro ⟨hwire, hloops⟩
    have hp' : PairApart c d a b :=
      ⟨Ne.symm hp.1, Ne.symm hp.2.2.1, Ne.symm hp.2.1, Ne.symm hp.2.2.2⟩
    refine ⟨h.residual hw hr g hp, g.residual hw hs h hp', ?_⟩
    apply Net.ext'
    · exact fire_agents_commute hw r s h.active.left h.active.right
        g.active.left g.active.right hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    · exact hwire
    · rfl
    · exact hloops

/-- Commutation proposition for arbitrary disjoint active pairs. The net and RHS
invariants are hypotheses; no restrictions on auxiliary adjacency are added. -/
def DisjointCommutation {S : Signature} (T : Table S) : Prop :=
  ∀ (N : Net S) (r s : Rule S) (a b c d : Name),
    WF N → r ∈ T → s ∈ T → r.WellFormed → s.WellFormed →
    Enabled N r a b → Enabled N s c d → PairApart a b c d →
    CommutesAt N r s a b c d

/-- Adjacent-pairs commutation proposition, stated without suppressing direct wires or loops. -/
def AdjacentCommutation {S : Signature} (T : Table S) : Prop :=
  ∀ (N : Net S) (r s : Rule S) (a b c d : Name),
    WF N → r ∈ T → s ∈ T → r.WellFormed → s.WellFormed →
    Enabled N r a b → Enabled N s c d → PairApart a b c d →
    ¬ NonAdjacent N a b c d → CommutesAt N r s a b c d

/-- Non-adjacent-pairs commutation proposition, retaining internal auxiliary wiring. -/
def NonAdjacentCommutation {S : Signature} (T : Table S) : Prop :=
  ∀ (N : Net S) (r s : Rule S) (a b c d : Name),
    WF N → r ∈ T → s ∈ T → r.WellFormed → s.WellFormed →
    Enabled N r a b → Enabled N s c d → PairApart a b c d →
    NonAdjacent N a b c d → CommutesAt N r s a b c d

theorem disjointCommutation_of_cases {S : Signature} {T : Table S}
    (ha : AdjacentCommutation T) (hn : NonAdjacentCommutation T) :
    DisjointCommutation T := by
  intro N r s a b c d hw hr hs hwr hws he hf hp
  by_cases h : NonAdjacent N a b c d
  · exact hn N r s a b c d hw hr hs hwr hws he hf hp h
  · exact ha N r s a b c d hw hr hs hwr hws he hf hp h

/-- **Every table has disjoint commutation.** Only the two selected RHSs
need be well formed, as already required by `DisjointCommutation`. -/
theorem disjointCommutation {S : Signature} (T : Table S) : DisjointCommutation T := by
  intro N r s a b c d hw _ _ hr hs h g hp
  have hp' : PairApart c d a b :=
    ⟨Ne.symm hp.1, Ne.symm hp.2.2.1, Ne.symm hp.2.1, Ne.symm hp.2.2.2⟩
  exact ⟨h.residual hw hr g hp, g.residual hw hs h hp',
    fire_commute hw hr hs h.left h.right g.left g.right h.joined g.joined
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩

/-- Direct auxiliary adjacency does not obstruct commutation. -/
theorem adjacentCommutation {S : Signature} (T : Table S) : AdjacentCommutation T := by
  intro N r s a b c d hw hr hs hwr hws h g hp _
  exact disjointCommutation T N r s a b c d hw hr hs hwr hws h g hp

/-- Non-adjacent firings commute, with internal cycles and loops retained. -/
theorem nonAdjacentCommutation {S : Signature} (T : Table S) : NonAdjacentCommutation T := by
  intro N r s a b c d hw hr hs hwr hws h g hp _
  exact disjointCommutation T N r s a b c d hw hr hs hwr hws h g hp

/-- A disjoint-commutation proof suffices for the diamond at every well-formed
net. This theorem does not discharge that hypothesis. -/
theorem diamond_of_disjointCommutation {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) (hc : DisjointCommutation T)
    {N A B : Net S} (hw : WF N) (hA : Step T N A) (hB : Step T N B) :
    A = B ∨ ∃ C, Step T A C ∧ Step T B C := by
  cases hA with
  | @fire r a b hr hal har haj hao =>
    cases hB with
    | @fire s c d hs hbl hbr hbj hbo =>
      have he : Enabled N r a b := ⟨hal, har, haj, hao⟩
      have hf : Enabled N s c d := ⟨hbl, hbr, hbj, hbo⟩
      by_cases hp : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      · exact .inl (same_pair_reduct hd hr hs he hf hp)
      · have apart := he.active.disjoint hw.wiring hf.active hp
        obtain ⟨he', hf', eq⟩ := hc N r s a b c d hw hr hs (ht r hr) (ht s hs) he hf apart
        refine .inr ⟨fire (fire N r a b) s c d, he'.step hs, ?_⟩
        rw [eq]
        exact hf'.step hr

/-- Preservation proposition, discharged by `invariantPreservation` for a
well-formed table. It is not part of the definition of a step. -/
def InvariantPreservation {S : Signature} (T : Table S) : Prop :=
  ∀ {N M : Net S}, WF N → Step T N M → WF M

/-- Checked rule tables preserve all net invariants. -/
theorem invariantPreservation {S : Signature} {T : Table S} (ht : WellFormed T) :
    InvariantPreservation T := fun hw hs => hs.wf ht hw

/-- Restrict sources to well-formed nets without changing `Step`. -/
def WfStep {S : Signature} (T : Table S) (N M : Net S) : Prop := WF N ∧ Step T N M

/-- A commutation proof yields a global diamond for the
source-restricted relation. Malformed nets are not assumed confluent. -/
theorem wfStep_diamond_of_commutation {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) (hc : DisjointCommutation T) :
    Ars.Diamond (WfStep T) := by
  intro N A B hA hB
  rcases diamond_of_disjointCommutation ht hd hc hA.1 hA.2 hB.2 with he | ⟨C, hAC, hBC⟩
  · exact .inl he
  · exact .inr ⟨C, ⟨hA.2.wf ht hA.1, hAC⟩, ⟨hB.2.wf ht hB.1, hBC⟩⟩

/-- Lift an actual run from a well-formed net to the restricted relation. -/
theorem Steps.to_wfStep {S : Signature} {T : Table S} (ht : WellFormed T)
    {N M : Net S} {n : Nat} (h : Steps T N n M) (hw : WF N) :
    Ars.Run (WfStep T) N n M := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step ⟨hw, s⟩ (ih (s.wf ht hw))

/-- Forget the source invariant of a restricted run. -/
theorem Steps.of_wfStep {S : Signature} {T : Table S} {N M : Net S} {n : Nat}
    (h : Ars.Run (WfStep T) N n M) : Steps T N n M := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step s.2 ih

/-- A finishing run bounds every run from the same well-formed source,
conditional only on the disjoint-commutation proposition. -/
theorem Steps.bound_of_commutation {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) (hc : DisjointCommutation T)
    {N F C : Net S} {n k : Nat} (hw : WF N)
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k C) :
    k ≤ n ∧ Steps T C (n - k) F := by
  have hf' : Ars.Normal (WfStep T) F := fun M hs => hf M hs.2
  obtain ⟨hk, hcf⟩ := Ars.Run.bound (wfStep_diamond_of_commutation ht hd hc)
    (h.to_wfStep ht hw) hf' (g.to_wfStep ht hw)
  exact ⟨hk, Steps.of_wfStep hcf⟩

/-- Normal forms and finishing lengths are unique from a well-formed source,
conditional on the explicit disjoint-commutation proposition. -/
theorem Steps.unique_of_commutation {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) (hc : DisjointCommutation T)
    {N F G : Net S} {n k : Nat} (hw : WF N)
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k G) (hg : Normal T G) :
    k = n ∧ G = F := by
  exact Ars.Run.unique (wfStep_diamond_of_commutation ht hd hc) (h.to_wfStep ht hw)
    (fun M hs => hf M hs.2) (g.to_wfStep ht hw) (fun M hs => hg M hs.2)

/-- A finishing run precludes infinite reduction from a well-formed source,
conditional on the explicit disjoint-commutation proposition. -/
theorem no_infinite_run_of_commutation {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) (hc : DisjointCommutation T)
    {N F : Net S} {n : Nat} (hw : WF N) (h : Steps T N n F) (hf : Normal T F) :
    ¬ ∃ s : Nat → Net S, s 0 = N ∧ ∀ i, Step T (s i) (s (i + 1)) := by
  rintro ⟨s, hs, hstep⟩
  have allwf : ∀ i, WF (s i) := by
    intro i
    induction i with
    | zero => simpa [hs] using hw
    | succ i ih => exact (hstep i).wf ht ih
  apply Ars.no_infinite_run (wfStep_diamond_of_commutation ht hd hc) (h.to_wfStep ht hw)
    (fun M hM => hf M hM.2)
  exact ⟨s, hs, fun i => ⟨allwf i, hstep i⟩⟩

/-- **The one-step diamond on well-formed sources**, for checked deterministic
tables, including arbitrary auxiliary adjacency and all closed-loop scalars. -/
theorem strong_confluence {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N A B : Net S} (hw : WF N) (hA : Step T N A) (hB : Step T N B) :
    A = B ∨ ∃ C, Step T A C ∧ Step T B C :=
  diamond_of_disjointCommutation ht hd (disjointCommutation T) hw hA hB

/-- The unrestricted diamond for the relation whose sources carry `WF`. -/
theorem wfStep_diamond {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T) : Ars.Diamond (WfStep T) :=
  wfStep_diamond_of_commutation ht hd (disjointCommutation T)

/-- **A finishing run bounds every run**, leaving exactly the remaining
number of steps to the same normal form. -/
theorem Steps.bound {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N F C : Net S} {n k : Nat} (hw : WF N)
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k C) :
    k ≤ n ∧ Steps T C (n - k) F :=
  Steps.bound_of_commutation ht hd (disjointCommutation T) hw h hf g

/-- **The normal form and finishing length are unique** from every
well-formed source of a checked deterministic table. -/
theorem Steps.unique {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N F G : Net S} {n k : Nat} (hw : WF N)
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k G) (hg : Normal T G) :
    k = n ∧ G = F :=
  Steps.unique_of_commutation ht hd (disjointCommutation T) hw h hf g hg

/-- Finishing runs have the same interaction count in every reduction order. -/
theorem Steps.equal_lengths {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N F G : Net S} {n k : Nat} (hw : WF N)
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k G) (hg : Normal T G) :
    k = n := (Steps.unique ht hd hw h hf g hg).1

/-- **Weak normalization implies strong normalization** for well-formed nets
of any checked deterministic table. -/
theorem no_infinite_run {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N F : Net S} {n : Nat} (hw : WF N) (h : Steps T N n F) (hf : Normal T F) :
    ¬ ∃ s : Nat → Net S, s 0 = N ∧ ∀ i, Step T (s i) (s (i + 1)) :=
  no_infinite_run_of_commutation ht hd (disjointCommutation T) hw h hf

/-- Net specialization of the abstract bound, conditional on a global diamond. -/
theorem Steps.bound_of_diamond {S : Signature} {T : Table S}
    (hd : Ars.Diamond (Step T)) {N F C : Net S} {n k : Nat}
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k C) :
    k ≤ n ∧ Steps T C (n - k) F := Ars.Run.bound hd h hf g

/-- Net specialization of normal-form and exact-length uniqueness. -/
theorem Steps.unique_of_diamond {S : Signature} {T : Table S}
    (hd : Ars.Diamond (Step T)) {N F G : Net S} {n k : Nat}
    (h : Steps T N n F) (hf : Normal T F) (g : Steps T N k G) (hg : Normal T G) :
    k = n ∧ G = F := Ars.Run.unique hd h hf g hg

end TreeCalculus.Ix
