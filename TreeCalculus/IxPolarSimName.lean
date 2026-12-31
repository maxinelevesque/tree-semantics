/-
# A structural naming relation for textual and port-graph nets

`TextAgent` distinguishes duplicator names, eraser names and constructor
occurrences (root plus syntax path). `AgentNaming` assigns distinct tidy Ix
names to live textual agents. **`R`** requires exact agreement of agent kinds
and every wire with these named occurrences, a sink-only output interface,
and zero scalar loops. It does not assume any simulation property.
**`R.invariant`** derives port polarity from textual validity and the actual
structural wire correspondence; **`R.tidy`** derives name tidiness.

Not proved here. Existence of a representative for every `Fragment`, exact
port coverage and wire involution of representatives, and forward/backward
simulation of the six interactions remain separate proof obligations.
-/
import TreeCalculus.IxPolarSimFragment
import TreeCalculus.IxPolarNets
import TreeCalculus.IxPolarMap

namespace TreeCalculus.Ix.Polar

/-- Constructors are named by occurrence, and the two consumer stores are distinct. -/
inductive TextAgent where
  | dup : INet.Name → TextAgent
  | era : INet.Name → TextAgent
  | cons : TextRoot → List Bool → TextAgent
  deriving DecidableEq

/-- The optional wire at a textual root, before descending into its syntax. -/
def rootWire (N : INet.Net) : TextRoot → Option INet.W
  | .dup n => N.dup n
  | .era n => N.era n
  | .output i => N.out[i]?

/-- Descend along constructor-child positions. Ports and leaves have no children. -/
def atPosition (w : INet.W) : List Bool → Option INet.W
  | [] => some w
  | b :: bs => (w.child b).bind (fun v => atPosition v bs)

/-- A syntax occurrence retains its root and its entire child path. -/
def Occurrence (N : INet.Net) (r : TextRoot) (pos : List Bool) (w : INet.W) : Prop :=
  ∃ v, rootWire N r = some v ∧ atPosition v pos = some w

/-- Ports do not name constructors; only the three constructor heads do. -/
def headKind : INet.W → Option NetsKind
  | .leaf => some .leaf
  | .stem _ => some .stem
  | .fork _ _ => some .fork
  | .port _ _ => none

/-- The live textual agent kinds, independently of any choice of Ix names. -/
def TextKind (N : INet.Net) : TextAgent → NetsKind → Prop
  | .dup n, k => (N.dup n).isSome ∧ k = .delta
  | .era n, k => (N.era n).isSome ∧ k = .epsilon
  | .cons r pos, k => ∃ w, Occurrence N r pos w ∧ headKind w = some k

/-- Names are injective on live agents and form an ancestry antichain.
No step correspondence or graph well-formedness is included in this data. -/
structure AgentNaming (N : INet.Net) where
  name : TextAgent → Name
  injective : ∀ a b k l, TextKind N a k → TextKind N b l → name a = name b → a = b
  tidy : ∀ a b k l, TextKind N a k → TextKind N b l →
    name a ∈ (name b).ancestors → name a = name b

/-- A constructor principal or a live duplicator's selected auxiliary output. -/
def producerPort (ν : TextAgent → Name) (r : TextRoot) (pos : List Bool) : INet.W → Port
  | .port n b => .auxiliary (ν (.dup n)) (if b then 1 else 0)
  | _ => .principal (ν (.cons r pos))

/-- Consumers of occurrences: named root principals, output sinks, or the
ordered auxiliary of the parent constructor. The child premise prevents
out-of-arity auxiliary indices. -/
inductive SinkAt (N : INet.Net) (ν : TextAgent → Name) : TextRoot → List Bool → Port → Prop where
  | dup (n : INet.Name) : (N.dup n).isSome →
      SinkAt N ν (.dup n) [] (.principal (ν (.dup n)))
  | era (n : INet.Name) : (N.era n).isSome →
      SinkAt N ν (.era n) [] (.principal (ν (.era n)))
  | output (i : Nat) : i < N.out.length → SinkAt N ν (.output i) [] (.free i)
  | child {r : TextRoot} {pos : List Bool} {t w : INet.W} (b : Bool) :
      Occurrence N r pos t → t.child b = some w →
      SinkAt N ν r (pos ++ [b]) (.auxiliary (ν (.cons r pos)) (if b then 1 else 0))

/-- One directed textual wire, from its producer to its consumer. -/
def TextEdge (N : INet.Net) (ν : TextAgent → Name) (p q : Port) : Prop :=
  ∃ r pos w, Occurrence N r pos w ∧ SinkAt N ν r pos q ∧ producerPort ν r pos w = p

/-- Exact structural agreement, up to a naming of every live textual agent.
There are no extra agents, extra wires, free input ports or scalar loops.
The representation does not contain forward/backward simulation hypotheses. -/
structure R (N : INet.Net) (M : Net netsSignature) : Prop where
  fragment : Fragment N
  named : ∃ ν : AgentNaming N,
    (∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a) ∧
    (∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p) ∧
    M.interface = N.out.length ∧ M.loops = 0

private theorem free_atPosition {P : INet.Name → Prop} {v w : INet.W}
    (pos : List Bool) (hv : v.Free P) (hp : atPosition v pos = some w) : w.Free P := by
  induction pos generalizing v with
  | nil => have he : v = w := Option.some.inj hp; exact he ▸ hv
  | cons b bs ih =>
    obtain ⟨u, hu, hup⟩ := Option.bind_eq_some_iff.mp hp
    exact ih (INet.W.free_child hv hu) hup

/-- Validity holds at every constructor or port occurrence, not only roots. -/
theorem occurrence_free {N : INet.Net} (hv : INet.Valid N)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    w.Free (fun m => N.dup m = none) := by
  obtain ⟨v, hr, hp⟩ := ho
  have hf : v.Free (fun m => N.dup m = none) := by
    cases r with
    | dup n => exact hv.1 n v hr
    | era n => exact hv.2.1 n v hr
    | output i => exact hv.2.2 v (List.mem_of_getElem? hr)
  exact free_atPosition pos hf hp

private theorem producer_color {N : INet.Net} {M : Net netsSignature}
    (hv : INet.Valid N) (ν : TextAgent → Name)
    (ha : ∀ x k, TextKind N x k → M.agents (ν x) = some k)
    {r : TextRoot} {pos : List Bool} {w : INet.W} (ho : Occurrence N r pos w) :
    netColor netsAssignment (fun _ => false) M (producerPort ν r pos w) = true := by
  cases w with
  | leaf =>
    have he := ha (.cons r pos) .leaf ⟨.leaf, ho, rfl⟩
    simp [producerPort, netColor, he, netsAssignment] <;> rfl
  | stem v =>
    have he := ha (.cons r pos) .stem ⟨.stem v, ho, rfl⟩
    simp [producerPort, netColor, he, netsAssignment] <;> rfl
  | fork u v =>
    have he := ha (.cons r pos) .fork ⟨.fork u v, ho, rfl⟩
    simp [producerPort, netColor, he, netsAssignment] <;> rfl
  | port n b =>
    have hf := occurrence_free hv ho
    have hp : (N.dup n).isSome := by
      cases hn : N.dup n with
      | none => exact False.elim (hf hn)
      | some v => rfl
    have he := ha (.dup n) .delta ⟨hp, rfl⟩
    simp [producerPort, netColor, he, netsAssignment] <;> rfl

private theorem sink_color {N : INet.Net} {M : Net netsSignature}
    (ν : TextAgent → Name)
    (ha : ∀ x k, TextKind N x k → M.agents (ν x) = some k)
    {r : TextRoot} {pos : List Bool} {p : Port} (hs : SinkAt N ν r pos p) :
    netColor netsAssignment (fun _ => false) M p = false := by
  cases hs with
  | dup n hn => simp [netColor, ha (.dup n) .delta ⟨hn, rfl⟩, netsAssignment] <;> rfl
  | era n hn => simp [netColor, ha (.era n) .epsilon ⟨hn, rfl⟩, netsAssignment] <;> rfl
  | output _ _ => rfl
  | @child r pos t w b ho hc =>
    have he : ∃ k, headKind t = some k ∧ netsAssignment.auxiliary k (if b then 1 else 0) = false := by
      cases t <;> cases b <;> simp [INet.W.child] at hc
      · exact ⟨.stem, rfl, rfl⟩
      · exact ⟨.fork, rfl, rfl⟩
      · exact ⟨.fork, rfl, rfl⟩
    obtain ⟨k, hk, hcolor⟩ := he
    have hm := ha (.cons r pos) k ⟨t, ho, hk⟩
    simp only [netColor, hm]
    change netsAssignment.auxiliary k (if b then 1 else 0) = false
    exact hcolor

/-- Structural representatives have exactly the expected source/sink polarity. -/
theorem R.invariant {N : INet.Net} {M : Net netsSignature} (h : R N M) :
    Invariant netsAssignment (fun _ => false) M := by
  obtain ⟨ν, ha, hw, _⟩ := h.named
  have hagent : ∀ x k, TextKind N x k → M.agents (ν.name x) = some k :=
    fun x k hx => (ha _ _).2 ⟨x, hx, rfl⟩
  have hedge : ∀ p q, TextEdge N ν.name p q →
      netColor netsAssignment (fun _ => false) M p ≠
        netColor netsAssignment (fun _ => false) M q := by
    rintro p q ⟨r, pos, w, ho, hs, rfl⟩
    rw [producer_color h.fragment.valid ν.name hagent ho, sink_color ν.name hagent hs]
    decide
  intro p q hpq
  rcases (hw p q).1 hpq with he | he
  · exact hedge p q he
  · exact Ne.symm (hedge q p he)

/-- The naming discipline entails the W1 ancestry invariant on live names. -/
theorem R.tidy {N : INet.Net} {M : Net netsSignature} (h : R N M) : Tidy M := by
  obtain ⟨ν, ha, _⟩ := h.named
  intro a b hap hbp hab
  cases hea : M.agents a with
  | none => simp [hea] at hap
  | some k =>
    cases heb : M.agents b with
    | none => simp [heb] at hbp
    | some l =>
      obtain ⟨x, hx, ex⟩ := (ha a k).1 hea
      obtain ⟨y, hy, ey⟩ := (ha b l).1 heb
      subst a b
      exact ν.tidy x y k l hx hy hab

end TreeCalculus.Ix.Polar
