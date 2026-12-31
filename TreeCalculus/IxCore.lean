/-
# General port-graph interaction nets with canonical names

`Signature`, `Name`, `Port`, and **`Net`** describe finite-agent nets with
free interfaces, partial-involution wiring, and counted scalar loops. `WF`
requires exact port coverage, finite agent support, and an ancestry antichain.
**`WF.fresh`** makes canonical creation names unused; `Name.before_total` and
`Name.before_asymm` give a unique orientation of different names.
**`ActivePair.disjoint`** says distinct unordered active pairs share no agent.

`Rhs` and `Rule` are finite descriptions. **`fire`** removes two agents,
inserts cells named `made a b k`, and eliminates auxiliary interface sockets
in left-then-right order. `Step` fixes heterogeneous orientation by the rule
and self-rule orientation by name order. `Steps` records exact run lengths.

Not proved here. `IxFiring` proves full `WF` preservation and `IxWirePerm`
proves independence of the join enumeration. `IxCommutation` proves disjoint
net commutation and `IxConfluence` the diamond for well-formed, deterministic
tables on well-formed nets, with no polarity hypothesis. Polarized translation,
tree-calculus tables, event causality, ledgers, and reversibility are later work.
Because a same-kind pair is oriented by name order, results are not claimed to
be invariant under renaming agents: for a self-rule that is not symmetric under
swapping its two sides, exchanging the two names can change the reduct. Renaming
equivariance is not proved here and needs symmetric self-rules (`IxTable`).
-/
import TreeCalculus.IxWire
import TreeCalculus.IxArs

namespace TreeCalculus.Ix

/-- Agent kinds, their number of auxiliary ports, and decidable kind equality. -/
structure Signature where
  Kind : Type
  arity : Kind → Nat
  kindDecEq : DecidableEq Kind

instance (S : Signature) : DecidableEq S.Kind := S.kindDecEq

/-- Initial agents have base names; creations remember the oriented event and
the index in its right-hand side. No global counter is used. -/
inductive Name where
  | base : Nat → Name
  | made : Name → Name → Nat → Name
  deriving DecidableEq, Repr

namespace Name

/-- A structural size, used to exclude a name from its proper descendants. -/
def weight : Name → Nat
  | .base _ => 1
  | .made a b _ => weight a + weight b + 1

/-- All subnames, including the name itself. Multiplicities do not matter. -/
def ancestors : Name → List Name
  | .base i => [.base i]
  | .made a b k => .made a b k :: (ancestors a ++ ancestors b)

theorem self_mem_ancestors (a : Name) : a ∈ ancestors a := by
  cases a <;> simp [ancestors]

theorem left_mem_ancestors (a b : Name) (k : Nat) : a ∈ ancestors (.made a b k) := by
  simp [ancestors, self_mem_ancestors]

theorem ne_made_left (a b : Name) (k : Nat) : a ≠ .made a b k := by
  intro h
  have hw := congrArg weight h
  simp only [weight] at hw
  omega

/-- Lexicographic order on finite name trees, used only to orient self-pairs. -/
def before : Name → Name → Bool
  | .base i, .base j => decide (i < j)
  | .base _, .made _ _ _ => true
  | .made _ _ _, .base _ => false
  | .made a b k, .made c d l =>
    if a = c then (if b = d then decide (k < l) else before b d) else before a c

/-- The canonical name orientation cannot select both directions. -/
theorem before_asymm : ∀ a b : Name, a.before b = true → b.before a = false
  | .base i, .base j, h => by
    simp only [before, decide_eq_true_eq] at h
    simp only [before, decide_eq_false_iff_not]
    omega
  | .base _, .made _ _ _, _ => rfl
  | .made _ _ _, .base _, h => by cases h
  | .made a b k, .made c d l, h => by
    by_cases hac : a = c
    · subst c
      by_cases hbd : b = d
      · subst d
        simp only [before, ite_true, decide_eq_true_eq] at h
        simp only [before, ite_true, decide_eq_false_iff_not]
        omega
      · have h' : b.before d = true := by simpa [before, hbd] using h
        simpa [before, hbd, Ne.symm hbd] using before_asymm b d h'
    · have h' : a.before c = true := by simpa [before, hac] using h
      simpa [before, hac, Ne.symm hac] using before_asymm a c h'

/-- Every pair of different names has a canonical orientation. In particular,
self-rules are not disabled by an incomplete name comparison. -/
theorem before_total : ∀ a b : Name, a ≠ b → a.before b = true ∨ b.before a = true
  | .base i, .base j, h => by
    have hij : i ≠ j := by intro e; subst j; exact h rfl
    simp only [before, decide_eq_true_eq]
    omega
  | .base _, .made _ _ _, _ => .inl rfl
  | .made _ _ _, .base _, _ => .inr rfl
  | .made a b k, .made c d l, h => by
    by_cases hac : a = c
    · subst c
      by_cases hbd : b = d
      · subst d
        have hkl : k ≠ l := by intro e; subst l; exact h rfl
        simp only [before, ite_true, decide_eq_true_eq]
        omega
      · simpa [before, hbd, Ne.symm hbd] using before_total b d hbd
    · simpa [before, hac, Ne.symm hac] using before_total a c hac

end Name

/-- Principal ports, numbered auxiliary ports, and numbered free ports. -/
inductive Port where
  | principal : Name → Port
  | auxiliary : Name → Nat → Port
  | free : Nat → Port
  deriving DecidableEq, Repr

/-- Local slot zero is principal; slot `i+1` is auxiliary port `i`. -/
def Port.cell (n : Name) : Nat → Port
  | 0 => .principal n
  | i + 1 => .auxiliary n i

def Port.owner : Port → Option Name
  | .principal n => some n
  | .auxiliary n _ => some n
  | .free _ => none

/-- Function stores make equality independent of enumeration or insertion order.
Finiteness is an invariant, rather than an additional list field in the net. -/
structure Net (S : Signature) where
  agents : Name → Option S.Kind
  wire : Wire Port
  interface : Nat
  loops : Nat

/-- Extensional equality includes the scalar loop count. -/
theorem Net.ext' {S : Signature} {N M : Net S}
    (ha : ∀ n, N.agents n = M.agents n) (hw : ∀ p, N.wire p = M.wire p)
    (hi : N.interface = M.interface) (hl : N.loops = M.loops) : N = M := by
  cases N; cases M
  simp only at ha hw hi hl
  have ea := funext ha
  have ew := funext hw
  subst ea ew hi hl
  rfl

/-- Exactly the ports that must be wired; out-of-arity auxiliary ports are absent. -/
def HasPort {S : Signature} (N : Net S) : Port → Prop
  | .principal n => (N.agents n).isSome
  | .auxiliary n i => ∃ α, N.agents n = some α ∧ i < S.arity α
  | .free i => i < N.interface

/-- Present names form an antichain for ancestry, including both parents. -/
def Tidy {S : Signature} (N : Net S) : Prop :=
  ∀ a b, (N.agents a).isSome → (N.agents b).isSome → a ∈ b.ancestors → a = b

/-- Finiteness, involution, exact port coverage, and freshness discipline.
No restriction is imposed on auxiliary adjacency, cycles, or polarity. -/
structure WF {S : Signature} (N : Net S) : Prop where
  finite : ∃ names : List Name, ∀ a, (N.agents a).isSome ↔ a ∈ names
  wiring : Wire.Valid N.wire
  coverage : ∀ p, (N.wire p).isSome ↔ HasPort N p
  tidy : Tidy N

/-- **A creation name is fresh** whenever its first parent is present. -/
theorem WF.fresh {S : Signature} {N : Net S} (h : WF N)
    {a b : Name} (ha : (N.agents a).isSome) (k : Nat) :
    N.agents (.made a b k) = none := by
  cases he : N.agents (.made a b k) with
  | none => rfl
  | some α =>
    have hab := h.tidy a (.made a b k) ha (by simp [he])
      (Name.left_mem_ancestors a b k)
    exact False.elim (Name.ne_made_left a b k hab)

/-- A present pair joined at its two principal ports. -/
structure ActivePair {S : Signature} (N : Net S) (a b : Name) : Prop where
  left : (N.agents a).isSome
  right : (N.agents b).isSome
  joined : N.wire (.principal a) = some (.principal b)

theorem ActivePair.ne {S : Signature} {N : Net S} (hw : Wire.Valid N.wire)
    {a b : Name} (h : ActivePair N a b) : a ≠ b := by
  intro e
  subst b
  exact hw.no_fixed h.joined

theorem ActivePair.reverse {S : Signature} {N : Net S} (hw : Wire.Valid N.wire)
    {a b : Name} (h : ActivePair N a b) : ActivePair N b a :=
  ⟨h.right, h.left, hw.reverse h.joined⟩

/-- Principal functionality: a shared first agent forces a shared second agent. -/
theorem ActivePair.partner_unique {S : Signature} {N : Net S} {a b c : Name}
    (h : ActivePair N a b) (g : ActivePair N a c) : b = c := by
  have he : some (Port.principal b) = some (Port.principal c) := h.joined.symm.trans g.joined
  cases he
  rfl

/-- **Distinct unordered active pairs are disjoint**, even when auxiliaries
of the pairs are directly wired to one another. -/
theorem ActivePair.disjoint {S : Signature} {N : Net S} (hw : Wire.Valid N.wire)
    {a b c d : Name} (h : ActivePair N a b) (g : ActivePair N c d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e; subst c
    exact hne (.inl ⟨rfl, h.partner_unique g⟩)
  · intro e; subst d
    exact hne (.inr ⟨rfl, h.partner_unique (g.reverse hw)⟩)
  · intro e; subst c
    exact hne (.inr ⟨(h.reverse hw).partner_unique g, rfl⟩)
  · intro e; subst d
    exact hne (.inl ⟨(h.reverse hw).partner_unique (g.reverse hw), rfl⟩)

/-- Rule-local ports. Cell slot zero is principal; boundary slots list the
left agent's auxiliaries followed by the right agent's auxiliaries. -/
inductive RPort where
  | cell : Nat → Nat → RPort
  | boundary : Nat → RPort
  deriving DecidableEq, Repr

/-- Lookup in a finite undirected wire list. Well-formedness will require
every valid endpoint to occur exactly once. -/
def wireOf {P : Type} [DecidableEq P] : List (P × P) → Wire P
  | [] => fun _ => none
  | (a, b) :: rest => fun p =>
    if p = a then some b else if p = b then some a else wireOf rest p

/-- The endpoints of a finite wire description, retaining multiplicity. -/
def wireEnds {P : Type} : List (P × P) → List P
  | [] => []
  | (a, b) :: rest => a :: b :: wireEnds rest

/-- A finite rule body, including any port-free closed loops in that body. -/
structure Rhs (S : Signature) where
  kinds : List S.Kind
  links : List (RPort × RPort)
  loops : Nat := 0
  deriving DecidableEq

/-- Ordered kinds fix the orientation of heterogenous pairs. `mirror` supplies
the finite cell renaming witnessing self-rule symmetry; it is checked in IxTable. -/
structure Rule (S : Signature) where
  left : S.Kind
  right : S.Kind
  rhs : Rhs S
  mirror : List Nat := []
  deriving DecidableEq

abbrev Table (S : Signature) := List (Rule S)

/-- Temporary sockets distinguish the rule's interface from the old net's. -/
inductive Socket where
  | port : Port → Socket
  | boundary : Nat → Socket
  deriving DecidableEq

def Rule.embed {S : Signature} (_r : Rule S) (a b : Name) : RPort → Socket
  | .cell k j => .port (Port.cell (.made a b k) j)
  | .boundary i => .boundary i

/-- Decode precisely the newly created cell names. -/
def createdIndex (a b : Name) : Name → Option Nat
  | .base _ => none
  | .made c d k => if c = a ∧ d = b then some k else none

def createdPort (a b : Name) : Port → Option RPort
  | .principal n => (createdIndex a b n).map (fun k => .cell k 0)
  | .auxiliary n i => (createdIndex a b n).map (fun k => .cell k (i + 1))
  | .free _ => none

/-- The disjoint union of old wiring and the renamed rule body. On well-formed
input freshness ensures that the new-name branch cannot hide an old port. -/
def initialWire {S : Signature} (N : Net S) (r : Rule S) (a b : Name) : Wire Socket
  | .boundary i => ((wireOf r.rhs.links) (.boundary i)).map (r.embed a b)
  | .port p =>
    match createdPort a b p with
    | some q => ((wireOf r.rhs.links) q).map (r.embed a b)
    | none => (N.wire p).map Socket.port

/-- Decode a boundary index as the corresponding old auxiliary port. -/
def Rule.oldAux {S : Signature} (r : Rule S) (a b : Name) (i : Nat) : Port :=
  if i < S.arity r.left then .auxiliary a i
  else .auxiliary b (i - S.arity r.left)

/-- One old auxiliary port and one RHS slot are eliminated for each slot,
in left-then-right boundary order. -/
def Rule.joins {S : Signature} (r : Rule S) (a b : Name) : List (Socket × Socket) :=
  (List.range (S.arity r.left + S.arity r.right)).map fun i =>
    (.port (r.oldAux a b i), .boundary i)

/-- Remove the pair, insert its canonical creations, and reconnect all boundary
wires. The surgery count includes loops formed by old auxiliary-to-auxiliary
wires, including chains traversing several slots. -/
def fire {S : Signature} (N : Net S) (r : Rule S) (a b : Name) : Net S :=
  let glued := Wire.compose (initialWire N r a b) (r.joins a b)
  { agents := fun n =>
      if n = a ∨ n = b then none else
      match createdIndex a b n with
      | some k => r.rhs.kinds[k]?
      | none => N.agents n
    wire := fun p =>
      if p.owner = some a ∨ p.owner = some b then none else
      match glued.1 (.port p) with
      | some (.port q) => some q
      | _ => none
    interface := N.interface
    loops := N.loops + r.rhs.loops + glued.2 }

/-- Rule orientation: the rule fixes different-kind pairs, and name order
selects one orientation of same-kind pairs. -/
def Oriented {S : Signature} (r : Rule S) (a b : Name) : Prop :=
  r.left ≠ r.right ∨ a.before b = true

/-- Fire one covered principal pair. This relation imposes no well-formedness
postcondition: preservation must be proved, not assumed in the definition. -/
inductive Step {S : Signature} (T : Table S) : Net S → Net S → Prop where
  | fire {N : Net S} {r : Rule S} {a b : Name} :
      r ∈ T → N.agents a = some r.left → N.agents b = some r.right →
      N.wire (.principal a) = some (.principal b) → Oriented r a b →
      Step T N (Ix.fire N r a b)

/-- Exact-length net runs. -/
abbrev Steps {S : Signature} (T : Table S) := Ars.Run (Step T)

/-- Irreducibility includes active pairs for which the table has no rule. -/
abbrev Normal {S : Signature} (T : Table S) := Ars.Normal (Step T)

theorem Step.active {S : Signature} {T : Table S} {N M : Net S} (h : Step T N M) :
    ∃ a b, ActivePair N a b := by
  cases h with
  | fire _ ha hb hw _ => exact ⟨_, _, ⟨by simp [ha], by simp [hb], hw⟩⟩

end TreeCalculus.Ix
