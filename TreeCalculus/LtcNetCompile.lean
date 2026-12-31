/-
# Open syntax compilation and finite net certificates for LTC

**`compile`** translates LTC syntax to W1 nets: every literal node is a leaf
producer, and every application is an application consumer. **`compilePattern`**
leaves one free port per pattern variable and one result port. It is intended
for left-linear patterns; repeated RHS variables require explicit duplicators.
**`Graph.wf`** turns a finite socket certificate into W1 well-formedness, and
**`equal_of_checks`** compares a supported well-formed net with a finite graph.

The source rules are LTC V5 [disp], `disp-ic.md` §3.1, disp commit `26e2509`
(Python prototypes only). This compiler and its graph representation are our
own. Consumers block on pending results, so unrestricted contextual rewriting
is not the claimed operational semantics.

Not proved here. Well-formedness of compilation for every closed term, a
readback theorem for arbitrary regions, and strict evaluation soundness are
not established. Finite local certificates are supplied separately.
-/
import TreeCalculus.LtcNet
import TreeCalculus.LtcCore

namespace TreeCalculus.Ltc.Interaction

/-- Finite agent lookup, with the first occurrence taking precedence. -/
def lookup : List (Ix.Name × Kind) → Ix.Name → Option Kind
  | [], _ => none
  | (a, k) :: cs, n => if n = a then some k else lookup cs n

/-- A finite named graph description. Result port is free 0. -/
structure Graph where
  cells : List (Ix.Name × Kind)
  links : List (Ix.Port × Ix.Port)
  interface : Nat
  loops : Nat := 0

/-- Interpret a finite graph as the W1 function-store net. -/
def Graph.net (g : Graph) : Ix.Net signature :=
  ⟨lookup g.cells, Ix.wireOf g.links, g.interface, g.loops⟩

/-- A finite set containing every present agent. -/
def Supported (N : Ix.Net signature) (ns : List Ix.Name) : Prop :=
  ∀ a, (N.agents a).isSome → a ∈ ns

/-- Lookup cannot invent an agent name. -/
theorem lookup_support (cs : List (Ix.Name × Kind)) (n : Ix.Name)
    (h : (lookup cs n).isSome) : n ∈ cs.map Prod.fst := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    rcases c with ⟨a, k⟩
    by_cases he : n = a
    · simp [he]
    · have hh : (lookup cs n).isSome := by simpa [lookup, he] using h
      exact List.mem_cons_of_mem _ (ih hh)

/-- Listed names really are present, even if the description repeats a name. -/
theorem lookup_present (cs : List (Ix.Name × Kind)) (n : Ix.Name)
    (hn : n ∈ cs.map Prod.fst) : (lookup cs n).isSome := by
  induction cs with
  | nil => cases hn
  | cons c cs ih =>
    rcases c with ⟨a, k⟩
    simp only [List.map_cons, List.mem_cons] at hn
    by_cases he : n = a
    · simp [lookup, he]
    · simpa [lookup, he] using ih (hn.resolve_left he)

/-- Every finite graph has its listed support. -/
theorem Graph.supported (g : Graph) : Supported g.net (g.cells.map Prod.fst) :=
  fun n h => lookup_support g.cells n h

/-- Candidate ports include all five possible cell slots and the free interface. -/
def candidates (ns : List Ix.Name) (i : Nat) : List Ix.Port :=
  ns.flatMap (fun n => (List.range 5).map (Ix.Port.cell n)) ++
    (List.range i).map Ix.Port.free

/-- A computable version of exact port presence. -/
def present (N : Ix.Net signature) : Ix.Port → Bool
  | .principal n => (N.agents n).isSome
  | .auxiliary n i => match N.agents n with
    | none => false
    | some k => decide (i < signature.arity k)
  | .free i => decide (i < N.interface)

/-- The finite check uses precisely W1's port predicate. -/
theorem present_iff (N : Ix.Net signature) (p : Ix.Port) :
    present N p = true ↔ Ix.HasPort N p := by
  cases p with
  | principal n => rfl
  | free i => simp [present, Ix.HasPort]
  | auxiliary n i =>
    cases he : N.agents n <;> simp [present, Ix.HasPort, he]

/-- All arities in this signature are at most four. -/
theorem arity_le_four (k : Kind) : signature.arity k ≤ 4 := by cases k <;> decide

/-- Finite support bounds all ports of a net. -/
theorem hasPort_mem {N : Ix.Net signature} {ns : List Ix.Name}
    (hs : Supported N ns) {p : Ix.Port} (hp : Ix.HasPort N p) :
    p ∈ candidates ns N.interface := by
  cases p with
  | principal n =>
    have hn := hs n hp
    simp only [candidates, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨n, hn, 0, by decide, rfl⟩
  | auxiliary n i =>
    obtain ⟨k, hk, hi⟩ := hp
    have hn := hs n (by simp [hk])
    have hb := arity_le_four k
    simp only [candidates, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨n, hn, i + 1, List.mem_range.mpr (by omega), rfl⟩
  | free i =>
    simp only [candidates, List.mem_append, List.mem_map]
    exact Or.inr ⟨i, List.mem_range.mpr hp, rfl⟩

/-- Entirely finite certificate: linear wires, supported endpoints, exact
coverage on candidates, and the ancestry antichain. -/
def Graph.Checked (g : Graph) : Prop :=
  (Ix.wireEnds g.links).Nodup ∧
  (∀ p ∈ Ix.wireEnds g.links, p ∈ candidates (g.cells.map Prod.fst) g.interface) ∧
  (∀ p ∈ candidates (g.cells.map Prod.fst) g.interface,
    (Ix.wireOf g.links p).isSome = present g.net p) ∧
  (∀ a ∈ g.cells.map Prod.fst, ∀ b ∈ g.cells.map Prod.fst,
    a ∈ b.ancestors → a = b)

instance (g : Graph) : Decidable g.Checked := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A finite certificate proves every W1 invariant. -/
theorem Graph.wf (g : Graph) (hc : g.Checked) : Ix.WF g.net := by
  constructor
  · exact ⟨g.cells.map Prod.fst, fun n =>
      ⟨lookup_support _ n, lookup_present _ n⟩⟩
  · exact Ix.wireOf_valid hc.1
  · intro p
    by_cases hm : p ∈ candidates (g.cells.map Prod.fst) g.interface
    · have he := hc.2.2.1 p hm
      change (Ix.wireOf g.links p).isSome = true ↔ Ix.HasPort g.net p
      rw [he]
      exact present_iff _ _
    · have hw : Ix.wireOf g.links p = none :=
        Ix.wireOf_none (fun h => hm (hc.2.1 p h))
      have hp : ¬ Ix.HasPort g.net p := fun h => hm (hasPort_mem g.supported h)
      constructor
      · intro h
        change (Ix.wireOf g.links p).isSome = true at h
        rw [hw] at h
        cases h
      · intro h
        exact False.elim (hp h)
  · intro a b ha hb hab
    exact hc.2.2.2 a (g.supported a ha) b (g.supported b hb) hab

/-- The enlarged finite support after a raw firing, without a WF assumption. -/
theorem supported_fire {N : Ix.Net signature} {ns : List Ix.Name}
    (hs : Supported N ns) (r : Ix.Rule signature) (a b : Ix.Name) :
    Supported (Ix.fire N r a b)
      (ns ++ (List.range r.rhs.kinds.length).map (Ix.Name.made a b)) := by
  intro n hn
  by_cases he : n = a ∨ n = b
  · simp [Ix.fire, he] at hn
  · cases hi : Ix.createdIndex a b n with
    | none =>
      have hh : (N.agents n).isSome := by simpa [Ix.fire, he, hi] using hn
      exact List.mem_append_left _ (hs n hh)
    | some k =>
      have hk : (r.rhs.kinds[k]?).isSome := by simpa [Ix.fire, he, hi] using hn
      have hbnd : k < r.rhs.kinds.length := by simpa using hk
      have heq : n = Ix.Name.made a b k := by
        cases n with
        | base j => cases hi
        | made c d j =>
          simp only [Ix.createdIndex] at hi
          split at hi
          next h => obtain ⟨rfl, rfl⟩ := h; cases hi; rfl
          next h => cases hi
      rw [heq]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hbnd, rfl⟩)

/-- Finite comparisons imply literal equality of named nets, including loops. -/
theorem equal_of_checks {N : Ix.Net signature} (g : Graph) (ns : List Ix.Name)
    (hw : Ix.WF N) (hs : Supported N ns) (hg : Supported g.net ns)
    (ha : ∀ a ∈ ns, N.agents a = g.net.agents a)
    (hi : N.interface = g.interface) (hl : N.loops = g.loops)
    (hp : ∀ p ∈ candidates ns g.interface, N.wire p = g.net.wire p)
    (gc : g.Checked) : N = g.net := by
  have hae : ∀ a, N.agents a = g.net.agents a := by
    intro a
    by_cases hm : a ∈ ns
    · exact ha a hm
    · have hn : N.agents a = none := by
        cases he : N.agents a with
        | none => rfl
        | some k => exact False.elim (hm (hs a (by simp [he])))
      have hm' : g.net.agents a = none := by
        cases he : g.net.agents a with
        | none => rfl
        | some k => exact False.elim (hm (hg a (by simp [he])))
      rw [hn, hm']
  apply Ix.Net.ext' hae _ hi hl
  intro p
  by_cases hm : p ∈ candidates ns g.interface
  · exact hp p hm
  · have hn : ¬ Ix.HasPort N p := by
      intro h
      have hh := hasPort_mem hs h
      rw [hi] at hh
      exact hm hh
    have hg' : ¬ Ix.HasPort g.net p := fun h => hm (hasPort_mem hg h)
    have nw : N.wire p = none := by
      cases he : N.wire p with
      | none => rfl
      | some q => exact False.elim (hn ((hw.coverage p).mp (by simp [he])))
    have gw : g.net.wire p = none := by
      cases he : g.net.wire p with
      | none => rfl
      | some q => exact False.elim (hg' (((g.wf gc).coverage p).mp (by simp [he])))
    rw [nw, gw]

/-- Accumulator builder. Fresh base names are consecutive. Hole ports start at 1. -/
def buildPattern : Pattern → Ix.Port → Nat → List (Ix.Name × Kind) ×
    List (Ix.Port × Ix.Port) × Nat
  | .var i, out, next => ([], [(out, .free (i + 1))], next)
  | .node, out, next => ([(.base next, .leaf)], [(out, .principal (.base next))], next + 1)
  | .app f x, out, next =>
    let n := Ix.Name.base next
    let bf := buildPattern f (.principal n) (next + 1)
    let bx := buildPattern x (.auxiliary n 0) bf.2.2
    ((n, .app) :: (bf.1 ++ bx.1),
      (.auxiliary n 1, out) :: (bf.2.1 ++ bx.2.1), bx.2.2)

/-- Compile an open pattern, with declared number of holes. -/
def compilePattern (p : Pattern) (holes : Nat) : Graph :=
  let b := buildPattern p (.free 0) 0
  ⟨b.1, b.2.1, holes + 1, 0⟩

/-- View a closed term as a hole-free pattern. -/
def termPattern : Tm → Pattern
  | .L => .node
  | .A f x => .app (termPattern f) (termPattern x)

/-- Syntactic compilation: nodes become leaves, applications become consumers. -/
def compile (t : Tm) : Ix.Net signature := (compilePattern (termPattern t) 0).net

end TreeCalculus.Ltc.Interaction

namespace TreeCalculus.Ltc.Interaction

/-- Names possibly present after this finite graph fires one rule. -/
def afterNames (g : Graph) (r : Ix.Rule signature) (a b : Ix.Name) : List Ix.Name :=
  g.cells.map Prod.fst ++ (List.range r.rhs.kinds.length).map (Ix.Name.made a b)

/-- Finite, independently checkable evidence for one literal W1 graph step. -/
def FireChecked (g h : Graph) (r : Ix.Rule signature) (a b : Ix.Name) : Prop :=
  g.Checked ∧ h.Checked ∧ r ∈ table ∧
  g.net.agents a = some r.left ∧ g.net.agents b = some r.right ∧
  g.net.wire (.principal a) = some (.principal b) ∧ r.left ≠ r.right ∧
  (∀ n ∈ h.cells.map Prod.fst, n ∈ afterNames g r a b) ∧
  (∀ n ∈ afterNames g r a b, (Ix.fire g.net r a b).agents n = h.net.agents n) ∧
  g.interface = h.interface ∧ (Ix.fire g.net r a b).loops = h.loops ∧
  (∀ p ∈ candidates (afterNames g r a b) h.interface,
    (Ix.fire g.net r a b).wire p = h.net.wire p)

instance (g h : Graph) (r : Ix.Rule signature) (a b : Ix.Name) :
    Decidable (FireChecked g h r a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Finite checks establish an actual `Step`, including complete store equality. -/
theorem checked_step {g h : Graph} {r : Ix.Rule signature} {a b : Ix.Name}
    (hc : FireChecked g h r a b) : Ix.Step table g.net h.net := by
  rcases hc with ⟨gc, hc, hr, ha, hb, hj, ho, hs, he, hi, hl, hp⟩
  have step : Ix.Step table g.net (Ix.fire g.net r a b) :=
    .fire hr ha hb hj (Or.inl ho)
  have eq := equal_of_checks h (afterNames g r a b)
    (step.wf table_wellFormed (g.wf gc)) (supported_fire g.supported r a b)
    (fun n hn => hs n (h.supported n hn)) he hi hl hp hc
  rw [eq] at step
  exact step

/-- No principal-principal wire among the finite support means no step. -/
theorem graph_normal (g : Graph)
    (hn : ∀ a ∈ g.cells.map Prod.fst, ∀ b ∈ g.cells.map Prod.fst,
      g.net.wire (.principal a) ≠ some (.principal b)) : Ix.Normal table g.net := by
  intro M hs
  obtain ⟨a, b, hp⟩ := hs.active
  exact hn a (g.supported a hp.left) b (g.supported b hp.right) hp.joined

/-- Rename a concrete graph, including both endpoints of every wire. -/
def renamePort (f : Ix.Name → Ix.Name) : Ix.Port → Ix.Port
  | .principal n => .principal (f n)
  | .auxiliary n i => .auxiliary (f n) i
  | .free i => .free i

def renameGraph (f : Ix.Name → Ix.Name) (g : Graph) : Graph :=
  { g with cells := g.cells.map (fun c => (f c.1, c.2))
           links := g.links.map (fun e => (renamePort f e.1, renamePort f e.2)) }

/-- Route the two occurrences of W's variable 1 to distinct duplicator outputs. -/
def splitCopyLinks (dupName : Ix.Name) :
    List (Ix.Port × Ix.Port) → Nat → List (Ix.Port × Ix.Port)
  | [], _ => []
  | (p, q) :: es, i =>
    if q = .free 2 then (p, .auxiliary dupName i) :: splitCopyLinks dupName es (i + 1)
    else (p, q) :: splitCopyLinks dupName es i

/-- Compile a right-hand pattern with explicit K/W resource agents.
All other right-hand patterns are linear. The compiler uses base names. -/
def rhsTemplate (r : Rule) : Graph :=
  let g := compilePattern r.rhs r.arity
  if r = .k then
    { g with cells := [(.base 0, .erase)]
             links := g.links ++ [(.principal (.base 0), .free 2)] }
  else if r = .w then
    { g with cells := g.cells ++ [(.base 2, .dup)]
             links := splitCopyLinks (.base 2) g.links 0 ++
               [(.principal (.base 2), .free 2)] }
  else g

/-- Compile the RHS using the creation names selected by the local run.
This explicit name supply avoids pretending W1 quotients graphs by renaming. -/
def namedRhs (r : Rule) (names : List Ix.Name) : Graph :=
  renameGraph (fun n => match n with
    | .base i => (names[i]?).getD n
    | .made _ _ _ => n) (rhsTemplate r)

end TreeCalculus.Ltc.Interaction
