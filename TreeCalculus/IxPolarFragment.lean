/-
# An explicit finite linear fragment of the textual nets

`FiniteSupport` bounds both consumer stores by finite name lists.
`references` records duplicator-output occurrences with multiplicity.
**`LinearCovered`** requires every live duplicator output to have exactly one
occurrence, at one root and one position in that root's reference list.
Together with textual `INet.WF` and `INet.Valid`, these define **`Fragment`**.
Constructors are finite syntax, so finite consumer support also bounds the
number of unnamed constructor occurrences.

**`finiteSupport_step`** proves finite-support preservation. The canonical
copy, routing and erasure configurations belong to the fragment; an arbitrary
`copy_run` or `short_sound` input needs the additional fragment hypotheses.

Not proved here. Preservation of `LinearCovered`, preservation of the full
`Fragment`, a naming-based translation into Ix nets, and forward/backward
one-interaction simulation remain open. Consequently no textual count,
normal-form, or shortcut theorem is transferred through an Ix simulation.
-/
import TreeCalculus.Nets

namespace TreeCalculus.Ix.Polar

/-- Finite support of one textual consumer store, expressed by an upper bound.
The list need not be duplicate-free: it is a finiteness witness, not a count. -/
def FiniteStore (S : INet.Store) : Prop :=
  ∃ ns : List INet.Name, ∀ n, (S n).isSome → n ∈ ns

/-- Both named consumer stores are finite. All constructor terms are finite. -/
def FiniteSupport (N : INet.Net) : Prop := FiniteStore N.dup ∧ FiniteStore N.era

/-- Output references, retaining every occurrence even when it is repeated. -/
def references : INet.W → List (INet.Name × Bool)
  | .leaf => []
  | .stem u => references u
  | .fork u v => references u ++ references v
  | .port n b => [(n, b)]

/-- Roots partition all constructor syntax in a textual net. Duplicator and
eraser paths live in distinct stores, and outputs have list indices. -/
inductive TextRoot where
  | dup : INet.Name → TextRoot
  | era : INet.Name → TextRoot
  | output : Nat → TextRoot
  deriving DecidableEq

/-- Reference occurrences at one root, in left-to-right syntax order. -/
def rootReferences (N : INet.Net) : TextRoot → List (INet.Name × Bool)
  | .dup n => ((N.dup n).map references).getD []
  | .era n => ((N.era n).map references).getD []
  | .output i => ((N.out[i]?).map references).getD []

/-- A reference occurrence is identified by root and list position; repeated
references at different positions are distinct uses. -/
def Uses (N : INet.Net) (n : INet.Name) (b : Bool) (s : TextRoot × Nat) : Prop :=
  (rootReferences N s.1)[s.2]? = some (n, b)

/-- Every output of every live duplicator is used exactly once in the entire
net. Validity separately excludes references to missing duplicators. -/
def LinearCovered (N : INet.Net) : Prop :=
  ∀ n b, (N.dup n).isSome →
    ∃ s, Uses N n b s ∧ ∀ t, Uses N n b t → t = s

/-- The finite, linear, fully covered fragment required for port graphs.
No closure or simulation is built into this predicate. -/
structure Fragment (N : INet.Net) : Prop where
  wf : INet.WF N
  valid : INet.Valid N
  finite : FiniteSupport N
  linear : LinearCovered N

/-- Mapping wires changes no store support. -/
theorem finiteStore_map {S : INet.Store} (h : FiniteStore S) (f : INet.W → INet.W) :
    FiniteStore (fun n => (S n).map f) := by
  obtain ⟨ns, hns⟩ := h
  exact ⟨ns, fun n hn => hns n (by simpa using hn)⟩

/-- One consumer can create only its two immediate child names. -/
theorem finiteStore_kids {S : INet.Store} (h : FiniteStore S) (n : INet.Name) (t : INet.W) :
    FiniteStore (INet.kids n t S) := by
  obtain ⟨ns, hns⟩ := h
  refine ⟨(n ++ [false]) :: (n ++ [true]) :: ns, fun x hx => ?_⟩
  obtain ⟨_, hx⟩ := INet.kids_isSome hx
  rcases hx with hx | ⟨b, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hns x hx))
  · cases b <;> simp

/-- Finite support is preserved by every textual interaction, independently
of the separate linear-use preservation obligation. -/
theorem finiteSupport_step {N M : INet.Net} (h : FiniteSupport N) (hs : INet.Step N M) :
    FiniteSupport M := by
  cases hs with
  | dup _ _ => exact ⟨finiteStore_map (finiteStore_kids h.1 _ _) _, finiteStore_map h.2 _⟩
  | era _ _ => exact ⟨h.1, finiteStore_kids h.2 _ _⟩

/-- Finite support along an exact textual run. -/
theorem finiteSupport_steps {N M : INet.Net} {n : Nat} (h : FiniteSupport N)
    (hs : INet.Steps N n M) : FiniteSupport M := by
  induction hs with
  | refl => exact h
  | step hs _ ih => exact ih (finiteSupport_step h hs)

/-- Trees contain no duplicator-output references. -/
theorem references_ofTree (t : Tree) : references (INet.W.ofTree t) = [] := by
  induction t with
  | leaf => rfl
  | stem t ih => exact ih
  | fork t u ih₁ ih₂ => simp [INet.W.ofTree, references, ih₁, ih₂]

private theorem finiteStore_none : FiniteStore (fun _ => none) :=
  ⟨[], fun _ h => by cases h⟩

private theorem finiteStore_root (w : INet.W) :
    FiniteStore (fun n => if n = [] then some w else none) := by
  refine ⟨[[]], fun n hn => ?_⟩
  by_cases he : n = []
  · simp [he]
  · simp [he] at hn

/-- The two outputs in `copyNet` are precisely its two distinct output uses. -/
theorem copyNet_uses_iff (t : Tree) (n : INet.Name) (b : Bool) (s : TextRoot × Nat) :
    Uses (INet.copyNet t) n b s ↔ n = [] ∧ s = (.output (if b then 1 else 0), 0) := by
  rcases s with ⟨r, k⟩
  cases r with
  | dup m =>
    by_cases hm : m = [] <;>
      simp [Uses, rootReferences, INet.copyNet, hm, references_ofTree]
  | era m => simp [Uses, rootReferences, INet.copyNet]
  | output i =>
    cases i with
    | zero => cases b <;> cases k <;> simp [Uses, rootReferences, INet.copyNet, references]
    | succ i =>
      cases i with
      | zero => cases b <;> cases k <;> simp [Uses, rootReferences, INet.copyNet, references]
      | succ i => cases b <;> simp [Uses, rootReferences, INet.copyNet]

/-- Canonical copying uses each duplicator output once, for every tree. -/
theorem copyNet_fragment (t : Tree) : Fragment (INet.copyNet t) := by
  refine ⟨INet.copyNet_wf t, INet.copyNet_valid t,
    ⟨finiteStore_root _, finiteStore_none⟩, ?_⟩
  intro n b hn
  have en : n = [] := by
    by_cases en : n = []
    · exact en
    · simp [INet.copyNet, en] at hn
  refine ⟨(.output (if b then 1 else 0), 0), (copyNet_uses_iff t n b _).2 ⟨en, rfl⟩, ?_⟩
  intro s hs
  exact ((copyNet_uses_iff t n b s).1 hs).2

/-- In the routing configuration the false output is free and the true
output is used once at the root eraser. -/
theorem routeNet_uses_iff (t : Tree) (n : INet.Name) (b : Bool) (s : TextRoot × Nat) :
    Uses (INet.routeNet t) n b s ↔
      n = [] ∧ s = ((if b then .era [] else .output 0), 0) := by
  rcases s with ⟨r, k⟩
  cases r with
  | dup m =>
    by_cases hm : m = [] <;> cases b <;>
      simp [Uses, rootReferences, INet.routeNet, hm, references_ofTree]
  | era m =>
    by_cases hm : m = [] <;> cases b <;> cases k <;>
      simp [Uses, rootReferences, INet.routeNet, hm, references]
  | output i =>
    cases i with
    | zero => cases b <;> cases k <;> simp [Uses, rootReferences, INet.routeNet, references]
    | succ i => cases b <;> simp [Uses, rootReferences, INet.routeNet]

/-- Canonical routing copies satisfy finite linear full coverage. -/
theorem routeNet_fragment (t : Tree) : Fragment (INet.routeNet t) := by
  refine ⟨INet.routeNet_wf t, INet.routeNet_valid t,
    ⟨finiteStore_root _, finiteStore_root _⟩, ?_⟩
  intro n b hn
  have en : n = [] := by
    by_cases en : n = []
    · exact en
    · simp [INet.routeNet, en] at hn
  refine ⟨((if b then .era [] else .output 0), 0),
    (routeNet_uses_iff t n b _).2 ⟨en, rfl⟩, ?_⟩
  intro s hs
  exact ((routeNet_uses_iff t n b s).1 hs).2

/-- A single eraser on a tree is valid; it has no duplicator references. -/
theorem eraseNet_valid (t : Tree) : INet.Valid (INet.eraseNet t) := by
  refine ⟨(fun _ _ h => by cases h), INet.sfree_root _ (INet.W.free_ofTree _ _), ?_⟩
  intro w hw
  cases hw

/-- Canonical erasure also lies in the finite linear fragment. -/
theorem eraseNet_fragment (t : Tree) : Fragment (INet.eraseNet t) := by
  refine ⟨INet.eraseNet_wf t, eraseNet_valid t,
    ⟨finiteStore_none, finiteStore_root _⟩, ?_⟩
  intro n b hn
  cases hn

/-- Completed tree outputs are valid, finite and have no live duplicators. -/
theorem done_fragment (ts : List Tree) : Fragment (INet.done (ts.map INet.W.ofTree)) := by
  refine ⟨⟨INet.anti_none, INet.anti_none⟩,
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩,
    ⟨finiteStore_none, finiteStore_none⟩, ?_⟩
  · intro w hw
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
    exact INet.W.free_ofTree _ t
  · intro n b hn
    cases hn

/-- A finite antichain-valid textual net using one output twice and the
other output zero times. It cannot be a linear port graph. -/
def repeatedOutput : INet.Net :=
  { INet.copyNet .leaf with out := [.port [] false, .port [] false] }

/-- `WF ∧ Valid` and finite support do not imply linear full coverage. -/
theorem wf_valid_not_linear :
    INet.WF repeatedOutput ∧ INet.Valid repeatedOutput ∧
      FiniteSupport repeatedOutput ∧ ¬ LinearCovered repeatedOutput := by
  refine ⟨INet.copyNet_wf .leaf, ?_, ⟨finiteStore_root _, finiteStore_none⟩, ?_⟩
  · refine ⟨INet.sfree_root _ (INet.W.free_ofTree _ _),
      (fun _ _ h => by cases h), ?_⟩
    intro w hw
    have ew : w = .port [] false := by simpa [repeatedOutput, INet.copyNet] using hw
    subst w
    simp [INet.W.Free, repeatedOutput, INet.copyNet]
  · intro hl
    obtain ⟨s, _, hu⟩ := hl [] false (by decide)
    have h₀ := hu (.output 0, 0) (by rfl)
    have h₁ := hu (.output 1, 0) (by rfl)
    have bad := h₀.trans h₁.symm
    cases bad

end TreeCalculus.Ix.Polar
