/-
# A concrete root-suspension compiler and its first demand

**`compileDemand f x`** stores the application of two tree values in one P.
A D demands that suspension; its first output is the result and its second
output is erased. This driver is deliberately charged for copying and erasing
the result. **`compileDemand_wf`** proves all substrate invariants.
**`Demand.open_step`** performs the real D/P forcing rule and reaches the eager
image; the following lemmas locate its application, inputs, and waiting D/E.
The eager surrogate and `openRule` describe the surgery, not extra runtime rules.

Not proved here. Only the input application is suspended; both inputs are
tree values and applications created later by S remain eager. This compiler
is not a compiler for arbitrary nested suspended terms, and its driver is not
W3's N driver. Evaluation soundness is established separately in `IxLazySound`.
-/
import TreeCalculus.IxLazyRegion
import TreeCalculus.IxTreeBoundary

namespace TreeCalculus.Ix.Lazy

namespace Demand

/-- Tree-valued children start after the driver D, spare eraser, and P. -/
def functionNames (f : Tree) : List Name := TC.ofTreeNames f 3

/-- The argument follows the entire stored function tree. -/
def argumentNames (f x : Tree) : List Name :=
  TC.ofTreeNames x (3 + (TC.ofTree f).kinds.length)

/-- Two driver wires followed by a binary syntax tree at base two. -/
def links (f x : Tree) : List (Port × Port) :=
  [(.free 0, .auxiliary (.base 0) 0),
   (.principal (.base 1), .auxiliary (.base 0) 1)] ++
    TC.ofTreeLinks (.fork f x) 2 (.principal (.base 0))

/-- A checked eager graph with F as a port-compatible surrogate for P. -/
def surrogate (f x : Tree) : Net TC.treeSig :=
  TC.baseNet (.D :: .E :: (TC.ofTree (.fork f x)).kinds) (links f x)

/-- Exact linear coverage of all ports of the demand compiler. -/
theorem ports (f x : Tree) :
    (wireEnds (links f x)).Perm
      (.free 0 :: TC.basePorts (.D :: .E :: (TC.ofTree (.fork f x)).kinds) 0) := by
  have h := ((TC.ofTree (.fork f x)).links_ports 2 (.principal (.base 0)))
    |>.cons (.auxiliary (.base 0) 1) |>.cons (.principal (.base 1))
    |>.cons (.auxiliary (.base 0) 0) |>.cons (.free 0)
  have perm : ([.free 0, .auxiliary (.base 0) 0, .principal (.base 1),
      .auxiliary (.base 0) 1, .principal (.base 0)] : List Port).Perm
      [.free 0, .principal (.base 0), .auxiliary (.base 0) 0,
       .auxiliary (.base 0) 1, .principal (.base 1)] := by decide
  simpa [links, TC.ofTreeLinks, TC.ofTree, TC.Code.kinds, wireEnds, TC.basePorts,
    TC.cellPorts, TC.treeSig, List.range_succ] using h.trans (perm.append_right _)

/-- The eager surrogate is well formed before changing F to P. -/
theorem surrogate_wf (f x : Tree) : WF (surrogate f x) :=
  TC.baseNet_wf _ _ (ports f x)

/-- Every edge in the compiler's finite presentation is an actual wire. -/
theorem edge (f x : Tree) {p q : Port} (h : (p, q) ∈ links f x) :
    (surrogate f x).wire p = some q := by
  apply TC.wireOf_edge _ h
  apply (ports f x).nodup_iff.mpr
  refine List.nodup_cons.mpr ⟨?_, TC.basePorts_nodup _ _⟩
  intro hm
  obtain ⟨i, he, _, _⟩ := TC.basePorts_owner hm
  cases he

/-- The complete initial support, in preorder. -/
theorem support (f x : Tree) (c : Name) :
    ((surrogate f x).agents c).isSome ↔
      c ∈ .base 0 :: .base 1 :: .base 2 :: (functionNames f ++ argumentNames f x) := by
  have names : .base 0 :: .base 1 :: .base 2 ::
      (functionNames f ++ argumentNames f x) =
      (List.range' 0 (.D :: .E :: (TC.ofTree (.fork f x)).kinds).length).map Name.base := by
    simp [functionNames, argumentNames, TC.ofTreeNames, TC.ofTree, TC.Code.kinds,
      List.range'_succ, List.range'_append_1, ← List.map_append]
  rw [names]
  exact TC.baseStore_support _ _ _

/-- Driver, spare eraser, and stored syntax have distinct names. -/
theorem distinct (f x : Tree) :
    (.base 0 :: .base 1 :: .base 2 :: (functionNames f ++ argumentNames f x)).Nodup := by
  have h : (.base 0 :: .base 1 :: .base 2 ::
      (functionNames f ++ argumentNames f x)) =
      (List.range' 0 (.D :: .E :: (TC.ofTree (.fork f x)).kinds).length).map Name.base := by
    simp [functionNames, argumentNames, TC.ofTreeNames, TC.ofTree, TC.Code.kinds,
      List.range'_succ, List.range'_append_1, ← List.map_append]
  rw [h]
  exact List.Pairwise.map Name.base (fun _ _ hn he => hn (Name.base.inj he)) List.nodup_range'

/-- The stored function and argument are the original eager value regions. -/
theorem regions (f x : Tree) :
    TC.RegionShape (surrogate f x) (.auxiliary (.base 2) 0) f (functionNames f) ∧
    TC.RegionShape (surrogate f x) (.auxiliary (.base 2) 1) x (argumentNames f x) := by
  constructor
  · apply TC.ofTree_regionShape
    · intro a k ha
      exact TC.baseStore_cons_tail (TC.baseStore_cons_tail
        (TC.baseStore_cons_tail (TC.baseStore_append_left ha)))
    · intro p q hpq
      apply edge
      simp only [links, TC.ofTreeLinks, TC.ofTree, TC.Code.links,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact .inr (.inr (.inl hpq))
  · apply TC.ofTree_regionShape
    · intro a k ha
      exact TC.baseStore_cons_tail (TC.baseStore_cons_tail
        (TC.baseStore_cons_tail (TC.baseStore_append_right ha)))
    · intro p q hpq
      apply edge
      simp only [links, TC.ofTreeLinks, TC.ofTree, TC.Code.links,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact .inr (.inr (.inr hpq))

/-- A surrogate forcing body; used to describe the eager graph after D/P. -/
def openRule : Rule TC.treeSig :=
  ⟨.D, .F, ⟨[.A, .D],
    [(.boundary 2, .cell 0 0), (.boundary 3, .cell 0 1),
     (.cell 0 2, .cell 1 0), (.boundary 0, .cell 1 1),
     (.boundary 1, .cell 1 2)], 0⟩, []⟩

/-- This surrogate body has the same linear interface as the actual D/P body. -/
theorem openRule_wf : openRule.WellFormed := by decide

/-- The actual D/P step is enabled by the compiled demand. -/
theorem enabled (f x : Tree) : Enabled (surrogate f x) openRule (.base 0) (.base 2) :=
  ⟨rfl, rfl, edge f x (by simp [links, TC.ofTreeLinks, TC.ofTree, TC.Code.links]),
    .inl (by decide)⟩

/-- Eager graph reached by the first actual lazy forcing interaction. -/
def opened (f x : Tree) : Net TC.treeSig :=
  fire (surrogate f x) openRule (.base 0) (.base 2)

/-- The newly started application has the first creation name. -/
def application : Name := .made (.base 0) (.base 2) 0

/-- The retained duplicator has the second creation name. -/
def duplicator : Name := .made (.base 0) (.base 2) 1

/-- Replacing the surrogate P label vanishes in the actual D/P surgery. -/
theorem open_fire (N : Net TC.treeSig) (d p : Name) :
    fire (suspendAt N p) (forceRule (.old .D)) d p =
      eagerEmbedding.toMorphism.net (fire N openRule d p) := by
  rw [eagerEmbedding.toMorphism.fire_map]
  apply Net.ext'
  · intro a
    by_cases h : a = d ∨ a = p
    · simp [fire, h]
    · have hap : a ≠ p := fun he => h (.inr he)
      have had : a ≠ d := fun he => h (.inl he)
      cases hc : createdIndex d p a <;>
        simp [fire, hc, suspendAt, hap, had, Polar.Morphism.net,
          Polar.Morphism.rule, Polar.Morphism.rhs, eagerEmbedding, forceRule,
          lazySig, TC.treeSig, openRule] <;> rfl
  · intro q
    rfl
  · rfl
  · rfl

end Demand

/-- Suspend exactly the root application of two values. D demands its value;
one copy is returned and the spare copy is erased. Runtime S remains eager. -/
def compileDemand (f x : Tree) : Net lazySig :=
  suspendAt (Demand.surrogate f x) (.base 2)

/-- The root-suspension compiler has exact coverage, finite support, and tidiness. -/
theorem compileDemand_wf (f x : Tree) : WF (compileDemand f x) :=
  suspendAt_wf (Demand.surrogate_wf f x) rfl

/-- Forcing the single compiled suspension reaches the eager image in one step. -/
theorem Demand.open_step (f x : Tree) :
    Step lazyTable (compileDemand f x) (eagerEmbedding.toMorphism.net (Demand.opened f x)) := by
  rw [compileDemand, Demand.opened, ← Demand.open_fire]
  exact .fire (by decide) (by simp [suspendAt, Demand.surrogate, TC.baseNet,
    TC.baseStore, forceRule, Option.map]) (by simp [suspendAt, forceRule])
    (Demand.enabled f x).joined (.inl (by decide))

/-- The graph after forcing satisfies the substrate invariants. -/
theorem Demand.opened_wf (f x : Tree) : WF (Demand.opened f x) :=
  fire_wf (Demand.surrogate_wf f x) Demand.openRule_wf
    (Demand.enabled f x).left (Demand.enabled f x).right (Demand.enabled f x).joined

end TreeCalculus.Ix.Lazy
