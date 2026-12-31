/-
# Label trees for structural duplication

`LabelTree t` decorates exactly the nodes of a constructor tree with event
labels. `traceTree` assigns each original constructor its copying duplicator:
the root uses the supplied name, and child duplicators use canonical creation
indices two and three. `LabelTree.labels` enumerates the nodes in either
left-first or right-first preorder. `TraceAt` asks for an actual context-local
copy run with that precise enumeration, retaining F2's full result certificate.

Not proved here. The execution obligation is discharged in the following
copy-trace modules. No causal-order or span identification is assumed by these
definitions; `TraceAt` states the execution obligation proved by those modules.
-/
import TreeCalculus.IxEventCopy

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- One event label for each constructor, retaining the tree shape. -/
inductive LabelTree : Tree → Type where
  | leaf (event : Label) : LabelTree .leaf
  | stem {t : Tree} (event : Label) (child : LabelTree t) : LabelTree (.stem t)
  | fork {t u : Tree} (event : Label) (left : LabelTree t) (right : LabelTree u) :
      LabelTree (.fork t u)

/-- The event at the root. -/
def LabelTree.root : {t : Tree} → LabelTree t → Label
  | _, .leaf e => e
  | _, .stem e _ => e
  | _, .fork e _ _ => e

/-- Preorder, reversing the sibling order when `rev` is true. -/
def LabelTree.labels : {t : Tree} → LabelTree t → Bool → List Label
  | _, .leaf e, _ => [e]
  | _, .stem e c, rev => e :: c.labels rev
  | _, .fork e l r, rev =>
      e :: (if rev then r.labels rev ++ l.labels rev else l.labels rev ++ r.labels rev)

/-- Decode the canonical duplicator for every node from a region's preorder
name list. The default at malformed empty lists has no execution claim. -/
def traceTree : (t : Tree) → Name → List Name → LabelTree t
  | .leaf, d, ns => .leaf (d, ns.headD (.base 0))
  | .stem t, d, ns =>
      let b := ns.headD (.base 0)
      .stem (d, b) (traceTree t (.made d b 2) ns.tail)
  | .fork t u, d, ns =>
      let b := ns.headD (.base 0)
      .fork (d, b)
        (traceTree t (.made d b 2) (ns.tail.take (treeSize t)))
        (traceTree u (.made d b 3) (ns.tail.drop (treeSize t)))

/-- The leaf trace is a single interaction. -/
theorem traceTree_leaf (d b : Name) : traceTree .leaf d [b] = .leaf (d, b) := rfl

/-- The child duplicator is created at index two. -/
theorem traceTree_stem (t : Tree) (d b : Name) (ns : List Name) :
    traceTree (.stem t) d (b :: ns) =
      .stem (d, b) (traceTree t (.made d b 2) ns) := rfl

/-- A region length certificate splits a fork into its two original name lists. -/
theorem traceTree_fork (t u : Tree) (d b : Name) (ns ms : List Name)
    (hn : ns.length = treeSize t) :
    traceTree (.fork t u) d (b :: (ns ++ ms)) =
      .fork (d, b) (traceTree t (.made d b 2) ns) (traceTree u (.made d b 3) ms) := by
  simp only [traceTree, List.headD_cons, List.tail_cons,
    List.take_left' hn, List.drop_left' hn]

/-- A labelled strengthening of F2's context-local copy contract. -/
def TraceAt (t : Tree) (rev : Bool) : Prop :=
  ∀ (N : Net treeSig) (d : Name) (ns : List Name) (q₀ q₁ : Port),
    WF N → N.agents d = some .D → Region N (.principal d) t ns →
    (d :: ns).Nodup → q₀ ≠ q₁ →
    N.wire q₀ = some (.auxiliary d 0) → N.wire q₁ = some (.auxiliary d 1) →
    (∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) →
    ∃ G ns₀ ns₁, Run eagerTable N ((traceTree t d ns).labels rev) G ∧
      Region G q₀ t ns₀ ∧ Region G q₁ t ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁)

end TreeCalculus.Ix.Event.Copy
