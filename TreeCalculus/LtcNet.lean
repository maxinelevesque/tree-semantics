/-
# An interaction table for linear tree calculus

An independent interaction-system design for the nine LTC V5 rules [disp]
(`docs/interaction-nets/disp-ic.md` §3.1, disp commit `26e2509`; Python
prototypes only). Producers are leaf, stem and fork. Application constructs
stems and forks and starts a two-level dispatch. Direct auxiliary ports carry
all dispatch arguments. Only the W dispatch introduces a duplicator; only K
introduces an eraser. Copying and erasure propagate through producers.

**`table_wellFormed`**, **`table_deterministic`**, **`table_polarized`** and
**`table_covered`** check the finite table. **`strong_confluence`** and
**`finishing_unique`** specialize W1 to this system, including counted loops.
The intended operational reading is strict: consumers wait for producers;
this is not a simulation of arbitrary contextual `Ltc.Red`.

Not proved here. Port-level polarity preservation, compilation invariants,
local simulations and agent accounting are separate modules. General strict
soundness and adequacy require a region/frame simulation.
-/
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ltc.Interaction

/-- Three value producers and seven consumers. -/
inductive Kind where
  | leaf | stem | fork | app | dispatch | onLeaf | onStem | onFork | dup | erase
  deriving DecidableEq, Repr

/-- Auxiliary order: app=(argument,result), dispatch=(b,x,result),
onLeaf=(x,result), onStem=(b,x,result), onFork=(c,d,b,result). -/
def signature : Ix.Signature where
  Kind := Kind
  arity := fun
    | .leaf | .erase => 0
    | .stem => 1
    | .fork | .app | .onLeaf | .dup => 2
    | .dispatch | .onStem => 3
    | .onFork => 4
  kindDecEq := inferInstance

/-- Producer principals have polarity true. This is kind-level polarity only. -/
def producer : Kind → Bool
  | .leaf | .stem | .fork => true
  | _ => false

private abbrev C := Ix.RPort.cell
private abbrev B := Ix.RPort.boundary

/-- Apply a leaf: build a stem. -/
def appLeaf : Ix.Rule signature :=
  ⟨.app, .leaf, ⟨[.stem], [(C 0 1, B 0), (C 0 0, B 1)], 0⟩, []⟩
/-- Apply a stem: build a fork. -/
def appStem : Ix.Rule signature :=
  ⟨.app, .stem, ⟨[.fork], [(C 0 1, B 2), (C 0 2, B 0), (C 0 0, B 1)], 0⟩, []⟩
/-- Apply a fork: dispatch on a, retaining b and x. -/
def appFork : Ix.Rule signature :=
  ⟨.app, .fork, ⟨[.dispatch],
    [(C 0 0, B 2), (C 0 1, B 3), (C 0 2, B 0), (C 0 3, B 1)], 0⟩, []⟩

/-- First dispatch, a is a leaf: inspect b. -/
def dispatchLeaf : Ix.Rule signature :=
  ⟨.dispatch, .leaf, ⟨[.onLeaf],
    [(C 0 0, B 0), (C 0 1, B 1), (C 0 2, B 2)], 0⟩, []⟩
/-- First dispatch, a is a stem: inspect its child. -/
def dispatchStem : Ix.Rule signature :=
  ⟨.dispatch, .stem, ⟨[.onStem],
    [(C 0 0, B 3), (C 0 1, B 0), (C 0 2, B 1), (C 0 3, B 2)], 0⟩, []⟩
/-- First dispatch, a is a fork: inspect x and retain all three arms. -/
def dispatchFork : Ix.Rule signature :=
  ⟨.dispatch, .fork, ⟨[.onFork],
    [(C 0 0, B 1), (C 0 1, B 3), (C 0 2, B 4),
     (C 0 3, B 0), (C 0 4, B 2)], 0⟩, []⟩

/-- I: return x. -/
def ruleI : Ix.Rule signature :=
  ⟨.onLeaf, .leaf, ⟨[], [(B 0, B 1)], 0⟩, []⟩
/-- K: return q and erase x. -/
def ruleK : Ix.Rule signature :=
  ⟨.onLeaf, .stem, ⟨[.erase], [(B 2, B 1), (C 0 0, B 0)], 0⟩, []⟩
/-- C: q x r. -/
def ruleC : Ix.Rule signature :=
  ⟨.onLeaf, .fork, ⟨[.app, .app],
    [(C 0 0, B 2), (C 0 1, B 0), (C 0 2, C 1 0),
     (C 1 1, B 3), (C 1 2, B 1)], 0⟩, []⟩
/-- W: b x x, with one explicit duplicator. -/
def ruleW : Ix.Rule signature :=
  ⟨.onStem, .leaf, ⟨[.dup, .app, .app],
    [(C 0 0, B 1), (C 0 1, C 1 1), (C 0 2, C 2 1),
     (C 1 0, B 0), (C 1 2, C 2 0), (C 2 2, B 2)], 0⟩, []⟩
/-- B: f (b x). -/
def ruleB : Ix.Rule signature :=
  ⟨.onStem, .stem, ⟨[.app, .app],
    [(C 0 0, B 0), (C 0 1, B 1), (C 0 2, C 1 1),
     (C 1 0, B 3), (C 1 2, B 2)], 0⟩, []⟩
/-- B-prime: f (g (b x)). -/
def ruleBp : Ix.Rule signature :=
  ⟨.onStem, .fork, ⟨[.app, .app, .app],
    [(C 0 0, B 0), (C 0 1, B 1), (C 0 2, C 1 1),
     (C 1 0, B 4), (C 1 2, C 2 1), (C 2 0, B 3), (C 2 2, B 2)], 0⟩, []⟩
/-- Leaf triage: c d b, with every arm returned. -/
def ruleTl : Ix.Rule signature :=
  ⟨.onFork, .leaf, ⟨[.app, .app],
    [(C 0 0, B 0), (C 0 1, B 1), (C 0 2, C 1 0),
     (C 1 1, B 2), (C 1 2, B 3)], 0⟩, []⟩
/-- Stem triage: d c b u. -/
def ruleTs : Ix.Rule signature :=
  ⟨.onFork, .stem, ⟨[.app, .app, .app],
    [(C 0 0, B 1), (C 0 1, B 0), (C 0 2, C 1 0),
     (C 1 1, B 2), (C 1 2, C 2 0), (C 2 1, B 4), (C 2 2, B 3)], 0⟩, []⟩
/-- Fork triage: b c d u v. -/
def ruleTf : Ix.Rule signature :=
  ⟨.onFork, .fork, ⟨[.app, .app, .app, .app],
    [(C 0 0, B 2), (C 0 1, B 0), (C 0 2, C 1 0),
     (C 1 1, B 1), (C 1 2, C 2 0), (C 2 1, B 4),
     (C 2 2, C 3 0), (C 3 1, B 5), (C 3 2, B 3)], 0⟩, []⟩

/-- Copy one producer layer, recursively copying its children. -/
def copyRule : Kind → Ix.Rule signature
  | .stem => ⟨.dup, .stem, ⟨[.dup, .stem, .stem],
      [(C 0 0, B 2), (C 0 1, C 1 1), (C 0 2, C 2 1),
       (C 1 0, B 0), (C 2 0, B 1)], 0⟩, []⟩
  | .fork => ⟨.dup, .fork, ⟨[.dup, .dup, .fork, .fork],
      [(C 0 0, B 2), (C 1 0, B 3), (C 0 1, C 2 1),
       (C 0 2, C 3 1), (C 1 1, C 2 2), (C 1 2, C 3 2),
       (C 2 0, B 0), (C 3 0, B 1)], 0⟩, []⟩
  | _ => ⟨.dup, .leaf, ⟨[.leaf, .leaf], [(C 0 0, B 0), (C 1 0, B 1)], 0⟩, []⟩

/-- Erase one producer layer, recursively erasing its children. -/
def eraseRule : Kind → Ix.Rule signature
  | .stem => ⟨.erase, .stem, ⟨[.erase], [(C 0 0, B 0)], 0⟩, []⟩
  | .fork => ⟨.erase, .fork, ⟨[.erase, .erase], [(C 0 0, B 0), (C 1 0, B 1)], 0⟩, []⟩
  | _ => ⟨.erase, .leaf, ⟨[], [], 0⟩, []⟩

/-- All 21 interactions, with consumers on the left. -/
def table : Ix.Table signature :=
  [appLeaf, appStem, appFork, dispatchLeaf, dispatchStem, dispatchFork,
   ruleI, ruleK, ruleC, ruleW, ruleB, ruleBp, ruleTl, ruleTs, ruleTf,
   copyRule .leaf, copyRule .stem, copyRule .fork,
   eraseRule .leaf, eraseRule .stem, eraseRule .fork]

/-- Every local socket is used exactly once. -/
theorem table_wellFormed : Ix.WellFormed table := by decide
/-- Every unordered pair has at most one rule. -/
theorem table_deterministic : Ix.Deterministic table := by decide
/-- All interactions have opposite kind-level polarities. -/
theorem table_polarized : Ix.Polarized table producer := by
  unfold Ix.Polarized
  decide
/-- Every consumer can interact with every producer. -/
theorem table_covered (c p : Kind) (hc : producer c = false) (hp : producer p = true) :
    ∃ r ∈ table, r.left = c ∧ r.right = p := by
  cases c <;> cases p <;> simp_all [producer]
  all_goals first
    | exact ⟨appLeaf, by decide, rfl, rfl⟩
    | exact ⟨appStem, by decide, rfl, rfl⟩
    | exact ⟨appFork, by decide, rfl, rfl⟩
    | exact ⟨dispatchLeaf, by decide, rfl, rfl⟩
    | exact ⟨dispatchStem, by decide, rfl, rfl⟩
    | exact ⟨dispatchFork, by decide, rfl, rfl⟩
    | exact ⟨ruleI, by decide, rfl, rfl⟩
    | exact ⟨ruleK, by decide, rfl, rfl⟩
    | exact ⟨ruleC, by decide, rfl, rfl⟩
    | exact ⟨ruleW, by decide, rfl, rfl⟩
    | exact ⟨ruleB, by decide, rfl, rfl⟩
    | exact ⟨ruleBp, by decide, rfl, rfl⟩
    | exact ⟨ruleTl, by decide, rfl, rfl⟩
    | exact ⟨ruleTs, by decide, rfl, rfl⟩
    | exact ⟨ruleTf, by decide, rfl, rfl⟩
    | exact ⟨copyRule .leaf, by decide, rfl, rfl⟩
    | exact ⟨copyRule .stem, by decide, rfl, rfl⟩
    | exact ⟨copyRule .fork, by decide, rfl, rfl⟩
    | exact ⟨eraseRule .leaf, by decide, rfl, rfl⟩
    | exact ⟨eraseRule .stem, by decide, rfl, rfl⟩
    | exact ⟨eraseRule .fork, by decide, rfl, rfl⟩

/-- The complete consumer/producer plane as a bounded executable check. -/
def coverageCheck : Bool :=
  ([Kind.app, .dispatch, .onLeaf, .onStem, .onFork, .dup, .erase].all fun c =>
    [Kind.leaf, .stem, .fork].all fun p => table.any fun r =>
      (@decide (r.left = c) (signature.kindDecEq r.left c) &&
       @decide (r.right = p) (signature.kindDecEq r.right p)))

/-- Kernel check of all 7 × 3 consumer/producer pairs. -/
theorem coverage_checked : coverageCheck = true := by decide

/-- The W1 diamond, specialized to this table. -/
theorem strong_confluence {N A D : Ix.Net signature} (hw : Ix.WF N)
    (ha : Ix.Step table N A) (hd : Ix.Step table N D) :
    A = D ∨ ∃ E, Ix.Step table A E ∧ Ix.Step table D E :=
  Ix.strong_confluence table_wellFormed table_deterministic hw ha hd

/-- Both the normal form and its exact finishing length are unique. -/
theorem finishing_unique {N F G : Ix.Net signature} {n k : Nat} (hw : Ix.WF N)
    (h : Ix.Steps table N n F) (hf : Ix.Normal table F)
    (g : Ix.Steps table N k G) (hg : Ix.Normal table G) : k = n ∧ G = F :=
  Ix.Steps.unique table_wellFormed table_deterministic hw h hf g hg

/-- Exact interaction lengths agree for all finishing schedules. -/
theorem equal_lengths {N F G : Ix.Net signature} {n k : Nat} (hw : Ix.WF N)
    (h : Ix.Steps table N n F) (hf : Ix.Normal table F)
    (g : Ix.Steps table N k G) (hg : Ix.Normal table G) : k = n :=
  (finishing_unique hw h hf g hg).1

/-- A known finishing run bounds every prefix in every schedule. -/
theorem finishing_bound {N F G : Ix.Net signature} {n k : Nat} (hw : Ix.WF N)
    (h : Ix.Steps table N n F) (hf : Ix.Normal table F)
    (g : Ix.Steps table N k G) : k ≤ n ∧ Ix.Steps table G (n - k) F :=
  Ix.Steps.bound table_wellFormed table_deterministic hw h hf g

end TreeCalculus.Ltc.Interaction
