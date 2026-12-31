/-
# An eager interaction table for tree calculus

`Kind` and **`treeSig`** give three constructor producers and five consumers.
**`eagerTable`** contains the fifteen consumer/constructor interactions, with
direct auxiliary ports for triage arms. `eagerTable_wellFormed`,
`eagerTable_deterministic`, `eagerTable_polarized`, and `eagerTable_covered`
check linear wiring, unique rules, opposite principal polarities, and coverage.
`eager_strong_confluence`, `eager_unique`, `eager_bound`, and
`eager_no_infinite_run` specialize the general substrate theorems.

This is an independent eager design. [disp] The suspension/pair/unpair ROM in
`docs/interaction-nets/disp-ic.md` sections 2.2–2.4 is a precedent; this table
has none of those agents and uses the substrate's unrestricted arities.

Not proved here. Kind polarity is not port polarity or a reachability theorem.
Compilation, readback, and simulation require separate proofs. No termination
claim is made without a supplied finishing run.
-/
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ix.TC

/-- Constructors L/S/F; application A; triage T/Sel; duplication D; erasure E. -/
inductive Kind where
  | L | S | F | A | T | Sel | D | E
  deriving DecidableEq, Repr

/-- Auxiliary order: S(child), F(left,right), A(arg,res), T(y,z,res),
Sel(w,x,y,res), D(out₀,out₁). -/
def treeSig : Signature where
  Kind := Kind
  arity := fun | .L => 0 | .S => 1 | .F => 2 | .A => 2
               | .T => 3 | .Sel => 4 | .D => 2 | .E => 0
  kindDecEq := inferInstance

/-- True exactly on constructor producers. -/
def producer : Kind → Bool
  | .L | .S | .F => true
  | _ => false

/-- Consumer principals are opposite to constructor principals. -/
def consumer (k : Kind) : Bool := !producer k

/-- Applying a leaf builds a stem. Boundary: arg,res. -/
def ruleAL : Rule treeSig :=
  ⟨.A, .L, ⟨[.S], [(.boundary 0, .cell 0 1), (.boundary 1, .cell 0 0)], 0⟩, []⟩

/-- Applying a stem builds a fork. Boundary: arg,res,u. -/
def ruleAS : Rule treeSig :=
  ⟨.A, .S, ⟨[.F], [(.boundary 0, .cell 0 2), (.boundary 1, .cell 0 0),
    (.boundary 2, .cell 0 1)], 0⟩, []⟩

/-- Applying a fork dispatches on its left child. Boundary: z,res,u,y. -/
def ruleAF : Rule treeSig :=
  ⟨.A, .F, ⟨[.T], [(.boundary 0, .cell 0 2), (.boundary 1, .cell 0 3),
    (.boundary 2, .cell 0 0), (.boundary 3, .cell 0 1)], 0⟩, []⟩

/-- K returns y and explicitly erases z. Boundary: y,z,res. -/
def ruleTL : Rule treeSig :=
  ⟨.T, .L, ⟨[.E], [(.boundary 0, .boundary 2), (.boundary 1, .cell 0 0)], 0⟩, []⟩

/-- S makes a duplicator and applications (x z₀), (y z₁), and their application.
Fresh cells: D,A₁,A₂,A₃. Boundary: y,z,res,x. -/
def ruleTS : Rule treeSig :=
  ⟨.T, .S, ⟨[.D, .A, .A, .A],
    [(.boundary 0, .cell 2 0), (.boundary 1, .cell 0 0),
     (.boundary 2, .cell 3 2), (.boundary 3, .cell 1 0),
     (.cell 0 1, .cell 1 1), (.cell 0 2, .cell 2 1),
     (.cell 1 2, .cell 3 0), (.cell 2 2, .cell 3 1)], 0⟩, []⟩

/-- Nested triage dispatches on z. Boundary: y,z,res,w,x. -/
def ruleTF : Rule treeSig :=
  ⟨.T, .F, ⟨[.Sel], [(.boundary 0, .cell 0 3), (.boundary 1, .cell 0 0),
    (.boundary 2, .cell 0 4), (.boundary 3, .cell 0 1),
    (.boundary 4, .cell 0 2)], 0⟩, []⟩

/-- Leaf triage returns w and erases x,y. Boundary: w,x,y,res. -/
def ruleSelL : Rule treeSig :=
  ⟨.Sel, .L, ⟨[.E, .E], [(.boundary 0, .boundary 3),
    (.boundary 1, .cell 0 0), (.boundary 2, .cell 1 0)], 0⟩, []⟩

/-- Stem triage applies x to u, erasing w,y. Boundary: w,x,y,res,u. -/
def ruleSelS : Rule treeSig :=
  ⟨.Sel, .S, ⟨[.A, .E, .E], [(.boundary 0, .cell 1 0),
    (.boundary 1, .cell 0 0), (.boundary 2, .cell 2 0),
    (.boundary 3, .cell 0 2), (.boundary 4, .cell 0 1)], 0⟩, []⟩

/-- Fork triage applies (y u) to v, erasing w,x. Boundary: w,x,y,res,u,v. -/
def ruleSelF : Rule treeSig :=
  ⟨.Sel, .F, ⟨[.A, .A, .E, .E], [(.boundary 0, .cell 2 0),
    (.boundary 1, .cell 3 0), (.boundary 2, .cell 0 0),
    (.boundary 3, .cell 1 2), (.boundary 4, .cell 0 1),
    (.boundary 5, .cell 1 1), (.cell 0 2, .cell 1 0)], 0⟩, []⟩

/-- Copy a leaf onto the two outputs. -/
def ruleDL : Rule treeSig :=
  ⟨.D, .L, ⟨[.L, .L], [(.boundary 0, .cell 0 0),
    (.boundary 1, .cell 1 0)], 0⟩, []⟩

/-- Copy a stem, propagating a duplicator onto its child. -/
def ruleDS : Rule treeSig :=
  ⟨.D, .S, ⟨[.S, .S, .D], [(.boundary 0, .cell 0 0),
    (.boundary 1, .cell 1 0), (.boundary 2, .cell 2 0),
    (.cell 0 1, .cell 2 1), (.cell 1 1, .cell 2 2)], 0⟩, []⟩

/-- Copy a fork, propagating a duplicator onto each child. -/
def ruleDF : Rule treeSig :=
  ⟨.D, .F, ⟨[.F, .F, .D, .D], [(.boundary 0, .cell 0 0),
    (.boundary 1, .cell 1 0), (.boundary 2, .cell 2 0),
    (.boundary 3, .cell 3 0), (.cell 0 1, .cell 2 1),
    (.cell 1 1, .cell 2 2), (.cell 0 2, .cell 3 1),
    (.cell 1 2, .cell 3 2)], 0⟩, []⟩

/-- Erase a leaf without producing agents or loops. -/
def ruleEL : Rule treeSig := ⟨.E, .L, ⟨[], [], 0⟩, []⟩

/-- Erase a stem, propagating an eraser onto its child. -/
def ruleES : Rule treeSig :=
  ⟨.E, .S, ⟨[.E], [(.boundary 0, .cell 0 0)], 0⟩, []⟩

/-- Erase a fork, propagating erasers onto its children. -/
def ruleEF : Rule treeSig :=
  ⟨.E, .F, ⟨[.E, .E], [(.boundary 0, .cell 0 0),
    (.boundary 1, .cell 1 0)], 0⟩, []⟩

/-- The complete five-consumer by three-constructor eager table. -/
def eagerTable : Table treeSig :=
  [ruleAL, ruleAS, ruleAF, ruleTL, ruleTS, ruleTF,
   ruleSelL, ruleSelS, ruleSelF, ruleDL, ruleDS, ruleDF, ruleEL, ruleES, ruleEF]

/-- Every right-hand-side port occurs exactly once. -/
theorem eagerTable_wellFormed : WellFormed eagerTable := by decide

/-- Each unordered kind pair has at most one entry. -/
theorem eagerTable_deterministic : Deterministic eagerTable := by decide

/-- Every rule joins a consumer to a producer at its principal ports. -/
theorem eagerTable_polarized : Polarized eagerTable producer := by
  change ∀ r ∈ eagerTable, producer r.left ≠ producer r.right
  decide

/-- There are no self-pairs; the self-symmetry check holds. -/
theorem eagerTable_selfSymmetric : SelfSymmetric eagerTable := by decide

/-- All fifteen consumer/constructor combinations have a rule. -/
theorem eagerTable_covered (c p : Kind) (hc : consumer c = true)
    (hp : producer p = true) :
    ∃ r ∈ eagerTable, r.left = c ∧ r.right = p := by
  cases c <;> cases p <;> simp_all [consumer, producer]
  all_goals first
    | exact ⟨ruleAL, by decide, rfl, rfl⟩
    | exact ⟨ruleAS, by decide, rfl, rfl⟩
    | exact ⟨ruleAF, by decide, rfl, rfl⟩
    | exact ⟨ruleTL, by decide, rfl, rfl⟩
    | exact ⟨ruleTS, by decide, rfl, rfl⟩
    | exact ⟨ruleTF, by decide, rfl, rfl⟩
    | exact ⟨ruleSelL, by decide, rfl, rfl⟩
    | exact ⟨ruleSelS, by decide, rfl, rfl⟩
    | exact ⟨ruleSelF, by decide, rfl, rfl⟩
    | exact ⟨ruleDL, by decide, rfl, rfl⟩
    | exact ⟨ruleDS, by decide, rfl, rfl⟩
    | exact ⟨ruleDF, by decide, rfl, rfl⟩
    | exact ⟨ruleEL, by decide, rfl, rfl⟩
    | exact ⟨ruleES, by decide, rfl, rfl⟩
    | exact ⟨ruleEF, by decide, rfl, rfl⟩

/-- Two eager steps from a well-formed source close in a diamond. -/
theorem eager_strong_confluence {N A B : Net treeSig} (hw : WF N)
    (ha : Step eagerTable N A) (hb : Step eagerTable N B) :
    A = B ∨ ∃ C, Step eagerTable A C ∧ Step eagerTable B C :=
  Ix.strong_confluence eagerTable_wellFormed eagerTable_deterministic hw ha hb

/-- Finishing eager runs have literally equal named nets and equal lengths. -/
theorem eager_unique {N F G : Net treeSig} {n k : Nat} (hw : WF N)
    (h : Steps eagerTable N n F) (hf : Normal eagerTable F)
    (g : Steps eagerTable N k G) (hg : Normal eagerTable G) : k = n ∧ G = F :=
  Steps.unique eagerTable_wellFormed eagerTable_deterministic hw h hf g hg

/-- Every prefix of a finishing eager run extends to the same result. -/
theorem eager_bound {N F C : Net treeSig} {n k : Nat} (hw : WF N)
    (h : Steps eagerTable N n F) (hf : Normal eagerTable F)
    (g : Steps eagerTable N k C) : k ≤ n ∧ Steps eagerTable C (n - k) F :=
  Steps.bound eagerTable_wellFormed eagerTable_deterministic hw h hf g

/-- One finishing eager run excludes all infinite runs from that source. -/
theorem eager_no_infinite_run {N F : Net treeSig} {n : Nat} (hw : WF N)
    (h : Steps eagerTable N n F) (hf : Normal eagerTable F) :
    ¬ ∃ s : Nat → Net treeSig, s 0 = N ∧ ∀ i, Step eagerTable (s i) (s (i + 1)) :=
  Ix.no_infinite_run eagerTable_wellFormed eagerTable_deterministic hw h hf

end TreeCalculus.Ix.TC
