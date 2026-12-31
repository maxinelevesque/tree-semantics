/-
# Simultaneous components and earlier-group composition

This syntax extends the frozen two-tier instance. Every group has finitely
many components. A recursive slot identifies a child and component; the
compiler emits an ordinary repeated call with the unchanged complete safe
root. Composition can call only an earlier group, with a certified normal
root/child projection and a checked safe expression. A local `peek` observes
one constructor and chooses a branch; it never directs structural descent.

The definitions below do not themselves assert a polynomial bound. The
parametric compiled trace proof must retain the full enclosing function
table, including when invoking an earlier group.

**`rps14PairGroup_checked`** accepts a two-component simultaneous group;
**`rps14ComposedGroup_checked`** accepts an earlier-tier composition using
computed safe values. **`rps14GroupHistory_rejected`** rejects recursive calls
that grow their safe history, while **`rps14Group_repeat_code`** records the
literal repeated calls and their unchanged complete arguments.

Not proved here. These are syntax, checker, independent equations, compiler,
and concrete validation results. Actual compiled trace covers, correctness
and memo-polynomial execution for this hierarchy are separate obligations
discharged in the later GroupTrace, GroupCover and Tiers modules.
-/
import TreeCalculus.ReflPolyShareRamifiedTrace

namespace TreeCalculus
namespace Tree

/-- Certified projections of the current original normal root. -/
inductive rps14NormalSlot where
  | root | left | right
  deriving DecidableEq, Repr

def rps14NormalAllowed (p : rps14Phase) : rps14NormalSlot → Bool
  | .root => true
  | .left => rps14Allowed p false
  | .right => rps14Allowed p true

def rps14NormalValue (n l r : Tree) : rps14NormalSlot → Tree
  | .root => n
  | .left => l
  | .right => r

def rps14NormalIndex (ni li ri : Nat) : rps14NormalSlot → Nat
  | .root => ni
  | .left => li
  | .right => ri

/-- Local safe expressions for a simultaneous structural group. -/
inductive rps14GroupExpr where
  | normal | safe | leaf
  | stem : rps14GroupExpr → rps14GroupExpr
  | fork : rps14GroupExpr → rps14GroupExpr → rps14GroupExpr
  | peek : rps14GroupExpr → rps14GroupExpr → rps14GroupExpr → rps14GroupExpr → rps14GroupExpr
  | recur : Bool → Nat → rps14GroupExpr → rps14GroupExpr
  | lower : Nat → rps14NormalSlot → rps14GroupExpr → rps14GroupExpr
  deriving DecidableEq, Repr

/-- `m` is this group's component count; `base` counts earlier components.
These are syntax checks, not supplied cost or cache-cardinality certificates. -/
def rps14GroupCheckE (m base : Nat) (p : rps14Phase) : rps14GroupExpr → Bool
  | .normal | .safe | .leaf => true
  | .stem e => rps14GroupCheckE m base p e
  | .fork a b => rps14GroupCheckE m base p a && rps14GroupCheckE m base p b
  | .peek e a b c => rps14GroupCheckE m base p e && rps14GroupCheckE m base p a &&
      rps14GroupCheckE m base p b && rps14GroupCheckE m base p c
  | .recur side i arg => rps14Allowed p side && decide (i<m) && decide (arg=.safe)
  | .lower f slot arg => decide (f<base) && rps14NormalAllowed p slot && rps14GroupCheckE m base p arg

/-- Independent equations, with explicit child-component and earlier-group maps. -/
def rps14GroupExprValue (n s l r : Tree) (R : Bool → Nat → Tree → Tree)
    (L : Nat → Tree → Tree → Tree) : rps14GroupExpr → Tree
  | .normal => n
  | .safe => s
  | .leaf => .leaf
  | .stem e => .stem (rps14GroupExprValue n s l r R L e)
  | .fork a b => .fork (rps14GroupExprValue n s l r R L a) (rps14GroupExprValue n s l r R L b)
  | .peek e a b c => match rps14GroupExprValue n s l r R L e with
      | .leaf => rps14GroupExprValue n s l r R L a
      | .stem _ => rps14GroupExprValue n s l r R L b
      | .fork _ _ => rps14GroupExprValue n s l r R L c
  | .recur side i arg => R side i (rps14GroupExprValue n s l r R L arg)
  | .lower f slot arg => L f (rps14NormalValue n l r slot) (rps14GroupExprValue n s l r R L arg)

structure rps14GroupDef where
  zero : rps14GroupExpr
  unary : rps14GroupExpr
  binary : rps14GroupExpr
  deriving DecidableEq, Repr

def rps14GroupCheckD (m base : Nat) (d : rps14GroupDef) : Bool :=
  rps14GroupCheckE m base .zero d.zero && rps14GroupCheckE m base .unary d.unary &&
    rps14GroupCheckE m base .binary d.binary

/-- All components at one normal node are defined simultaneously from the
already defined child vectors. Safe parameters stay external to the group. -/
def rps14GroupValues (ds : List rps14GroupDef) (L : Nat → Tree → Tree → Tree) :
    Tree → Tree → List Tree
  | .leaf, s => ds.map (fun d => rps14GroupExprValue .leaf s .leaf .leaf
      (fun _ _ _ => .leaf) L d.zero)
  | .stem u, s => ds.map (fun d => rps14GroupExprValue (.stem u) s u u
      (fun side i z => if side then .leaf else (rps14GroupValues ds L u z)[i]?.getD .leaf) L d.unary)
  | .fork u v, s => ds.map (fun d => rps14GroupExprValue (.fork u v) s u v
      (fun side i z => if side then (rps14GroupValues ds L v z)[i]?.getD .leaf
        else (rps14GroupValues ds L u z)[i]?.getD .leaf) L d.binary)

/-- Direct compilation repeats recursive occurrences literally. Earlier-group
indices remain unchanged; current-group components start at `base`. -/
def rps14GroupExprFO (base ni si li ri : Nat) : rps14GroupExpr → FO
  | .normal => .var ni
  | .safe => .var si
  | .leaf => .leaf
  | .stem e => .stem (rps14GroupExprFO base ni si li ri e)
  | .fork a b => .fork (rps14GroupExprFO base ni si li ri a) (rps14GroupExprFO base ni si li ri b)
  | .peek e a b c => .case (rps14GroupExprFO base ni si li ri e)
      (rps14GroupExprFO base ni si li ri a)
      (rps14GroupExprFO base (ni+1) (si+1) (li+1) (ri+1) b)
      (rps14GroupExprFO base (ni+2) (si+2) (li+2) (ri+2) c)
  | .recur side i arg => .call (base+i) (.fork (.var (if side then ri else li))
      (rps14GroupExprFO base ni si li ri arg))
  | .lower f slot arg => .call f (.fork (.var (rps14NormalIndex ni li ri slot))
      (rps14GroupExprFO base ni si li ri arg))

def rps14GroupBody (base : Nat) (d : rps14GroupDef) : FO :=
  .case (.var 0) .leaf .leaf (.case (.var 1)
    (rps14GroupExprFO base 1 0 1 1 d.zero)
    (rps14GroupExprFO base 2 1 0 0 d.unary)
    (rps14GroupExprFO base 3 2 1 0 d.binary))

/-- A finite tier hierarchy. Later groups may compose earlier components;
no earlier group can invoke a later group. -/
inductive rps14Module where
  | empty
  | group : rps14Module → List rps14GroupDef → rps14Module
  deriving DecidableEq, Repr

def rps14ModuleProgram : rps14Module → List FO
  | .empty => []
  | .group prior ds => rps14ModuleProgram prior ++ ds.map (rps14GroupBody (rps14ModuleProgram prior).length)

def rps14ModuleCheck : rps14Module → Bool
  | .empty => true
  | .group prior ds => rps14ModuleCheck prior &&
      ds.all (rps14GroupCheckD ds.length (rps14ModuleProgram prior).length)

def rps14ModuleValues : rps14Module → Tree → Tree → List Tree
  | .empty, _, _ => []
  | .group prior ds, n, s => rps14ModuleValues prior n s ++
      rps14GroupValues ds (fun f u z => (rps14ModuleValues prior u z)[f]?.getD .leaf) n s

def rps14ModuleCompile (P : rps14Module) (f : Nat) : Tree := fxEntry (rps14ModuleProgram P) f

/-- One simultaneous binary group: the first component combines left-first
and right-second child components; the other deliberately repeats left-first. -/
def rps14PairGroup : List rps14GroupDef :=
  [⟨.safe,.fork (.recur false 0 .safe) (.recur false 1 .safe),
      .fork (.recur false 0 .safe) (.recur true 1 .safe)⟩,
   ⟨.stem .safe,.fork (.recur false 0 .safe) (.recur false 0 .safe),
      .fork (.recur true 0 .safe) (.recur false 1 .safe)⟩]

theorem rps14PairGroup_checked : rps14ModuleCheck (.group .empty rps14PairGroup)=true := rfl

/-- Later-tier composition consumes a recursive result as a safe argument;
its normal argument remains the certified original normal root. -/
def rps14ComposedGroup : List rps14GroupDef :=
  [⟨.lower 0 .root .safe,
    .lower 1 .root (.fork (.recur false 0 .safe) .safe),
    .lower 0 .root (.fork (.recur false 0 .safe) (.recur true 0 .safe))⟩]

theorem rps14ComposedGroup_checked :
    rps14ModuleCheck (.group (.group .empty rps14PairGroup) rps14ComposedGroup)=true := rfl

/-- Growing safe histories fail in the generalized group checker too. -/
theorem rps14GroupHistory_rejected :
    rps14GroupCheckE 2 0 .unary
      (.fork (.recur false 0 (.fork .leaf .safe))
        (.recur false 1 (.fork (.stem .leaf) .safe)))=false := by decide +kernel

/-- Both ordinary occurrences retain the same complete argument tuple. -/
theorem rps14Group_repeat_code :
    rps14GroupExprFO 7 2 1 0 0 (.fork (.recur false 1 .safe) (.recur false 1 .safe))=
      .fork (.call 8 (.fork (.var 0) (.var 1))) (.call 8 (.fork (.var 0) (.var 1))) := rfl

end Tree
end TreeCalculus
