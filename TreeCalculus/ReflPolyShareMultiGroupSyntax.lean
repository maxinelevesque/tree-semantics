/-
# Combined multi-coordinate simultaneous groups and tier composition

**`rps14MultiGroupCheck`** checks a finite hierarchy whose groups have a fixed
normal arity and finitely many components. Recursive occurrences identify a
component and a direct child of one coordinate, retaining all other normal
coordinates and the literal full safe tuple. Earlier-group calls carry a
checked vector of original coordinate projections and a computed safe value.
**`rps14MultiGroupValues`** gives independent equations by sum-size descent.

Not proved here. This module defines the language and literal compiler; it
does not by itself establish a complete compiled-key cover or a memo runtime
bound. No computed safe result becomes normal data, and no efficient heap,
hashing, equality, allocation or expanded serialization is asserted.
-/
import TreeCalculus.ReflPolyShareMultiExecution

namespace TreeCalculus
namespace Tree

inductive rps14MultiGroupExpr where
  | normal : Nat → rps14MultiGroupExpr
  | safe | leaf
  | stem : rps14MultiGroupExpr → rps14MultiGroupExpr
  | fork : rps14MultiGroupExpr → rps14MultiGroupExpr → rps14MultiGroupExpr
  | peek : rps14MultiGroupExpr → rps14MultiGroupExpr → rps14MultiGroupExpr → rps14MultiGroupExpr → rps14MultiGroupExpr
  | coordinate : Nat → Nat → rps14MultiGroupExpr → rps14MultiGroupExpr
  | lower : Nat → List Nat → rps14MultiGroupExpr → rps14MultiGroupExpr
  deriving DecidableEq, Repr

def rps14MultiGroupCheckE (a m base : Nat) (arity : Nat → Nat) : rps14MultiGroupExpr → Bool
  | .normal i => decide (i<a)
  | .safe | .leaf => true
  | .stem e => rps14MultiGroupCheckE a m base arity e
  | .fork e f => rps14MultiGroupCheckE a m base arity e && rps14MultiGroupCheckE a m base arity f
  | .peek e f g h => rps14MultiGroupCheckE a m base arity e && rps14MultiGroupCheckE a m base arity f &&
      rps14MultiGroupCheckE a m base arity g && rps14MultiGroupCheckE a m base arity h
  | .coordinate i j arg => decide (i<a) && decide (j<m) && decide (arg=.safe)
  | .lower f π arg => decide (f<base) && decide (π.length=arity f) &&
      π.all (fun i => decide (i<a)) && rps14MultiGroupCheckE a m base arity arg

def rps14MultiGroupRec (ns : List Tree) :=
  ∀ (j i : Nat) (u : Tree), (∃ t, ns[i]?=some t ∧ u ∈ rps14MultiChildren t) → Tree → Tree

def rps14MultiGroupProject (ns : List Tree) (π : List Nat) : List Tree :=
  π.map (fun i => ns[i]?.getD .leaf)

def rps14MultiGroupExprValue (ns : List Tree) (s : Tree) (R : rps14MultiGroupRec ns)
    (L : Nat → List Tree → Tree → Tree) : rps14MultiGroupExpr → Tree
  | .normal i => ns[i]?.getD .leaf
  | .safe => s
  | .leaf => .leaf
  | .stem e => .stem (rps14MultiGroupExprValue ns s R L e)
  | .fork e f => .fork (rps14MultiGroupExprValue ns s R L e) (rps14MultiGroupExprValue ns s R L f)
  | .peek e f g h => match rps14MultiGroupExprValue ns s R L e with
      | .leaf => rps14MultiGroupExprValue ns s R L f
      | .stem _ => rps14MultiGroupExprValue ns s R L g
      | .fork _ _ => rps14MultiGroupExprValue ns s R L h
  | .coordinate i j arg =>
      let z := rps14MultiGroupExprValue ns s R L arg
      match hi : ns[i]? with
      | none => .leaf
      | some .leaf => z
      | some (.stem u) => R j i u ⟨.stem u,hi,by simp [rps14MultiChildren]⟩ z
      | some (.fork u v) => .fork (R j i u ⟨.fork u v,hi,by simp [rps14MultiChildren]⟩ z)
          (R j i v ⟨.fork u v,hi,by simp [rps14MultiChildren]⟩ z)
  | .lower f π arg => L f (rps14MultiGroupProject ns π) (rps14MultiGroupExprValue ns s R L arg)

/-- All components at one tuple are defined simultaneously from strictly
smaller coordinate tuples; the lower-group interpretation is independent. -/
def rps14MultiGroupValues (es : List rps14MultiGroupExpr) (L : Nat → List Tree → Tree → Tree)
    (ns : List Tree) (s : Tree) : List Tree :=
  es.map (rps14MultiGroupExprValue ns s (fun j i u hchild z =>
    (rps14MultiGroupValues es L (rps14MultiReplace ns i u) z)[j]?.getD .leaf) L)
termination_by rps14MultiMeasure ns
decreasing_by
  obtain ⟨t,ht,hc⟩ := hchild
  exact rps14MultiReplace_decreases ht hc

def rps14MultiGroupResult (es : List rps14MultiGroupExpr) (L : Nat → List Tree → Tree → Tree)
    (ns : List Tree) (s : Tree) (e : rps14MultiGroupExpr) : Tree :=
  rps14MultiGroupExprValue ns s (fun j i u _ z =>
    (rps14MultiGroupValues es L (rps14MultiReplace ns i u) z)[j]?.getD .leaf) L e

theorem rps14MultiGroupValues_map (es : List rps14MultiGroupExpr) (L : Nat → List Tree → Tree → Tree)
    (ns : List Tree) (s : Tree) :
    rps14MultiGroupValues es L ns s=es.map (rps14MultiGroupResult es L ns s) := by
  rw [rps14MultiGroupValues]
  rfl

theorem rps14MultiGroupValue_get {es : List rps14MultiGroupExpr} {L : Nat → List Tree → Tree → Tree}
    {ns : List Tree} {s : Tree} {j : Nat} {e : rps14MultiGroupExpr} (he : es[j]?=some e) :
    (rps14MultiGroupValues es L ns s)[j]?.getD .leaf=rps14MultiGroupResult es L ns s e := by
  simp only [rps14MultiGroupValues_map,List.getElem?_map,he,Option.map_some,Option.getD_some]

/-- Compile a complete normal projection vector, including its tuple spine. -/
def rps14MultiGroupProjectFO (ti : Nat) : List Nat → FO
  | [] => .leaf
  | i::π => .fork (rps14MultiNthFO i (.var ti)) (rps14MultiGroupProjectFO ti π)

def rps14MultiGroupCallFO (f i ti si ui : Nat) : FO :=
  .call f (.fork (rps14MultiUpdateFO i ti ui) (.var si))

def rps14MultiGroupExprFO (base ti si : Nat) : rps14MultiGroupExpr → FO
  | .normal i => rps14MultiNthFO i (.var ti)
  | .safe => .var si
  | .leaf => .leaf
  | .stem e => .stem (rps14MultiGroupExprFO base ti si e)
  | .fork e f => .fork (rps14MultiGroupExprFO base ti si e) (rps14MultiGroupExprFO base ti si f)
  | .peek e f g h => .case (rps14MultiGroupExprFO base ti si e) (rps14MultiGroupExprFO base ti si f)
      (rps14MultiGroupExprFO base (ti+1) (si+1) g) (rps14MultiGroupExprFO base (ti+2) (si+2) h)
  | .coordinate i j arg => .case (rps14MultiNthFO i (.var ti)) (rps14MultiGroupExprFO base ti si arg)
      (.call (base+j) (.fork (rps14MultiUpdateFO i (ti+1) 0) (rps14MultiGroupExprFO base (ti+1) (si+1) arg)))
      (.fork (.call (base+j) (.fork (rps14MultiUpdateFO i (ti+2) 1) (rps14MultiGroupExprFO base (ti+2) (si+2) arg)))
        (.call (base+j) (.fork (rps14MultiUpdateFO i (ti+2) 0) (rps14MultiGroupExprFO base (ti+2) (si+2) arg))))
  | .lower f π arg => .call f (.fork (rps14MultiGroupProjectFO ti π) (rps14MultiGroupExprFO base ti si arg))

def rps14MultiGroupBody (base : Nat) (e : rps14MultiGroupExpr) : FO :=
  .case (.var 0) .leaf .leaf (rps14MultiGroupExprFO base 1 0 e)

inductive rps14MultiGroupModule where
  | empty
  | group : rps14MultiGroupModule → Nat → List rps14MultiGroupExpr → rps14MultiGroupModule
  deriving DecidableEq, Repr

def rps14MultiGroupCount : rps14MultiGroupModule → Nat
  | .empty => 0
  | .group prior _ es => rps14MultiGroupCount prior+es.length

def rps14MultiGroupArity : rps14MultiGroupModule → Nat → Nat
  | .empty,_ => 0
  | .group prior a _,f => if f<rps14MultiGroupCount prior then rps14MultiGroupArity prior f else a

def rps14MultiGroupProgram : rps14MultiGroupModule → List FO
  | .empty => []
  | .group prior _ es => rps14MultiGroupProgram prior ++ es.map (rps14MultiGroupBody (rps14MultiGroupCount prior))

def rps14MultiGroupCheck : rps14MultiGroupModule → Bool
  | .empty => true
  | .group prior a es => rps14MultiGroupCheck prior &&
      es.all (rps14MultiGroupCheckE a es.length (rps14MultiGroupCount prior) (rps14MultiGroupArity prior))

def rps14MultiGroupValue : rps14MultiGroupModule → Nat → List Tree → Tree → Tree
  | .empty,_,_,_ => .leaf
  | .group prior _ es,f,ns,s => if f<rps14MultiGroupCount prior then rps14MultiGroupValue prior f ns s else
      (rps14MultiGroupValues es (rps14MultiGroupValue prior) ns s)[f-rps14MultiGroupCount prior]?.getD .leaf

def rps14MultiGroupCompile (A : rps14MultiGroupModule) (f : Nat) : Tree := fxEntry (rps14MultiGroupProgram A) f

theorem rps14MultiGroupProgram_length (A : rps14MultiGroupModule) :
    (rps14MultiGroupProgram A).length=rps14MultiGroupCount A := by
  induction A <;> simp_all [rps14MultiGroupProgram,rps14MultiGroupCount,List.length_append]

/-- Two components, arity two, and real descent in either coordinate. -/
def rps14MultiGroupPair : List rps14MultiGroupExpr :=
  [.fork (.coordinate 0 0 .safe) (.coordinate 1 1 .safe),
   .fork (.coordinate 1 0 .safe) (.coordinate 0 1 .safe)]

/-- The later group supplies a reordered/duplicated normal projection vector
and safe data computed from its own two-coordinate recursive components. -/
def rps14MultiGroupComposed : rps14MultiGroupModule :=
  .group (.group .empty 2 rps14MultiGroupPair) 2
    [.lower 1 [1,0] (.fork (.coordinate 0 0 .safe) (.coordinate 1 0 .safe)),
     .lower 0 [0,0] (.coordinate 1 1 .safe)]

theorem rps14MultiGroupComposed_checked : rps14MultiGroupCheck rps14MultiGroupComposed=true := rfl

theorem rps14MultiGroupHistory_rejected : rps14MultiGroupCheck
    (.group .empty 2 [.fork (.coordinate 0 0 (.fork .leaf .safe))
      (.coordinate 1 0 (.fork (.stem .leaf) .safe))])=false := by decide +kernel

end Tree
end TreeCalculus
