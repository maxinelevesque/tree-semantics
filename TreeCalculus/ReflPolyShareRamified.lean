/-
# Binary structural folds with immutable external safe parameters

The two-tier syntax separates the normal root, the opaque safe root and
recursive child calls. Recursive results may occur repeatedly, and fork
clauses can combine both children's independent results. The raw syntax
allows a changed safe argument, but **`rps14CheckE`** accepts a recursive
edge only when that argument is literally the original safe root. Local
`peek` observes one constructor; it cannot turn a safe value into a normal
recursive argument. A tuple of safe parameters is represented by one root,
which remains present in the complete compiled argument and cache key.

**`rps14Double_checked`** accepts one fixed doubled-demand fold;
**`rps14History_rejected`** rejects the two growing safe histories. The
independent structural equations and the FO compiler are definitions, with
repeated slots emitted as repeated literal `.call` expressions.

Not proved here. The single-group two-tier instance precedes simultaneous
groups and tier composition. Compiler realization, complete compiled trace
coverage and memo-polynomial execution are further obligations; accepting
syntax alone does not establish them. Expanded tree output is not charged
as if it were a graph.
-/
import TreeCalculus.ReflPolyShareTrace

namespace TreeCalculus
namespace Tree

/-- Which structural clause is being checked. -/
inductive rps14Phase where
  | zero | unary | binary
  deriving DecidableEq, Repr

/-- A local safe expression. Recursive slots name only the normal children. -/
inductive rps14Expr where
  | normal | safe | leaf
  | stem : rps14Expr → rps14Expr
  | fork : rps14Expr → rps14Expr → rps14Expr
  | peek : rps14Expr → rps14Expr → rps14Expr → rps14Expr → rps14Expr
  | recur : Bool → rps14Expr → rps14Expr
  deriving DecidableEq, Repr

/-- Only structurally present children may be demanded. `false` is left. -/
def rps14Allowed : rps14Phase → Bool → Bool
  | .zero, _ => false
  | .unary, false => true
  | .unary, true => false
  | .binary, _ => true

/-- Every recursive edge preserves the entire original safe tuple literally. -/
def rps14CheckE (p : rps14Phase) : rps14Expr → Bool
  | .normal | .safe | .leaf => true
  | .stem e => rps14CheckE p e
  | .fork a b => rps14CheckE p a && rps14CheckE p b
  | .peek e a b c => rps14CheckE p e && rps14CheckE p a && rps14CheckE p b && rps14CheckE p c
  | .recur side arg => rps14Allowed p side && decide (arg = .safe)

/-- An independent local interpretation; calls receive explicit return maps. -/
def rps14ExprValue (n s : Tree) (R : Bool → Tree → Tree) : rps14Expr → Tree
  | .normal => n
  | .safe => s
  | .leaf => .leaf
  | .stem e => .stem (rps14ExprValue n s R e)
  | .fork a b => .fork (rps14ExprValue n s R a) (rps14ExprValue n s R b)
  | .peek e a b c =>
    match rps14ExprValue n s R e with
    | .leaf => rps14ExprValue n s R a
    | .stem _ => rps14ExprValue n s R b
    | .fork _ _ => rps14ExprValue n s R c
  | .recur side arg => R side (rps14ExprValue n s R arg)

/-- A single simultaneous component's three structural clauses. -/
structure rps14Def where
  zero : rps14Expr
  unary : rps14Expr
  binary : rps14Expr
  deriving DecidableEq, Repr

/-- The initial two-tier checker, without supplied complexity annotations. -/
def rps14Check (d : rps14Def) : Bool :=
  rps14CheckE .zero d.zero && rps14CheckE .unary d.unary && rps14CheckE .binary d.binary

/-- Structural equations are independent of compiler and memo execution. -/
def rps14Value (d : rps14Def) : Tree → Tree → Tree
  | .leaf, s => rps14ExprValue .leaf s (fun _ _ => .leaf) d.zero
  | .stem u, s => rps14ExprValue (.stem u) s
      (fun side z => if side then .leaf else rps14Value d u z) d.unary
  | .fork u v, s => rps14ExprValue (.fork u v) s
      (fun side z => if side then rps14Value d v z else rps14Value d u z) d.binary

/-- Compile a local expression. All indices shift together under inspection. -/
def rps14ExprFO (f ni si li ri : Nat) : rps14Expr → FO
  | .normal => .var ni
  | .safe => .var si
  | .leaf => .leaf
  | .stem e => .stem (rps14ExprFO f ni si li ri e)
  | .fork a b => .fork (rps14ExprFO f ni si li ri a) (rps14ExprFO f ni si li ri b)
  | .peek e a b c => .case (rps14ExprFO f ni si li ri e)
      (rps14ExprFO f ni si li ri a)
      (rps14ExprFO f (ni+1) (si+1) (li+1) (ri+1) b)
      (rps14ExprFO f (ni+2) (si+2) (li+2) (ri+2) c)
  | .recur side arg => .call f (.fork (.var (if side then ri else li))
      (rps14ExprFO f ni si li ri arg))

/-- Arguments are complete `(normal,safe)` pairs. Malformed outer shapes
return leaf. The outer fork branch binds `[safe,normal,argument]`. -/
def rps14Body (f : Nat) (d : rps14Def) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (rps14ExprFO f 1 0 1 1 d.zero)
      (rps14ExprFO f 2 1 0 0 d.unary)
      (rps14ExprFO f 3 2 1 0 d.binary))

def rps14Prog (d : rps14Def) : List FO := [rps14Body 0 d]

def rps14Compile (d : rps14Def) : Tree := fxEntry (rps14Prog d) 0

/-- One fixed accepted program; program code does not grow with its input. -/
def rps14Double : rps14Def :=
  ⟨.safe,.fork (.recur false .safe) (.recur false .safe),
    .fork (.recur false .safe) (.recur true .safe)⟩

theorem rps14Double_checked : rps14Check rps14Double = true := rfl

/-- The dangerous safe-history recurrence is representable as raw syntax,
but fails the immutable-parameter check. -/
def rps14History : rps14Def :=
  ⟨.safe,.fork (.recur false (.fork .leaf .safe))
    (.recur false (.fork (.stem .leaf) .safe)),.leaf⟩

theorem rps14History_rejected : rps14Check rps14History = false := by decide +kernel

/-- The recursive slots literally repeat the same complete call in unary code. -/
theorem rps14Double_unary_code :
    rps14ExprFO 0 2 1 0 0 rps14Double.unary =
      .fork (.call 0 (.fork (.var 0) (.var 1)))
        (.call 0 (.fork (.var 0) (.var 1))) := rfl

/-- Independent unary result equations. -/
def rps14Doubled (s : Tree) : Nat → Tree
  | 0 => s
  | j+1 => .fork (rps14Doubled s j) (rps14Doubled s j)

theorem rps14Double_value (s : Tree) (j : Nat) :
    rps14Value rps14Double (num j) s = rps14Doubled s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Tree.fork (rps14Value rps14Double (num j) s) (rps14Value rps14Double (num j) s) =
      Tree.fork (rps14Doubled s j) (rps14Doubled s j)
    rw [ih]

/-- The fixed compiler body executes the independent doubled equations. -/
theorem rps14Double_run (j : Nat) (s : Tree) :
    Run (rps14Prog rps14Double) [.fork (num j) s] (rps14Body 0 rps14Double)
      (rps14Doubled s j) := by
  induction j with
  | zero =>
    exact .caseFork (.var rfl) (.caseLeaf (.var rfl) (.var rfl))
  | succ j ih =>
    have hc : Run (rps14Prog rps14Double)
        [num j,s,num (j+1),.fork (num (j+1)) s]
        (.call 0 (.fork (.var 0) (.var 1))) (rps14Doubled s j) :=
      .call (.fork (.var rfl) (.var rfl)) rfl ih
    exact .caseFork (.var rfl) (.caseStem (.var rfl) (.fork hc hc))

/-- The fixed actual `fxEntry` program terminates, under strict and disp
semantics, for every unary normal input and arbitrarily large safe root. -/
theorem rps14Double_eval (j : Nat) (s : Tree) :
    (∃ k, EvalC (rps14Compile rps14Double) (.fork (num j) s) (rps14Doubled s j) k) ∧
    EvalD (rps14Compile rps14Double) (.fork (num j) s) (rps14Doubled s j) := by
  obtain ⟨k,n,h⟩ := gcRunC_of_run (rps14Double_run j s)
  have ht := gcEntry (gcSim h)
  exact ⟨⟨_,ht⟩,ht.eval.evalD⟩

/-- Expanded tree size grows exponentially, even when its graph can share roots. -/
theorem rps14Doubled_size (s : Tree) (j : Nat) :
    (rps14Doubled s j).size+1 = 2^j*(s.size+1) := by
  induction j with
  | zero => simp [rps14Doubled]
  | succ j ih =>
    simp only [rps14Doubled,Tree.size,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (s.size+1),← Nat.mul_assoc,Nat.mul_comm (2^j*(s.size+1)) 2,Nat.two_mul]
    omega

end Tree
end TreeCalculus
