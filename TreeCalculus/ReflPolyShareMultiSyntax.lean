/-
# Checked arbitrary-arity coordinate folds

**`rps14MultiCheck`** checks all coordinate indices against the fixed arity
and accepts recursive arguments only when they are literally the original
safe tuple. **`rps14MultiValue`** defines independent equations by strict
sum-of-coordinate-sizes descent. **`rps14MultiExprFO`** emits repeated literal
calls and rebuilds only the selected coordinate of the complete normal tuple.

Not proved here. Definitions alone do not establish actual compiled
correctness or a polynomial memo bound; those require the later local trace
proof and the derived product-family cover. Simultaneous multi-coordinate
groups and calls between such groups are not included in this syntax.
-/
import TreeCalculus.ReflPolyShareMultiCompiler

namespace TreeCalculus
namespace Tree

inductive rps14MultiExpr where
  | normal : Nat → rps14MultiExpr
  | safe | leaf
  | stem : rps14MultiExpr → rps14MultiExpr
  | fork : rps14MultiExpr → rps14MultiExpr → rps14MultiExpr
  | peek : rps14MultiExpr → rps14MultiExpr → rps14MultiExpr → rps14MultiExpr → rps14MultiExpr
  | coordinate : Nat → rps14MultiExpr → rps14MultiExpr
  deriving DecidableEq, Repr

def rps14MultiCheckE (a : Nat) : rps14MultiExpr → Bool
  | .normal i => decide (i<a)
  | .safe | .leaf => true
  | .stem e => rps14MultiCheckE a e
  | .fork e f => rps14MultiCheckE a e && rps14MultiCheckE a f
  | .peek e f g h => rps14MultiCheckE a e && rps14MultiCheckE a f && rps14MultiCheckE a g && rps14MultiCheckE a h
  | .coordinate i arg => decide (i<a) && decide (arg=.safe)

def rps14MultiRec (ns : List Tree) :=
  ∀ (i : Nat) (u : Tree), (∃ t, ns[i]?=some t ∧ u ∈ rps14MultiChildren t) → Tree → Tree

/-- The proof argument only certifies structural descent; it is erased from
compiled data and does not erase any coordinate or safe value from a key. -/
def rps14MultiExprValue (ns : List Tree) (s : Tree) (R : rps14MultiRec ns) : rps14MultiExpr → Tree
  | .normal i => ns[i]?.getD .leaf
  | .safe => s
  | .leaf => .leaf
  | .stem e => .stem (rps14MultiExprValue ns s R e)
  | .fork e f => .fork (rps14MultiExprValue ns s R e) (rps14MultiExprValue ns s R f)
  | .peek e f g h => match rps14MultiExprValue ns s R e with
      | .leaf => rps14MultiExprValue ns s R f
      | .stem _ => rps14MultiExprValue ns s R g
      | .fork _ _ => rps14MultiExprValue ns s R h
  | .coordinate i arg =>
      let z := rps14MultiExprValue ns s R arg
      match hi : ns[i]? with
      | none => .leaf
      | some .leaf => z
      | some (.stem u) => R i u ⟨.stem u,hi,by simp [rps14MultiChildren]⟩ z
      | some (.fork u v) => .fork
          (R i u ⟨.fork u v,hi,by simp [rps14MultiChildren]⟩ z)
          (R i v ⟨.fork u v,hi,by simp [rps14MultiChildren]⟩ z)

structure rps14MultiDef where
  arity : Nat
  body : rps14MultiExpr
  deriving DecidableEq, Repr

def rps14MultiCheck (d : rps14MultiDef) : Bool := rps14MultiCheckE d.arity d.body

def rps14MultiValue (d : rps14MultiDef) (ns : List Tree) (s : Tree) : Tree :=
  rps14MultiExprValue ns s (fun i u hchild z => rps14MultiValue d (rps14MultiReplace ns i u) z) d.body
termination_by rps14MultiMeasure ns
decreasing_by
  obtain ⟨t,ht,hc⟩ := hchild
  exact rps14MultiReplace_decreases ht hc

def rps14MultiCallFO (i ti si ui : Nat) : FO :=
  .call 0 (.fork (rps14MultiUpdateFO i ti ui) (.var si))

def rps14MultiExprFO (ti si : Nat) : rps14MultiExpr → FO
  | .normal i => rps14MultiNthFO i (.var ti)
  | .safe => .var si
  | .leaf => .leaf
  | .stem e => .stem (rps14MultiExprFO ti si e)
  | .fork e f => .fork (rps14MultiExprFO ti si e) (rps14MultiExprFO ti si f)
  | .peek e f g h => .case (rps14MultiExprFO ti si e) (rps14MultiExprFO ti si f)
      (rps14MultiExprFO (ti+1) (si+1) g) (rps14MultiExprFO (ti+2) (si+2) h)
  | .coordinate i arg => .case (rps14MultiNthFO i (.var ti))
      (rps14MultiExprFO ti si arg)
      (.call 0 (.fork (rps14MultiUpdateFO i (ti+1) 0) (rps14MultiExprFO (ti+1) (si+1) arg)))
      (.fork (.call 0 (.fork (rps14MultiUpdateFO i (ti+2) 1) (rps14MultiExprFO (ti+2) (si+2) arg)))
        (.call 0 (.fork (rps14MultiUpdateFO i (ti+2) 0) (rps14MultiExprFO (ti+2) (si+2) arg))))

def rps14MultiBody (d : rps14MultiDef) : FO := .case (.var 0) .leaf .leaf (rps14MultiExprFO 1 0 d.body)
def rps14MultiProgram (d : rps14MultiDef) : List FO := [rps14MultiBody d]
def rps14MultiCompile (d : rps14MultiDef) : Tree := fxEntry (rps14MultiProgram d) 0

def rps14MultiCallBudget (i ti si ui : Nat) : Nat := rps14MultiUpdateBudget i ti ui+14*si+197

def rps14MultiExprBudget : rps14MultiExpr → Nat → Nat → Nat
  | .normal i,ti,_ => 14*ti+17+500*(i+1)
  | .safe,_,si => 14*si+17
  | .leaf,_,_ => 1
  | .stem e,ti,si => rps14MultiExprBudget e ti si+9
  | .fork e f,ti,si => rps14MultiExprBudget e ti si+rps14MultiExprBudget f ti si+17
  | .peek e f g h,ti,si => rps14MultiExprBudget e ti si+rps14MultiExprBudget f ti si+
      rps14MultiExprBudget g (ti+1) (si+1)+rps14MultiExprBudget h (ti+2) (si+2)+425
  | .coordinate i _,ti,si => 14*ti+17+500*(i+1)+(14*si+17)+
      rps14MultiCallBudget i (ti+1) (si+1) 0+
      rps14MultiCallBudget i (ti+2) (si+2) 1+
      rps14MultiCallBudget i (ti+2) (si+2) 0+17+425

def rps14MultiBodyBudget (d : rps14MultiDef) : Nat := rps14MultiExprBudget d.body 1 0+442

/-- A fixed accepted arity-two program demands both coordinate changes. -/
def rps14MultiBoth : rps14MultiDef := ⟨2,.fork (.coordinate 0 .safe) (.coordinate 1 .safe)⟩
theorem rps14MultiBoth_checked : rps14MultiCheck rps14MultiBoth=true := rfl

/-- Immutable-safe checking rejects the exponential safe-history variant. -/
theorem rps14MultiHistory_rejected : rps14MultiCheck
    ⟨2,.fork (.coordinate 0 (.fork .leaf .safe)) (.coordinate 1 (.fork (.stem .leaf) .safe))⟩=false := by decide +kernel

/-- The literal compiler is well scoped even for raw unchecked expressions. -/
theorem rps14MultiExpr_wfe {F k ti si : Nat} (hF : 0<F) (ht : ti<k) (hs : si<k)
    (e : rps14MultiExpr) : WFE F (rps14MultiExprFO ti si e) k := by
  induction e generalizing k ti si with
  | normal i => exact rps14MultiNth_wfe i (.var ti) ht
  | safe => exact hs
  | leaf => trivial
  | stem e ih => exact ih ht hs
  | fork e f ihe ihf => exact ⟨ihe ht hs,ihf ht hs⟩
  | peek e f g h ihe ihf ihg ihh =>
    exact ⟨ihe ht hs,ihf ht hs,ihg (by omega) (by omega),ihh (by omega) (by omega)⟩
  | coordinate i arg ih =>
    exact ⟨rps14MultiNth_wfe i (.var ti) ht,ih ht hs,
      ⟨hF,rps14MultiUpdate_wfe i (ti+1) 0 (by omega) (by omega),ih (by omega) (by omega)⟩,
      ⟨hF,rps14MultiUpdate_wfe i (ti+2) 1 (by omega) (by omega),ih (by omega) (by omega)⟩,
      ⟨hF,rps14MultiUpdate_wfe i (ti+2) 0 (by omega) (by omega),ih (by omega) (by omega)⟩⟩

theorem rps14MultiBody_wfe (d : rps14MultiDef) : WFE 1 (rps14MultiBody d) 1 := by
  exact ⟨by change (0:Nat)<1; omega,trivial,trivial,
    rps14MultiExpr_wfe (by omega) (by omega) (by omega) d.body⟩

theorem rps14MultiProgram_wfp (d : rps14MultiDef) : WFP (rps14MultiProgram d) := by
  intro f body hb
  cases f with
  | zero =>
    have he : rps14MultiBody d=body := by simpa only [rps14MultiProgram,List.getElem?_cons_zero,Option.some.injEq] using hb
    subst body
    exact rps14MultiBody_wfe d
  | succ f => simp [rps14MultiProgram] at hb

end Tree
end TreeCalculus
