/-
# A genuine two-coordinate recursive grid program

Each recursive call replaces one coordinate by a direct child, keeps the
other coordinate literally, and retains the entire immutable safe root.
The independent equations terminate by the sum of both expanded sizes.
The compiler rebuilds the normal pair explicitly: these updates need not be
subterms of the original packed pair.

**`rps14MultiGrid_segment`**: the literal compiled two-coordinate body has
a complete local application residual of at most 7000 outside its common
child trace cover. **`rps14MultiGridValue`**: independent structural equations
terminate by the sum of both normal coordinate sizes.

Not proved here. Polynomial memo execution requires the finite product-family
cover, not induction on recursion paths. No normal-height or normal-DAG-size
bound, efficient lookup implementation or expanded-output charge is asserted.
-/
import TreeCalculus.ReflPolyShareRamifiedGroupCover

namespace TreeCalculus
namespace Tree

/-- Direct structural children, with both fork children available. -/
def rps14MultiChildren : Tree → List Tree
  | .leaf => []
  | .stem u => [u]
  | .fork u v => [u,v]

theorem rps14MultiChild_size {t u : Tree} (h : u ∈ rps14MultiChildren t) : u.size<t.size := by
  cases t with
  | leaf => cases h
  | stem v => have he : u=v := List.mem_singleton.1 h; subst u; simp only [Tree.size]; omega
  | fork v w =>
    simp only [rps14MultiChildren,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h <;> subst u <;> simp only [Tree.size] <;> omega

/-- Independent equations. Both coordinates can decrease at the same node;
the many recursion paths may revisit exactly the same complete tuple. -/
def rps14MultiGridValue : Tree → Tree → Tree → Tree
  | .leaf,.leaf,s => s
  | .leaf,.stem v,s => rps14MultiGridValue .leaf v s
  | .leaf,.fork v w,s => .fork (rps14MultiGridValue .leaf v s) (rps14MultiGridValue .leaf w s)
  | .stem u,.leaf,s => .fork (rps14MultiGridValue u .leaf s) s
  | .stem u,.stem v,s => .fork (rps14MultiGridValue u (.stem v) s) (rps14MultiGridValue (.stem u) v s)
  | .stem u,.fork v w,s => .fork (rps14MultiGridValue u (.fork v w) s)
      (.fork (rps14MultiGridValue (.stem u) v s) (rps14MultiGridValue (.stem u) w s))
  | .fork u v,.leaf,s => .fork (.fork (rps14MultiGridValue u .leaf s) (rps14MultiGridValue v .leaf s)) s
  | .fork u v,.stem w,s => .fork (.fork (rps14MultiGridValue u (.stem w) s) (rps14MultiGridValue v (.stem w) s))
      (rps14MultiGridValue (.fork u v) w s)
  | .fork u v,.fork w z,s => .fork (.fork (rps14MultiGridValue u (.fork w z) s) (rps14MultiGridValue v (.fork w z) s))
      (.fork (rps14MultiGridValue (.fork u v) w s) (rps14MultiGridValue (.fork u v) z s))
termination_by x y _ => x.size+y.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

def rps14MultiGridYValue (x y s : Tree) : Tree :=
  match y with
  | .leaf => s
  | .stem v => rps14MultiGridValue x v s
  | .fork v w => .fork (rps14MultiGridValue x v s) (rps14MultiGridValue x w s)

theorem rps14MultiGrid_leaf (y s : Tree) : rps14MultiGridValue .leaf y s=rps14MultiGridYValue .leaf y s := by
  cases y <;> simp only [rps14MultiGridValue,rps14MultiGridYValue]

theorem rps14MultiGrid_stem (u y s : Tree) : rps14MultiGridValue (.stem u) y s=
    .fork (rps14MultiGridValue u y s) (rps14MultiGridYValue (.stem u) y s) := by
  cases y <;> simp only [rps14MultiGridValue,rps14MultiGridYValue]

theorem rps14MultiGrid_fork (u v y s : Tree) : rps14MultiGridValue (.fork u v) y s=
    .fork (.fork (rps14MultiGridValue u y s) (rps14MultiGridValue v y s))
      (rps14MultiGridYValue (.fork u v) y s) := by
  cases y <;> simp only [rps14MultiGridValue,rps14MultiGridYValue]

/-- Complete argument: `((x,y),safe)`. -/
def rps14MultiGridArg (x y s : Tree) : Tree := .fork (.fork x y) s

def rps14MultiGridPack (xi yi si : Nat) : FO := .fork (.fork (.var xi) (.var yi)) (.var si)
def rps14MultiGridCall (xi yi si : Nat) : FO := .call 0 (rps14MultiGridPack xi yi si)

/-- Inspect y locally, then update only its coordinate. -/
def rps14MultiGridYFO (xi yi si : Nat) : FO :=
  .case (.var yi) (.var si) (rps14MultiGridCall (xi+1) 0 (si+1))
    (.fork (rps14MultiGridCall (xi+2) 1 (si+2)) (rps14MultiGridCall (xi+2) 0 (si+2)))

def rps14MultiGridCore : FO := .case (.var 1)
  (rps14MultiGridYFO 1 0 2)
  (.fork (rps14MultiGridCall 0 1 3) (rps14MultiGridYFO 2 1 3))
  (.fork (.fork (rps14MultiGridCall 1 2 4) (rps14MultiGridCall 0 2 4)) (rps14MultiGridYFO 3 2 4))

def rps14MultiGridBody : FO := .case (.var 0) .leaf .leaf
  (.case (.var 1) .leaf .leaf rps14MultiGridCore)

def rps14MultiGridProgram : List FO := [rps14MultiGridBody]
def rps14MultiGridCompile : Tree := fxEntry rps14MultiGridProgram 0

/-- Each literal call carries both full coordinates and the original safe root. -/
theorem rps14MultiGrid_call_literal : rps14MultiGridCall 0 1 3=
    .call 0 (.fork (.fork (.var 0) (.var 1)) (.var 3)) := rfl

/-- Every call wrapper and both tuple constructors are charged. -/
theorem rps14MultiGrid_call_segment {env : List Tree} {xi yi si : Nat} {x y s : Tree}
    {C : List (Tree × Tree)} (hx : env[xi]?=some x) (hy : env[yi]?=some y) (hs : env[si]?=some s)
    (hxi : xi ≤ 8) (hyi : yi ≤ 8) (hsi : si ≤ 8)
    (hc : rps14Segment (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg x y s]))
      (rps14MultiGridValue x y s) C 0) :
    rps14Segment (comp (rps14MultiGridCall xi yi si))
      (.fork (fxCompile rps14MultiGridProgram) (encEnv env)) (rps14MultiGridValue x y s) C 1000 := by
  have hp := rps14Segment_fork (rps14Segment_fork (rps14Segment_var rps14MultiGridProgram hx C)
    (rps14Segment_var rps14MultiGridProgram hy C)) (rps14Segment_var rps14MultiGridProgram hs C)
  exact rps14Segment_mono (by omega) (rps14Segment_call (f := 0) rfl hp hc)

/-- The y-coordinate local case costs a constant independently of either
normal value and independently of the size of the complete safe root. -/
theorem rps14MultiGrid_y_segment {env : List Tree} {xi yi si : Nat} {x y s : Tree}
    {C : List (Tree × Tree)} (hx : env[xi]?=some x) (hy : env[yi]?=some y) (hs : env[si]?=some s)
    (hxi : xi ≤ 6) (hyi : yi ≤ 6) (hsi : si ≤ 6)
    (hc : ∀ v ∈ rps14MultiChildren y, rps14Segment (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg x v s]))
      (rps14MultiGridValue x v s) C 0) :
    rps14Segment (comp (rps14MultiGridYFO xi yi si))
      (.fork (fxCompile rps14MultiGridProgram) (encEnv env)) (rps14MultiGridYValue x y s) C 3000 := by
  cases y with
  | leaf =>
    have ht := rps14Segment_caseLeaf
      (e1 := rps14MultiGridCall (xi+1) 0 (si+1))
      (e2 := .fork (rps14MultiGridCall (xi+2) 1 (si+2)) (rps14MultiGridCall (xi+2) 0 (si+2)))
      (rps14Segment_var rps14MultiGridProgram hy C) (rps14Segment_var rps14MultiGridProgram hs C)
    exact rps14Segment_mono (by omega) ht
  | stem v =>
    have hc' := rps14MultiGrid_call_segment (env := v::env) (xi := xi+1) (yi := 0) (si := si+1)
      (by simpa using hx) rfl (by simpa using hs) (by omega) (by omega) (by omega) (hc v (by simp [rps14MultiChildren]))
    have ht := rps14Segment_caseStem (e0 := .var si)
      (e2 := .fork (rps14MultiGridCall (xi+2) 1 (si+2)) (rps14MultiGridCall (xi+2) 0 (si+2)))
      (rps14Segment_var rps14MultiGridProgram hy C) hc'
    exact rps14Segment_mono (by omega) ht
  | fork v w =>
    have hv := rps14MultiGrid_call_segment (env := w::v::env) (xi := xi+2) (yi := 1) (si := si+2)
      (by simpa using hx) rfl (by simpa using hs) (by omega) (by omega) (by omega) (hc v (by simp [rps14MultiChildren]))
    have hw := rps14MultiGrid_call_segment (env := w::v::env) (xi := xi+2) (yi := 0) (si := si+2)
      (by simpa using hx) rfl (by simpa using hs) (by omega) (by omega) (by omega) (hc w (by simp [rps14MultiChildren]))
    have ht := rps14Segment_caseFork (e0 := .var si) (e1 := rps14MultiGridCall (xi+1) 0 (si+1))
      (rps14Segment_var rps14MultiGridProgram hy C) (rps14Segment_fork hv hw)
    exact rps14Segment_mono (by omega) ht

/-- All local compiled applications outside the common child cover have a
fixed bound, including tuple projection, dispatch and complete packaging. -/
theorem rps14MultiGrid_segment (x y s : Tree) (C : List (Tree × Tree))
    (hX : ∀ u ∈ rps14MultiChildren x, rps14Segment (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg u y s])) (rps14MultiGridValue u y s) C 0)
    (hY : ∀ v ∈ rps14MultiChildren y, rps14Segment (comp rps14MultiGridBody)
      (.fork (fxCompile rps14MultiGridProgram) (encEnv [rps14MultiGridArg x v s])) (rps14MultiGridValue x v s) C 0) :
    rps14Segment (comp rps14MultiGridBody) (.fork (fxCompile rps14MultiGridProgram)
      (encEnv [rps14MultiGridArg x y s])) (rps14MultiGridValue x y s) C 7000 := by
  have hcore : rps14Segment (comp rps14MultiGridCore) (.fork (fxCompile rps14MultiGridProgram)
      (encEnv [y,x,s,.fork x y,rps14MultiGridArg x y s])) (rps14MultiGridValue x y s) C 5500 := by
    cases x with
    | leaf =>
      rw [rps14MultiGrid_leaf]
      have hy := rps14MultiGrid_y_segment (env := [y,.leaf,s,.fork .leaf y,rps14MultiGridArg .leaf y s])
        (xi := 1) (yi := 0) (si := 2) rfl rfl rfl (by omega) (by omega) (by omega) hY
      have ht := rps14Segment_caseLeaf
        (e1 := .fork (rps14MultiGridCall 0 1 3) (rps14MultiGridYFO 2 1 3))
        (e2 := .fork (.fork (rps14MultiGridCall 1 2 4) (rps14MultiGridCall 0 2 4)) (rps14MultiGridYFO 3 2 4))
        (rps14Segment_var rps14MultiGridProgram (env := [y,.leaf,s,.fork .leaf y,rps14MultiGridArg .leaf y s]) (i := 1) (t := .leaf) rfl C) hy
      exact rps14Segment_mono (by omega) ht
    | stem u =>
      rw [rps14MultiGrid_stem]
      let env := [u,y,.stem u,s,.fork (.stem u) y,rps14MultiGridArg (.stem u) y s]
      have hx := rps14MultiGrid_call_segment (env := env) (xi := 0) (yi := 1) (si := 3)
        rfl rfl rfl (by omega) (by omega) (by omega) (hX u (by simp [rps14MultiChildren]))
      have hy := rps14MultiGrid_y_segment (env := env) (xi := 2) (yi := 1) (si := 3)
        rfl rfl rfl (by omega) (by omega) (by omega) hY
      have ht := rps14Segment_caseStem (e0 := rps14MultiGridYFO 1 0 2)
        (e2 := .fork (.fork (rps14MultiGridCall 1 2 4) (rps14MultiGridCall 0 2 4)) (rps14MultiGridYFO 3 2 4))
        (rps14Segment_var rps14MultiGridProgram (env := [y,.stem u,s,.fork (.stem u) y,rps14MultiGridArg (.stem u) y s]) (i := 1) (t := .stem u) rfl C)
        (rps14Segment_fork hx hy)
      exact rps14Segment_mono (by omega) ht
    | fork u v =>
      rw [rps14MultiGrid_fork]
      let env := [v,u,y,.fork u v,s,.fork (.fork u v) y,rps14MultiGridArg (.fork u v) y s]
      have hu := rps14MultiGrid_call_segment (env := env) (xi := 1) (yi := 2) (si := 4)
        rfl rfl rfl (by omega) (by omega) (by omega) (hX u (by simp [rps14MultiChildren]))
      have hv := rps14MultiGrid_call_segment (env := env) (xi := 0) (yi := 2) (si := 4)
        rfl rfl rfl (by omega) (by omega) (by omega) (hX v (by simp [rps14MultiChildren]))
      have hy := rps14MultiGrid_y_segment (env := env) (xi := 3) (yi := 2) (si := 4)
        rfl rfl rfl (by omega) (by omega) (by omega) hY
      have ht := rps14Segment_caseFork (e0 := rps14MultiGridYFO 1 0 2)
        (e1 := .fork (rps14MultiGridCall 0 1 3) (rps14MultiGridYFO 2 1 3))
        (rps14Segment_var rps14MultiGridProgram (env := [y,.fork u v,s,.fork (.fork u v) y,rps14MultiGridArg (.fork u v) y s]) (i := 1) (t := .fork u v) rfl C)
        (rps14Segment_fork (rps14Segment_fork hu hv) hy)
      exact rps14Segment_mono (by omega) ht
  have htuple := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var rps14MultiGridProgram (env := [s,.fork x y,rps14MultiGridArg x y s]) (i := 1) (t := .fork x y) rfl C) hcore
  have harg := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var rps14MultiGridProgram (env := [rps14MultiGridArg x y s]) (i := 0) (t := rps14MultiGridArg x y s) rfl C) htuple
  exact rps14Segment_mono (by omega) harg

end Tree
end TreeCalculus
