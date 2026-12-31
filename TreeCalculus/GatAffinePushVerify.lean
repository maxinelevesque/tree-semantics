/-
UNCOMPILED N2 push-wave draft (roadmap C, verifiers). No local Lean/lake was
run; remote elaboration awaits a parent-coordinated grant.

# Encoded raw-answer verifier as one first-order tree program

Serialized format. Numerals are unary `Tree.num`; lists are `leaf` or
`fork head tail`; Booleans are `gtBool`. An instance is `fork ⌜n⌝ edges`, an
edge `fork ⌜s⌝ (fork ⌜d⌝ bit)`. A raw answer is `fork leaf table` (a list of
Booleans) or `fork (stem leaf) (fork ⌜start⌝ steps)`, a step `fork ⌜e⌝ dir`.

Fourteen first-order functions are appended to the arena program `garProg`
(equality is its function 0) and compiled by the existing `fxEntry` compiler.
Every function has a tree-level mirror with the same case structure, and its
counted run is proved on ALL input trees, including malformed ones, which are
rejected. Bounds are in sizes of the actual encoded inputs; the only cost
notion here is `gcRunC` weight, which is exactly EvalC rule count minus the
18-step entry (`gcEntry_sim`). Serialized size, allocation and peak storage
are separate quantities and are not bounded here.

The instance checker does not trust the certificate: it validates that `n` is
a numeral, every endpoint is a numeral below `n` and every bit is canonical.
The table checker validates canonical Booleans and exact length before
reading entries; the walk checker follows each step from the current vertex.
Lean-level adequacy against the native raw checker is in the next module.
-/
import TreeCalculus.GatAffinePushForest
import TreeCalculus.GatArenaProg

namespace TreeCalculus
namespace Gat

/-! ## Sizes and generic run helpers -/

def r15APSize : Tree → Nat
  | .leaf => 1
  | .stem t => r15APSize t + 1
  | .fork a b => r15APSize a + r15APSize b + 1

theorem r15APSize_pos (t : Tree) : 1 ≤ r15APSize t := by
  cases t <;> simp only [r15APSize] <;> omega

/-- Runs of a program remain runs, with identical counts, after appending functions. -/
theorem r15APRun_append {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    {k w : Nat} (h : Tree.gcRunC P env e r k w) (Q : List Tree.FO) :
    Tree.gcRunC (P ++ Q) env e r k w := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.gcRunC.call ia _ ib
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem r15APLe {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N B : Nat}
    (h : Tree.gcRunC P env e r k N) (hN : N ≤ B) :
    ∃ k N, Tree.gcRunC P env e r k N ∧ N ≤ B := ⟨k, N, h, hN⟩

/-- Size facts followed by linear arithmetic; products of sizes are atoms. -/
macro "r15ap_bound" : tactic =>
  `(tactic| first
    | (simp only [r15APSize, Nat.add_mul, Nat.one_mul] at * <;> omega)
    | omega)

theorem r15APEqW_le_left : ∀ a b : Tree, garEqW a b ≤ 3000 * r15APSize a
  | .leaf, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .leaf, .stem _ => by simp only [garEqW, r15APSize] <;> omega
  | .leaf, .fork _ _ => by simp only [garEqW, r15APSize] <;> omega
  | .stem _, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .stem a, .stem b => by
    have h := r15APEqW_le_left a b
    simp only [garEqW, r15APSize] <;> omega
  | .stem _, .fork _ _ => by simp only [garEqW, r15APSize] <;> omega
  | .fork _ _, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .fork _ _, .stem _ => by simp only [garEqW, r15APSize] <;> omega
  | .fork a1 a2, .fork b1 b2 => by
    have h1 := r15APEqW_le_left a1 b1
    have h2 := r15APEqW_le_left a2 b2
    simp only [garEqW, r15APSize]
    split <;> omega

theorem r15APEqW_le_right : ∀ a b : Tree, garEqW a b ≤ 3000 * r15APSize b
  | .leaf, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .leaf, .stem _ => by simp only [garEqW, r15APSize] <;> omega
  | .leaf, .fork _ _ => by simp only [garEqW, r15APSize] <;> omega
  | .stem _, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .stem a, .stem b => by
    have h := r15APEqW_le_right a b
    simp only [garEqW, r15APSize] <;> omega
  | .stem _, .fork _ _ => by simp only [garEqW, r15APSize] <;> omega
  | .fork _ _, .leaf => by simp only [garEqW, r15APSize] <;> omega
  | .fork _ _, .stem _ => by simp only [garEqW, r15APSize] <;> omega
  | .fork a1 a2, .fork b1 b2 => by
    have h1 := r15APEqW_le_right a1 b1
    have h2 := r15APEqW_le_right a2 b2
    simp only [garEqW, r15APSize]
    split <;> omega

/-- The arena's equality, inside any extension of its program. -/
theorem r15APEq_run (Q : List Tree.FO) (a c : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork a c] garEqF (gtBool (decide (a = c))) k N ∧
      N ≤ 3000 * r15APSize a ∧ N ≤ 3000 * r15APSize c := by
  obtain ⟨k, h⟩ := garEq_run a c
  exact ⟨k, _, r15APRun_append h Q, r15APEqW_le_left a c, r15APEqW_le_right a c⟩

/-! ## First-order functions (indices in `garProg ++ Q`) -/

/-- F4: on `fork L i`, the `i`-th element as `stem x`, otherwise `leaf`. -/
def r15APNthF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      (.case (.var 1) .leaf .leaf (.stem (.var 1)))
      (.case (.var 2) .leaf .leaf (.call 4 (.fork (.var 0) (.var 2))))
      .leaf)

/-- F5: on `fork L nT`, a list of canonical Booleans whose length is the numeral. -/
def r15APLenOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      .leaf
      (.case (.var 2) .leaf
        (.case (.var 2)
          (.call 5 (.fork (.var 1) (.var 0)))
          (.case (.var 0) (.call 5 (.fork (.var 2) (.var 1))) .leaf .leaf)
          .leaf)
        .leaf))

/-- F6: on `fork table edge`, the edge's constraint holds for the table's entries. -/
def r15APEdgeOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 4 (.fork (.var 5) (.var 3))) .leaf
          (.case (.call 4 (.fork (.var 6) (.var 2))) .leaf
            (.case (.var 2)
              (.call 0 (.fork (.var 1) (.var 0)))
              (.case (.var 0)
                (.case (.call 0 (.fork (.var 2) (.var 1))) (.stem .leaf) .leaf .leaf)
                .leaf .leaf)
              .leaf)
            .leaf)
          .leaf)))

/-- F7: on `fork table edges`, every edge holds. -/
def r15APEdgesOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.call 6 (.fork (.var 3) (.var 1))) .leaf
        (.call 7 (.fork (.var 4) (.var 1)))
        .leaf))

/-- F8: on `fork a b`, unary strict order. -/
def r15APLtF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf
      (.case (.var 2) (.stem .leaf) (.call 8 (.fork (.var 0) (.var 1))) .leaf)
      .leaf)

/-- F9: the argument is a unary numeral. -/
def r15APIsNumF : Tree.FO :=
  .case (.var 0) (.stem .leaf) (.call 9 (.var 0)) .leaf

/-- F10: on `fork nT edge`, both endpoints are below `n` and the bit is canonical. -/
def r15APInstEdgeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 8 (.fork (.var 3) (.var 5))) .leaf
          (.case (.call 8 (.fork (.var 2) (.var 6))) .leaf
            (.case (.var 2) (.stem .leaf)
              (.case (.var 0) (.stem .leaf) .leaf .leaf)
              .leaf)
            .leaf)
          .leaf)))

/-- F11: on `fork nT edges`, every edge is well formed. -/
def r15APInstEdgesF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.call 10 (.fork (.var 3) (.var 1))) .leaf
        (.call 11 (.fork (.var 4) (.var 1)))
        .leaf))

/-- F12: the instance is `fork ⌜n⌝ edges` with well-formed edges. -/
def r15APInstOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 9 (.var 1)) .leaf (.call 11 (.var 3)) .leaf)

/-- F13: xor of canonical Booleans on `fork a b`. -/
def r15APXorF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.var 0)
      (.case (.var 1) (.stem .leaf) .leaf .leaf)
      .leaf)

/-- F14: on `fork (fork E start) (fork cur (fork par steps))`, follow the steps;
at the end return `par` if the walk closed at `start`, otherwise `leaf`. -/
def r15APWalkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0)
          (.case (.var 5) .leaf .leaf
            (.case (.call 0 (.fork (.var 5) (.var 0))) .leaf (.var 4) .leaf))
          .leaf
          (.case (.var 1) .leaf .leaf
            (.case (.var 9) .leaf .leaf
              (.case (.call 4 (.fork (.var 1) (.var 3))) .leaf
                (.case (.var 0) .leaf .leaf
                  (.case (.var 0) .leaf .leaf
                    (.case (.var 7)
                      (.case (.call 0 (.fork (.var 1) (.var 14))) .leaf
                        (.call 14 (.fork (.var 17) (.fork (.var 4)
                          (.fork (.call 13 (.fork (.var 1) (.var 13))) (.var 10)))))
                        .leaf)
                      (.case (.var 0)
                        (.case (.call 0 (.fork (.var 4) (.var 15))) .leaf
                          (.call 14 (.fork (.var 18) (.fork (.var 3)
                            (.fork (.call 13 (.fork (.var 2) (.var 14))) (.var 11)))))
                          .leaf)
                        .leaf .leaf)
                      .leaf)))
                .leaf))))))

/-- F15: on `fork inst (fork start steps)`, walk from `start` with parity false. -/
def r15APChkWalkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.call 14 (.fork (.fork (.var 2) (.var 1)) (.fork (.var 1) (.fork .leaf (.var 0)))))))

/-- F16: on `fork inst table`, exact length/canonical entries, then every edge. -/
def r15APChkTableF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.call 5 (.fork (.var 2) (.var 1))) .leaf
        (.call 7 (.fork (.var 3) (.var 1)))
        .leaf))

/-- F17: on `fork inst raw`, validate the instance, then dispatch on the tag. -/
def r15APChkRawF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 12 (.var 1)) .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 1)
          (.call 16 (.fork (.var 4) (.var 0)))
          (.case (.var 0) (.call 15 (.fork (.var 5) (.var 1))) .leaf .leaf)
          .leaf))
      .leaf)

/-- The verifier functions, at indices 4–17 after the arena program. -/
def r15APVProg : List Tree.FO :=
  [r15APNthF, r15APLenOkF, r15APEdgeOkF, r15APEdgesOkF, r15APLtF, r15APIsNumF,
    r15APInstEdgeF, r15APInstEdgesF, r15APInstOkF, r15APXorF, r15APWalkF,
    r15APChkWalkF, r15APChkTableF, r15APChkRawF]

/-- Index facts, so later layers may append further functions. -/
structure r15APVHyp (Q : List Tree.FO) : Prop where
  nth : (garProg ++ Q)[4]? = some r15APNthF
  lenOk : (garProg ++ Q)[5]? = some r15APLenOkF
  edgeOk : (garProg ++ Q)[6]? = some r15APEdgeOkF
  edgesOk : (garProg ++ Q)[7]? = some r15APEdgesOkF
  lt : (garProg ++ Q)[8]? = some r15APLtF
  isNum : (garProg ++ Q)[9]? = some r15APIsNumF
  instEdge : (garProg ++ Q)[10]? = some r15APInstEdgeF
  instEdges : (garProg ++ Q)[11]? = some r15APInstEdgesF
  instOk : (garProg ++ Q)[12]? = some r15APInstOkF
  xor : (garProg ++ Q)[13]? = some r15APXorF
  walk : (garProg ++ Q)[14]? = some r15APWalkF
  chkWalk : (garProg ++ Q)[15]? = some r15APChkWalkF
  chkTable : (garProg ++ Q)[16]? = some r15APChkTableF
  chkRaw : (garProg ++ Q)[17]? = some r15APChkRawF

theorem r15APVProg_hyp (R : List Tree.FO) : r15APVHyp (r15APVProg ++ R) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APVProg_hyp' : r15APVHyp r15APVProg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Tree-level mirrors with the same case structure -/

def r15APIsLeaf : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork _ _ => false

def r15APNthT : Tree → Tree → Tree
  | L, .leaf =>
    match L with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork h _ => .stem h
  | L, .stem i =>
    match L with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork _ t => r15APNthT t i
  | _, .fork _ _ => .leaf

def r15APLenOkT : Tree → Tree → Bool
  | .leaf, nT => r15APIsLeaf nT
  | .stem _, _ => false
  | .fork h t, nT =>
    match nT with
    | .leaf => false
    | .stem n' =>
      match h with
      | .leaf => r15APLenOkT t n'
      | .stem u =>
        match u with
        | .leaf => r15APLenOkT t n'
        | .stem _ => false
        | .fork _ _ => false
      | .fork _ _ => false
    | .fork _ _ => false

def r15APEdgeOkT (table edge : Tree) : Bool :=
  match edge with
  | .leaf => false
  | .stem _ => false
  | .fork sT sub =>
    match sub with
    | .leaf => false
    | .stem _ => false
    | .fork dT bitT =>
      match r15APNthT table sT with
      | .leaf => false
      | .fork _ _ => false
      | .stem a =>
        match r15APNthT table dT with
        | .leaf => false
        | .fork _ _ => false
        | .stem c =>
          match bitT with
          | .leaf => decide (a = c)
          | .stem w =>
            match w with
            | .leaf => !decide (a = c)
            | .stem _ => false
            | .fork _ _ => false
          | .fork _ _ => false

def r15APEdgesOkT (table : Tree) : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork edge rest => r15APEdgeOkT table edge && r15APEdgesOkT table rest

def r15APLtT : Tree → Tree → Bool
  | _, .leaf => false
  | a, .stem b' =>
    match a with
    | .leaf => true
    | .stem a' => r15APLtT a' b'
    | .fork _ _ => false
  | _, .fork _ _ => false

def r15APIsNumT : Tree → Bool
  | .leaf => true
  | .stem u => r15APIsNumT u
  | .fork _ _ => false

def r15APBoolOkT : Tree → Bool
  | .leaf => true
  | .stem w => r15APIsLeaf w
  | .fork _ _ => false

def r15APInstEdgeT (nT edge : Tree) : Bool :=
  match edge with
  | .leaf => false
  | .stem _ => false
  | .fork sT sub =>
    match sub with
    | .leaf => false
    | .stem _ => false
    | .fork dT bitT => r15APLtT sT nT && (r15APLtT dT nT && r15APBoolOkT bitT)

def r15APInstEdgesT (nT : Tree) : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork edge rest => r15APInstEdgeT nT edge && r15APInstEdgesT nT rest

def r15APInstOkT (inst : Tree) : Bool :=
  match inst with
  | .leaf => false
  | .stem _ => false
  | .fork nT E => r15APIsNumT nT && r15APInstEdgesT nT E

def r15APXorT : Tree → Tree → Tree
  | .leaf, b => b
  | .stem _, b =>
    match b with
    | .leaf => .stem .leaf
    | .stem _ => .leaf
    | .fork _ _ => .leaf
  | .fork _ _, _ => .leaf

def r15APWalkT (E start : Tree) : Tree → Tree → Tree → Tree
  | cur, par, .leaf => if cur = start then par else .leaf
  | _, _, .stem _ => .leaf
  | cur, par, .fork step rest =>
    match step with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork eT dirT =>
      match r15APNthT E eT with
      | .leaf => .leaf
      | .fork _ _ => .leaf
      | .stem edge =>
        match edge with
        | .leaf => .leaf
        | .stem _ => .leaf
        | .fork sT sub =>
          match sub with
          | .leaf => .leaf
          | .stem _ => .leaf
          | .fork dT bitT =>
            match dirT with
            | .leaf => if dT = cur then r15APWalkT E start sT (r15APXorT bitT par) rest else .leaf
            | .stem w =>
              match w with
              | .leaf => if sT = cur then r15APWalkT E start dT (r15APXorT bitT par) rest else .leaf
              | .stem _ => .leaf
              | .fork _ _ => .leaf
            | .fork _ _ => .leaf

def r15APChkWalkT (inst W : Tree) : Tree :=
  match inst with
  | .leaf => .leaf
  | .stem _ => .leaf
  | .fork _ E =>
    match W with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork start steps => r15APWalkT E start start .leaf steps

def r15APChkTableT (inst table : Tree) : Bool :=
  match inst with
  | .leaf => false
  | .stem _ => false
  | .fork nT E => r15APLenOkT table nT && r15APEdgesOkT table E

def r15APChkRawT (inst raw : Tree) : Tree :=
  if r15APInstOkT inst then
    match raw with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork tag payload =>
      match tag with
      | .leaf => gtBool (r15APChkTableT inst payload)
      | .stem w =>
        match w with
        | .leaf => r15APChkWalkT inst payload
        | .stem _ => .leaf
        | .fork _ _ => .leaf
      | .fork _ _ => .leaf
  else .leaf

theorem r15APNthT_size (i : Tree) :
    ∀ L x, r15APNthT L i = .stem x → r15APSize x < r15APSize L := by
  induction i with
  | leaf =>
    intro L x h
    cases L with
    | leaf => cases h
    | stem u => cases h
    | fork hd tl =>
      have hx : hd = x := Tree.stem.inj h
      subst hx
      show r15APSize hd < r15APSize hd + r15APSize tl + 1
      omega
  | stem i ih =>
    intro L x h
    cases L with
    | leaf => cases h
    | stem u => cases h
    | fork hd tl =>
      have hx := ih tl x h
      show r15APSize x < r15APSize hd + r15APSize tl + 1
      omega
  | fork a c _ _ =>
    intro L x h
    cases L <;> cases h

/-- After a successful length check every table entry is a canonical Boolean. -/
theorem r15APLenOkT_elems (L : Tree) :
    ∀ nT, r15APLenOkT L nT = true → ∀ i x, r15APNthT L i = .stem x → r15APSize x ≤ 2 := by
  induction L with
  | leaf =>
    intro nT _ i x hx
    cases i <;> cases hx
  | stem u _ =>
    intro nT h
    cases h
  | fork hd tl _ iht =>
    intro nT h i x hx
    cases nT with
    | leaf => cases h
    | fork _ _ => cases h
    | stem n' =>
      have hh : r15APBoolOkT hd = true ∧ r15APLenOkT tl n' = true := by
        cases hd with
        | leaf => exact ⟨rfl, h⟩
        | stem u =>
          cases u with
          | leaf => exact ⟨rfl, h⟩
          | stem _ => cases h
          | fork _ _ => cases h
        | fork _ _ => cases h
      cases i with
      | leaf =>
        cases hx
        have hb := hh.1
        cases hd with
        | leaf => show 1 ≤ 2; omega
        | stem u =>
          cases u with
          | leaf => show 1 + 1 ≤ 2; omega
          | stem _ => cases hb
          | fork _ _ => cases hb
        | fork _ _ => cases hb
      | stem i' => exact iht n' hh.2 i' x hx
      | fork _ _ => cases hx

/-! ## Counted runs on all inputs -/

theorem r15APNth_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (i : Tree) : ∀ L, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork L i] r15APNthF
      (r15APNthT L i) k N ∧ N ≤ 2000 * r15APSize i := by
  induction i with
  | leaf =>
    intro L
    cases L with
    | leaf => exact r15APLe (garCVF rfl (garCVL rfl (garCVL rfl .leaf))) (by r15ap_bound)
    | stem u => exact r15APLe (garCVF rfl (garCVL rfl (garCVS rfl .leaf))) (by r15ap_bound)
    | fork h t =>
      exact r15APLe (garCVF rfl (garCVL rfl (garCVF rfl (.stem (.var rfl))))) (by r15ap_bound)
  | stem i ih =>
    intro L
    cases L with
    | leaf => exact r15APLe (garCVF rfl (garCVS rfl (garCVL rfl .leaf))) (by r15ap_bound)
    | stem u => exact r15APLe (garCVF rfl (garCVS rfl (garCVS rfl .leaf))) (by r15ap_bound)
    | fork h t =>
      obtain ⟨k, N, hr, hN⟩ := ih t
      exact r15APLe (garCVF rfl (garCVS rfl (garCVF rfl
        (.call (.fork (.var rfl) (.var rfl)) h4 hr)))) (by r15ap_bound)
  | fork a c _ _ =>
    intro L
    cases L <;> exact r15APLe (garCVF rfl (garCVF rfl .leaf)) (by r15ap_bound)

theorem r15APLenOk_run (Q : List Tree.FO) (h5 : (garProg ++ Q)[5]? = some r15APLenOkF)
    (L : Tree) : ∀ nT, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork L nT] r15APLenOkF
      (gtBool (r15APLenOkT L nT)) k N ∧ N ≤ 3000 * r15APSize L := by
  induction L with
  | leaf =>
    intro nT
    cases nT with
    | leaf => exact r15APLe (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf)))) (by r15ap_bound)
    | stem u => exact r15APLe (garCVF rfl (garCVL rfl (garCVS rfl .leaf))) (by r15ap_bound)
    | fork x y => exact r15APLe (garCVF rfl (garCVL rfl (garCVF rfl .leaf))) (by r15ap_bound)
  | stem u _ =>
    intro nT
    exact r15APLe (garCVF rfl (garCVS rfl .leaf)) (by r15ap_bound)
  | fork hd tl _ iht =>
    intro nT
    cases nT with
    | leaf => exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15ap_bound)
    | fork x y => exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl .leaf))) (by r15ap_bound)
    | stem n' =>
      obtain ⟨k, N, hr, hN⟩ := iht n'
      cases hd with
      | leaf =>
        exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl
          (.call (.fork (.var rfl) (.var rfl)) h5 hr))))) (by r15ap_bound)
      | fork a c =>
        exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl .leaf)))) (by r15ap_bound)
      | stem u =>
        cases u with
        | leaf =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl (garCVL rfl
            (.call (.fork (.var rfl) (.var rfl)) h5 hr)))))) (by r15ap_bound)
        | stem _ =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl (garCVS rfl .leaf)))))
            (by r15ap_bound)
        | fork _ _ =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl (garCVF rfl .leaf)))))
            (by r15ap_bound)

theorem r15APEdgeOk_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (table : Tree) (A : Nat) (hA : ∀ i x, r15APNthT table i = .stem x → r15APSize x ≤ A)
    (edge : Tree) : ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork table edge] r15APEdgeOkF
      (gtBool (r15APEdgeOkT table edge)) k N ∧
      N ≤ 3000 * r15APSize edge + 3000 * A + 3000 := by
  cases edge with
  | leaf => exact r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15ap_bound)
  | stem u => exact r15APLe (garCVF rfl (garCVS rfl .leaf)) (by r15ap_bound)
  | fork sT sub =>
    cases sub with
    | leaf => exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15ap_bound)
    | stem u => exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15ap_bound)
    | fork dT bitT =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q h4 sT table
      cases hs : r15APNthT table sT with
      | leaf =>
        rw [hs] at h1
        have hv : r15APEdgeOkT table (.fork sT (.fork dT bitT)) = false := by
          simp [r15APEdgeOkT, hs]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 h4 (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15ap_bound)
      | fork x y =>
        rw [hs] at h1
        have hv : r15APEdgeOkT table (.fork sT (.fork dT bitT)) = false := by
          simp [r15APEdgeOkT, hs]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCF h1 h4 (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15ap_bound)
      | stem a =>
        rw [hs] at h1
        have ha := hA sT a hs
        obtain ⟨k2, N2, h2, hN2⟩ := r15APNth_run Q h4 dT table
        cases hd : r15APNthT table dT with
        | leaf =>
          rw [hd] at h2
          have hv : r15APEdgeOkT table (.fork sT (.fork dT bitT)) = false := by
            simp [r15APEdgeOkT, hs, hd]
          rw [hv]
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCL h2 h4 (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15ap_bound)
        | fork x y =>
          rw [hd] at h2
          have hv : r15APEdgeOkT table (.fork sT (.fork dT bitT)) = false := by
            simp [r15APEdgeOkT, hs, hd]
          rw [hv]
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCF h2 h4 (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15ap_bound)
        | stem c =>
          rw [hd] at h2
          obtain ⟨k3, N3, h3, hN3, _⟩ := r15APEq_run Q a c
          cases bitT with
          | leaf =>
            have hv : r15APEdgeOkT table (.fork sT (.fork dT .leaf)) = decide (a = c) := by
              simp [r15APEdgeOkT, hs, hd]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                  (garCVL rfl (.call (.fork (.var rfl) (.var rfl)) rfl h3)))))))
              (by r15ap_bound)
          | fork x y =>
            have hv : r15APEdgeOkT table (.fork sT (.fork dT (.fork x y))) = false := by
              simp [r15APEdgeOkT, hs, hd]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                (garCCS h2 h4 (.fork (.var rfl) (.var rfl)) (garCVF rfl .leaf))))))
              (by r15ap_bound)
          | stem w =>
            cases w with
            | stem x =>
              have hv : r15APEdgeOkT table (.fork sT (.fork dT (.stem (.stem x)))) = false := by
                simp [r15APEdgeOkT, hs, hd]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                  (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVS rfl .leaf)))))))
                (by r15ap_bound)
            | fork x y =>
              have hv : r15APEdgeOkT table (.fork sT (.fork dT (.stem (.fork x y)))) = false := by
                simp [r15APEdgeOkT, hs, hd]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                  (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVF rfl .leaf)))))))
                (by r15ap_bound)
            | leaf =>
              cases he : decide (a = c) with
              | true =>
                rw [he] at h3
                have hv : r15APEdgeOkT table (.fork sT (.fork dT (.stem .leaf))) = false := by
                  simp [r15APEdgeOkT, hs, hd, he]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                      (garCVS rfl (garCVL rfl
                        (garCCS h3 rfl (.fork (.var rfl) (.var rfl)) .leaf))))))))
                  (by r15ap_bound)
              | false =>
                rw [he] at h3
                have hv : r15APEdgeOkT table (.fork sT (.fork dT (.stem .leaf))) = true := by
                  simp [r15APEdgeOkT, hs, hd, he]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                      (garCVS rfl (garCVL rfl
                        (garCCL h3 rfl (.fork (.var rfl) (.var rfl)) (.stem .leaf)))))))))
                  (by r15ap_bound)

theorem r15APEdgesOk_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (h6 : (garProg ++ Q)[6]? = some r15APEdgeOkF) (h7 : (garProg ++ Q)[7]? = some r15APEdgesOkF)
    (table : Tree) (A : Nat) (hA : ∀ i x, r15APNthT table i = .stem x → r15APSize x ≤ A)
    (E : Tree) : ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork table E] r15APEdgesOkF
      (gtBool (r15APEdgesOkT table E)) k N ∧
      N ≤ 5000 * r15APSize E + r15APSize E * (3000 * A) := by
  induction E with
  | leaf => exact r15APLe (garCVF rfl (garCVL rfl (.stem .leaf))) (by r15ap_bound)
  | stem u _ => exact r15APLe (garCVF rfl (garCVS rfl .leaf)) (by r15ap_bound)
  | fork edge rest _ ihr =>
    obtain ⟨k1, N1, h1, hN1⟩ := r15APEdgeOk_run Q h4 table A hA edge
    obtain ⟨k2, N2, h2, hN2⟩ := ihr
    cases he : r15APEdgeOkT table edge with
    | false =>
      rw [he] at h1
      have hv : r15APEdgesOkT table (.fork edge rest) = false := by
        simp [r15APEdgesOkT, he]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl
        (garCCL h1 h6 (.fork (.var rfl) (.var rfl)) .leaf))) (by r15ap_bound)
    | true =>
      rw [he] at h1
      have hv : r15APEdgesOkT table (.fork edge rest) = r15APEdgesOkT table rest := by
        simp [r15APEdgesOkT, he]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl
        (garCCS h1 h6 (.fork (.var rfl) (.var rfl))
          (.call (.fork (.var rfl) (.var rfl)) h7 h2)))) (by r15ap_bound)

theorem r15APLt_run (Q : List Tree.FO) (h8 : (garProg ++ Q)[8]? = some r15APLtF)
    (b : Tree) : ∀ a, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork a b] r15APLtF
      (gtBool (r15APLtT a b)) k N ∧ N ≤ 2000 * r15APSize b := by
  induction b with
  | leaf =>
    intro a
    cases a <;> exact r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15ap_bound)
  | fork x y _ _ =>
    intro a
    cases a <;> exact r15APLe (garCVF rfl (garCVF rfl .leaf)) (by r15ap_bound)
  | stem b' ih =>
    intro a
    cases a with
    | leaf => exact r15APLe (garCVF rfl (garCVS rfl (garCVL rfl (.stem .leaf)))) (by r15ap_bound)
    | fork _ _ => exact r15APLe (garCVF rfl (garCVS rfl (garCVF rfl .leaf))) (by r15ap_bound)
    | stem a' =>
      obtain ⟨k, N, hr, hN⟩ := ih a'
      exact r15APLe (garCVF rfl (garCVS rfl (garCVS rfl
        (.call (.fork (.var rfl) (.var rfl)) h8 hr)))) (by r15ap_bound)

theorem r15APIsNum_run (Q : List Tree.FO) (h9 : (garProg ++ Q)[9]? = some r15APIsNumF)
    (t : Tree) : ∃ k N, Tree.gcRunC (garProg ++ Q) [t] r15APIsNumF
      (gtBool (r15APIsNumT t)) k N ∧ N ≤ 1000 * r15APSize t := by
  induction t with
  | leaf => exact r15APLe (garCVL rfl (.stem .leaf)) (by r15ap_bound)
  | fork _ _ _ _ => exact r15APLe (garCVF rfl .leaf) (by r15ap_bound)
  | stem u ih =>
    obtain ⟨k, N, hr, hN⟩ := ih
    exact r15APLe (garCVS rfl (.call (.var rfl) h9 hr)) (by r15ap_bound)

theorem r15APInstEdge_run (Q : List Tree.FO) (h8 : (garProg ++ Q)[8]? = some r15APLtF)
    (nT edge : Tree) : ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT edge] r15APInstEdgeF
      (gtBool (r15APInstEdgeT nT edge)) k N ∧ N ≤ 4000 * r15APSize nT + 3000 := by
  cases edge with
  | leaf => exact r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15ap_bound)
  | stem u => exact r15APLe (garCVF rfl (garCVS rfl .leaf)) (by r15ap_bound)
  | fork sT sub =>
    cases sub with
    | leaf => exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15ap_bound)
    | stem u => exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15ap_bound)
    | fork dT bitT =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APLt_run Q h8 nT sT
      cases hs : r15APLtT sT nT with
      | false =>
        rw [hs] at h1
        have hv : r15APInstEdgeT nT (.fork sT (.fork dT bitT)) = false := by
          simp [r15APInstEdgeT, hs]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 h8 (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15ap_bound)
      | true =>
        rw [hs] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := r15APLt_run Q h8 nT dT
        cases hd : r15APLtT dT nT with
        | false =>
          rw [hd] at h2
          have hv : r15APInstEdgeT nT (.fork sT (.fork dT bitT)) = false := by
            simp [r15APInstEdgeT, hs, hd]
          rw [hv]
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
              (garCCL h2 h8 (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15ap_bound)
        | true =>
          rw [hd] at h2
          cases bitT with
          | leaf =>
            have hv : r15APInstEdgeT nT (.fork sT (.fork dT .leaf)) = true := by
              simp [r15APInstEdgeT, hs, hd, r15APBoolOkT]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
                (garCCS h2 h8 (.fork (.var rfl) (.var rfl)) (garCVL rfl (.stem .leaf)))))))
              (by r15ap_bound)
          | fork x y =>
            have hv : r15APInstEdgeT nT (.fork sT (.fork dT (.fork x y))) = false := by
              simp [r15APInstEdgeT, hs, hd, r15APBoolOkT]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
                (garCCS h2 h8 (.fork (.var rfl) (.var rfl)) (garCVF rfl .leaf))))))
              (by r15ap_bound)
          | stem w =>
            cases w with
            | leaf =>
              have hv : r15APInstEdgeT nT (.fork sT (.fork dT (.stem .leaf))) = true := by
                simp [r15APInstEdgeT, hs, hd, r15APBoolOkT, r15APIsLeaf]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
                  (garCCS h2 h8 (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVL rfl (.stem .leaf))))))))
                (by r15ap_bound)
            | stem x =>
              have hv : r15APInstEdgeT nT (.fork sT (.fork dT (.stem (.stem x)))) = false := by
                simp [r15APInstEdgeT, hs, hd, r15APBoolOkT, r15APIsLeaf]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
                  (garCCS h2 h8 (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVS rfl .leaf)))))))
                (by r15ap_bound)
            | fork x y =>
              have hv : r15APInstEdgeT nT (.fork sT (.fork dT (.stem (.fork x y)))) = false := by
                simp [r15APInstEdgeT, hs, hd, r15APBoolOkT, r15APIsLeaf]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCS h1 h8 (.fork (.var rfl) (.var rfl))
                  (garCCS h2 h8 (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVF rfl .leaf)))))))
                (by r15ap_bound)

theorem r15APInstEdges_run (Q : List Tree.FO) (h8 : (garProg ++ Q)[8]? = some r15APLtF)
    (h10 : (garProg ++ Q)[10]? = some r15APInstEdgeF)
    (h11 : (garProg ++ Q)[11]? = some r15APInstEdgesF) (nT E : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT E] r15APInstEdgesF
      (gtBool (r15APInstEdgesT nT E)) k N ∧
      N ≤ 5000 * r15APSize E + r15APSize E * (4000 * r15APSize nT) := by
  induction E with
  | leaf => exact r15APLe (garCVF rfl (garCVL rfl (.stem .leaf))) (by r15ap_bound)
  | stem u _ => exact r15APLe (garCVF rfl (garCVS rfl .leaf)) (by r15ap_bound)
  | fork edge rest _ ihr =>
    obtain ⟨k1, N1, h1, hN1⟩ := r15APInstEdge_run Q h8 nT edge
    obtain ⟨k2, N2, h2, hN2⟩ := ihr
    have hpos := r15APSize_pos edge
    cases he : r15APInstEdgeT nT edge with
    | false =>
      rw [he] at h1
      have hv : r15APInstEdgesT nT (.fork edge rest) = false := by
        simp [r15APInstEdgesT, he]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl
        (garCCL h1 h10 (.fork (.var rfl) (.var rfl)) .leaf))) (by r15ap_bound)
    | true =>
      rw [he] at h1
      have hv : r15APInstEdgesT nT (.fork edge rest) = r15APInstEdgesT nT rest := by
        simp [r15APInstEdgesT, he]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl
        (garCCS h1 h10 (.fork (.var rfl) (.var rfl))
          (.call (.fork (.var rfl) (.var rfl)) h11 h2)))) (by r15ap_bound)

/-- A conservative charge for instance validation. -/
def r15APInstBound : Tree → Nat
  | .leaf => 1000
  | .stem _ => 1000
  | .fork nT E => 1000 * r15APSize nT + 5000 * r15APSize E +
      r15APSize E * (4000 * r15APSize nT) + 3000

theorem r15APInstOk_run (Q : List Tree.FO) (h8 : (garProg ++ Q)[8]? = some r15APLtF)
    (h9 : (garProg ++ Q)[9]? = some r15APIsNumF)
    (h10 : (garProg ++ Q)[10]? = some r15APInstEdgeF)
    (h11 : (garProg ++ Q)[11]? = some r15APInstEdgesF) (inst : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [inst] r15APInstOkF
      (gtBool (r15APInstOkT inst)) k N ∧ N ≤ r15APInstBound inst := by
  cases inst with
  | leaf => exact r15APLe (garCVL rfl .leaf) (by simp only [r15APInstBound] <;> omega)
  | stem u => exact r15APLe (garCVS rfl .leaf) (by simp only [r15APInstBound] <;> omega)
  | fork nT E =>
    obtain ⟨k1, N1, h1, hN1⟩ := r15APIsNum_run Q h9 nT
    cases hn : r15APIsNumT nT with
    | false =>
      rw [hn] at h1
      have hv : r15APInstOkT (.fork nT E) = false := by simp [r15APInstOkT, hn]
      rw [hv]
      exact r15APLe (garCVF rfl (garCCL h1 h9 (.var rfl) .leaf))
        (by simp only [r15APInstBound] <;> omega)
    | true =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APInstEdges_run Q h8 h10 h11 nT E
      have hv : r15APInstOkT (.fork nT E) = r15APInstEdgesT nT E := by
        simp [r15APInstOkT, hn]
      rw [hv]
      exact r15APLe (garCVF rfl (garCCS h1 h9 (.var rfl) (.call (.var rfl) h11 h2)))
        (by simp only [r15APInstBound] <;> omega)

theorem r15APXor_run (Q : List Tree.FO) (a b : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork a b] r15APXorF (r15APXorT a b) k N ∧
      N ≤ 2000 := by
  cases a with
  | leaf => exact r15APLe (garCVF rfl (garCVL rfl (.var rfl))) (by omega)
  | fork x y => exact r15APLe (garCVF rfl (garCVF rfl .leaf)) (by omega)
  | stem u =>
    cases b with
    | leaf => exact r15APLe (garCVF rfl (garCVS rfl (garCVL rfl (.stem .leaf)))) (by omega)
    | stem v => exact r15APLe (garCVF rfl (garCVS rfl (garCVS rfl .leaf))) (by omega)
    | fork x y => exact r15APLe (garCVF rfl (garCVS rfl (garCVF rfl .leaf))) (by omega)

/-- Endpoint numerals of `E` have size at most `D`. -/
def r15APEndpointBound (E : Tree) (D : Nat) : Prop :=
  ∀ i sT dT bitT, r15APNthT E i = .stem (.fork sT (.fork dT bitT)) →
    r15APSize sT ≤ D ∧ r15APSize dT ≤ D

theorem r15APWalk_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (h13 : (garProg ++ Q)[13]? = some r15APXorF) (h14 : (garProg ++ Q)[14]? = some r15APWalkF)
    (E start : Tree) (D : Nat) (hD : r15APEndpointBound E D) (steps : Tree) :
    ∀ cur par, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork E start) (.fork cur (.fork par steps))] r15APWalkF
      (r15APWalkT E start cur par steps) k N ∧
      N ≤ 3000 * r15APSize start + 6000 + 3000 * r15APSize steps +
        r15APSize steps * (3000 * D + 30000) := by
  induction steps with
  | leaf =>
    intro cur par
    obtain ⟨k1, N1, h1, _, hN1⟩ := r15APEq_run Q cur start
    by_cases hc : cur = start
    · rw [decide_eq_true hc] at h1
      have hv : r15APWalkT E start cur par .leaf = par := by simp [r15APWalkT, hc]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (garCVF rfl
        (garCCS h1 rfl (.fork (.var rfl) (.var rfl)) (.var rfl))))))) (by r15ap_bound)
    · rw [decide_eq_false hc] at h1
      have hv : r15APWalkT E start cur par .leaf = .leaf := by simp [r15APWalkT, hc]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (garCVF rfl
        (garCCL h1 rfl (.fork (.var rfl) (.var rfl)) .leaf)))))) (by r15ap_bound)
  | stem u _ =>
    intro cur par
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))) (by r15ap_bound)
  | fork step rest _ ihr =>
    intro cur par
    cases step with
    | leaf =>
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))))
        (by r15ap_bound)
    | stem u =>
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))))
        (by r15ap_bound)
    | fork eT dirT =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q h4 eT E
      cases hn : r15APNthT E eT with
      | leaf =>
        rw [hn] at h1
        have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
          simp [r15APWalkT, hn]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 h4 (.fork (.var rfl) (.var rfl)) .leaf))))))) (by r15ap_bound)
      | fork x y =>
        rw [hn] at h1
        have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
          simp [r15APWalkT, hn]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCF h1 h4 (.fork (.var rfl) (.var rfl)) .leaf))))))) (by r15ap_bound)
      | stem edge =>
        rw [hn] at h1
        cases edge with
        | leaf =>
          have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
            simp [r15APWalkT, hn]
          rw [hv]
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl)) (garCVL rfl .leaf))))))))
            (by r15ap_bound)
        | stem x =>
          have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
            simp [r15APWalkT, hn]
          rw [hv]
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl)) (garCVS rfl .leaf))))))))
            (by r15ap_bound)
        | fork sT sub =>
          cases sub with
          | leaf =>
            have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
              simp [r15APWalkT, hn]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h4 (.fork (.var rfl) (.var rfl)) (garCVF rfl (garCVL rfl .leaf)))))))))
              (by r15ap_bound)
          | stem x =>
            have hv : r15APWalkT E start cur par (.fork (.fork eT dirT) rest) = .leaf := by
              simp [r15APWalkT, hn]
            rw [hv]
            exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 h4 (.fork (.var rfl) (.var rfl)) (garCVF rfl (garCVS rfl .leaf)))))))))
              (by r15ap_bound)
          | fork dT bitT =>
            have hDb := hD eT sT dT bitT hn
            cases dirT with
            | fork x y =>
              have hv : r15APWalkT E start cur par (.fork (.fork eT (.fork x y)) rest) = .leaf := by
                simp [r15APWalkT, hn]
              rw [hv]
              exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                  (garCVF rfl (garCVF rfl (garCVF rfl .leaf))))))))))
                (by r15ap_bound)
            | leaf =>
              obtain ⟨k2, N2, h2, hN2, _⟩ := r15APEq_run Q dT cur
              by_cases hc : dT = cur
              · rw [decide_eq_true hc] at h2
                obtain ⟨k3, N3, h3, hN3⟩ := r15APXor_run Q bitT par
                obtain ⟨k4, N4, h5, hN4⟩ := ihr sT (r15APXorT bitT par)
                have hv : r15APWalkT E start cur par (.fork (.fork eT .leaf) rest) =
                    r15APWalkT E start sT (r15APXorT bitT par) rest := by
                  simp [r15APWalkT, hn, hc]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCVF rfl (garCVF rfl (garCVL rfl
                      (garCCS h2 rfl (.fork (.var rfl) (.var rfl))
                        (.call (.fork (.var rfl) (.fork (.var rfl)
                          (.fork (.call (.fork (.var rfl) (.var rfl)) h13 h3) (.var rfl))))
                          h14 h5))))))))))))
                  (by r15ap_bound)
              · rw [decide_eq_false hc] at h2
                have hv : r15APWalkT E start cur par (.fork (.fork eT .leaf) rest) = .leaf := by
                  simp [r15APWalkT, hn, hc]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCVF rfl (garCVF rfl (garCVL rfl
                      (garCCL h2 rfl (.fork (.var rfl) (.var rfl)) .leaf)))))))))))
                  (by r15ap_bound)
            | stem w =>
              cases w with
              | stem x =>
                have hv : r15APWalkT E start cur par
                    (.fork (.fork eT (.stem (.stem x))) rest) = .leaf := by
                  simp [r15APWalkT, hn]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl .leaf)))))))))))
                  (by r15ap_bound)
              | fork x y =>
                have hv : r15APWalkT E start cur par
                    (.fork (.fork eT (.stem (.fork x y))) rest) = .leaf := by
                  simp [r15APWalkT, hn]
                rw [hv]
                exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                  (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                    (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl .leaf)))))))))))
                  (by r15ap_bound)
              | leaf =>
                obtain ⟨k2, N2, h2, hN2, _⟩ := r15APEq_run Q sT cur
                by_cases hc : sT = cur
                · rw [decide_eq_true hc] at h2
                  obtain ⟨k3, N3, h3, hN3⟩ := r15APXor_run Q bitT par
                  obtain ⟨k4, N4, h5, hN4⟩ := ihr dT (r15APXorT bitT par)
                  have hv : r15APWalkT E start cur par (.fork (.fork eT (.stem .leaf)) rest) =
                      r15APWalkT E start dT (r15APXorT bitT par) rest := by
                    simp [r15APWalkT, hn, hc]
                  rw [hv]
                  exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                    (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                      (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl
                        (garCCS h2 rfl (.fork (.var rfl) (.var rfl))
                          (.call (.fork (.var rfl) (.fork (.var rfl)
                            (.fork (.call (.fork (.var rfl) (.var rfl)) h13 h3) (.var rfl))))
                            h14 h5)))))))))))))
                    (by r15ap_bound)
                · rw [decide_eq_false hc] at h2
                  have hv : r15APWalkT E start cur par
                      (.fork (.fork eT (.stem .leaf)) rest) = .leaf := by
                    simp [r15APWalkT, hn, hc]
                  rw [hv]
                  exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
                    (garCVF rfl (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
                      (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl
                        (garCCL h2 rfl (.fork (.var rfl) (.var rfl)) .leaf))))))))))))
                    (by r15ap_bound)

theorem r15APChkWalk_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (h13 : (garProg ++ Q)[13]? = some r15APXorF) (h14 : (garProg ++ Q)[14]? = some r15APWalkF)
    (nT E W : Tree) (D : Nat) (hD : r15APEndpointBound E D) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT E) W] r15APChkWalkF
      (r15APChkWalkT (.fork nT E) W) k N ∧
      N ≤ 6000 * r15APSize W + 10000 + r15APSize W * (3000 * D + 30000) := by
  cases W with
  | leaf => exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15ap_bound)
  | stem u => exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15ap_bound)
  | fork start steps =>
    obtain ⟨k, N, hr, hN⟩ := r15APWalk_run Q h4 h13 h14 E start D hD steps start .leaf
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
      (.call (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) (.fork .leaf (.var rfl))))
        h14 hr)))) (by r15ap_bound)

theorem r15APChkTable_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (h5 : (garProg ++ Q)[5]? = some r15APLenOkF) (h6 : (garProg ++ Q)[6]? = some r15APEdgeOkF)
    (h7 : (garProg ++ Q)[7]? = some r15APEdgesOkF) (nT E table : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT E) table] r15APChkTableF
      (gtBool (r15APChkTableT (.fork nT E) table)) k N ∧
      N ≤ 3000 * r15APSize table + 5000 * r15APSize E + r15APSize E * 6000 + 3000 := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APLenOk_run Q h5 table nT
  cases hl : r15APLenOkT table nT with
  | false =>
    rw [hl] at h1
    have hv : r15APChkTableT (.fork nT E) table = false := by simp [r15APChkTableT, hl]
    rw [hv]
    exact r15APLe (garCVF rfl (garCVF rfl (garCCL h1 h5 (.fork (.var rfl) (.var rfl)) .leaf)))
      (by r15ap_bound)
  | true =>
    rw [hl] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APEdgesOk_run Q h4 h6 h7 table 2
      (r15APLenOkT_elems table nT hl) E
    have hv : r15APChkTableT (.fork nT E) table = r15APEdgesOkT table E := by
      simp [r15APChkTableT, hl]
    rw [hv]
    exact r15APLe (garCVF rfl (garCVF rfl (garCCS h1 h5 (.fork (.var rfl) (.var rfl))
      (.call (.fork (.var rfl) (.var rfl)) h7 h2)))) (by r15ap_bound)

/-- Instance edges from the validated instance, used only in cost bounds. -/
def r15APInstE : Tree → Tree
  | .leaf => .leaf
  | .stem _ => .leaf
  | .fork _ E => E

def r15APRawBound (inst raw : Tree) (D : Nat) : Nat :=
  r15APInstBound inst + 6000 * r15APSize raw + 5000 * r15APSize (r15APInstE inst) +
    r15APSize (r15APInstE inst) * 6000 + r15APSize raw * (3000 * D + 30000) + 20000

theorem r15APChkRaw_run (Q : List Tree.FO) (H : r15APVHyp Q) (inst raw : Tree) (D : Nat)
    (hD : r15APEndpointBound (r15APInstE inst) D) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork inst raw] r15APChkRawF
      (r15APChkRawT inst raw) k N ∧ N ≤ r15APRawBound inst raw D := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APInstOk_run Q H.lt H.isNum H.instEdge H.instEdges inst
  cases hi : r15APInstOkT inst with
  | false =>
    rw [hi] at h1
    have hv : r15APChkRawT inst raw = .leaf := by simp [r15APChkRawT, hi]
    rw [hv]
    exact r15APLe (garCVF rfl (garCCL h1 H.instOk (.var rfl) .leaf))
      (by simp only [r15APRawBound] <;> omega)
  | true =>
    rw [hi] at h1
    cases inst with
    | leaf => cases hi
    | stem _ => cases hi
    | fork nT E =>
      cases raw with
      | leaf =>
        have hv : r15APChkRawT (.fork nT E) .leaf = .leaf := by simp [r15APChkRawT, hi]
        rw [hv]
        exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVL rfl .leaf)))
          (by simp only [r15APRawBound] <;> omega)
      | stem x =>
        have hv : r15APChkRawT (.fork nT E) (.stem x) = .leaf := by simp [r15APChkRawT, hi]
        rw [hv]
        exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVS rfl .leaf)))
          (by simp only [r15APRawBound] <;> omega)
      | fork tag payload =>
        cases tag with
        | leaf =>
          obtain ⟨k2, N2, h2, hN2⟩ := r15APChkTable_run Q H.nth H.lenOk H.edgeOk H.edgesOk
            nT E payload
          have hv : r15APChkRawT (.fork nT E) (.fork .leaf payload) =
              gtBool (r15APChkTableT (.fork nT E) payload) := by simp [r15APChkRawT, hi]
          rw [hv]
          exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVF rfl (garCVL rfl
            (.call (.fork (.var rfl) (.var rfl)) H.chkTable h2)))))
            (by simp only [r15APRawBound, r15APInstE, r15APSize, Nat.add_mul, Nat.one_mul] at * <;> omega)
        | fork x y =>
          have hv : r15APChkRawT (.fork nT E) (.fork (.fork x y) payload) = .leaf := by
            simp [r15APChkRawT, hi]
          rw [hv]
          exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVF rfl (garCVF rfl .leaf))))
            (by simp only [r15APRawBound] <;> omega)
        | stem w =>
          cases w with
          | stem x =>
            have hv : r15APChkRawT (.fork nT E) (.fork (.stem (.stem x)) payload) = .leaf := by
              simp [r15APChkRawT, hi]
            rw [hv]
            exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVF rfl (garCVS rfl
              (garCVS rfl .leaf))))) (by simp only [r15APRawBound] <;> omega)
          | fork x y =>
            have hv : r15APChkRawT (.fork nT E) (.fork (.stem (.fork x y)) payload) = .leaf := by
              simp [r15APChkRawT, hi]
            rw [hv]
            exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVF rfl (garCVS rfl
              (garCVF rfl .leaf))))) (by simp only [r15APRawBound] <;> omega)
          | leaf =>
            obtain ⟨k2, N2, h2, hN2⟩ := r15APChkWalk_run Q H.nth H.xor H.walk nT E payload D hD
            have hv : r15APChkRawT (.fork nT E) (.fork (.stem .leaf) payload) =
                r15APChkWalkT (.fork nT E) payload := by simp [r15APChkRawT, hi]
            rw [hv]
            exact r15APLe (garCVF rfl (garCCS h1 H.instOk (.var rfl) (garCVF rfl (garCVS rfl
              (garCVL rfl (.call (.fork (.var rfl) (.var rfl)) H.chkWalk h2))))))
              (by simp only [r15APRawBound, r15APInstE, r15APSize, Nat.add_mul, Nat.one_mul] at * <;> omega)

/-! ## The compiled verifier tree -/

def r15APVerifyProg : List Tree.FO := garProg ++ r15APVProg

/-- The actual verifier tree: entry 17 of the compiled program. -/
def r15APVerifier : Tree := Tree.fxEntry r15APVerifyProg 17

theorem r15APEndpointBound_size (inst : Tree) :
    r15APEndpointBound (r15APInstE inst) (r15APSize inst) := by
  intro i sT dT bitT h
  have hs := r15APNthT_size i (r15APInstE inst) _ h
  cases inst with
  | leaf => cases i <;> cases h
  | stem _ => cases i <;> cases h
  | fork nT E =>
    simp only [r15APInstE, r15APSize] at hs ⊢
    omega

/-- Every pair of input trees, well formed or not, has one exact EvalC run whose
output is the mirror's answer, with a conservative size bound. -/
theorem r15APVerifier_evalC (inst raw : Tree) :
    ∃ N, Tree.EvalC r15APVerifier (.fork inst raw) (r15APChkRawT inst raw) (N + 18) ∧
      N ≤ r15APRawBound inst raw (r15APSize inst) := by
  obtain ⟨k, N, h, hN⟩ := r15APChkRaw_run r15APVProg r15APVProg_hyp' inst raw (r15APSize inst)
    (r15APEndpointBound_size inst)
  exact ⟨N, gcEntry_sim (show r15APVerifyProg[17]? = some r15APChkRawF from rfl) h, hN⟩

end Gat
end TreeCalculus
