/-
# Compact address-based call graphs

The graph is the existing serialized instruction list, not a table of expanded
closed programs. Validation checks the ordinary seed certificates and strict
earlier-reference bounds. Execution follows only the selected arm to a literal
stored seed program/input. Expanded endpoints are retained as a separate
specification, through `r15DagGraphExpansion`.

Not proved here. This module's validator is a Lean function. Its compilation
and validation cost are separate from interpreter execution in the next module.
-/
import TreeCalculus.GatDag15Tiling

namespace TreeCalculus
namespace Gat

def r15DagGraphNodeOK (P : GtiSch) (G : Tree) («prefix» : Nat) : r15DagCallNode → Prop
  | .seed B x p => gtlSeedCheck P G B x p = true
  | .forward i => i < «prefix»
  | .branch i j _ => i < «prefix» ∧ j < «prefix»

def r15DagGraphValidFrom (P : GtiSch) (G : Tree) : Nat → List r15DagCallNode → Prop
  | _, [] => True
  | k, n :: ns => r15DagGraphNodeOK P G k n ∧ r15DagGraphValidFrom P G (k + 1) ns

def r15DagGraphNodeCheck (P : GtiSch) (G : Tree) («prefix» : Nat) : r15DagCallNode → Bool
  | .seed B x p => gtlSeedCheck P G B x p
  | .forward i => decide (i < «prefix»)
  | .branch i j _ => decide (i < «prefix» ∧ j < «prefix»)

def r15DagGraphValidateFrom (P : GtiSch) (G : Tree) : Nat → List r15DagCallNode → Bool
  | _, [] => true
  | k, n :: ns => r15DagGraphNodeCheck P G k n && r15DagGraphValidateFrom P G (k + 1) ns

theorem r15DagGraph_validate_iff (P : GtiSch) (G : Tree) (ns : List r15DagCallNode) (k : Nat) :
    r15DagGraphValidateFrom P G k ns = true ↔ r15DagGraphValidFrom P G k ns := by
  induction ns generalizing k with
  | nil => simp [r15DagGraphValidateFrom, r15DagGraphValidFrom]
  | cons n ns ih =>
    cases n <;> simp [r15DagGraphValidateFrom, r15DagGraphValidFrom,
      r15DagGraphNodeCheck, r15DagGraphNodeOK, ih]

theorem r15DagGraph_valid_nth {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    {start i : Nat} {n : r15DagCallNode} (hv : r15DagGraphValidFrom P G start ns)
    (hi : r15DagLookup ns i = some n) : r15DagGraphNodeOK P G (start + i) n := by
  induction ns generalizing start i with
  | nil => simp [r15DagLookup] at hi
  | cons a ns ih =>
    cases i with
    | zero => simp only [r15DagLookup, Option.some.injEq] at hi; subst n; exact hv.1
    | succ i =>
      have h := ih hv.2 hi
      have he : start + 1 + i = start + (i + 1) := by omega
      simpa only [he] using h

theorem r15DagGraph_lookup_exists {α : Type} (ns : List α) (i : Nat) (hi : i < ns.length) :
    ∃ n, r15DagLookup ns i = some n := by
  induction ns generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero => exact ⟨n, rfl⟩
    | succ i => exact ih i (by simpa using hi)

/-- A selected path: depth, summed unary lookup lengths, expanded wrapper cost.
The terminal call is an actual seed in the graph, never a supplied oracle. -/
inductive r15DagGraphPath (ns : List r15DagCallNode) :
    Nat → r15DagCall → Nat → Nat → Nat → Prop where
  | seed {i B x p} (h : r15DagLookup ns i = some (.seed B x p)) :
      r15DagGraphPath ns i (B, x) 1 (i + 1) 0
  | forward {i j q d l w} (h : r15DagLookup ns i = some (.forward j))
      (tail : r15DagGraphPath ns j q d l w) :
      r15DagGraphPath ns i q (d + 1) (l + (i + 1)) (w + 10)
  | left {i j k q d l w} (h : r15DagLookup ns i = some (.branch j k true))
      (tail : r15DagGraphPath ns j q d l w) :
      r15DagGraphPath ns i q (d + 1) (l + (i + 1)) (w + 14)
  | right {i j k q d l w} (h : r15DagLookup ns i = some (.branch j k false))
      (tail : r15DagGraphPath ns k q d l w) :
      r15DagGraphPath ns i q (d + 1) (l + (i + 1)) (w + 13)

theorem r15DagGraphPath_terminal_safe {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    (hv : r15DagGraphValidFrom P G 0 ns) {i d l w : Nat} {q : r15DagCall}
    (h : r15DagGraphPath ns i q d l w) : r15DagCallSafe G q := by
  induction h with
  | seed hn =>
    have hp := r15DagGraph_valid_nth hv hn
    exact (gtiSafe_true (P := P)).1 (gtlSeed_sound hp)
  | forward _ _ ih => exact ih
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- Strict earlier references prove termination; neither seed runtime nor
materialized endpoint size is used as the termination measure. -/
theorem r15DagGraph_path_exists {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    (hv : r15DagGraphValidFrom P G 0 ns) (i : Nat) (hi : i < ns.length) :
    ∃ q d l w, r15DagGraphPath ns i q d l w ∧ d ≤ i + 1 := by
  revert hi
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    obtain ⟨n, hn⟩ := r15DagGraph_lookup_exists ns i hi
    have hok := r15DagGraph_valid_nth hv hn
    simp only [Nat.zero_add] at hok
    cases n with
    | seed B x p => exact ⟨(B, x), 1, i + 1, 0, .seed hn, by omega⟩
    | forward j =>
      change j < i at hok
      obtain ⟨q, d, l, w, hp, hd⟩ := ih j hok (by omega)
      exact ⟨q, d + 1, l + (i + 1), w + 10, .forward hn hp, by omega⟩
    | branch j k b =>
      have hj : j < i := hok.1
      have hk : k < i := hok.2
      cases b with
      | false =>
        obtain ⟨q, d, l, w, hp, hd⟩ := ih k hk (by omega)
        exact ⟨q, d + 1, l + (i + 1), w + 13, .right hn hp, by omega⟩
      | true =>
        obtain ⟨q, d, l, w, hp, hd⟩ := ih j hj (by omega)
        exact ⟨q, d + 1, l + (i + 1), w + 14, .left hn hp, by omega⟩

theorem r15DagGraphPath_lookup_bound {ns : List r15DagCallNode} {i d l w : Nat}
    {q : r15DagCall} (h : r15DagGraphPath ns i q d l w) : l ≤ d * ns.length := by
  induction h with
  | seed hn => have hi := r15DagLookup_range hn; simp only [Nat.one_mul]; omega
  | forward hn _ ih | left hn _ ih | right hn _ ih =>
    have hi := r15DagLookup_range hn
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Finite expansion specification; this is not the execution store. -/
inductive r15DagGraphExpansion (ns : List r15DagCallNode) : Nat → r15DagCall → Prop where
  | seed {i B x p} (h : r15DagLookup ns i = some (.seed B x p)) :
      r15DagGraphExpansion ns i (B, x)
  | forward {i j q} (h : r15DagLookup ns i = some (.forward j))
      (tail : r15DagGraphExpansion ns j q) : r15DagGraphExpansion ns i (gtlNext q)
  | branch {i j k b left right} (h : r15DagLookup ns i = some (.branch j k b))
      (hl : r15DagGraphExpansion ns j left) (hr : r15DagGraphExpansion ns k right) :
      r15DagGraphExpansion ns i (r15DagBranchCall left right b)

/-- Exact counted bridge to the *existing* expanded branch/call semantics.
No expanded code is constructed by the graph interpreter. -/
theorem r15DagGraphExpansion_path {ns : List r15DagCallNode} {i : Nat} {target : r15DagCall}
    (h : r15DagGraphExpansion ns i target) :
    ∃ q d l w, r15DagGraphPath ns i q d l w ∧
      ∀ r m, Tree.EvalC q.1 q.2 r m → Tree.EvalC target.1 target.2 r (m + w) := by
  induction h with
  | seed hn => exact ⟨_, 1, _, 0, .seed hn, fun _ _ he => he.cast (by omega)⟩
  | forward hn _ ih =>
    obtain ⟨q, d, l, w, hp, he⟩ := ih
    refine ⟨q, d + 1, l + (_ + 1), w + 10, .forward hn hp, ?_⟩
    intro r m hm
    exact (r15DagCall_runC (he r m hm)).cast (by omega)
  | @branch i j k b left right hn _ _ ihl ihr =>
    cases b with
    | false =>
      obtain ⟨q, d, l, w, hp, he⟩ := ihr
      refine ⟨q, d + 1, l + (i + 1), w + 13, .right hn hp, ?_⟩
      intro r m hm
      exact (r15DagBranch_ff (left := left) (he r m hm)).cast (by omega)
    | true =>
      obtain ⟨q, d, l, w, hp, he⟩ := ihl
      refine ⟨q, d + 1, l + (i + 1), w + 14, .left hn hp, ?_⟩
      intro r m hm
      exact (r15DagBranch_tt (right := right) (he r m hm)).cast (by omega)

theorem r15DagGraphPath_depth {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    (hv : r15DagGraphValidFrom P G 0 ns) {i d l w : Nat} {q : r15DagCall}
    (h : r15DagGraphPath ns i q d l w) : d ≤ i + 1 := by
  induction h with
  | seed _ => omega
  | forward hn _ ih =>
    have hh := r15DagGraph_valid_nth hv hn
    change _ < _ at hh
    omega
  | left hn _ ih =>
    have hh := r15DagGraph_valid_nth hv hn
    have hj := hh.1
    omega
  | right hn _ ih =>
    have hh := r15DagGraph_valid_nth hv hn
    have hj := hh.2
    omega

/-- Graph requests retain the exact root identity and invocation selector.
The selector is checked against the root's stored input contract. -/
def r15DagGraphInput : r15DagCallNode → Tree
  | .seed _ x _ => x
  | .forward j => r15DagIndex j
  | .branch _ _ b => gtBool b

def r15DagGraphRequestCheck (P : GtiSch) (G : Tree) (ns : List r15DagCallNode)
    (certifiedRoot requestedRoot : Nat) (input : Tree) : Bool :=
  r15DagGraphValidateFrom P G 0 ns && decide (certifiedRoot = requestedRoot) &&
    match r15DagLookup ns requestedRoot with
    | none => false
    | some n => decide (r15DagGraphInput n = input)

theorem r15DagGraph_wrong_root (P : GtiSch) (G : Tree) (ns : List r15DagCallNode)
    (i j : Nat) (x : Tree) (hne : i ≠ j) :
    r15DagGraphRequestCheck P G ns i j x = false := by
  simp [r15DagGraphRequestCheck, hne]

theorem r15DagGraph_wrong_input (P : GtiSch) (G : Tree) (ns : List r15DagCallNode)
    (i : Nat) (n : r15DagCallNode) (x : Tree) (hn : r15DagLookup ns i = some n)
    (hne : r15DagGraphInput n ≠ x) : r15DagGraphRequestCheck P G ns i i x = false := by
  simp [r15DagGraphRequestCheck, hn, hne]

end Gat
end TreeCalculus
