/-
# Checked branching call DAGs and safe installation

Seed calls are checked by the unchanged `gpwChk` through `gtlSeedCheck`.
Later nodes name arbitrary *already checked* calls. A branch stores two
references and a Boolean; its generated tree really selects and runs a child.
The store contains only program/input pairs, with a separately proved prefix
invariant. In particular no endpoint safety theorem is a structure field.

Not proved here. Installation is static certificate checking by a total Lean
function. The DAG checker itself is not compiled here, nor is an exhaustive
runtime search agent constructed. Materialized endpoints can grow exponentially;
the small serialized DAG is not a polynomial bound for writing these endpoints.
The exact EvalC results below concern the installed branching programs.
-/
import TreeCalculus.GatDag15
import TreeCalculus.GatTilingShareChain

namespace TreeCalculus
namespace Gat

abbrev r15DagCall := Tree × Tree
abbrev r15DagCallStore := List r15DagCall

def r15DagCallCode (q : r15DagCall) : Tree := .fork q.1 q.2

/-- False selects `right`, true selects `left`; no child runs during selection. -/
def r15DagSelect (left right : Tree) : Tree :=
  .fork (.fork right (.fork .leaf left)) (.fork .leaf (.fork .leaf right))

theorem r15DagSelect_tt (a b : Tree) :
    Tree.EvalC (r15DagSelect a b) Tree.tt a 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k a .leaf)

theorem r15DagSelect_ff (a b : Tree) :
    Tree.EvalC (r15DagSelect a b) Tree.ff b 1 := Tree.EvalC.tleaf _ _ _

/-- Actual tree program; the selector is its runtime argument. -/
def r15DagBranch (left right : r15DagCall) : Tree :=
  gfbComp gtlCall (r15DagSelect (r15DagCallCode left) (r15DagCallCode right))

theorem r15DagCall_runC {B x r : Tree} {n : Nat} (h : Tree.EvalC B x r n) :
    Tree.EvalC gtlCall (.fork B x) r (n + 10) := by
  exact (Tree.EvalC.s (gfbFst_run (.fork B x)) (gfbSnd_run (.fork B x)) h).cast
    (by simp [gfbFstC, gfbSndC]; omega)

theorem r15DagBranch_tt {left right : r15DagCall} {r : Tree} {n : Nat}
    (h : Tree.EvalC left.1 left.2 r n) :
    Tree.EvalC (r15DagBranch left right) Tree.tt r (n + 14) := by
  exact (Tree.EvalC.s (Tree.EvalC.k gtlCall Tree.tt)
    (r15DagSelect_tt _ _) (r15DagCall_runC h)).cast (by omega)

theorem r15DagBranch_ff {left right : r15DagCall} {r : Tree} {n : Nat}
    (h : Tree.EvalC right.1 right.2 r n) :
    Tree.EvalC (r15DagBranch left right) Tree.ff r (n + 13) := by
  exact (Tree.EvalC.s (Tree.EvalC.k gtlCall Tree.ff)
    (r15DagSelect_ff _ _) (r15DagCall_runC h)).cast (by omega)

def r15DagBranchCall (left right : r15DagCall) (b : Bool) : r15DagCall :=
  (r15DagBranch left right, gtBool b)

def r15DagCallSafe (G : Tree) (q : r15DagCall) : Prop :=
  ∃ r, Tree.Eval q.1 q.2 r ∧ Tree.Eval G r Tree.tt

theorem r15DagBranch_safe {G : Tree} {left right : r15DagCall}
    (hl : r15DagCallSafe G left) (hr : r15DagCallSafe G right) (b : Bool) :
    r15DagCallSafe G (r15DagBranchCall left right b) := by
  cases b with
  | false =>
    obtain ⟨r, he, hg⟩ := hr
    obtain ⟨n, hn⟩ := he.cost
    exact ⟨r, (r15DagBranch_ff hn).eval, hg⟩
  | true =>
    obtain ⟨r, he, hg⟩ := hl
    obtain ⟨n, hn⟩ := he.cost
    exact ⟨r, (r15DagBranch_tt hn).eval, hg⟩

inductive r15DagCallNode where
  | seed (program input certificate : Tree)
  | forward (reference : Nat)
  | branch (leftReference rightReference : Nat) (selector : Bool)
  deriving DecidableEq

def r15DagCallStep (P : GtiSch) (G : Tree) (s : r15DagCallStore) :
    r15DagCallNode → Option r15DagCall
  | .seed B x p => if gtlSeedCheck P G B x p then some (B, x) else none
  | .forward i => (r15DagLookup s i).map gtlNext
  | .branch i j b => do
      let left ← r15DagLookup s i
      let right ← r15DagLookup s j
      pure (r15DagBranchCall left right b)

def r15DagCallRun (P : GtiSch) (G : Tree) :
    r15DagCallStore → List r15DagCallNode → Option r15DagCallStore
  | s, [] => some s
  | s, n :: ns => do
      let q ← r15DagCallStep P G s n
      r15DagCallRun P G (s ++ [q]) ns

def r15DagCallCheck (P : GtiSch) (G : Tree) (ns : List r15DagCallNode)
    (root : Nat) (target : r15DagCall) : Bool :=
  match r15DagCallRun P G [] ns with
  | none => false
  | some s => decide (r15DagLookup s root = some target)

def r15DagCallStoreOK (G : Tree) (s : r15DagCallStore) : Prop :=
  ∀ q, q ∈ s → r15DagCallSafe G q

theorem r15DagCallStep_sound {P : GtiSch} {G : Tree} {s : r15DagCallStore}
    (hs : r15DagCallStoreOK G s) {n : r15DagCallNode} {q : r15DagCall}
    (h : r15DagCallStep P G s n = some q) : r15DagCallSafe G q := by
  cases n with
  | seed B x p =>
    by_cases hp : gtlSeedCheck P G B x p = true
    · simp [r15DagCallStep, hp] at h
      subst q
      exact (gtiSafe_true (P := P)).1 (gtlSeed_sound hp)
    · simp [r15DagCallStep, hp] at h
  | forward i =>
    cases hi : r15DagLookup s i with
    | none => simp [r15DagCallStep, hi] at h
    | some a =>
      simp [r15DagCallStep, hi] at h
      subst q
      obtain ⟨r, hr, hg⟩ := hs a (r15DagLookup_mem hi)
      exact ⟨r, gtlCall_run hr, hg⟩
  | branch i j b =>
    cases hi : r15DagLookup s i with
    | none => simp [r15DagCallStep, hi] at h
    | some a =>
      cases hj : r15DagLookup s j with
      | none => simp [r15DagCallStep, hi, hj] at h
      | some c =>
        simp [r15DagCallStep, hi, hj] at h
        subst q
        exact r15DagBranch_safe (hs a (r15DagLookup_mem hi))
          (hs c (r15DagLookup_mem hj)) b

/-- Topological induction checks both references before admitting a branch. -/
theorem r15DagCallRun_sound {P : GtiSch} {G : Tree} (ns : List r15DagCallNode)
    {s out : r15DagCallStore} (hs : r15DagCallStoreOK G s)
    (h : r15DagCallRun P G s ns = some out) : r15DagCallStoreOK G out := by
  induction ns generalizing s with
  | nil => simp only [r15DagCallRun, Option.some.injEq] at h; subst out; exact hs
  | cons n ns ih =>
    cases hn : r15DagCallStep P G s n with
    | none => simp [r15DagCallRun, hn] at h
    | some q =>
      apply ih (s := s ++ [q]) ?_ (by simpa [r15DagCallRun, hn] using h)
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hs a ha
      · exact r15DagCallStep_sound hs hn

theorem r15DagCall_check_sound {P : GtiSch} {G : Tree} {ns : List r15DagCallNode}
    {root : Nat} {target : r15DagCall} (h : r15DagCallCheck P G ns root target = true) :
    r15DagCallSafe G target := by
  cases hr : r15DagCallRun P G [] ns with
  | none => simp [r15DagCallCheck, hr] at h
  | some s =>
    have hh : r15DagLookup s root = some target := by simpa [r15DagCallCheck, hr] using h
    exact r15DagCallRun_sound ns (by intro a ha; cases ha) hr target (r15DagLookup_mem hh)

/-- Static proof-carrying installation, checking the exact program and input. -/
def r15DagDeploy (P : GtiSch) (G d : Tree) (ns : List r15DagCallNode)
    (root : Nat) (target : r15DagCall) : Tree :=
  if r15DagCallCheck P G ns root target then target.1 else .fork .leaf d

theorem r15Dag_adoption {P : GtiSch} {G d : Tree} {ns : List r15DagCallNode}
    {root : Nat} {target : r15DagCall} {r : Tree} (hd : Tree.Eval G d Tree.tt)
    (h : Tree.Eval (r15DagDeploy P G d ns root target) target.2 r) :
    Tree.Eval G r Tree.tt := by
  unfold r15DagDeploy at h
  split at h
  · next hc =>
      obtain ⟨v, hv, hg⟩ := r15DagCall_check_sound hc
      have he := Tree.Eval.det h hv
      simpa [he] using hg
  · have he := Tree.Eval.det h (Tree.Eval.k d target.2)
    simpa [he] using hd

theorem r15Dag_adoption_terminates {P : GtiSch} {G d : Tree}
    {ns : List r15DagCallNode} {root : Nat} {target : r15DagCall}
    (hd : Tree.Eval G d Tree.tt) :
    ∃ r, Tree.Eval (r15DagDeploy P G d ns root target) target.2 r ∧ Tree.Eval G r Tree.tt := by
  by_cases hc : r15DagCallCheck P G ns root target = true
  · obtain ⟨r, hr, hg⟩ := r15DagCall_check_sound hc
    exact ⟨r, by simpa [r15DagDeploy, hc] using hr, hg⟩
  · exact ⟨d, by simp [r15DagDeploy, hc]; exact Tree.Eval.k _ _, hd⟩

def r15DagCallNodeCode : r15DagCallNode → Tree
  | .seed B x p => .fork .leaf (.fork B (.fork x p))
  | .forward i => .fork (.stem .leaf) (r15DagIndex i)
  | .branch i j b => .fork (.stem (.stem .leaf))
      (.fork (r15DagIndex i) (.fork (r15DagIndex j) (gtBool b)))

def r15DagReadBool : Tree → Option Bool
  | .leaf => some false
  | .stem .leaf => some true
  | _ => none

@[simp] theorem r15DagReadBool_code (b : Bool) : r15DagReadBool (gtBool b) = some b := by
  cases b <;> rfl

def r15DagReadCallNode : Tree → Option r15DagCallNode
  | .fork .leaf (.fork B (.fork x p)) => some (.seed B x p)
  | .fork (.stem .leaf) i => (r15DagReadIndex i).map r15DagCallNode.forward
  | .fork (.stem (.stem .leaf)) (.fork i (.fork j b)) => do
      let i ← r15DagReadIndex i
      let j ← r15DagReadIndex j
      let b ← r15DagReadBool b
      pure (.branch i j b)
  | _ => none

@[simp] theorem r15DagCallNode_roundtrip (n : r15DagCallNode) :
    r15DagReadCallNode (r15DagCallNodeCode n) = some n := by
  cases n <;> simp [r15DagCallNodeCode, r15DagReadCallNode]

def r15DagCallCodeList : List r15DagCallNode → Tree
  | [] => .leaf
  | n :: ns => .fork (r15DagCallNodeCode n) (r15DagCallCodeList ns)

def r15DagReadCallList : Tree → Option (List r15DagCallNode)
  | .leaf => some []
  | .stem _ => none
  | .fork n ns => do
      let n ← r15DagReadCallNode n
      let ns ← r15DagReadCallList ns
      pure (n :: ns)

@[simp] theorem r15DagCallList_roundtrip (ns : List r15DagCallNode) :
    r15DagReadCallList (r15DagCallCodeList ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [r15DagCallCodeList, r15DagReadCallList, ih]

/-- The requested endpoint, guard, and final root are all serialized and charged. -/
def r15DagCallCertificate (G : Tree) (ns : List r15DagCallNode)
    (root : Nat) (target : r15DagCall) : Tree :=
  .fork G (.fork (r15DagIndex root) (.fork (r15DagCallCode target) (r15DagCallCodeList ns)))

def r15DagCallTreeCheck (P : GtiSch) : Tree → Bool
  | .fork G (.fork root (.fork (.fork B x) code)) =>
    match r15DagReadIndex root, r15DagReadCallList code with
    | some root, some ns => r15DagCallCheck P G ns root (B, x)
    | _, _ => false
  | _ => false

@[simp] theorem r15DagCallTreeCheck_code (P : GtiSch) (G : Tree)
    (ns : List r15DagCallNode) (root : Nat) (target : r15DagCall) :
    r15DagCallTreeCheck P (r15DagCallCertificate G ns root target) =
      r15DagCallCheck P G ns root target := by
  rcases target with ⟨B, x⟩
  simp [r15DagCallTreeCheck, r15DagCallCertificate, r15DagCallCode]

theorem r15DagCallCertificate_size (G : Tree) (ns : List r15DagCallNode)
    (root : Nat) (target : r15DagCall) :
    (r15DagCallCertificate G ns root target).size =
      G.size + (root + 1) + (r15DagCallCode target).size + (r15DagCallCodeList ns).size + 3 := by
  simp only [r15DagCallCertificate, Tree.size, r15DagIndex_size]
  omega

/-- Budget checking pays for the guard, root index, exact endpoint and all nodes. -/
def r15DagBudgetDeploy (P : GtiSch) (G d : Tree) (ns : List r15DagCallNode)
    (root : Nat) (target : r15DagCall) (K : Nat) : Tree :=
  if r15DagCallCheck P G ns root target &&
      decide ((r15DagCallCertificate G ns root target).size ≤ K)
  then target.1 else .fork .leaf d

theorem r15Dag_adoption_budgeted {P : GtiSch} {G d : Tree}
    {ns : List r15DagCallNode} {root K : Nat} {target : r15DagCall} {r : Tree}
    (hd : Tree.Eval G d Tree.tt)
    (h : Tree.Eval (r15DagBudgetDeploy P G d ns root target K) target.2 r) :
    Tree.Eval G r Tree.tt := by
  unfold r15DagBudgetDeploy at h
  split at h
  · next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨v, hv, hg⟩ := r15DagCall_check_sound hc.1
      have he := Tree.Eval.det h hv
      simpa [he] using hg
  · have he := Tree.Eval.det h (Tree.Eval.k d target.2)
    simpa [he] using hd

theorem r15DagBudgetDeploy_accept {P : GtiSch} {G d : Tree}
    {ns : List r15DagCallNode} {root K : Nat} {target : r15DagCall}
    (hc : r15DagCallCheck P G ns root target = true)
    (hk : (r15DagCallCertificate G ns root target).size ≤ K) :
    r15DagBudgetDeploy P G d ns root target K = target.1 := by
  simp [r15DagBudgetDeploy, hc, hk]

/-- Unfolding is measured separately; branch arms both occur in the generated code. -/
def r15DagCallUnfoldStep (sizes : List Nat) : r15DagCallNode → Option Nat
  | .seed _ _ _ => some 1
  | .forward i => (r15DagLookup sizes i).map (fun n => n + 1)
  | .branch i j _ => do
      let left ← r15DagLookup sizes i
      let right ← r15DagLookup sizes j
      pure (left + right + 1)

def r15DagCallUnfold : List Nat → List r15DagCallNode → Option (List Nat)
  | s, [] => some s
  | s, n :: ns => do
      let a ← r15DagCallUnfoldStep s n
      r15DagCallUnfold (s ++ [a]) ns

/-- Executed work follows a selected arm; unfolded grammar size counts both arms. -/
theorem r15DagCallUnfold_branch (n : Nat) (b : Bool) :
    r15DagCallUnfoldStep [n] (.branch 0 0 b) = some (2 * n + 1) := by
  simp [r15DagCallUnfoldStep, r15DagLookup]; omega

def r15DagCallReferenceSize : r15DagCallNode → Nat
  | .seed _ _ _ => 0
  | .forward i => i + 1
  | .branch i j _ => (i + 1) + (j + 1)

def r15DagCallEndpointData : r15DagCallNode → Nat
  | .seed B x _ => B.size + x.size
  | _ => 0

def r15DagCallProofData : r15DagCallNode → Nat
  | .seed _ _ p => p.size
  | _ => 0

def r15DagCallFraming : r15DagCallNode → Nat
  | .seed _ _ _ => 4
  | .forward _ => 3
  | .branch _ _ b => 6 + (gtBool b).size

theorem r15DagCallNode_size (n : r15DagCallNode) :
    (r15DagCallNodeCode n).size = r15DagCallEndpointData n + r15DagCallProofData n +
      r15DagCallReferenceSize n + r15DagCallFraming n := by
  cases n <;> simp only [r15DagCallNodeCode, r15DagCallEndpointData, r15DagCallProofData,
    r15DagCallReferenceSize, r15DagCallFraming, Tree.size, r15DagIndex_size] <;> omega

def r15DagCallStepWork (s : r15DagCallStore) : r15DagCallNode → Nat
  | .seed _ _ _ => s.length + 1
  | .forward i => s.length + 1 + r15DagLookupWork s i
  | .branch i j _ => s.length + 1 + r15DagLookupWork s i + r15DagLookupWork s j

theorem r15DagCall_store_cost (s : r15DagCallStore) (n : r15DagCallNode) :
    r15DagCallStepWork s n ≤ 3 * (s.length + 1) := by
  cases n with
  | seed B x p => simp only [r15DagCallStepWork]; omega
  | forward i =>
    have hi := r15DagLookup_work s i
    simp only [r15DagCallStepWork]; omega
  | branch i j b =>
    have hi := r15DagLookup_work s i
    have hj := r15DagLookup_work s j
    simp only [r15DagCallStepWork]; omega

/-- No endpoint lookup can license a forward reference. -/
theorem r15DagCall_reject_forward (P : GtiSch) (G : Tree) (s : r15DagCallStore)
    (i : Nat) (hi : s.length ≤ i) : r15DagCallStep P G s (.forward i) = none := by
  simp [r15DagCallStep, r15DagLookup_out_of_range s i hi]

theorem r15DagCall_reject_substitution {P : GtiSch} {G : Tree}
    {ns : List r15DagCallNode} {root : Nat} {a b : r15DagCall}
    (ha : r15DagCallCheck P G ns root a = true) (hne : a ≠ b) :
    r15DagCallCheck P G ns root b = false := by
  cases hr : r15DagCallRun P G [] ns with
  | none => simp [r15DagCallCheck, hr] at ha
  | some s =>
    have he : r15DagLookup s root = some a := by simpa [r15DagCallCheck, hr] using ha
    simp [r15DagCallCheck, hr, he, hne]

/-- Endpoint expansion is a separate resource from stored nodes and references. -/
theorem r15DagBranch_size (left right : r15DagCall) :
    (r15DagBranch left right).size = gtlCall.size +
      (r15DagCallCode left).size + 2 * (r15DagCallCode right).size + 12 := by
  simp only [r15DagBranch, r15DagSelect, gfbComp, Tree.size]
  omega

/-- Reusing one checked endpoint twice really duplicates its expanded code. -/
theorem r15DagBranch_doubles_endpoint (q : r15DagCall) (b : Bool) :
    2 * (r15DagCallCode q).size ≤ (r15DagCallCode (r15DagBranchCall q q b)).size := by
  simp only [r15DagBranchCall, r15DagCallCode, Tree.size]
  have h := r15DagBranch_size q q
  simp only [r15DagCallCode, Tree.size] at h
  omega

/-- Previous-slot forwarding is literally the old materialized endpoint. -/
theorem r15DagCall_previous_endpoint (q : r15DagCall) (n : Nat) :
    gtlNext (gtlIter q n) = gtlIter q (n + 1) := rfl

/-- The entire old instruction-stream safety theorem remains available. -/
theorem r15DagCall_previous_specialization {P : GtiSch} {G B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (n : Nat) :
    r15DagCallSafe G (gtlIter (B, x) n) :=
  (gtiSafe_true (P := P)).1 (gtlIter_sound (gtlSeed_sound hp) n)

theorem r15DagCallRun_append (P : GtiSch) (G : Tree) (xs ys : List r15DagCallNode)
    (s : r15DagCallStore) :
    r15DagCallRun P G s (xs ++ ys) =
      (r15DagCallRun P G s xs).bind (fun out => r15DagCallRun P G out ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n xs ih =>
    cases hn : r15DagCallStep P G s n with
    | none => simp [r15DagCallRun, hn]
    | some a => simp [r15DagCallRun, hn, ih]

theorem r15DagCallLookup_last (s : r15DagCallStore) (q : r15DagCall) :
    r15DagLookup (s ++ [q]) s.length = some q := by
  induction s with
  | nil => rfl
  | cons a s ih => simpa [r15DagLookup] using ih

def r15DagPrevious (B x p : Tree) : Nat → List r15DagCallNode
  | 0 => [.seed B x p]
  | n + 1 => r15DagPrevious B x p n ++ [.forward n]

/-- Actual checker specialization, with every old endpoint and its absolute index. -/
theorem r15DagPrevious_checked {P : GtiSch} {G B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (n : Nat) :
    ∃ s, r15DagCallRun P G [] (r15DagPrevious B x p n) = some s ∧
      s.length = n + 1 ∧ r15DagLookup s n = some (gtlIter (B, x) n) := by
  induction n with
  | zero =>
    exact ⟨[(B, x)], by simp [r15DagPrevious, r15DagCallRun, r15DagCallStep, hp], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, hs, hlen, hi⟩ := ih
    refine ⟨s ++ [gtlIter (B, x) (n + 1)], ?_, by simp [hlen], ?_⟩
    · rw [r15DagPrevious, r15DagCallRun_append, hs]
      simp [r15DagCallRun, r15DagCallStep, hi, gtlIter]
    · simpa only [hlen] using r15DagCallLookup_last s (gtlIter (B, x) (n + 1))

theorem r15DagPrevious_accepts {P : GtiSch} {G B x p : Tree}
    (hp : gtlSeedCheck P G B x p = true) (n : Nat) :
    r15DagCallCheck P G (r15DagPrevious B x p n) n (gtlIter (B, x) n) = true := by
  obtain ⟨s, hs, _, hi⟩ := r15DagPrevious_checked hp n
  simp [r15DagCallCheck, hs, hi]

end Gat
end TreeCalculus
