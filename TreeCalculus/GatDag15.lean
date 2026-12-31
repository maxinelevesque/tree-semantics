/-
# Arbitrary earlier references, without a trusted proof table

The store contains sentences, never proof values. Instructions are processed in
chronological order; a reference is an absolute, zero-based index into the
already checked prefix. The `base` instruction accepts the *actual* round-14
serialized checker, including its specialized sharing instructions.

Not proved here. The total Lean checker below is not yet compiled to a tree
program. Its explicit linear lookup charge is not an EvalC runtime theorem.
No polynomial bound for exhaustive search or unfolded proofs is claimed.
-/
import TreeCalculus.GatRefusalCheapDagSound

namespace TreeCalculus
namespace Gat

/-- Public store interface: chronological, checked sentences, no proof objects. -/
abbrev r15DagStore := List Tree

inductive r15DagNode where
  | base (certificate : Tree)
  | copy (reference : Nat)
  | mp (functionReference argumentReference : Nat)
  deriving DecidableEq

/-- Linear lookup; a failed or forward reference is `none`. -/
def r15DagLookup {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: s, i + 1 => r15DagLookup s i

/-- Cells inspected, including the terminal failed lookup. -/
def r15DagLookupWork {α : Type} : List α → Nat → Nat
  | [], _ => 1
  | _ :: _, 0 => 1
  | _ :: s, i + 1 => r15DagLookupWork s i + 1

theorem r15DagLookup_work {α : Type} (s : List α) (i : Nat) :
    r15DagLookupWork s i ≤ s.length + 1 := by
  induction s generalizing i with
  | nil => simp [r15DagLookupWork]
  | cons a s ih =>
    cases i with
    | zero => simp [r15DagLookupWork]
    | succ i => simpa [r15DagLookupWork] using Nat.add_le_add_right (ih i) 1

theorem r15DagLookup_mem {α : Type} {s : List α} {i : Nat} {a : α}
    (h : r15DagLookup s i = some a) : a ∈ s := by
  induction s generalizing i with
  | nil => simp [r15DagLookup] at h
  | cons b s ih =>
    cases i with
    | zero => simp only [r15DagLookup, Option.some.injEq] at h; subst a; simp
    | succ i => exact List.mem_cons_of_mem b (ih h)

theorem r15DagLookup_range {α : Type} {s : List α} {i : Nat} {a : α}
    (h : r15DagLookup s i = some a) : i < s.length := by
  induction s generalizing i with
  | nil => simp [r15DagLookup] at h
  | cons b s ih =>
    cases i with
    | zero => simp
    | succ i => have hi := ih h; simp only [List.length_cons]; omega

theorem r15DagLookup_out_of_range {α : Type} (s : List α) (i : Nat)
    (h : s.length ≤ i) : r15DagLookup s i = none := by
  cases he : r15DagLookup s i with
  | none => rfl
  | some a => have hi := r15DagLookup_range he; omega

/-- Canonical unary index codec: its physical size is charged separately. -/
def r15DagIndex : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (r15DagIndex n)

def r15DagReadIndex : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (r15DagReadIndex t).map Nat.succ
  | .fork _ _ => none

@[simp] theorem r15DagIndex_read (n : Nat) :
    r15DagReadIndex (r15DagIndex n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [r15DagIndex, r15DagReadIndex, ih]

@[simp] theorem r15DagIndex_size (n : Nat) : (r15DagIndex n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [r15DagIndex, Tree.size, ih]

def r15DagNodeCode : r15DagNode → Tree
  | .base p => .fork .leaf p
  | .copy i => .fork (.stem .leaf) (r15DagIndex i)
  | .mp i j => .fork (.stem (.stem .leaf)) (.fork (r15DagIndex i) (r15DagIndex j))

def r15DagReadNode : Tree → Option r15DagNode
  | .fork .leaf p => some (.base p)
  | .fork (.stem .leaf) i => (r15DagReadIndex i).map r15DagNode.copy
  | .fork (.stem (.stem .leaf)) (.fork i j) => do
      let i ← r15DagReadIndex i
      let j ← r15DagReadIndex j
      pure (.mp i j)
  | _ => none

@[simp] theorem r15DagNode_roundtrip (n : r15DagNode) :
    r15DagReadNode (r15DagNodeCode n) = some n := by
  cases n <;> simp [r15DagNodeCode, r15DagReadNode]

def r15DagCode : List r15DagNode → Tree
  | [] => .leaf
  | n :: ns => .fork (r15DagNodeCode n) (r15DagCode ns)

def r15DagRead : Tree → Option (List r15DagNode)
  | .leaf => some []
  | .stem _ => none
  | .fork n ns => do
      let n ← r15DagReadNode n
      let ns ← r15DagRead ns
      pure (n :: ns)

@[simp] theorem r15Dag_roundtrip (ns : List r15DagNode) :
    r15DagRead (r15DagCode ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [r15DagCode, r15DagRead, ih]

/-- A deterministic rule checker with exact MP antecedent matching. -/
def r15DagStep (Ax : Tree) (s : r15DagStore) : r15DagNode → Option Tree
  | .base p => grc14DagTreeCheck Ax p
  | .copy i => r15DagLookup s i
  | .mp i j => do
      let f ← r15DagLookup s i
      let a ← r15DagLookup s j
      let (A, B) ← grc14ImpView f
      if A = a then some B else none

/-- All intermediate entries are produced by checking, rather than supplied. -/
def r15DagRun (Ax : Tree) : r15DagStore → List r15DagNode → Option r15DagStore
  | s, [] => some s
  | s, n :: ns => do
      let a ← r15DagStep Ax s n
      r15DagRun Ax (s ++ [a]) ns

def r15DagCheck (Ax : Tree) (ns : List r15DagNode) (root : Nat) (target : Tree) : Bool :=
  match r15DagRun Ax [] ns with
  | none => false
  | some s => decide (r15DagLookup s root = some target)

def r15DagTreeCheck (Ax t : Tree) (root : Nat) (target : Tree) : Bool :=
  match r15DagRead t with
  | none => false
  | some ns => r15DagCheck Ax ns root target

@[simp] theorem r15DagTreeCheck_code (Ax : Tree) (ns : List r15DagNode)
    (root : Nat) (target : Tree) :
    r15DagTreeCheck Ax (r15DagCode ns) root target = r15DagCheck Ax ns root target := by
  simp [r15DagTreeCheck]

def r15DagStoreOK (Ax : Tree) (s : r15DagStore) : Prop :=
  ∀ a, a ∈ s → grc14DagTrue Ax a

theorem r15DagStep_sound {Ax : Tree} (hAx : grc14DagAxTrue Ax)
    {s : r15DagStore} (hs : r15DagStoreOK Ax s) {n : r15DagNode} {a : Tree}
    (h : r15DagStep Ax s n = some a) : grc14DagTrue Ax a := by
  cases n with
  | base p => exact grc14DagTreeCheck_true hAx h
  | copy i => exact hs a (r15DagLookup_mem h)
  | mp i j =>
    cases hf : r15DagLookup s i with
    | none => simp [r15DagStep, hf] at h
    | some f =>
      cases hb : r15DagLookup s j with
      | none => simp [r15DagStep, hf, hb] at h
      | some b =>
        cases hv : grc14ImpView f with
        | none => simp [r15DagStep, hf, hb, hv] at h
        | some v =>
          rcases v with ⟨A, B⟩
          by_cases he : A = b
          · simp [r15DagStep, hf, hb, hv, he] at h
            subst a
            have ht := hs f (r15DagLookup_mem hf)
            rw [grc14ImpView_inv hv] at ht
            exact ht (by rw [he]; exact hs b (r15DagLookup_mem hb))
          · simp [r15DagStep, hf, hb, hv, he] at h

/-- Topological induction over the actually checked prefix. -/
theorem r15DagRun_sound {Ax : Tree} (hAx : grc14DagAxTrue Ax)
    (ns : List r15DagNode) {s out : r15DagStore} (hs : r15DagStoreOK Ax s)
    (h : r15DagRun Ax s ns = some out) : r15DagStoreOK Ax out := by
  induction ns generalizing s with
  | nil => simp only [r15DagRun, Option.some.injEq] at h; subst out; exact hs
  | cons n ns ih =>
    cases hn : r15DagStep Ax s n with
    | none => simp [r15DagRun, hn] at h
    | some a =>
      apply ih (s := s ++ [a]) ?_ (by simpa [r15DagRun, hn] using h)
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hs b hb
      · exact r15DagStep_sound hAx hs hn

theorem r15Dag_check_sound {Ax target : Tree} (hAx : grc14DagAxTrue Ax)
    {ns : List r15DagNode} {root : Nat} (h : r15DagCheck Ax ns root target = true) :
    grc14DagTrue Ax target := by
  cases hr : r15DagRun Ax [] ns with
  | none => simp [r15DagCheck, hr] at h
  | some s =>
    have hh : r15DagLookup s root = some target := by simpa [r15DagCheck, hr] using h
    exact r15DagRun_sound hAx ns (by intro a ha; cases ha) hr target (r15DagLookup_mem hh)

theorem r15Dag_endpoint_unique {Ax a b : Tree} {ns : List r15DagNode} {i : Nat}
    (ha : r15DagCheck Ax ns i a = true) (hb : r15DagCheck Ax ns i b = true) : a = b := by
  cases hr : r15DagRun Ax [] ns with
  | none => simp [r15DagCheck, hr] at ha
  | some s =>
    have h1 : r15DagLookup s i = some a := by simpa [r15DagCheck, hr] using ha
    have h2 : r15DagLookup s i = some b := by simpa [r15DagCheck, hr] using hb
    exact Option.some.inj (h1.symm.trans h2)

/-- Every previous fixed-shape proof embeds, with no change to its meaning. -/
theorem r15Dag_previous_specialization {Ax p a : Tree}
    (h : grc14DagTreeCheck Ax p = some a) :
    r15DagCheck Ax [.base p] 0 a = true := by
  simp [r15DagCheck, r15DagRun, r15DagStep, h, r15DagLookup]

/-- Prefix mutation is charged: one append traverses the whole old prefix. -/
def r15DagStepWork (s : r15DagStore) : r15DagNode → Nat
  | .base _ => s.length + 1
  | .copy i => s.length + 1 + r15DagLookupWork s i
  | .mp i j => s.length + 1 + r15DagLookupWork s i + r15DagLookupWork s j

/-- Store/lookup overhead only; seed checking and formula equality are separate. -/
theorem r15Dag_check_cost (s : r15DagStore) (n : r15DagNode) :
    r15DagStepWork s n ≤ 3 * (s.length + 1) := by
  cases n with
  | base p => simp [r15DagStepWork]; omega
  | copy i => have hi := r15DagLookup_work s i; simp [r15DagStepWork]; omega
  | mp i j =>
    have hi := r15DagLookup_work s i
    have hj := r15DagLookup_work s j
    simp [r15DagStepWork]; omega

def r15DagReferenceSize : r15DagNode → Nat
  | .base _ => 0
  | .copy i => i + 1
  | .mp i j => (i + 1) + (j + 1)

def r15DagCertificateData : r15DagNode → Nat
  | .base p => p.size
  | _ => 0

def r15DagFraming : r15DagNode → Nat
  | .base _ => 2
  | .copy _ => 3
  | .mp _ _ => 5

theorem r15DagNode_size (n : r15DagNode) :
    (r15DagNodeCode n).size =
      r15DagCertificateData n + r15DagReferenceSize n + r15DagFraming n := by
  cases n <;> simp [r15DagNodeCode, r15DagCertificateData, r15DagReferenceSize,
    r15DagFraming, Tree.size] <;> omega

/-- Stored instruction count differs from every serialized size component. -/
theorem r15Dag_stored_capacity (ns : List r15DagNode) :
    ns.length + 1 ≤ (r15DagCode ns).size := by
  induction ns with
  | nil => simp [r15DagCode, Tree.size]
  | cons n ns ih => simp only [r15DagCode, Tree.size, List.length_cons]; omega

/-- A forward reference and an arbitrary out-of-range reference both fail. -/
theorem r15Dag_reject_forward (Ax : Tree) (s : r15DagStore) (i : Nat)
    (hi : s.length ≤ i) : r15DagStep Ax s (.copy i) = none :=
  r15DagLookup_out_of_range s i hi

end Gat
end TreeCalculus
