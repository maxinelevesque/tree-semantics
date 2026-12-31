/-
# A unary pointer machine for the addressed evaluator's primitives

Addresses are immutable linked unary lists. Heap/memo cursors, saved roots and
continuations contain pointers, not expanded trees. `rhpNext` inspects at most
one unary node or one record tag per transition. In particular it never calls
Nat equality, List.length, the old scanner, or an old evaluator operation.

The allocation labels count words of a persistent pointer implementation:
two words per unary/list link, at most eight per saved continuation (including
its link), and explicit descriptor/row construction. The machine does not
reclaim allocations. Thus initial resident words plus cumulative allocation
is also a live-space upper bound, including abandoned scratch and frames.
Registers and finite control require a fixed additional baseline. Instrumented
step/allocation totals below are mathematical observations, not runtime logs.

Not proved here: input representation construction, the full evaluator,
physical host-runtime behavior, paid wire I/O, or the fixed-program separation.
In particular zero allocation in the old read event does not pay these frames;
the revised operational allocation bound is explicitly eight times machine work.
-/
import TreeCalculus.ReflHeap15Eval

namespace TreeCalculus
namespace Tree

abbrev rhpUnary := List Unit

def rhpUnaryOf : Nat → rhpUnary
  | 0 => []
  | n + 1 => () :: rhpUnaryOf n

@[simp] theorem rhpUnaryOf_zero : rhpUnaryOf 0 = [] := rfl

@[simp] theorem rhpUnaryOf_length (n : Nat) : (rhpUnaryOf n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rhpUnaryOf, ih]

theorem rhpUnaryOf_injective : Function.Injective rhpUnaryOf := by
  intro a b h
  have := congrArg List.length h
  simpa using this

inductive rhpCell where
  | leaf
  | stem : rhpUnary → rhpCell
  | fork : rhpUnary → rhpUnary → rhpCell
  deriving DecidableEq, Repr

def rhpCellOf : r15HeapCell → rhpCell
  | .leaf => .leaf
  | .stem a => .stem (rhpUnaryOf a)
  | .fork a b => .fork (rhpUnaryOf a) (rhpUnaryOf b)

def rhpCellVal : rhpCell → r15HeapCell
  | .leaf => .leaf
  | .stem a => .stem a.length
  | .fork a b => .fork a.length b.length

@[simp] theorem rhpCellVal_of (c : r15HeapCell) : rhpCellVal (rhpCellOf c) = c := by
  cases c <;> simp only [rhpCellOf, rhpCellVal, rhpUnaryOf_length]

theorem rhpCellOf_injective : Function.Injective rhpCellOf := by
  intro c d h
  have hv := congrArg rhpCellVal h
  simpa only [rhpCellVal_of] using hv

abbrev rhpStore := List rhpCell

def rhpStoreOf (H : r15HeapStore) : rhpStore := H.map rhpCellOf

structure rhpKey where
  fn : rhpUnary
  arg : rhpUnary
  deriving DecidableEq, Repr

def rhpKeyOf (k : r15HeapKey) : rhpKey :=
  ⟨rhpUnaryOf k.functionRoot, rhpUnaryOf k.argumentRoot⟩

theorem rhpKeyOf_injective : Function.Injective rhpKeyOf := by
  intro a b h
  cases a with
  | mk af aa =>
    cases b with
    | mk bf ba =>
      have hf : rhpUnaryOf af = rhpUnaryOf bf := congrArg rhpKey.fn h
      have ha : rhpUnaryOf aa = rhpUnaryOf ba := congrArg rhpKey.arg h
      cases rhpUnaryOf_injective hf
      cases rhpUnaryOf_injective ha
      rfl

abbrev rhpMemo := List (rhpKey × rhpUnary)

def rhpMemoOf (M : r15HeapMemo) : rhpMemo :=
  M.map (fun e => (rhpKeyOf e.1, rhpUnaryOf e.2))

structure rhpInternResult where
  root : rhpUnary
  store : rhpStore
  capacity : rhpUnary
  deriving DecidableEq, Repr

inductive rhpValue where
  | test : Bool → rhpValue
  | unary : rhpUnary → rhpValue
  | cell : rhpCell → rhpValue
  | read : Option rhpCell → rhpValue
  | address : Option rhpUnary → rhpValue
  | intern : Option rhpInternResult → rhpValue
  deriving DecidableEq, Repr

/-- Each field is one pointer/flag. The eight-word bound includes tag and
continuation-list link. Saved unary values are not silently recopied. -/
inductive rhpFrame where
  | cellRight : rhpUnary → rhpUnary → rhpFrame
  | checkRight : rhpUnary → rhpUnary → rhpFrame
  | readCompare : rhpCell → rhpStore → rhpUnary → rhpUnary → rhpFrame
  | findCompare : rhpStore → rhpUnary → rhpCell → rhpFrame
  | memoCompare : rhpMemo → rhpKey → rhpUnary → rhpFrame
  | memoCopied
  | stemCopied
  | forkLeft : rhpUnary → rhpFrame
  | forkRight : rhpUnary → rhpFrame
  | internChecked : rhpStore → rhpUnary → rhpCell → rhpFrame
  | internFound : rhpStore → rhpUnary → rhpCell → rhpFrame
  | internCloned : rhpStore → rhpUnary → rhpFrame
  deriving DecidableEq, Repr

abbrev rhpStack := List rhpFrame

inductive rhpCfg where
  | equal : rhpUnary → rhpUnary → rhpStack → rhpCfg
  | less : rhpUnary → rhpUnary → rhpStack → rhpCfg
  | copy : rhpUnary → rhpUnary → rhpStack → rhpCfg
  | cellEqual : rhpCell → rhpCell → rhpStack → rhpCfg
  | keyEqual : rhpKey → rhpKey → rhpStack → rhpCfg
  | check : rhpCell → rhpUnary → rhpStack → rhpCfg
  | read : rhpStore → rhpUnary → rhpUnary → rhpStack → rhpCfg
  | find : rhpStore → rhpUnary → rhpCell → rhpStack → rhpCfg
  | memo : rhpMemo → rhpKey → rhpStack → rhpCfg
  | clone : rhpCell → rhpStack → rhpCfg
  | intern : rhpStore → rhpUnary → rhpCell → rhpStack → rhpCfg
  | ret : rhpValue → rhpStack → rhpCfg
  deriving DecidableEq, Repr

/-- One finite-control transition; the label is newly allocated words.
No bulk unary comparison, unary copy or list scan is a transition. -/
def rhpNext : rhpCfg → Option (Fin 9 × rhpCfg)
  | .equal [] [] k => some (0, .ret (.test true) k)
  | .equal [] (_ :: _) k => some (0, .ret (.test false) k)
  | .equal (_ :: _) [] k => some (0, .ret (.test false) k)
  | .equal (_ :: a) (_ :: b) k => some (0, .equal a b k)
  | .less [] [] k => some (0, .ret (.test false) k)
  | .less [] (_ :: _) k => some (0, .ret (.test true) k)
  | .less (_ :: _) [] k => some (0, .ret (.test false) k)
  | .less (_ :: a) (_ :: b) k => some (0, .less a b k)
  | .copy [] out k => some (0, .ret (.unary out) k)
  | .copy (_ :: a) out k => some (2, .copy a (() :: out) k)
  | .cellEqual .leaf .leaf k => some (0, .ret (.test true) k)
  | .cellEqual (.stem a) (.stem b) k => some (0, .equal a b k)
  | .cellEqual (.fork a b) (.fork c d) k =>
      some (8, .equal a c (.cellRight b d :: k))
  | .cellEqual _ _ k => some (0, .ret (.test false) k)
  | .keyEqual a b k => some (8, .equal a.fn b.fn (.cellRight a.arg b.arg :: k))
  | .check .leaf _ k => some (0, .ret (.test true) k)
  | .check (.stem a) n k => some (0, .less a n k)
  | .check (.fork a b) n k => some (8, .less a n (.checkRight b n :: k))
  | .read [] _ _ k => some (0, .ret (.read none) k)
  | .read (_ :: _) [] _ k => some (0, .ret (.read none) k)
  | .read (c :: H) (_ :: n) a k =>
      some (8, .equal a n (.readCompare c H n a :: k))
  | .find [] _ _ k => some (0, .ret (.address none) k)
  | .find (_ :: _) [] _ k => some (0, .ret (.address none) k)
  | .find (d :: H) (_ :: n) c k =>
      some (8, .cellEqual c d (.findCompare H n c :: k))
  | .memo [] _ k => some (0, .ret (.address none) k)
  | .memo ((j, r) :: M) q k =>
      some (8, .keyEqual q j (.memoCompare M q r :: k))
  | .clone .leaf k => some (1, .ret (.cell .leaf) k)
  | .clone (.stem a) k => some (8, .copy a [] (.stemCopied :: k))
  | .clone (.fork a b) k => some (8, .copy a [] (.forkLeft b :: k))
  | .intern H n c k => some (8, .check c n (.internChecked H n c :: k))
  | .ret (.test b) (.cellRight a c :: k) =>
      if b then some (0, .equal a c k) else some (0, .ret (.test false) k)
  | .ret (.test b) (.checkRight a n :: k) =>
      if b then some (0, .less a n k) else some (0, .ret (.test false) k)
  | .ret (.test b) (.readCompare c H n a :: k) =>
      if b then some (0, .ret (.read (some c)) k)
      else some (0, .read H n a k)
  | .ret (.test b) (.findCompare H n c :: k) =>
      if b then some (0, .ret (.address (some n)) k)
      else some (0, .find H n c k)
  | .ret (.test b) (.memoCompare M q r :: k) =>
      if b then some (8, .copy r [] (.memoCopied :: k))
      else some (0, .memo M q k)
  | .ret (.unary a) (.memoCopied :: k) => some (0, .ret (.address (some a)) k)
  | .ret (.unary a) (.stemCopied :: k) => some (2, .ret (.cell (.stem a)) k)
  | .ret (.unary a) (.forkLeft b :: k) => some (8, .copy b [] (.forkRight a :: k))
  | .ret (.unary b) (.forkRight a :: k) => some (3, .ret (.cell (.fork a b)) k)
  | .ret (.test b) (.internChecked H n c :: k) =>
      if b then some (8, .find H n c (.internFound H n c :: k))
      else some (0, .ret (.intern none) k)
  | .ret (.address a) (.internFound H n c :: k) =>
      match a with
      | some r => some (0, .ret (.intern (some ⟨r, H, n⟩)) k)
      | none => some (8, .clone c (.internCloned H n :: k))
  | .ret (.cell c) (.internCloned H n :: k) =>
      some (4, .ret (.intern (some ⟨n, c :: H, () :: n⟩)) k)
  | .ret _ _ => none

def rhpStep (c : rhpCfg) (allocated : Nat) (d : rhpCfg) : Prop :=
  (rhpNext c).map (fun q => (q.1.val, q.2)) = some (allocated, d)

/-- All paths, including failure-returning paths, retain spent work. -/
inductive rhpExec : rhpCfg → Nat → Nat → rhpCfg → Prop where
  | refl (c) : rhpExec c 0 0 c
  | cons {c d e t a b} : rhpStep c a d → rhpExec d t b e →
      rhpExec c (t + 1) (a + b) e

theorem rhpExec_one {c d : rhpCfg} {a : Nat} (h : rhpStep c a d) :
    rhpExec c 1 a d := by
  simpa using rhpExec.cons h (rhpExec.refl d)

theorem rhpExec_trans {c d e : rhpCfg} {t u a b : Nat}
    (h : rhpExec c t a d) (g : rhpExec d u b e) :
    rhpExec c (t + u) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      rhpExec.cons hs (ih g)

theorem rhpStep_allocation {c d : rhpCfg} {a : Nat} (h : rhpStep c a d) : a ≤ 8 := by
  obtain ⟨q, _, he⟩ := Option.map_eq_some_iff.1 h
  have ha : q.1.val = a := congrArg Prod.fst he
  have hb := q.1.isLt
  omega

theorem rhpExec_allocation {c d : rhpCfg} {t a : Nat} (h : rhpExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih =>
    have hb := rhpStep_allocation hs
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- Persistent allocation gives a conservative peak even for unused frames
and failed operations. No release/GC theorem is being assumed. -/
theorem rhpExec_resident_bound {c d : rhpCfg} {t a : Nat}
    (h : rhpExec c t a d) (initial : Nat) : initial + a ≤ initial + 8 * t :=
  Nat.add_le_add_left (rhpExec_allocation h) initial

/-- A bounded path includes its allocations, rather than storing an assumed
cost in a result record. -/
def rhpRuns (c d : rhpCfg) (budget : Nat) : Prop :=
  ∃ t a, rhpExec c t a d ∧ t ≤ budget

theorem rhpRuns_one {c d : rhpCfg} {a : Nat} (h : rhpStep c a d) : rhpRuns c d 1 :=
  ⟨1, a, rhpExec_one h, Nat.le_refl _⟩

theorem rhpRuns_trans {c d e : rhpCfg} {s t : Nat}
    (h : rhpRuns c d s) (g : rhpRuns d e t) : rhpRuns c e (s + t) := by
  obtain ⟨u, a, hu, hs⟩ := h
  obtain ⟨v, b, hv, ht⟩ := g
  exact ⟨u + v, a + b, rhpExec_trans hu hv, Nat.add_le_add hs ht⟩

theorem rhpRuns_mono {c d : rhpCfg} {s t : Nat}
    (h : rhpRuns c d s) (hst : s ≤ t) : rhpRuns c d t := by
  obtain ⟨u, a, hu, hs⟩ := h
  exact ⟨u, a, hu, Nat.le_trans hs hst⟩

theorem rhpRuns_resources {c d : rhpCfg} {bound : Nat} (h : rhpRuns c d bound)
    (initial : Nat) : ∃ t a, rhpExec c t a d ∧ t ≤ bound ∧
      a ≤ 8 * bound ∧ initial + a ≤ initial + 8 * bound := by
  obtain ⟨t, a, ht, hb⟩ := h
  have ha := Nat.le_trans (rhpExec_allocation ht) (Nat.mul_le_mul_left 8 hb)
  exact ⟨t, a, ht, hb, ha, Nat.add_le_add_left ha initial⟩

theorem rhpEqual_runs (a b : Nat) (k : rhpStack) :
    rhpRuns (.equal (rhpUnaryOf a) (rhpUnaryOf b) k)
      (.ret (.test (decide (a = b))) k) (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b <;> apply rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) <;> omega
  | succ a ih =>
    cases b with
    | zero => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by omega)
    | succ b =>
      have hs : rhpStep (.equal (rhpUnaryOf (a + 1)) (rhpUnaryOf (b + 1)) k)
          0 (.equal (rhpUnaryOf a) (rhpUnaryOf b) k) := rfl
      have h := rhpRuns_trans (rhpRuns_one hs) (ih b)
      apply rhpRuns_mono (by simpa only [Nat.succ.injEq] using h)
      omega

theorem rhpLess_runs (a b : Nat) (k : rhpStack) :
    rhpRuns (.less (rhpUnaryOf a) (rhpUnaryOf b) k)
      (.ret (.test (decide (a < b))) k) (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b <;> apply rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) <;> omega
  | succ a ih =>
    cases b with
    | zero => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by omega)
    | succ b =>
      have hs : rhpStep (.less (rhpUnaryOf (a + 1)) (rhpUnaryOf (b + 1)) k)
          0 (.less (rhpUnaryOf a) (rhpUnaryOf b) k) := rfl
      have h := rhpRuns_trans (rhpRuns_one hs) (ih b)
      apply rhpRuns_mono (by simpa only [Nat.succ_lt_succ_iff] using h)
      omega

/-- Comparison stops as soon as the left unary word ends. This sharper
bound makes failed reference checks independent of a large capacity word. -/
theorem rhpLess_short_runs (a b : Nat) (k : rhpStack) :
    rhpRuns (.less (rhpUnaryOf a) (rhpUnaryOf b) k)
      (.ret (.test (decide (a < b))) k) (a + 1) := by
  induction a generalizing b with
  | zero => cases b <;> exact rhpRuns_one (a := 0) (by rfl)
  | succ a ih =>
    cases b with
    | zero => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by omega)
    | succ b =>
      have hs : rhpStep (.less (rhpUnaryOf (a + 1)) (rhpUnaryOf (b + 1)) k)
          0 (.less (rhpUnaryOf a) (rhpUnaryOf b) k) := rfl
      have h := rhpRuns_trans (rhpRuns_one hs) (ih b)
      apply rhpRuns_mono (by simpa only [Nat.succ_lt_succ_iff] using h)
      omega

/-- Unary copying allocates one actual two-word link per source node. The
accumulator reverses order, which preserves the unary representation. -/
theorem rhpCopy_exec (a b : Nat) (k : rhpStack) :
    rhpExec (.copy (rhpUnaryOf a) (rhpUnaryOf b) k) (a + 1) (2 * a)
      (.ret (.unary (rhpUnaryOf (a + b))) k) := by
  induction a generalizing b with
  | zero =>
    simpa only [Nat.zero_add, Nat.mul_zero, rhpUnaryOf_zero] using
      (rhpExec_one (show rhpStep (.copy [] (rhpUnaryOf b) k) 0
        (.ret (.unary (rhpUnaryOf b)) k) from rfl))
  | succ a ih =>
    have hs : rhpStep (.copy (rhpUnaryOf (a + 1)) (rhpUnaryOf b) k) 2
        (.copy (rhpUnaryOf a) (rhpUnaryOf (b + 1)) k) := rfl
    have h := rhpExec.cons hs (ih (b + 1))
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.mul_add, Nat.mul_one] using h

theorem rhpCopy_runs (a : Nat) (k : rhpStack) :
    rhpRuns (.copy (rhpUnaryOf a) [] k)
      (.ret (.unary (rhpUnaryOf a)) k) (a + 1) := by
  simpa only [Nat.add_zero, rhpUnaryOf_zero] using
    (show rhpRuns (.copy (rhpUnaryOf a) (rhpUnaryOf 0) k)
      (.ret (.unary (rhpUnaryOf (a + 0))) k) (a + 1) from
      ⟨a + 1, 2 * a, rhpCopy_exec a 0 k, Nat.le_refl _⟩)

end Tree
end TreeCalculus
