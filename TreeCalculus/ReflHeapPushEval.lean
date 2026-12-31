/-
# A composed constructor/memo evaluator on the unary pointer machine

This fragment executes the actual prepare order (two root reads, K inspection,
literal priority, then ordered memo consultation), terminal leaf/stem bodies,
interning, full-key memo insertion and return. Saved control records explicitly
retain the original roots and an intermediate result across unary copies.
Primitive execution embeds EACH `rhpStep`, never a bulk primitive transition.
Fuel and the retained dispatch counter are unary lists; terminal constructors
insert a zero-dispatch row, exactly as the original evaluator does.

Not proved here: recursive S/T bodies, conversion from external source/input,
paid graph emission/parsing, full failure accounting outside this fragment,
or the same fixed-program exponential/polynomial operational separation.
`unsupported` is an explicit fragment boundary, not a replacement semantics
for any theorem about the full original evaluator.
-/
import TreeCalculus.ReflHeapPushPrimitives
import TreeCalculus.ReflHeap15Primitive

namespace TreeCalculus
namespace Tree

private instance rhpPosRepr : Repr Pos where
  reprPrec p _ := match p with
    | .app => "app"
    | .branch => "branch"

structure rhpRuntime where
  store : rhpStore
  capacity : rhpUnary
  memo : rhpMemo
  dispatches : rhpUnary
  deriving DecidableEq, Repr

def rhpRuntimeOf (S : r15HeapMachine) : rhpRuntime :=
  ⟨rhpStoreOf S.store, rhpUnaryOf S.store.length, rhpMemoOf S.memo, rhpUnaryOf S.dispatches⟩

/-- Exact ordered representation, with ghost trace omitted. -/
def rhpRep (S : r15HeapMachine) (D : rhpRuntime) : Prop := D = rhpRuntimeOf S

structure rhpCall where
  fuel : rhpUnary
  position : Pos
  functionRoot : rhpUnary
  argumentRoot : rhpUnary
  deriving DecidableEq, Repr

inductive rhpResume where
  | readFunction : rhpCall → rhpResume
  | readArgument : rhpCall → rhpCell → rhpResume
  | inspect : rhpCall → rhpCell → rhpCell → rhpResume
  | inspectLeft : rhpCall → rhpCell → rhpCell → rhpUnary → rhpResume
  | consulted : rhpCall → rhpCell → rhpResume
  | interned : rhpCall → rhpResume
  | copiedFunction : rhpCall → rhpUnary → rhpResume
  | copiedArgument : rhpCall → rhpUnary → rhpUnary → rhpResume
  | copiedResult : rhpKey → rhpUnary → rhpResume
  | returned
  deriving DecidableEq, Repr

inductive rhpECode where
  | call : rhpCall → rhpECode
  | primitive : rhpCfg → rhpResume → rhpECode
  | done : rhpUnary → rhpECode
  | exhausted
  | invalid
  | unsupported
  deriving DecidableEq, Repr

structure rhpECfg where
  data : rhpRuntime
  code : rhpECode
  deriving DecidableEq, Repr

def rhpConsult (D : rhpRuntime) (f : rhpCall) (c : rhpCell) : rhpECfg :=
  ⟨D, .primitive (.memo D.memo ⟨f.functionRoot, f.argumentRoot⟩ []) (.consulted f c)⟩

def rhpReturn (D : rhpRuntime) (r : rhpUnary) : rhpECfg :=
  ⟨D, .primitive (.copy r [] []) .returned⟩

/-- Only finite record/tag manipulation occurs here. Loops are primitive
microsteps, and each construction/copy is separately charged there. -/
def rhpEControl : rhpECfg → Option (Fin 9 × rhpECfg)
  | ⟨D, .call f⟩ =>
      match f.fuel with
      | [] => some (0, ⟨D, .exhausted⟩)
      | _ :: fuel =>
          let held := { f with fuel := fuel }
          some (8, ⟨D, .primitive (.read D.store D.capacity f.functionRoot [])
            (.readFunction held)⟩)
  | ⟨D, .primitive (.ret (.read a) []) (.readFunction f)⟩ =>
      match a with
      | none => some (0, ⟨D, .invalid⟩)
      | some c => some (0, ⟨D, .primitive (.read D.store D.capacity f.argumentRoot [])
          (.readArgument f c)⟩)
  | ⟨D, .primitive (.ret (.read a) []) (.readArgument f c)⟩ =>
      match a with
      | none => some (0, ⟨D, .invalid⟩)
      | some d => some (0, ⟨D, .primitive (.read D.store D.capacity f.functionRoot [])
          (.inspect f c d)⟩)
  | ⟨D, .primitive (.ret (.read a) []) (.inspect f c d)⟩ =>
      match a with
      | none => some (0, ⟨D, .invalid⟩)
      | some (.fork u v) => some (0, ⟨D, .primitive (.read D.store D.capacity u [])
          (.inspectLeft f c d v)⟩)
      | some _ => some (0, rhpConsult D f c)
  | ⟨D, .primitive (.ret (.read a) []) (.inspectLeft f c _ v)⟩ =>
      match a with
      | none => some (0, ⟨D, .invalid⟩)
      | some .leaf =>
          match f.position with
          | .branch => some (0, rhpReturn D v)
          | .app => some (0, rhpConsult D f c)
      | some _ => some (0, rhpConsult D f c)
  | ⟨D, .primitive (.ret (.address a) []) (.consulted f c)⟩ =>
      match a with
      | some r => some (0, rhpReturn D r)
      | none =>
          match c with
          | .leaf => some (2, ⟨D, .primitive (.intern D.store D.capacity (.stem f.argumentRoot) [])
              (.interned f)⟩)
          | .stem u => some (3, ⟨D, .primitive (.intern D.store D.capacity (.fork u f.argumentRoot) [])
              (.interned f)⟩)
          | .fork _ _ => some (0, ⟨D, .unsupported⟩)
  | ⟨D, .primitive (.ret (.intern a) []) (.interned f)⟩ =>
      match a with
      | none => some (0, ⟨D, .invalid⟩)
      | some q =>
          let E := { D with store := q.store, capacity := q.capacity }
          some (8, ⟨E, .primitive (.copy f.functionRoot [] []) (.copiedFunction f q.root)⟩)
  | ⟨D, .primitive (.ret (.unary a) []) (.copiedFunction f r)⟩ =>
      some (8, ⟨D, .primitive (.copy f.argumentRoot [] []) (.copiedArgument f r a)⟩)
  | ⟨D, .primitive (.ret (.unary b) []) (.copiedArgument _ r a)⟩ =>
      some (8, ⟨D, .primitive (.copy r [] []) (.copiedResult ⟨a, b⟩ r)⟩)
  | ⟨D, .primitive (.ret (.unary r) []) (.copiedResult key held)⟩ =>
      some (6, rhpReturn { D with memo := (key, r) :: D.memo } held)
  | ⟨D, .primitive (.ret (.unary r) []) .returned⟩ => some (0, ⟨D, .done r⟩)
  | _ => none

inductive rhpEStep : rhpECfg → Nat → rhpECfg → Prop where
  | micro {D q q' resume a} : rhpStep q a q' →
      rhpEStep ⟨D, .primitive q resume⟩ a ⟨D, .primitive q' resume⟩
  | control {c d} {a : Fin 9} : rhpEControl c = some (a, d) → rhpEStep c a.val d

inductive rhpEExec : rhpECfg → Nat → Nat → rhpECfg → Prop where
  | refl (c) : rhpEExec c 0 0 c
  | cons {c d e t a b} : rhpEStep c a d → rhpEExec d t b e →
      rhpEExec c (t + 1) (a + b) e

theorem rhpEExec_one {c d : rhpECfg} {a : Nat} (h : rhpEStep c a d) :
    rhpEExec c 1 a d := by simpa using rhpEExec.cons h (rhpEExec.refl d)

theorem rhpEExec_trans {c d e : rhpECfg} {t u a b : Nat}
    (h : rhpEExec c t a d) (g : rhpEExec d u b e) :
    rhpEExec c (t + u) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      rhpEExec.cons hs (ih g)

def rhpERuns (c d : rhpECfg) (budget : Nat) : Prop :=
  ∃ t a, rhpEExec c t a d ∧ t ≤ budget

theorem rhpERuns_control {c d : rhpECfg} {a : Fin 9}
    (h : rhpEControl c = some (a, d)) : rhpERuns c d 1 :=
  ⟨1, a.val, rhpEExec_one (.control h), Nat.le_refl _⟩

theorem rhpERuns_trans {c d e : rhpECfg} {s t : Nat}
    (h : rhpERuns c d s) (g : rhpERuns d e t) : rhpERuns c e (s + t) := by
  obtain ⟨u, a, hu, hs⟩ := h
  obtain ⟨v, b, hv, ht⟩ := g
  exact ⟨u + v, a + b, rhpEExec_trans hu hv, Nat.add_le_add hs ht⟩

theorem rhpERuns_mono {c d : rhpECfg} {s t : Nat}
    (h : rhpERuns c d s) (hst : s ≤ t) : rhpERuns c d t := by
  obtain ⟨u, a, hu, hs⟩ := h
  exact ⟨u, a, hu, Nat.le_trans hs hst⟩

theorem rhpEControl_allocation {c d : rhpECfg} {a : Fin 9}
    (_h : rhpEControl c = some (a, d)) : a.val ≤ 8 := by
  have ha := a.isLt
  omega

theorem rhpEStep_allocation {c d : rhpECfg} {a : Nat} (h : rhpEStep c a d) : a ≤ 8 := by
  cases h with
  | micro h => exact rhpStep_allocation h
  | control h => exact rhpEControl_allocation h

theorem rhpEExec_allocation {c d : rhpECfg} {t a : Nat} (h : rhpEExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih =>
    have hb := rhpEStep_allocation hs
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem rhpERuns_resources {c d : rhpECfg} {bound : Nat} (h : rhpERuns c d bound)
    (initial : Nat) : ∃ t a, rhpEExec c t a d ∧ t ≤ bound ∧
      a ≤ 8 * bound ∧ initial + a ≤ initial + 8 * bound := by
  obtain ⟨t, a, ht, hb⟩ := h
  have ha := Nat.le_trans (rhpEExec_allocation ht) (Nat.mul_le_mul_left 8 hb)
  exact ⟨t, a, ht, hb, ha, Nat.add_le_add_left ha initial⟩

theorem rhpEExec_primitive {q q' : rhpCfg} {t a : Nat}
    (h : rhpExec q t a q') (D : rhpRuntime) (resume : rhpResume) :
    rhpEExec ⟨D, .primitive q resume⟩ t a ⟨D, .primitive q' resume⟩ := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.micro hs) ih

theorem rhpERuns_primitive {q q' : rhpCfg} {t : Nat}
    (h : rhpRuns q q' t) (D : rhpRuntime) (resume : rhpResume) :
    rhpERuns ⟨D, .primitive q resume⟩ ⟨D, .primitive q' resume⟩ t := by
  obtain ⟨n, a, he, hn⟩ := h
  exact ⟨n, a, rhpEExec_primitive he D resume, hn⟩

theorem rhpReturn_runs (D : rhpRuntime) (r : Nat) :
    rhpERuns (rhpReturn D (rhpUnaryOf r)) ⟨D, .done (rhpUnaryOf r)⟩ (r + 2) := by
  have hp := rhpERuns_primitive (rhpCopy_runs r []) D .returned
  have hc : rhpEControl ⟨D, .primitive (.ret (.unary (rhpUnaryOf r)) []) .returned⟩ =
      some (0, ⟨D, .done (rhpUnaryOf r)⟩) := rfl
  exact rhpERuns_mono (rhpERuns_trans hp (rhpERuns_control hc)) (by omega)

def rhpCallOf (fuel : Nat) (p : Pos) (a b : Nat) : rhpCall :=
  ⟨rhpUnaryOf fuel, p, rhpUnaryOf a, rhpUnaryOf b⟩

/-- Physical unary copies of all three row fields, then an explicit six-word
memo row/link; the original result is held across both key-field copies. -/
theorem rhpRecord_runs (D : rhpRuntime) (fuel : Nat) (p : Pos) (a b r : Nat) :
    let f := rhpCallOf fuel p a b
    rhpERuns ⟨D, .primitive (.copy (rhpUnaryOf a) [] []) (.copiedFunction f (rhpUnaryOf r))⟩
      ⟨{ D with memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: D.memo }, .done (rhpUnaryOf r)⟩
      (a + b + 2 * r + 8) := by
  dsimp only
  let f := rhpCallOf fuel p a b
  have ha := rhpERuns_primitive (rhpCopy_runs a []) D (.copiedFunction f (rhpUnaryOf r))
  have hA : rhpEControl
      ⟨D, .primitive (.ret (.unary (rhpUnaryOf a)) []) (.copiedFunction f (rhpUnaryOf r))⟩ =
      some (8, ⟨D, .primitive (.copy (rhpUnaryOf b) [] [])
        (.copiedArgument f (rhpUnaryOf r) (rhpUnaryOf a))⟩) := rfl
  have hb := rhpERuns_primitive (rhpCopy_runs b []) D
    (.copiedArgument f (rhpUnaryOf r) (rhpUnaryOf a))
  have hB : rhpEControl
      ⟨D, .primitive (.ret (.unary (rhpUnaryOf b)) [])
        (.copiedArgument f (rhpUnaryOf r) (rhpUnaryOf a))⟩ =
      some (8, ⟨D, .primitive (.copy (rhpUnaryOf r) [] [])
        (.copiedResult (rhpKeyOf ⟨a, b⟩) (rhpUnaryOf r))⟩) := rfl
  have hr := rhpERuns_primitive (rhpCopy_runs r []) D
    (.copiedResult (rhpKeyOf ⟨a, b⟩) (rhpUnaryOf r))
  have hR : rhpEControl
      ⟨D, .primitive (.ret (.unary (rhpUnaryOf r)) [])
        (.copiedResult (rhpKeyOf ⟨a, b⟩) (rhpUnaryOf r))⟩ =
      some (6, rhpReturn { D with memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: D.memo }
        (rhpUnaryOf r)) := rfl
  have h := rhpERuns_trans
    (rhpERuns_trans (rhpERuns_trans (rhpERuns_trans (rhpERuns_trans
      (rhpERuns_trans ha (rhpERuns_control hA)) hb) (rhpERuns_control hB)) hr)
      (rhpERuns_control hR))
    (rhpReturn_runs { D with memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: D.memo } r)
  exact rhpERuns_mono h (by omega)

def rhpTerminal (c : r15HeapCell) : Prop :=
  c = .leaf ∨ ∃ a, c = .stem a

def rhpResultCell : r15HeapCell → Nat → r15HeapCell
  | .leaf, b => .stem b
  | .stem a, b => .fork a b
  | .fork _ _, _ => .leaf

def rhpPrepareBudget (S : r15HeapMachine) (a b : Nat) : Nat :=
  2 * (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + 4

/-- The same three constructor reads as the actual terminal prepare branch,
with both original roots held in a concrete call record throughout. -/
theorem rhpPrepare_constructor_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (ht : rhpTerminal c)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d) :
    rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      (rhpConsult (rhpRuntimeOf S) (rhpCallOf fuel p a b) (rhpCellOf c))
      (rhpPrepareBudget S a b) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have h0 : rhpEControl ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ =
      some (8, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) []) (.readFunction f)⟩) := rfl
  have hreadA := rhpRead_runs S.store a []
  have hreadB := rhpRead_runs S.store b []
  unfold r15HeapLookup at ha hb
  have hA := rhpERuns_primitive
    (by simpa only [ha, Option.map_some] using hreadA) D (.readFunction f)
  have h1 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf c))) []) (.readFunction f)⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument f (rhpCellOf c))⟩) := rfl
  have hB := rhpERuns_primitive
    (by simpa only [hb, Option.map_some] using hreadB) D (.readArgument f (rhpCellOf c))
  have h2 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf d))) []) (.readArgument f (rhpCellOf c))⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩) := rfl
  have hK := rhpERuns_primitive
    (by simpa only [ha, Option.map_some] using hreadA) D (.inspect f (rhpCellOf c) (rhpCellOf d))
  have h3 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf c))) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩ = some (0, rhpConsult D f (rhpCellOf c)) := by
    rcases ht with rfl | ⟨u, rfl⟩ <;> rfl
  have h := rhpERuns_trans
    (rhpERuns_trans (rhpERuns_trans (rhpERuns_trans (rhpERuns_trans
      (rhpERuns_trans (rhpERuns_control h0) hA) (rhpERuns_control h1)) hB)
      (rhpERuns_control h2)) hK) (rhpERuns_control h3)
  exact rhpERuns_mono h (by dsimp only [rhpPrepareBudget]; omega)

def rhpConstructorBudget (S : r15HeapMachine) (a b : Nat) (c : r15HeapCell)
    (q : r15HeapInternResult) : Nat :=
  rhpPrepareBudget S a b + 2 * (r15HeapMemoRead S.memo ⟨a, b⟩).2 +
    rhpInternBudget S.store (rhpResultCell c b) + a + b + 2 * q.root + 11

def rhpConstructorPost (S : r15HeapMachine) (a b : Nat) (q : r15HeapInternResult) : r15HeapMachine :=
  { S with store := q.store, memo := (⟨a, b⟩, q.root) :: S.memo }

/-- Complete composed miss path, including interning and full ordered memo
insertion. The only success premise is for the independently realized
allocator; it is discharged by reference validity in total corollaries. -/
theorem rhpConstructor_miss_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (q : r15HeapInternResult)
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) :
    rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      ⟨rhpRuntimeOf (rhpConstructorPost S a b q), .done (rhpUnaryOf q.root)⟩
      (rhpConstructorBudget S a b c q) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  let E : rhpRuntime := { D with store := rhpStoreOf q.store, capacity := rhpUnaryOf q.store.length }
  have hp := rhpPrepare_constructor_runs S fuel p a b c d ht ha hb
  have hmemo := rhpERuns_primitive
    (by simpa only [hm, Option.map_none] using rhpMemo_runs S.memo ⟨a, b⟩ [])
    D (.consulted f (rhpCellOf c))
  have h0 : ∃ allocation, rhpEControl
      ⟨D, .primitive (.ret (.address none) []) (.consulted f (rhpCellOf c))⟩ =
      some (allocation, ⟨D, .primitive
        (.intern D.store D.capacity (rhpCellOf (rhpResultCell c b)) []) (.interned f)⟩) := by
    rcases ht with rfl | ⟨u, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨alloc, h0⟩ := h0
  have hint := rhpERuns_primitive
    (by simpa only [hi, Option.map_some] using rhpIntern_runs S.store (rhpResultCell c b) [])
    D (.interned f)
  have h1 : rhpEControl
      ⟨D, .primitive (.ret (.intern (some (rhpInternOf q))) []) (.interned f)⟩ =
      some (8, ⟨E, .primitive (.copy (rhpUnaryOf a) [] [])
        (.copiedFunction f (rhpUnaryOf q.root))⟩) := rfl
  have hr := rhpRecord_runs E fuel p a b q.root
  have h := rhpERuns_trans (rhpERuns_trans
    (rhpERuns_trans (rhpERuns_trans (rhpERuns_trans hp hmemo)
      (rhpERuns_control h0)) hint) (rhpERuns_control h1)) hr
  apply rhpERuns_mono (by
    simpa only [E, D, rhpRuntimeOf, rhpConstructorPost, rhpMemoOf, List.map_cons] using h)
  dsimp only [rhpConstructorBudget]; omega

def rhpHitBudget (S : r15HeapMachine) (a b r : Nat) : Nat :=
  rhpPrepareBudget S a b + 2 * (r15HeapMemoRead S.memo ⟨a, b⟩).2 + r + 3

theorem rhpConstructor_hit_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b r : Nat) (c d : r15HeapCell) (ht : rhpTerminal c)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = some r) :
    rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      ⟨rhpRuntimeOf S, .done (rhpUnaryOf r)⟩ (rhpHitBudget S a b r) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have hp := rhpPrepare_constructor_runs S fuel p a b c d ht ha hb
  have hmemo := rhpERuns_primitive
    (by simpa only [hm, Option.map_some] using rhpMemo_runs S.memo ⟨a, b⟩ [])
    D (.consulted f (rhpCellOf c))
  have hret : rhpEControl
      ⟨D, .primitive (.ret (.address (some (rhpUnaryOf r))) []) (.consulted f (rhpCellOf c))⟩ =
      some (0, rhpReturn D (rhpUnaryOf r)) := rfl
  have h := rhpERuns_trans (rhpERuns_trans (rhpERuns_trans hp hmemo)
    (rhpERuns_control hret)) (rhpReturn_runs D r)
  exact rhpERuns_mono h (by dsimp only [rhpHitBudget]; omega)

/-- This is an equation for the original charged evaluator, including its
actual ghost trace. No substituted evaluator is the specification. -/
theorem rhpOld_constructor_miss (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (q : r15HeapInternResult)
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) :
    ∃ T, r15HeapEval (fuel + 1) p a b S = some (q.root, T) ∧
      T.store = q.store ∧ T.memo = (⟨a, b⟩, q.root) :: S.memo ∧
      T.dispatches = S.dispatches := by
  unfold r15HeapLookup at ha hb
  rcases ht with rfl | ⟨u, rfl⟩
  all_goals cases p
  all_goals simp only [rhpResultCell] at hi
  all_goals
    simp only [r15HeapEval, r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
      r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapBodyM, r15HeapInternM,
      r15HeapRecordM, r15HeapReturnM, r15HeapPay, r15HeapCharge,
      r15HeapFixture_bind_result, r15HeapFixture_pure, ha, hb, hm, hi,
      Option.bind_some, Nat.add_zero]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem rhpOld_constructor_hit (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b r : Nat) (c d : r15HeapCell) (ht : rhpTerminal c)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = some r) :
    ∃ T, r15HeapEval (fuel + 1) p a b S = some (r, T) ∧ r15HeapStable S T := by
  unfold r15HeapLookup at ha hb
  rcases ht with rfl | ⟨u, rfl⟩
  all_goals cases p
  all_goals
    simp only [r15HeapEval, r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
      r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapReturnM,
      r15HeapPay, r15HeapCharge, r15HeapFixture_bind_result,
      r15HeapFixture_pure, ha, hb, hm, Option.bind_some]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Joint same-run operational correspondence. T is the actual old final
state and the machine ends in its exact store, ordered memo and counter
representation. Bounds are for that machine path, including all copies. -/
theorem rhpConstructor_miss_adequate (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (q : r15HeapInternResult)
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) (initial : Nat) :
    ∃ T steps allocated,
      r15HeapEval (fuel + 1) p a b S = some (q.root, T) ∧
      rhpEExec ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf q.root)⟩ ∧
      steps ≤ rhpConstructorBudget S a b c q ∧
      allocated ≤ 8 * rhpConstructorBudget S a b c q ∧
      initial + allocated ≤ initial + 8 * rhpConstructorBudget S a b c q ∧
      T.store = q.store ∧ T.memo = (⟨a, b⟩, q.root) :: S.memo ∧
      T.dispatches = S.dispatches := by
  obtain ⟨T, hT, hH, hM, hD⟩ := rhpOld_constructor_miss S fuel p a b c d q ht ha hb hm hi
  have he := rhpConstructor_miss_runs S fuel p a b c d q ht ha hb hm hi
  have hrep : rhpRuntimeOf T = rhpRuntimeOf (rhpConstructorPost S a b q) := by
    simp only [rhpRuntimeOf, rhpConstructorPost, hH, hM, hD]
  rw [← hrep] at he
  obtain ⟨steps, allocated, hpath, hsteps, halloc, hpeak⟩ := rhpERuns_resources he initial
  exact ⟨T, steps, allocated, hT, hpath, hsteps, halloc, hpeak, hH, hM, hD⟩

theorem rhpIntern_root_bound {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (h : r15HeapIntern H c = some q) : q.root ≤ H.length := by
  obtain ⟨_, hq⟩ := r15HeapIntern_cases h
  rcases hq with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
  · exact Nat.le_of_lt (r15HeapFindCell_sound ha).1
  · exact Nat.le_refl _

/-- The polynomial is derived from the microstep paths, including control,
full unary result/key copies, and scan frames. It is not inferred merely from
a small number of semantic dispatches (these terminal misses have zero). -/
theorem rhpConstructorBudget_polynomial (S : r15HeapMachine) (a b : Nat)
    (c : r15HeapCell) (q : r15HeapInternResult)
    (hH : r15HeapOK S.store) (hM : r15HeapMemoBound S.store.length S.memo)
    (ha : a < S.store.length) (hb : b < S.store.length)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) :
    rhpConstructorBudget S a b c q ≤ 128 * (S.store.length + S.memo.length + 1) ^ 2 := by
  let P := S.store.length + S.memo.length + 1
  have hP : 0 < P := by dsimp only [P]; omega
  have hn : S.store.length + 1 ≤ P := by dsimp only [P]; omega
  have hm : S.memo.length + 1 ≤ P := by dsimp only [P]; omega
  have hsq : P ≤ P ^ 2 := by
    simpa only [Nat.pow_two] using Nat.le_mul_of_pos_left P hP
  have hsq1 : 1 ≤ P ^ 2 := by omega
  have hr : q.root ≤ S.store.length := rhpIntern_root_bound hi
  have hrootSq : q.root ≤ P ^ 2 :=
    Nat.le_trans hr (Nat.le_trans (by dsimp only [P]; omega) hsq)
  have hread (x : Nat) (hx : x < S.store.length) :
      (r15HeapRead S.store x).2 ≤ 5 * P ^ 2 := by
    calc
      _ ≤ (S.store.length + 1) * (S.store.length + x + 3) := r15HeapRead_steps _ _
      _ ≤ P * (5 * P) := Nat.mul_le_mul hn (by omega)
      _ = 5 * P ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hreadA := hread a ha
  have hreadB := hread b hb
  have hlookup : (r15HeapMemoRead S.memo ⟨a, b⟩).2 ≤ 10 * P ^ 2 := by
    calc
      _ ≤ (S.memo.length + 1) * (5 * S.store.length + 10) :=
        r15HeapMemoRead_steps _ _ hM _ ha hb
      _ ≤ P * (10 * P) := Nat.mul_le_mul hm (by omega)
      _ = 10 * P ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hqi : q.steps ≤ 20 * P ^ 2 :=
    Nat.le_trans (r15HeapIntern_steps hH hi)
      (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hn 2))
  have hN : S.store.length ≤ P ^ 2 :=
    Nat.le_trans (by dsimp only [P]; omega) hsq
  have hAsq : a ≤ P ^ 2 := Nat.le_trans (Nat.le_of_lt ha) hN
  have hBsq : b ≤ P ^ 2 := Nat.le_trans (Nat.le_of_lt hb) hN
  have hprepare : rhpPrepareBudget S a b ≤ 19 * P ^ 2 := by
    unfold rhpPrepareBudget
    calc
      _ ≤ 2 * (5 * P ^ 2) + 5 * P ^ 2 + 4 :=
        Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hreadA) hreadB) 4
      _ ≤ 19 * P ^ 2 := by omega
  have hintern : rhpInternBudget S.store (rhpResultCell c b) ≤ 47 * P ^ 2 := by
    calc
      _ ≤ 2 * q.steps + 7 := rhpInternBudget_paid hi
      _ ≤ 2 * (20 * P ^ 2) + 7 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hqi) 7
      _ ≤ 47 * P ^ 2 := by omega
  have hsum0 := Nat.add_le_add hprepare (Nat.mul_le_mul_left 2 hlookup)
  have hsum1 := Nat.add_le_add hsum0 hintern
  have hsum2 := Nat.add_le_add hsum1 hAsq
  have hsum3 := Nat.add_le_add hsum2 hBsq
  have hsum4 := Nat.add_le_add hsum3 (Nat.mul_le_mul_left 2 hrootSq)
  unfold rhpConstructorBudget
  calc
    _ ≤ 19 * P ^ 2 + 2 * (10 * P ^ 2) + 47 * P ^ 2 +
        P ^ 2 + P ^ 2 + 2 * P ^ 2 + 11 := Nat.add_le_add_right hsum4 11
    _ ≤ 128 * P ^ 2 := by omega

/-- A concrete zero-dispatch miss allocates a shared stem, records the FULL
key, and a second identical request reuses that row without changing heap or
memo. Both are actual evaluator calls and actual microstep machine paths. -/
theorem rhpLeaf_miss_then_hit :
    let S : r15HeapMachine := { store := [.leaf] }
    let q : r15HeapInternResult := ⟨1, [.stem 0, .leaf], 16, 1⟩
    ∃ T U,
      r15HeapEval 1 .app 0 0 S = some (1, T) ∧
      r15HeapEval 1 .app 0 0 T = some (1, U) ∧
      T.store = [.stem 0, .leaf] ∧ T.memo = [(⟨0, 0⟩, 1)] ∧
      U.store = T.store ∧ U.memo = T.memo ∧ T.dispatches = 0 ∧ U.dispatches = 0 ∧
      rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf 1 .app 0 0)⟩
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf 1)⟩ (rhpConstructorBudget S 0 0 .leaf q) ∧
      rhpERuns ⟨rhpRuntimeOf T, .call (rhpCallOf 1 .app 0 0)⟩
        ⟨rhpRuntimeOf U, .done (rhpUnaryOf 1)⟩ (rhpHitBudget T 0 0 1) := by
  dsimp only
  let S : r15HeapMachine := { store := [.leaf] }
  let q : r15HeapInternResult := ⟨1, [.stem 0, .leaf], 16, 1⟩
  have hi : r15HeapIntern S.store (.stem 0) = some q := rfl
  have ha : r15HeapLookup S.store 0 = some .leaf := rfl
  have hm : (r15HeapMemoRead S.memo ⟨0, 0⟩).1 = none := rfl
  have ht : rhpTerminal .leaf := Or.inl rfl
  obtain ⟨T, hT, hH, hM, hD⟩ := rhpOld_constructor_miss S 0 .app 0 0 .leaf .leaf q ht ha ha hm hi
  have hrun := rhpConstructor_miss_runs S 0 .app 0 0 .leaf .leaf q ht ha ha hm hi
  have htA : r15HeapLookup T.store 0 = some .leaf := by rw [hH]; rfl
  have htM : (r15HeapMemoRead T.memo ⟨0, 0⟩).1 = some 1 := by rw [hM]; rfl
  obtain ⟨U, hU, hstable⟩ := rhpOld_constructor_hit T 0 .app 0 0 1 .leaf .leaf ht htA htA htM
  have hhit := rhpConstructor_hit_runs T 0 .app 0 0 1 .leaf .leaf ht htA htA htM
  have hrepT : rhpRuntimeOf T = rhpRuntimeOf (rhpConstructorPost S 0 0 q) := by
    simp only [rhpRuntimeOf, rhpConstructorPost, hH, hM, hD]
  have hrepU : rhpRuntimeOf U = rhpRuntimeOf T := by
    simp only [rhpRuntimeOf, hstable.1, hstable.2.1, hstable.2.2]
  rw [← hrepT] at hrun
  exact ⟨T, U, hT, hU, hH, hM, hstable.1, hstable.2.1, hD,
    hstable.2.2.trans hD, hrun, by simpa only [hrepU] using hhit⟩

end Tree
end TreeCalculus
