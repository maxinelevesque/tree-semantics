/-
# Explicit recursive S/T control over the unary primitive machine

The terminal evaluator is embedded one elementary transition at a time. On
its explicit unsupported fork-dispatch boundary this machine re-reads the
addressed function and enters K/S/T control. Recursive calls save concrete
continuation records; S keeps the left result across right recursion and
keeps both results across the final application. T likewise retains its
intermediate result. No expanded value or recursive semantic oracle is used.

Re-reading at this interface is intentional extra operational work; a future
global cost theorem must dominate it explicitly. Recording a fork dispatch
really extends the unary dispatch counter and copies the full memo row.

Not proved here: generic recursive simulation or its polynomial bound, paid
external source/input conversion, graph emission/parser, or the complete
same fixed-program separation. The finite composition lemmas below are
intermediate operational results, not full evaluator adequacy.
-/
import TreeCalculus.ReflHeapPushSpace

namespace TreeCalculus
namespace Tree

inductive rhpRFrame where
  | sLeft : rhpCall → rhpUnary → rhpRFrame
  | sRight : rhpCall → rhpUnary → rhpRFrame
  | sApply : rhpCall → rhpUnary → rhpUnary → rhpRFrame
  | tStem : rhpCall → rhpRFrame
  | tLeft : rhpCall → rhpUnary → rhpRFrame
  | tRight : rhpCall → rhpUnary → rhpRFrame
  deriving DecidableEq, Repr

abbrev rhpRStack := List rhpRFrame

inductive rhpRResume where
  | function : rhpCall → rhpRResume
  | head : rhpCall → rhpUnary → rhpRResume
  | triage : rhpCall → rhpUnary → rhpUnary → rhpUnary → rhpRResume
  | sInspect : rhpCall → rhpUnary → rhpUnary → rhpRResume
  | sInspectLeft : rhpCall → rhpUnary → rhpUnary → rhpUnary → rhpRResume
  deriving DecidableEq, Repr

inductive rhpRCode where
  | start : rhpCall → rhpRCode
  | terminal : rhpECode → rhpCall → rhpRCode
  | primitive : rhpCfg → rhpRResume → rhpRCode
  | record : rhpCall → rhpUnary → rhpRCode
  | returning : rhpUnary → rhpRCode
  | done : rhpUnary → rhpRCode
  | failed
  deriving DecidableEq, Repr

structure rhpRCfg where
  data : rhpRuntime
  code : rhpRCode
  stack : rhpRStack
  deriving DecidableEq, Repr

/-- Tail of an immutable unary word is a single pointer inspection. Each
recursive call's new four-field call record is included in the control label. -/
def rhpChild (f : rhpCall) (p : Pos) (a b : rhpUnary) : rhpCall :=
  ⟨f.fuel.tail, p, a, b⟩

def rhpSRight (D : rhpRuntime) (f : rhpCall) (y xz : rhpUnary) (k : rhpRStack) : rhpRCfg :=
  ⟨D, .start (rhpChild f .branch y f.argumentRoot), .sRight f xz :: k⟩

/-- Allocation is bounded by sixteen words: a call record plus a linked
continuation record. Data-dependent unary copies remain primitive loops. -/
def rhpRControl : rhpRCfg → Option (Fin 17 × rhpRCfg)
  | ⟨D, .start f, k⟩ => some (0, ⟨D, .terminal (.call f) f, k⟩)
  | ⟨D, .terminal (.done r) _, k⟩ => some (0, ⟨D, .returning r, k⟩)
  | ⟨D, .terminal .exhausted _, k⟩ => some (0, ⟨D, .failed, k⟩)
  | ⟨D, .terminal .invalid _, k⟩ => some (0, ⟨D, .failed, k⟩)
  | ⟨D, .terminal .unsupported f, k⟩ =>
      some (0, ⟨D, .primitive (.read D.store D.capacity f.functionRoot []) (.function f), k⟩)
  | ⟨D, .primitive (.ret (.read c) []) (.function f), k⟩ =>
      match c with
      | some (.fork u v) =>
          some (0, ⟨D, .primitive (.read D.store D.capacity u []) (.head f v), k⟩)
      | _ => some (0, ⟨D, .failed, k⟩)
  | ⟨D, .primitive (.ret (.read c) []) (.head f v), k⟩ =>
      match c with
      | none => some (0, ⟨D, .failed, k⟩)
      | some .leaf => some (0, ⟨D, .record f v, k⟩)
      | some (.stem x) =>
          some (16, ⟨D, .start (rhpChild f .branch x f.argumentRoot), .sLeft f v :: k⟩)
      | some (.fork w x) =>
          some (0, ⟨D, .primitive (.read D.store D.capacity f.argumentRoot []) (.triage f v w x), k⟩)
  | ⟨D, .primitive (.ret (.read c) []) (.triage f v w x), k⟩ =>
      match c with
      | none => some (0, ⟨D, .failed, k⟩)
      | some .leaf => some (0, ⟨D, .record f w, k⟩)
      | some (.stem z) =>
          some (16, ⟨D, .start (rhpChild f .app x z), .tStem f :: k⟩)
      | some (.fork z t) =>
          some (16, ⟨D, .start (rhpChild f .app v z), .tLeft f t :: k⟩)
  | ⟨D, .returning r, []⟩ => some (0, ⟨D, .done r, []⟩)
  | ⟨D, .returning xz, .sLeft f y :: k⟩ =>
      some (0, ⟨D, .primitive (.read D.store D.capacity xz []) (.sInspect f y xz), k⟩)
  | ⟨D, .primitive (.ret (.read c) []) (.sInspect f y xz), k⟩ =>
      match c with
      | none => some (0, ⟨D, .failed, k⟩)
      | some (.fork u w) =>
          some (0, ⟨D, .primitive (.read D.store D.capacity u []) (.sInspectLeft f y xz w), k⟩)
      | some _ => some (16, rhpSRight D f y xz k)
  | ⟨D, .primitive (.ret (.read c) []) (.sInspectLeft f y xz w), k⟩ =>
      match c with
      | none => some (0, ⟨D, .failed, k⟩)
      | some .leaf => some (0, ⟨D, .record f w, k⟩)
      | some _ => some (16, rhpSRight D f y xz k)
  | ⟨D, .returning yz, .sRight f xz :: k⟩ =>
      some (16, ⟨D, .start (rhpChild f .app xz yz), .sApply f xz yz :: k⟩)
  | ⟨D, .returning r, .sApply f _ _ :: k⟩ => some (0, ⟨D, .record f r, k⟩)
  | ⟨D, .returning r, .tStem f :: k⟩ => some (0, ⟨D, .record f r, k⟩)
  | ⟨D, .returning yz, .tLeft f t :: k⟩ =>
      some (16, ⟨D, .start (rhpChild f .app yz t), .tRight f yz :: k⟩)
  | ⟨D, .returning r, .tRight f _ :: k⟩ => some (0, ⟨D, .record f r, k⟩)
  | ⟨D, .record f r, k⟩ =>
      let E := { D with dispatches := () :: D.dispatches }
      some (2, ⟨E, .terminal
        (.primitive (.copy f.functionRoot [] []) (.copiedFunction f r)) f, k⟩)
  | _ => none

inductive rhpRStep : rhpRCfg → Nat → rhpRCfg → Prop where
  | terminal {D D' code code' f k a} : rhpEStep ⟨D, code⟩ a ⟨D', code'⟩ →
      rhpRStep ⟨D, .terminal code f, k⟩ a ⟨D', .terminal code' f, k⟩
  | micro {D q q' resume k a} : rhpStep q a q' →
      rhpRStep ⟨D, .primitive q resume, k⟩ a ⟨D, .primitive q' resume, k⟩
  | control {c d a} : (rhpRControl c).map (fun q => (q.1.val, q.2)) = some (a, d) →
      rhpRStep c a d

inductive rhpRExec : rhpRCfg → Nat → Nat → rhpRCfg → Prop where
  | refl (c) : rhpRExec c 0 0 c
  | cons {c d e t a b} : rhpRStep c a d → rhpRExec d t b e →
      rhpRExec c (t + 1) (a + b) e

theorem rhpRExec_one {c d : rhpRCfg} {a : Nat} (h : rhpRStep c a d) :
    rhpRExec c 1 a d := by simpa using rhpRExec.cons h (rhpRExec.refl d)

theorem rhpRExec_trans {c d e : rhpRCfg} {t u a b : Nat}
    (h : rhpRExec c t a d) (g : rhpRExec d u b e) :
    rhpRExec c (t + u) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      rhpRExec.cons hs (ih g)

def rhpRRuns (c d : rhpRCfg) (budget : Nat) : Prop :=
  ∃ t a, rhpRExec c t a d ∧ t ≤ budget

theorem rhpRRuns_control {c d : rhpRCfg} {a : Nat}
    (h : (rhpRControl c).map (fun q => (q.1.val, q.2)) = some (a, d)) : rhpRRuns c d 1 :=
  ⟨1, a, rhpRExec_one (.control h), Nat.le_refl _⟩

theorem rhpRRuns_trans {c d e : rhpRCfg} {s t : Nat}
    (h : rhpRRuns c d s) (g : rhpRRuns d e t) : rhpRRuns c e (s + t) := by
  obtain ⟨u, a, hu, hs⟩ := h
  obtain ⟨v, b, hv, ht⟩ := g
  exact ⟨u + v, a + b, rhpRExec_trans hu hv, Nat.add_le_add hs ht⟩

theorem rhpRRuns_mono {c d : rhpRCfg} {s t : Nat}
    (h : rhpRRuns c d s) (hst : s ≤ t) : rhpRRuns c d t := by
  obtain ⟨u, a, hu, hs⟩ := h
  exact ⟨u, a, hu, Nat.le_trans hs hst⟩

theorem rhpRStep_allocation {c d : rhpRCfg} {a : Nat} (h : rhpRStep c a d) : a ≤ 16 := by
  cases h with
  | terminal h => have := rhpEStep_allocation h; omega
  | micro h => have := rhpStep_allocation h; omega
  | control h =>
    obtain ⟨q, _, he⟩ := Option.map_eq_some_iff.1 h
    have ha : q.1.val = a := congrArg Prod.fst he
    have hb := q.1.isLt
    omega

theorem rhpRExec_allocation {c d : rhpRCfg} {t a : Nat} (h : rhpRExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih =>
    have hb := rhpRStep_allocation hs
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem rhpRExec_terminal {D D' : rhpRuntime} {code code' : rhpECode} {t a : Nat}
    (h : rhpEExec ⟨D, code⟩ t a ⟨D', code'⟩) (f : rhpCall) (k : rhpRStack) :
    rhpRExec ⟨D, .terminal code f, k⟩ t a ⟨D', .terminal code' f, k⟩ := by
  have lift {c d : rhpECfg} {n words : Nat} (he : rhpEExec c n words d) :
      rhpRExec ⟨c.data, .terminal c.code f, k⟩ n words
        ⟨d.data, .terminal d.code f, k⟩ := by
    induction he with
    | refl => exact .refl _
    | @cons c d e n a b hs ht ih =>
      rcases c with ⟨D, code⟩
      rcases d with ⟨D', code'⟩
      exact .cons (.terminal hs) ih
  exact lift h

theorem rhpRRuns_terminal {D D' : rhpRuntime} {code code' : rhpECode} {t : Nat}
    (h : rhpERuns ⟨D, code⟩ ⟨D', code'⟩ t) (f : rhpCall) (k : rhpRStack) :
    rhpRRuns ⟨D, .terminal code f, k⟩ ⟨D', .terminal code' f, k⟩ t := by
  obtain ⟨n, a, he, hn⟩ := h
  exact ⟨n, a, rhpRExec_terminal he f k, hn⟩

theorem rhpRExec_primitive {q q' : rhpCfg} {t a : Nat}
    (h : rhpExec q t a q') (D : rhpRuntime) (resume : rhpRResume) (k : rhpRStack) :
    rhpRExec ⟨D, .primitive q resume, k⟩ t a ⟨D, .primitive q' resume, k⟩ := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.micro hs) ih

theorem rhpRRuns_primitive {q q' : rhpCfg} {t : Nat}
    (h : rhpRuns q q' t) (D : rhpRuntime) (resume : rhpRResume) (k : rhpRStack) :
    rhpRRuns ⟨D, .primitive q resume, k⟩ ⟨D, .primitive q' resume, k⟩ t := by
  obtain ⟨n, a, he, hn⟩ := h
  exact ⟨n, a, rhpRExec_primitive he D resume k, hn⟩

/-- A recursive fork return records one actual unary dispatch successor,
copies all three row fields, and preserves the caller's continuation stack. -/
theorem rhpRRecord_runs (D : rhpRuntime) (fuel : Nat) (p : Pos)
    (a b r : Nat) (k : rhpRStack) :
    let f := rhpCallOf fuel p a b
    let E := { D with
      dispatches := () :: D.dispatches
      memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: D.memo }
    rhpRRuns ⟨D, .record f (rhpUnaryOf r), k⟩
      ⟨E, .returning (rhpUnaryOf r), k⟩ (a + b + 2 * r + 10) := by
  dsimp only
  let f := rhpCallOf fuel p a b
  let U := { D with dispatches := () :: D.dispatches }
  have hc : (rhpRControl ⟨D, .record f (rhpUnaryOf r), k⟩).map
      (fun q => (q.1.val, q.2)) = some (2, ⟨U, .terminal
        (.primitive (.copy (rhpUnaryOf a) [] []) (.copiedFunction f (rhpUnaryOf r))) f, k⟩) := rfl
  have hr := rhpRRuns_terminal (rhpRecord_runs U fuel p a b r) f k
  have hf : (rhpRControl
      ⟨{ U with memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: U.memo },
        .terminal (.done (rhpUnaryOf r)) f, k⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨{ U with memo := (rhpKeyOf ⟨a, b⟩, rhpUnaryOf r) :: U.memo },
        .returning (rhpUnaryOf r), k⟩) := rfl
  exact rhpRRuns_mono
    (rhpRRuns_trans (rhpRRuns_trans (rhpRRuns_control hc) hr) (rhpRRuns_control hf)) (by omega)

theorem rhpRCall_terminal {D D' : rhpRuntime} {f : rhpCall} {r : rhpUnary} {t : Nat}
    (h : rhpERuns ⟨D, .call f⟩ ⟨D', .done r⟩ t) (k : rhpRStack) :
    rhpRRuns ⟨D, .start f, k⟩ ⟨D', .returning r, k⟩ (t + 2) := by
  have hs : (rhpRControl ⟨D, .start f, k⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨D, .terminal (.call f) f, k⟩) := rfl
  have hf : (rhpRControl ⟨D', .terminal (.done r) f, k⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨D', .returning r, k⟩) := rfl
  exact rhpRRuns_mono (rhpRRuns_trans
    (rhpRRuns_trans (rhpRRuns_control hs) (rhpRRuns_terminal h f k))
    (rhpRRuns_control hf)) (by omega)

def rhpForkPrepareBudget (S : r15HeapMachine) (a b u : Nat) : Nat :=
  2 * (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 +
    (r15HeapRead S.store u).2 + 2 * (r15HeapMemoRead S.memo ⟨a, b⟩).2 + 6

/-- The terminal engine reaches its explicit fork boundary only after the
same constructor reads, literal-priority decision and full ordered memo miss
as the original evaluator. No semantic fork dispatch has happened yet. -/
theorem rhpFork_prepare_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b u v : Nat) (head arg : r15HeapCell)
    (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg)
    (hu : r15HeapLookup S.store u = some head)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hp : p = .app ∨ head ≠ .leaf) :
    rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      ⟨rhpRuntimeOf S, .unsupported⟩ (rhpForkPrepareBudget S a b u) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have h0 : rhpEControl ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ =
      some (8, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) []) (.readFunction f)⟩) := rfl
  unfold r15HeapLookup at ha hb hu
  have hA := rhpERuns_primitive
    (by simpa only [ha, Option.map_some] using rhpRead_runs S.store a []) D (.readFunction f)
  have h1 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) []) (.readFunction f)⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument f (rhpCellOf (.fork u v)))⟩) := rfl
  have hB := rhpERuns_primitive
    (by simpa only [hb, Option.map_some] using rhpRead_runs S.store b [])
    D (.readArgument f (rhpCellOf (.fork u v)))
  have h2 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf arg))) [])
        (.readArgument f (rhpCellOf (.fork u v)))⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.inspect f (rhpCellOf (.fork u v)) (rhpCellOf arg))⟩) := rfl
  have hK := rhpERuns_primitive
    (by simpa only [ha, Option.map_some] using rhpRead_runs S.store a [])
    D (.inspect f (rhpCellOf (.fork u v)) (rhpCellOf arg))
  have h3 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) [])
        (.inspect f (rhpCellOf (.fork u v)) (rhpCellOf arg))⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf u) [])
        (.inspectLeft f (rhpCellOf (.fork u v)) (rhpCellOf arg) (rhpUnaryOf v))⟩) := rfl
  have hU := rhpERuns_primitive
    (by simpa only [hu, Option.map_some] using rhpRead_runs S.store u [])
    D (.inspectLeft f (rhpCellOf (.fork u v)) (rhpCellOf arg) (rhpUnaryOf v))
  have h4 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf head))) [])
        (.inspectLeft f (rhpCellOf (.fork u v)) (rhpCellOf arg) (rhpUnaryOf v))⟩ =
      some (0, rhpConsult D f (rhpCellOf (.fork u v))) := by
    cases head with
    | leaf =>
      rcases hp with rfl | hfalse
      · rfl
      · exact (hfalse rfl).elim
    | stem x => rfl
    | fork w x => rfl
  have hM := rhpERuns_primitive
    (by simpa only [hm, Option.map_none] using rhpMemo_runs S.memo ⟨a, b⟩ [])
    D (.consulted f (rhpCellOf (.fork u v)))
  have h5 : rhpEControl
      ⟨D, .primitive (.ret (.address none) []) (.consulted f (rhpCellOf (.fork u v)))⟩ =
      some (0, ⟨D, .unsupported⟩) := rfl
  have h := rhpERuns_trans (rhpERuns_control h0) hA
  have h := rhpERuns_trans h (rhpERuns_control h1)
  have h := rhpERuns_trans h hB
  have h := rhpERuns_trans h (rhpERuns_control h2)
  have h := rhpERuns_trans h hK
  have h := rhpERuns_trans h (rhpERuns_control h3)
  have h := rhpERuns_trans h hU
  have h := rhpERuns_trans h (rhpERuns_control h4)
  have h := rhpERuns_trans h hM
  have h := rhpERuns_trans h (rhpERuns_control h5)
  exact rhpERuns_mono h (by dsimp only [rhpForkPrepareBudget]; omega)

def rhpForkPrefixBudget (S : r15HeapMachine) (a b u : Nat) : Nat :=
  rhpForkPrepareBudget S a b u + (r15HeapRead S.store a).2 +
    (r15HeapRead S.store u).2 + 3

/-- Enter the real K/S/T head inspection, preserving arbitrary caller stack.
All extra reads introduced by the wrapper appear in the explicit bound. -/
theorem rhpRFork_prefix_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b u v : Nat) (head arg : r15HeapCell)
    (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg)
    (hu : r15HeapLookup S.store u = some head)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hp : p = .app ∨ head ≠ .leaf) (k : rhpRStack) :
    let f := rhpCallOf (fuel + 1) p a b
    rhpRRuns ⟨rhpRuntimeOf S, .start f, k⟩
      ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf head))) [])
        (.head f (rhpUnaryOf v)), k⟩ (rhpForkPrefixBudget S a b u) := by
  dsimp only
  let D := rhpRuntimeOf S
  let f := rhpCallOf (fuel + 1) p a b
  have h0 : (rhpRControl ⟨D, .start f, k⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨D, .terminal (.call f) f, k⟩) := rfl
  have hpref := rhpRRuns_terminal
    (rhpFork_prepare_runs S fuel p a b u v head arg ha hb hu hm hp) f k
  have h1 : (rhpRControl ⟨D, .terminal .unsupported f, k⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) []) (.function f), k⟩) := rfl
  unfold r15HeapLookup at ha hu
  have hA := rhpRRuns_primitive
    (by simpa only [ha, Option.map_some] using rhpRead_runs S.store a []) D (.function f) k
  have h2 : (rhpRControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) []) (.function f), k⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf u) []) (.head f (rhpUnaryOf v)), k⟩) := rfl
  have hU := rhpRRuns_primitive
    (by simpa only [hu, Option.map_some] using rhpRead_runs S.store u []) D (.head f (rhpUnaryOf v)) k
  have h := rhpRRuns_trans (rhpRRuns_trans (rhpRRuns_trans
    (rhpRRuns_trans (rhpRRuns_trans (rhpRRuns_control h0) hpref) (rhpRRuns_control h1)) hA)
    (rhpRRuns_control h2)) hU
  exact rhpRRuns_mono h (by dsimp only [rhpForkPrefixBudget]; omega)

def rhpKBudget (S : r15HeapMachine) (a b u v : Nat) : Nat :=
  rhpForkPrefixBudget S a b u + a + b + 2 * v + 11

def rhpKPost (S : r15HeapMachine) (a b v : Nat) : r15HeapMachine :=
  { S with memo := (⟨a, b⟩, v) :: S.memo, dispatches := S.dispatches + 1 }

theorem rhpRK_runs (S : r15HeapMachine) (fuel : Nat) (a b u v : Nat)
    (arg : r15HeapCell) (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg) (hu : r15HeapLookup S.store u = some .leaf)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none) (k : rhpRStack) :
    rhpRRuns ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) .app a b), k⟩
      ⟨rhpRuntimeOf (rhpKPost S a b v), .returning (rhpUnaryOf v), k⟩
      (rhpKBudget S a b u v) := by
  let f := rhpCallOf (fuel + 1) .app a b
  have hp := rhpRFork_prefix_runs S fuel .app a b u v .leaf arg ha hb hu hm (Or.inl rfl) k
  have hc : (rhpRControl
      ⟨rhpRuntimeOf S, .primitive (.ret (.read (some .leaf)) []) (.head f (rhpUnaryOf v)), k⟩).map
      (fun q => (q.1.val, q.2)) = some (0, ⟨rhpRuntimeOf S, .record f (rhpUnaryOf v), k⟩) := rfl
  have hr := rhpRRecord_runs (rhpRuntimeOf S) (fuel + 1) .app a b v k
  have h := rhpRRuns_trans (rhpRRuns_trans hp (rhpRRuns_control hc)) hr
  apply rhpRRuns_mono (by simpa only [rhpRuntimeOf, rhpKPost, rhpMemoOf, List.map_cons, rhpUnaryOf] using h)
  dsimp only [rhpKBudget]; omega

theorem rhpOld_K (S : r15HeapMachine) (fuel : Nat) (a b u v : Nat)
    (arg : r15HeapCell) (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg) (hu : r15HeapLookup S.store u = some .leaf)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none) :
    ∃ T, r15HeapEval (fuel + 1) .app a b S = some (v, T) ∧
      T.store = S.store ∧ T.memo = (⟨a, b⟩, v) :: S.memo ∧
      T.dispatches = S.dispatches + 1 := by
  unfold r15HeapLookup at ha hb hu
  simp only [r15HeapEval, r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
    r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapBodyM,
    r15HeapRecordM, r15HeapReturnM, r15HeapPay, r15HeapCharge,
    r15HeapFixture_bind_result, r15HeapFixture_pure, ha, hb, hu, hm, Option.bind_some]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem rhpRK_adequate (S : r15HeapMachine) (fuel : Nat) (a b u v : Nat)
    (arg : r15HeapCell) (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg) (hu : r15HeapLookup S.store u = some .leaf)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none) (k : rhpRStack) :
    ∃ T steps allocated,
      r15HeapEval (fuel + 1) .app a b S = some (v, T) ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) .app a b), k⟩ steps allocated
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ ∧
      steps ≤ rhpKBudget S a b u v ∧ allocated ≤ 16 * rhpKBudget S a b u v ∧
      T.store = S.store ∧ T.memo = (⟨a, b⟩, v) :: S.memo ∧
      T.dispatches = S.dispatches + 1 := by
  obtain ⟨T, hT, hH, hM, hD⟩ := rhpOld_K S fuel a b u v arg ha hb hu hm
  have he := rhpRK_runs S fuel a b u v arg ha hb hu hm k
  have hrep : rhpRuntimeOf T = rhpRuntimeOf (rhpKPost S a b v) := by
    simp only [rhpRuntimeOf, rhpKPost, hH, hM, hD]
  rw [← hrep] at he
  obtain ⟨steps, allocated, hpath, hsteps⟩ := he
  have halloc := Nat.le_trans (rhpRExec_allocation hpath) (Nat.mul_le_mul_left 16 hsteps)
  exact ⟨T, steps, allocated, hT, hpath, hsteps, halloc, hH, hM, hD⟩

end Tree
end TreeCalculus
