/-
# Executable addressed memo evaluator with explicit linear-table charges

`r15HeapEval` implements every constructor case and both S shortcuts of
`EvalMS`. It operates only on addresses and constructor cells: it never expands
a graph to perform a lookup or evaluate a program. Its memo keys contain the
complete function and argument roots. Input roots must belong to a canonical
well-formed store for address equality to implement extensional key equality.
`r15HeapEncode` builds an interned input store rather than treating conversion
as free. Stack frames, memo rows, lookup/equality and allocation are charged.

Not proved here. The general `EvalMS` refinement, fuel sufficiency, and
concrete polynomial bound are not yet proved. In
particular no abstract dispatch bound is claimed as a bound on these concrete
charges. `r15HeapRun` is an equation for the executable algorithm, with no
semantic or complexity conclusion supplied as a field.
-/
import TreeCalculus.ReflHeap15Store
import TreeCalculus.Optimal

namespace TreeCalculus
namespace Tree

structure r15HeapKey where
  functionRoot : r15HeapAddr
  argumentRoot : r15HeapAddr
  deriving DecidableEq, Repr

abbrev r15HeapMemo := List (r15HeapKey × r15HeapAddr)

def r15HeapKey_words (k : r15HeapKey) : Nat :=
  k.functionRoot + k.argumentRoot + 3

/-- Linear lookup compares both entire unary addresses. Scanning a row pays
for equality and traversal even on a miss; a hit also pays for its result. -/
def r15HeapMemoRead : r15HeapMemo → r15HeapKey → Option r15HeapAddr × Nat
  | [], _ => (none, 1)
  | (j, r) :: M, k =>
      let cost := r15HeapKey_words k + r15HeapKey_words j + 2
      if k = j then (some r, cost + r + 1)
      else let q := r15HeapMemoRead M k
           (q.1, cost + q.2)

theorem r15HeapMemoRead_sound {M : r15HeapMemo} {k : r15HeapKey} {r : Nat}
    (h : (r15HeapMemoRead M k).1 = some r) : (k, r) ∈ M := by
  induction M with
  | nil => simp [r15HeapMemoRead] at h
  | cons e M ih =>
    obtain ⟨j, v⟩ := e
    by_cases he : k = j
    · subst j
      have hv : v = r := by simpa [r15HeapMemoRead] using h
      subst r
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [r15HeapMemoRead, he] using h))

theorem r15HeapMemoRead_miss {M : r15HeapMemo} {k : r15HeapKey}
    (h : (r15HeapMemoRead M k).1 = none) : ∀ r, (k, r) ∉ M := by
  induction M with
  | nil => simp
  | cons e M ih =>
    obtain ⟨j, v⟩ := e
    by_cases he : k = j
    · simp [r15HeapMemoRead, he] at h
    · have h' : (r15HeapMemoRead M k).1 = none := by
        simpa [r15HeapMemoRead, he] using h
      intro r hr
      rcases List.mem_cons.1 hr with hr | hr
      · exact he (congrArg Prod.fst hr)
      · exact ih h' r hr

def r15HeapMemoBound (capacity : Nat) (M : r15HeapMemo) : Prop :=
  ∀ e ∈ M, e.1.functionRoot < capacity ∧ e.1.argumentRoot < capacity ∧ e.2 < capacity

theorem r15HeapMemoRead_steps (N : Nat) (M : r15HeapMemo) (hM : r15HeapMemoBound N M)
    (k : r15HeapKey) (ha : k.functionRoot < N) (hb : k.argumentRoot < N) :
    (r15HeapMemoRead M k).2 ≤ (M.length + 1) * (5 * N + 10) := by
  induction M with
  | nil => simp [r15HeapMemoRead] <;> omega
  | cons e M ih =>
    obtain ⟨j, r⟩ := e
    have hrowBounds := hM (j, r) List.mem_cons_self
    change j.functionRoot < N ∧ j.argumentRoot < N ∧ r < N at hrowBounds
    obtain ⟨hj, hk, hr⟩ := hrowBounds
    have htail : r15HeapMemoBound N M :=
      fun e he => hM e (List.mem_cons_of_mem _ he)
    have hi : (r15HeapMemoRead M k).2 ≤ (M.length + 1) * (5 * N + 10) :=
      ih htail
    have hka : k.functionRoot ≤ N := Nat.le_of_lt ha
    have hkb : k.argumentRoot ≤ N := Nat.le_of_lt hb
    have hja : j.functionRoot ≤ N := Nat.le_of_lt hj
    have hjb : j.argumentRoot ≤ N := Nat.le_of_lt hk
    have hrr : r ≤ N := Nat.le_of_lt hr
    have hkw : r15HeapKey_words k ≤ N + N + 3 :=
      Nat.add_le_add_right (Nat.add_le_add hka hkb) 3
    have hjw : r15HeapKey_words j ≤ N + N + 3 :=
      Nat.add_le_add_right (Nat.add_le_add hja hjb) 3
    have hrowN : r15HeapKey_words k + r15HeapKey_words j + 2 ≤
        (N + N + 3) + (N + N + 3) + 2 :=
      Nat.add_le_add_right (Nat.add_le_add hkw hjw) 2
    have hrow : r15HeapKey_words k + r15HeapKey_words j + 2 ≤ 5 * N + 10 := by
      calc
        _ ≤ (N + N + 3) + (N + N + 3) + 2 := hrowN
        _ ≤ 5 * N + 10 := by omega
    by_cases hkey : k = j
    · have hhit : r15HeapKey_words k + r15HeapKey_words j + 2 + r + 1 ≤
          5 * N + 10 := by
        calc
          _ ≤ (N + N + 3) + (N + N + 3) + 2 + N + 1 :=
            Nat.add_le_add_right (Nat.add_le_add hrowN hrr) 1
          _ ≤ 5 * N + 10 := by omega
      simp only [r15HeapMemoRead, ite_eq_left hkey, List.length_cons]
      calc
        _ ≤ 5 * N + 10 := hhit
        _ ≤ (M.length + 1 + 1) * (5 * N + 10) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
    · simp only [r15HeapMemoRead, ite_eq_right hkey, List.length_cons]
      calc
        _ ≤ (5 * N + 10) + (M.length + 1) * (5 * N + 10) :=
          Nat.add_le_add hrow hi
        _ = (M.length + 1 + 1) * (5 * N + 10) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega

structure r15HeapMachine where
  store : r15HeapStore := []
  memo : r15HeapMemo := []
  /-- Ghost instrumentation: erased from the represented runtime store. A
  physical logger must pay separately for retaining/serializing this trace. -/
  traceRev : r15HeapTrace := []
  dispatches : Nat := 0
  deriving DecidableEq, Repr

abbrev r15HeapM (α : Type) := StateT r15HeapMachine Option α

def r15HeapCharge (S : r15HeapMachine) (e : r15HeapEvent) : r15HeapMachine :=
  { S with traceRev := e :: S.traceRev }

def r15HeapPay (e : r15HeapEvent) : r15HeapM Unit := fun S =>
  some ((), r15HeapCharge S e)

def r15HeapReadM (a : r15HeapAddr) : r15HeapM r15HeapCell := fun S =>
  let q := r15HeapRead S.store a
  match q.1 with
  | none => none
  | some c => some (c, r15HeapCharge S
      { steps := q.2, workspace := a + r15HeapCell_words c + 2 })

def r15HeapInternM (c : r15HeapCell) : r15HeapM r15HeapAddr := fun S =>
  match r15HeapIntern S.store c with
  | none => none
  | some q =>
      let words := q.allocated * r15HeapCell_words c
      some (q.root, r15HeapCharge { S with store := q.store }
        { steps := q.steps, allocated := words, retained := words,
          workspace := S.store.length + r15HeapCell_words c + 3 })

def r15HeapMemoM (k : r15HeapKey) : r15HeapM (Option r15HeapAddr) := fun S =>
  let q := r15HeapMemoRead S.memo k
  some (q.1, r15HeapCharge S
    { steps := q.2, workspace := r15HeapKey_words k + 2 })

def r15HeapRecordM (k : r15HeapKey) (r dispatch : Nat) : r15HeapM Unit := fun S =>
  let words := r15HeapKey_words k + r + 2
  some ((), r15HeapCharge
    { S with memo := (k, r) :: S.memo, dispatches := S.dispatches + dispatch }
    { steps := words + dispatch, allocated := words, retained := words,
      workspace := words + 2 })

def r15HeapFrame_words (a b : r15HeapAddr) : Nat := 6 * (a + b + 1) + 12

def r15HeapPushM (a b : r15HeapAddr) : r15HeapM Unit :=
  r15HeapPay { steps := r15HeapFrame_words a b, allocated := r15HeapFrame_words a b, retained := r15HeapFrame_words a b }

def r15HeapReturnM (a b r : r15HeapAddr) : r15HeapM r15HeapAddr := do
  r15HeapPay { steps := r15HeapFrame_words a b + r + 1, released := r15HeapFrame_words a b }
  return r

/-- Retain a unary root across a subsequent call. The retained S result is
not silently released when its producing recursive frame returns. -/
def r15HeapHoldM (a : r15HeapAddr) : r15HeapM Unit :=
  r15HeapPay { steps := a + 2, allocated := a + 1, retained := a + 1 }

def r15HeapDropM (a : r15HeapAddr) : r15HeapM Unit :=
  r15HeapPay { steps := a + 2, released := a + 1 }

/-- Pure control projection of the charged constructor inspection. The outer
option rejects invalid references; the inner option distinguishes literals. -/
def r15HeapKRoot (H : r15HeapStore) (a : r15HeapAddr) : Option (Option r15HeapAddr) := do
  match ← r15HeapLookup H a with
  | .fork u v =>
      match ← r15HeapLookup H u with
      | .leaf => return some v
      | _ => return none
  | _ => return none

/-- Inspect just enough of the addressed function to recognize a K literal.
Every constructor lookup remains charged; no expansion is performed. -/
def r15HeapKRootM (a : r15HeapAddr) : r15HeapM (Option r15HeapAddr) := do
  match ← r15HeapReadM a with
  | .fork u v =>
      match ← r15HeapReadM u with
      | .leaf => return some v
      | _ => return none
  | _ => return none

inductive r15HeapRequest where
  | answer : r15HeapAddr → r15HeapRequest
  | dispatch : r15HeapCell → r15HeapCell → r15HeapRequest
  deriving DecidableEq, Repr

def r15HeapConsultM (a b : r15HeapAddr) (ca cb : r15HeapCell) :
    r15HeapM r15HeapRequest := do
  match ← r15HeapMemoM ⟨a, b⟩ with
  | some r => return .answer r
  | none => return .dispatch ca cb

/-- Priority is explicit: literal branch, then full memo key, then dispatch.
The frame remains live until `r15HeapReturnM`. -/
def r15HeapPrepareM (p : Pos) (a b : r15HeapAddr) : r15HeapM r15HeapRequest := do
      r15HeapPushM a b
      let ca ← r15HeapReadM a
      let cb ← r15HeapReadM b
      let lit ← r15HeapKRootM a
      match p, lit with
      | .branch, some v => return .answer v
      | _, _ => r15HeapConsultM a b ca cb

/-- Combine an already computed left S result, retaining the right result
across the final application. -/
def r15HeapSCombineM (go : Pos → r15HeapAddr → r15HeapAddr → r15HeapM r15HeapAddr)
    (xz y b : r15HeapAddr) : r15HeapM r15HeapAddr := do
  match ← r15HeapKRootM xz with
  | some w => return w
  | none =>
    let yz ← go .branch y b
    r15HeapHoldM yz
    let r ← go .app xz yz
    r15HeapDropM yz
    return r

/-- One raw constructor dispatch. Its recursive callback is the actual
smaller-fuel evaluator, rather than a semantic oracle. -/
def r15HeapBodyM (go : Pos → r15HeapAddr → r15HeapAddr → r15HeapM r15HeapAddr)
    (ca cb : r15HeapCell) (b : r15HeapAddr) : r15HeapM (r15HeapAddr × Nat) := do
      match ca with
        | .leaf => do
            let r ← r15HeapInternM (.stem b)
            pure (r, 0)
        | .stem u => do
            let r ← r15HeapInternM (.fork u b)
            pure (r, 0)
        | .fork u v => do
            match ← r15HeapReadM u with
            | .leaf => pure (v, 1)
            | .stem x => do
                let xz ← go .branch x b
                r15HeapHoldM xz
                let r ← r15HeapSCombineM go xz v b
                r15HeapDropM xz
                pure (r, 1)
            | .fork w x => do
                match cb with
                | .leaf => pure (w, 1)
                | .stem z => do
                    let r ← go .app x z
                    pure (r, 1)
                | .fork z t => do
                    let yz ← go .app v z
                    r15HeapHoldM yz
                    let r ← go .app yz t
                    r15HeapDropM yz
                    pure (r, 1)

/-- Fuel bounds recursive depth, including hit/read-off calls, rather than the
abstract number of charged dispatches. `none` includes fuel exhaustion. -/
def r15HeapEval : Nat → Pos → r15HeapAddr → r15HeapAddr → r15HeapM r15HeapAddr
  | 0, _, _, _ => fun _ => none
  | fuel + 1, p, a, b => do
      match ← r15HeapPrepareM p a b with
      | .answer r => r15HeapReturnM a b r
      | .dispatch ca cb =>
        let (r, dispatch) ← r15HeapBodyM (r15HeapEval fuel) ca cb b
        let key : r15HeapKey := ⟨a, b⟩
        r15HeapRecordM key r dispatch
        r15HeapReturnM a b r

/-- Input conversion performs the same charged interning operations as result
construction. It does not install an expanded tree in a heap cell. -/
def r15HeapEncode : Tree → r15HeapM r15HeapAddr
  | .leaf => r15HeapInternM .leaf
  | .stem u => do
      let a ← r15HeapEncode u
      r15HeapInternM (.stem a)
  | .fork u v => do
      let a ← r15HeapEncode u
      let b ← r15HeapEncode v
      r15HeapInternM (.fork a b)

def r15HeapRun (fuel : Nat) (p : Pos) (S : r15HeapMachine)
    (a b r : r15HeapAddr) (S' : r15HeapMachine) : Prop :=
  r15HeapEval fuel p a b S = some (r, S')

theorem r15HeapRun_deterministic {fuel : Nat} {p : Pos} {S S1 S2 : r15HeapMachine}
    {a b r1 r2 : r15HeapAddr} (h1 : r15HeapRun fuel p S a b r1 S1)
    (h2 : r15HeapRun fuel p S a b r2 S2) : r1 = r2 ∧ S1 = S2 := by
  have e := Option.some.inj (h1.symm.trans h2)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- Fixture equations retain the entire machine, including the ghost trace.
Only one StateT constructor is reduced by these composition lemmas. -/
theorem r15HeapFixture_bind_result {α β : Type} (m : r15HeapM α)
    (f : α → r15HeapM β) (S : r15HeapMachine) :
    (m >>= f) S = (m S).bind (fun q => f q.1 q.2) := rfl

theorem r15HeapFixture_bind {α β : Type} {m : r15HeapM α}
    {f : α → r15HeapM β} {S U T : r15HeapMachine} {x : α} {y : β}
    (hm : m S = some (x, U)) (hf : f x U = some (y, T)) :
    (m >>= f) S = some (y, T) := by
  change (m S).bind (fun q => f q.1 q.2) = some (y, T)
  rw [hm]
  exact hf

theorem r15HeapFixture_pure {α : Type} (x : α) (S : r15HeapMachine) :
    (pure x : r15HeapM α) S = some (x, S) := rfl

theorem r15HeapFixture_answer_eq {fuel : Nat} {p : Pos} {a b r : Nat}
    {S U : r15HeapMachine}
    (hp : r15HeapPrepareM p a b S = some (.answer r, U)) :
    r15HeapEval (fuel + 1) p a b S = r15HeapReturnM a b r U := by
  simp only [r15HeapEval, r15HeapFixture_bind_result, hp, Option.bind_some]

theorem r15HeapFixture_dispatch_eq {fuel : Nat} {p : Pos} {a b r d : Nat}
    {ca cb : r15HeapCell} {S U V : r15HeapMachine}
    (hp : r15HeapPrepareM p a b S = some (.dispatch ca cb, U))
    (hb : r15HeapBodyM (r15HeapEval fuel) ca cb b U = some ((r, d), V)) :
    r15HeapEval (fuel + 1) p a b S =
      (do r15HeapRecordM ⟨a, b⟩ r d; r15HeapReturnM a b r) V := by
  simp only [r15HeapEval, r15HeapFixture_bind_result, hp, hb, Option.bind_some]

theorem r15HeapFixture_prepare_none {fuel : Nat} {p : Pos} {a b : Nat}
    {S : r15HeapMachine} (hp : r15HeapPrepareM p a b S = none) :
    r15HeapEval (fuel + 1) p a b S = none := by
  simp only [r15HeapEval, r15HeapFixture_bind_result, hp, Option.bind_none]

/-- A charged read exposes its actual event, with an arbitrary incoming trace. -/
theorem r15HeapFixture_read {H : r15HeapStore} {a : Nat} {c : r15HeapCell}
    (h : (r15HeapRead H a).1 = some c) :
    ∃ tr : r15HeapTrace → r15HeapTrace, ∀ M t n,
      r15HeapReadM a { store := H, memo := M, traceRev := t, dispatches := n } =
        some (c, { store := H, memo := M, traceRev := tr t, dispatches := n }) := by
  refine ⟨fun t => { steps := (r15HeapRead H a).2, workspace := a + r15HeapCell_words c + 2 } :: t, ?_⟩
  intro M t n
  simp only [r15HeapReadM, h] <;> rfl

/-- Answer/dispatch composition leaves trace transformations opaque. The
premises are equations for actual charged computations, not erased semantics. -/
theorem r15HeapFixture_answer {fuel : Nat} {p : Pos} {a b r : Nat}
    {H : r15HeapStore} {M : r15HeapMemo} {tp : r15HeapTrace → r15HeapTrace}
    (hp : ∀ t n, r15HeapPrepareM p a b
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (.answer r, { store := H, memo := M, traceRev := tp t, dispatches := n })) :
    ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n, r15HeapEval (fuel + 1) p a b
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H, memo := M, traceRev := tr t, dispatches := n }) := by
  refine ⟨fun t => { steps := r15HeapFrame_words a b + r + 1, released := r15HeapFrame_words a b } :: tp t, ?_⟩
  intro t n
  rw [r15HeapFixture_answer_eq (hp t n)] <;> rfl

theorem r15HeapFixture_dispatch {fuel : Nat} {p : Pos} {a b r d k : Nat}
    {H H' : r15HeapStore} {M M' : r15HeapMemo} {ca cb : r15HeapCell}
    {tp tb : r15HeapTrace → r15HeapTrace}
    (hp : ∀ t n, r15HeapPrepareM p a b
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (.dispatch ca cb, { store := H, memo := M, traceRev := tp t, dispatches := n }))
    (hb : ∀ t n, r15HeapBodyM (r15HeapEval fuel) ca cb b
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some ((r, d), { store := H', memo := M', traceRev := tb t, dispatches := n + k })) :
    ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n, r15HeapEval (fuel + 1) p a b
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H', memo := (⟨a, b⟩, r) :: M', traceRev := tr t, dispatches := n + k + d }) := by
  let words := r15HeapKey_words ⟨a, b⟩ + r + 2
  refine ⟨fun t => { steps := r15HeapFrame_words a b + r + 1, released := r15HeapFrame_words a b } ::
    { steps := words + d, allocated := words, retained := words, workspace := words + 2 } :: tb (tp t), ?_⟩
  intro t n
  rw [r15HeapFixture_dispatch_eq (hp t n) (hb (tp t) n)] <;> rfl

theorem r15HeapFixture_encode_stem {u : Tree} {H H1 H2 : r15HeapStore}
    {M : r15HeapMemo} {a r : Nat} {tu ti : r15HeapTrace → r15HeapTrace}
    (hu : ∀ t n, r15HeapEncode u
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (a, { store := H1, memo := M, traceRev := tu t, dispatches := n }))
    (hi : ∀ t n, r15HeapInternM (.stem a)
      { store := H1, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H2, memo := M, traceRev := ti t, dispatches := n })) :
    ∀ t n, r15HeapEncode (.stem u)
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H2, memo := M, traceRev := ti (tu t), dispatches := n }) := by
  intro t n
  simp only [r15HeapEncode, r15HeapFixture_bind_result, hu, hi, Option.bind_some]

theorem r15HeapFixture_encode_fork {u v : Tree} {H H1 H2 H3 : r15HeapStore}
    {M : r15HeapMemo} {a b r : Nat} {tu tv ti : r15HeapTrace → r15HeapTrace}
    (hu : ∀ t n, r15HeapEncode u
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (a, { store := H1, memo := M, traceRev := tu t, dispatches := n }))
    (hv : ∀ t n, r15HeapEncode v
      { store := H1, memo := M, traceRev := t, dispatches := n } =
      some (b, { store := H2, memo := M, traceRev := tv t, dispatches := n }))
    (hi : ∀ t n, r15HeapInternM (.fork a b)
      { store := H2, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H3, memo := M, traceRev := ti t, dispatches := n })) :
    ∀ t n, r15HeapEncode (.fork u v)
      { store := H, memo := M, traceRev := t, dispatches := n } =
      some (r, { store := H3, memo := M, traceRev := ti (tv (tu t)), dispatches := n }) := by
  intro t n
  simp only [r15HeapEncode, r15HeapFixture_bind_result, hu, hv, hi, Option.bind_some]

/-- The complete argument distinguishes two safe roots despite identical code.
The first key is not reused for the second root. -/
theorem r15Heap_safe_key_control :
    (r15HeapMemoRead [(⟨0, 1⟩, 2)] ⟨0, 3⟩).1 = none ∧
    (r15HeapMemoRead [(⟨0, 1⟩, 2)] ⟨0, 1⟩).1 = some 2 := ⟨rfl, rfl⟩

def r15HeapExampleLeaf : Option (r15HeapAddr × r15HeapMachine) :=
  r15HeapEval 1 .app 0 0 { store := [.leaf] }

theorem r15Heap_leaf_execution :
    r15HeapExampleLeaf.map (fun q => r15HeapExpand q.2.store q.1) =
      some (some (.stem .leaf)) ∧
    r15HeapExampleLeaf.map (fun q => q.2.dispatches) = some 0 := by
  -- Proof-local event constructors mirror the actual charged primitives.
  -- The fresh/reuse branch is checked by each complete machine equation.
  let er (J : r15HeapStore) (a : Nat) (c : r15HeapCell) : r15HeapEvent :=
    { steps := (r15HeapRead J a).2, workspace := a + r15HeapCell_words c + 2 }
  let ei (J : r15HeapStore) (c : r15HeapCell) (fresh : Bool) : r15HeapEvent :=
    { steps := if fresh then J.length + 2 * r15HeapCell_words c + 4 + (r15HeapFindCell J c).2
        else J.length + r15HeapCell_words c + 2 + (r15HeapFindCell J c).2,
      allocated := if fresh then r15HeapCell_words c else 0,
      retained := if fresh then r15HeapCell_words c else 0,
      workspace := J.length + r15HeapCell_words c + 3 }
  let ep (a b : Nat) : r15HeapEvent :=
    { steps := r15HeapFrame_words a b, allocated := r15HeapFrame_words a b, retained := r15HeapFrame_words a b }
  let em (M : r15HeapMemo) (a b : Nat) : r15HeapEvent :=
    { steps := (r15HeapMemoRead M ⟨a, b⟩).2, workspace := r15HeapKey_words ⟨a, b⟩ + 2 }
  have hp : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 0 0 { store := [.leaf], traceRev := t, dispatches := n } =
      some (.dispatch .leaf .leaf, { store := [.leaf], traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em [] 0 0 :: er [.leaf] 0 .leaf :: er [.leaf] 0 .leaf :: er [.leaf] 0 .leaf :: ep 0 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tp, hp⟩ := hp
  have hb : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 0) .leaf .leaf 0
        { store := [.leaf], traceRev := t, dispatches := n } =
      some ((1, 0), { store := [.stem 0, .leaf], traceRev := tr t, dispatches := n + 0 }) := by
    refine ⟨fun t => ei [.leaf] (.stem 0) true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tb, hb⟩ := hb
  obtain ⟨tr, he⟩ := r15HeapFixture_dispatch (k := 0) hp hb
  change (r15HeapEval 1 .app 0 0 { store := [.leaf] }).map _ = _ ∧
    (r15HeapEval 1 .app 0 0 { store := [.leaf] }).map _ = _
  rw [he [] 0]
  exact ⟨rfl, rfl⟩

theorem r15Heap_zero_fuel :
    r15HeapEval 0 p a b S = none := rfl

theorem r15Heap_invalid_execution :
    r15HeapEval 2 .app 0 1 { store := [.leaf] } = none := by
  have hp : r15HeapPrepareM .app 0 1 { store := [.leaf] } = none := rfl
  exact r15HeapFixture_prepare_none hp

def r15HeapRunTrees (fuel : Nat) (p : Pos) (a b : Tree) :
    Option (r15HeapAddr × r15HeapMachine) :=
  (do
    let ar ← r15HeapEncode a
    let br ← r15HeapEncode b
    r15HeapEval fuel p ar br) {}

/-- Read-off and ordinary K application agree on the tree, while only the
ordinary application records a dispatch and memo row. -/
theorem r15Heap_literal_control :
    (r15HeapRunTrees 1 .branch (.fork .leaf (.stem .leaf)) .leaf).map
      (fun q => r15HeapExpand q.2.store q.1) = some (some (.stem .leaf)) ∧
    (r15HeapRunTrees 1 .branch (.fork .leaf (.stem .leaf)) .leaf).map
      (fun q => q.2.memo.length) = some 0 ∧
    (r15HeapRunTrees 1 .app (.fork .leaf (.stem .leaf)) .leaf).map
      (fun q => q.2.dispatches) = some 1 := by
  -- Proof-local event constructors mirror the actual charged primitives.
  -- The fresh/reuse branch is checked by each complete machine equation.
  let er (J : r15HeapStore) (a : Nat) (c : r15HeapCell) : r15HeapEvent :=
    { steps := (r15HeapRead J a).2, workspace := a + r15HeapCell_words c + 2 }
  let ei (J : r15HeapStore) (c : r15HeapCell) (fresh : Bool) : r15HeapEvent :=
    { steps := if fresh then J.length + 2 * r15HeapCell_words c + 4 + (r15HeapFindCell J c).2
        else J.length + r15HeapCell_words c + 2 + (r15HeapFindCell J c).2,
      allocated := if fresh then r15HeapCell_words c else 0,
      retained := if fresh then r15HeapCell_words c else 0,
      workspace := J.length + r15HeapCell_words c + 3 }
  let ep (a b : Nat) : r15HeapEvent :=
    { steps := r15HeapFrame_words a b, allocated := r15HeapFrame_words a b, retained := r15HeapFrame_words a b }
  let em (M : r15HeapMemo) (a b : Nat) : r15HeapEvent :=
    { steps := (r15HeapMemoRead M ⟨a, b⟩).2, workspace := r15HeapKey_words ⟨a, b⟩ + 2 }
  let H : r15HeapStore := [.fork 0 1, .stem 0, .leaf]
  have ha : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode (.fork .leaf (.stem .leaf)) { traceRev := t, dispatches := n } =
      some (2, { store := H, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei [.stem 0, .leaf] (.fork 0 1) true :: ei [.leaf] (.stem 0) true :: ei [.leaf] .leaf false :: ei [] .leaf true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨ta, ha⟩ := ha
  have hz : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode .leaf { store := H, traceRev := t, dispatches := n } =
      some (0, { store := H, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H .leaf false :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tz, hz⟩ := hz
  have hp : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .branch 2 0 { store := H, traceRev := t, dispatches := n } =
      some (.answer 1, { store := H, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => er H 0 .leaf :: er H 2 (.fork 0 1) :: er H 0 .leaf :: er H 2 (.fork 0 1) :: ep 2 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tp, hp⟩ := hp
  obtain ⟨tbranch, hbranch⟩ := r15HeapFixture_answer (fuel := 0) hp
  have hpa : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 2 0 { store := H, traceRev := t, dispatches := n } =
      some (.dispatch (.fork 0 1) .leaf,
        { store := H, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em [] 2 0 :: er H 0 .leaf :: er H 2 (.fork 0 1) :: er H 0 .leaf :: er H 2 (.fork 0 1) :: ep 2 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tpa, hpa⟩ := hpa
  have hba : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 0) (.fork 0 1) .leaf 0
        { store := H, traceRev := t, dispatches := n } =
      some ((1, 1), { store := H, traceRev := tr t, dispatches := n + 0 }) := by
    refine ⟨fun t => er H 0 .leaf :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tba, hba⟩ := hba
  obtain ⟨tapp, happ⟩ := r15HeapFixture_dispatch (k := 0) hpa hba
  have eb : r15HeapRunTrees 1 .branch (.fork .leaf (.stem .leaf)) .leaf =
      some (1, { store := H, traceRev := tbranch (tz (ta [])), dispatches := 0 }) := by
    simp only [r15HeapRunTrees, r15HeapFixture_bind_result, ha, hz, hbranch, Option.bind_some]
  have ea : r15HeapRunTrees 1 .app (.fork .leaf (.stem .leaf)) .leaf =
      some (1, { store := H, memo := [(⟨2, 0⟩, 1)], traceRev := tapp (tz (ta [])), dispatches := 1 }) := by
    simp only [r15HeapRunTrees, r15HeapFixture_bind_result, ha, hz, happ, Option.bind_some]
  rw [eb, ea]
  exact ⟨rfl, rfl, rfl⟩

/-- The seven descriptors in the skip fixture are installed in allocation
order; canonicality follows by the actual fresh-descriptor scan at each step. -/
theorem r15HeapFixture_skip_canonical :
    r15HeapCanonical [.fork 1 5, .fork 4 3, .stem 3, .fork 0 2,
      .stem 0, .fork 0 0, .leaf] := by
  have h0 : r15HeapCanonical [] := by
    intro a b t ha hb
    cases ha
  have o0 : r15HeapOK [] := True.intro
  have c1 := r15HeapCanonical_fresh (c := .leaf) o0 h0 (by rfl)
  have o1 : r15HeapOK [.leaf] := ⟨o0, rfl⟩
  have c2 := r15HeapCanonical_fresh (c := .fork 0 0) o1 c1 (by rfl)
  have o2 : r15HeapOK [.fork 0 0, .leaf] := ⟨o1, rfl⟩
  have c3 := r15HeapCanonical_fresh (c := .stem 0) o2 c2 (by rfl)
  have o3 : r15HeapOK [.stem 0, .fork 0 0, .leaf] := ⟨o2, rfl⟩
  have c4 := r15HeapCanonical_fresh (c := .fork 0 2) o3 c3 (by rfl)
  have o4 : r15HeapOK [.fork 0 2, .stem 0, .fork 0 0, .leaf] := ⟨o3, rfl⟩
  have c5 := r15HeapCanonical_fresh (c := .stem 3) o4 c4 (by rfl)
  have o5 : r15HeapOK [.stem 3, .fork 0 2, .stem 0, .fork 0 0, .leaf] := ⟨o4, rfl⟩
  have c6 := r15HeapCanonical_fresh (c := .fork 4 3) o5 c5 (by rfl)
  have o6 : r15HeapOK [.fork 4 3, .stem 3, .fork 0 2, .stem 0, .fork 0 0, .leaf] := ⟨o5, rfl⟩
  exact r15HeapCanonical_fresh (c := .fork 1 5) o6 c6 (by rfl)

/-- Exact full-state execution ledger. The trace is produced by composing
the actual charged subcalls; it is never erased from a computation equation. -/
theorem r15HeapFixture_skip_ledger :
    ∃ t, r15HeapRunTrees 12 .app
      (.fork (.fork .leaf .leaf) memoSkipS) (.fork .leaf .leaf) =
      some (2, { store := [.fork 1 5, .fork 4 3, .stem 3, .fork 0 2, .stem 0, .fork 0 0, .leaf], memo := [(⟨6, 1⟩, 2), (⟨3, 0⟩, 2), (⟨5, 0⟩, 3), (⟨2, 2⟩, 3)], traceRev := t, dispatches := 3 }) := by
  -- Proof-local event constructors mirror the actual charged primitives.
  -- The fresh/reuse branch is checked by each complete machine equation.
  let er (J : r15HeapStore) (a : Nat) (c : r15HeapCell) : r15HeapEvent :=
    { steps := (r15HeapRead J a).2, workspace := a + r15HeapCell_words c + 2 }
  let ei (J : r15HeapStore) (c : r15HeapCell) (fresh : Bool) : r15HeapEvent :=
    { steps := if fresh then J.length + 2 * r15HeapCell_words c + 4 + (r15HeapFindCell J c).2
        else J.length + r15HeapCell_words c + 2 + (r15HeapFindCell J c).2,
      allocated := if fresh then r15HeapCell_words c else 0,
      retained := if fresh then r15HeapCell_words c else 0,
      workspace := J.length + r15HeapCell_words c + 3 }
  let ep (a b : Nat) : r15HeapEvent :=
    { steps := r15HeapFrame_words a b, allocated := r15HeapFrame_words a b, retained := r15HeapFrame_words a b }
  let em (M : r15HeapMemo) (a b : Nat) : r15HeapEvent :=
    { steps := (r15HeapMemoRead M ⟨a, b⟩).2, workspace := r15HeapKey_words ⟨a, b⟩ + 2 }
  let eh (a : Nat) : r15HeapEvent :=
    { steps := a + 2, allocated := a + 1, retained := a + 1 }
  let ed (a : Nat) : r15HeapEvent := { steps := a + 2, released := a + 1 }
  let H2 : r15HeapStore := [.fork 0 0, .leaf]
  let H4 : r15HeapStore := [.fork 0 2, .stem 0, .fork 0 0, .leaf]
  let H5 : r15HeapStore := .stem 3 :: H4
  let H6 : r15HeapStore := .fork 4 3 :: H5
  let H7 : r15HeapStore := .fork 1 5 :: H6
  let K : Tree := .fork .leaf (.stem .leaf)
  have ha : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode (.fork .leaf .leaf) { traceRev := t, dispatches := n } =
      some (1, { store := H2, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei [.leaf] (.fork 0 0) true :: ei [.leaf] .leaf false :: ei [] .leaf true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨ta, ha⟩ := ha
  have hk : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode K { store := H2, traceRev := t, dispatches := n } =
      some (3, { store := H4, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei (.stem 0 :: H2) (.fork 0 2) true :: ei H2 (.stem 0) true :: ei H2 .leaf false :: ei H2 .leaf false :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tk, hk⟩ := hk
  have hi4 : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapInternM (.stem 3) { store := H4, traceRev := t, dispatches := n } =
      some (4, { store := H5, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H4 (.stem 3) true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨ti4, hi4⟩ := hi4
  have hleft := r15HeapFixture_encode_stem hk hi4
  have hkr : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode K { store := H5, traceRev := t, dispatches := n } =
      some (3, { store := H5, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H5 (.fork 0 2) false :: ei H5 (.stem 0) false :: ei H5 .leaf false :: ei H5 .leaf false :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tkr, hkr⟩ := hkr
  have hi5 : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapInternM (.fork 4 3) { store := H5, traceRev := t, dispatches := n } =
      some (5, { store := H6, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H5 (.fork 4 3) true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨ti5, hi5⟩ := hi5
  have hencodeS := r15HeapFixture_encode_fork hleft hkr hi5
  have hi6 : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapInternM (.fork 1 5) { store := H6, traceRev := t, dispatches := n } =
      some (6, { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H6 (.fork 1 5) true :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨ti6, hi6⟩ := hi6
  have hencodeF := r15HeapFixture_encode_fork ha hencodeS hi6
  have haz : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapEncode (.fork .leaf .leaf) { store := H7, traceRev := t, dispatches := n } =
      some (1, { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => ei H7 (.fork 0 0) false :: ei H7 .leaf false :: ei H7 .leaf false :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨taz, haz⟩ := haz
  -- Each literal branch answers from constructor reads, without a memo row.
  have hpb : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .branch 3 0 { store := H7, traceRev := t, dispatches := n } =
      some (.answer 2, { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => er H7 0 .leaf :: er H7 3 (.fork 0 2) :: er H7 0 .leaf :: er H7 3 (.fork 0 2) :: ep 3 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tpb, hpb⟩ := hpb
  obtain ⟨tbranch, hbranch⟩ := r15HeapFixture_answer (fuel := 9) hpb
  -- V V reuses root3 for K and records a zero-dispatch row.
  have hpv : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 2 2 { store := H7, traceRev := t, dispatches := n } =
      some (.dispatch (.stem 0) (.stem 0),
        { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em [] 2 2 :: er H7 2 (.stem 0) :: er H7 2 (.stem 0) :: er H7 2 (.stem 0) :: ep 2 2 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tpv, hpv⟩ := hpv
  have hbv : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 9) (.stem 0) (.stem 0) 2
        { store := H7, traceRev := t, dispatches := n } =
      some ((3, 0), { store := H7, traceRev := tr t, dispatches := n + 0 }) := by
    refine ⟨fun t => ei H7 (.fork 0 2) false :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tbv, hbv⟩ := hbv
  obtain ⟨tv, hv⟩ := r15HeapFixture_dispatch (k := 0) hpv hbv
  let MV : r15HeapMemo := [(⟨2, 2⟩, 3)]
  let MS : r15HeapMemo := (⟨5, 0⟩, 3) :: MV
  let MK : r15HeapMemo := (⟨3, 0⟩, 2) :: MS
  obtain ⟨tr4, hr4⟩ := r15HeapFixture_read (H := H7) (a := 4) (c := .stem 3) (by rfl)
  obtain ⟨tr2, hr2⟩ := r15HeapFixture_read (H := H7) (a := 2) (c := .stem 0) (by rfl)
  have hps : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 5 0 { store := H7, traceRev := t, dispatches := n } =
      some (.dispatch (.fork 4 3) .leaf,
        { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em [] 5 0 :: er H7 4 (.stem 3) :: er H7 5 (.fork 4 3) :: er H7 0 .leaf :: er H7 5 (.fork 4 3) :: ep 5 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tps, hps⟩ := hps
  have hbs : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 10) (.fork 4 3) .leaf 0
        { store := H7, traceRev := t, dispatches := n } =
      some ((3, 1), { store := H7, memo := MV, traceRev := tr t, dispatches := n + 0 }) := by
    refine ⟨fun t => ed 2 :: ed 2 :: tv (eh 2 :: tbranch (tr2 (eh 2 :: tbranch (tr4 t)))), ?_⟩
    intro t n
    simp only [r15HeapBodyM, r15HeapSCombineM, r15HeapKRootM,
      r15HeapFixture_bind_result, r15HeapFixture_pure, hr4, hr2, hbranch, hv, Option.bind_some,
      r15HeapHoldM, r15HeapDropM, r15HeapPay, r15HeapCharge] <;> rfl
  obtain ⟨tbs, hbs⟩ := hbs
  obtain ⟨ts, hs⟩ := r15HeapFixture_dispatch (k := 0) hps hbs
  -- (3,0) is still absent: the earlier branch read-offs did not insert it.
  have hpk : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 3 0 { store := H7, memo := MS, traceRev := t, dispatches := n } =
      some (.dispatch (.fork 0 2) .leaf,
        { store := H7, memo := MS, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em MS 3 0 :: er H7 0 .leaf :: er H7 3 (.fork 0 2) :: er H7 0 .leaf :: er H7 3 (.fork 0 2) :: ep 3 0 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tpk, hpk⟩ := hpk
  have hbk : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 10) (.fork 0 2) .leaf 0
        { store := H7, memo := MS, traceRev := t, dispatches := n } =
      some ((2, 1), { store := H7, memo := MS, traceRev := tr t, dispatches := n + 0 }) := by
    refine ⟨fun t => er H7 0 .leaf :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tbk, hbk⟩ := hbk
  obtain ⟨tkapp, hkapp⟩ := r15HeapFixture_dispatch (k := 0) hpk hbk
  obtain ⟨tr1, hr1⟩ := r15HeapFixture_read (H := H7) (a := 1) (c := .fork 0 0) (by rfl)
  have hpf : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapPrepareM .app 6 1 { store := H7, traceRev := t, dispatches := n } =
      some (.dispatch (.fork 1 5) (.fork 0 0),
        { store := H7, traceRev := tr t, dispatches := n }) := by
    refine ⟨fun t => em [] 6 1 :: er H7 1 (.fork 0 0) :: er H7 6 (.fork 1 5) :: er H7 1 (.fork 0 0) :: er H7 6 (.fork 1 5) :: ep 6 1 :: t, ?_⟩
    intro t n
    rfl
  obtain ⟨tpf, hpf⟩ := hpf
  have hbf : ∃ tr : r15HeapTrace → r15HeapTrace, ∀ t n,
      r15HeapBodyM (r15HeapEval 11) (.fork 1 5) (.fork 0 0) 1
        { store := H7, traceRev := t, dispatches := n } =
      some ((2, 1), { store := H7, memo := MK, traceRev := tr t, dispatches := n + 2 }) := by
    refine ⟨fun t => ed 3 :: tkapp (eh 3 :: ts (tr1 t)), ?_⟩
    intro t n
    have hk' : r15HeapEval 11 .app 3 0
        { store := H7, memo := MS, traceRev := eh 3 :: ts (tr1 t), dispatches := n + 1 } =
        some (2, { store := H7, memo := MK, traceRev := tkapp (eh 3 :: ts (tr1 t)), dispatches := n + 2 }) := by
      simpa only [Nat.add_zero, Nat.add_assoc] using hkapp (eh 3 :: ts (tr1 t)) (n + 1)
    simp only [r15HeapBodyM, r15HeapFixture_bind_result, r15HeapFixture_pure, hr1, hs,
      Option.bind_some, r15HeapHoldM, r15HeapDropM, r15HeapPay, r15HeapCharge, Nat.add_zero]
    change ((r15HeapEval 11 .app 3 0
      { store := H7, memo := MS, traceRev := eh 3 :: ts (tr1 t), dispatches := n + 1 }).bind
      (fun q => some ((q.1, 1), r15HeapCharge q.2 (ed 3)))) =
        some ((2, 1), { store := H7, memo := MK, traceRev := ed 3 :: tkapp (eh 3 :: ts (tr1 t)), dispatches := n + 2 })
    rw [hk']
    rfl
  obtain ⟨tbf, hbf⟩ := hbf
  obtain ⟨tf, hf⟩ := r15HeapFixture_dispatch (k := 2) hpf hbf
  -- Encode F first, reuse A next, then run the composed exact execution once.
  change ∃ t, r15HeapRunTrees 12 .app
    (.fork (.fork .leaf .leaf) (.fork (.stem K) K)) (.fork .leaf .leaf) =
    some (2, { store := H7, memo := (⟨6, 1⟩, 2) :: MK, traceRev := t, dispatches := 3 })
  refine ⟨tf (taz (ti6 (ti5 (tkr (ti4 (tk (ta []))))))), ?_⟩
  simp only [r15HeapRunTrees, r15HeapFixture_bind_result, hencodeF, haz, hf, Option.bind_some]

/-- Actual addressed S execution, including the two literal branch shortcuts
and subsequent triage. This is the finite `Optimal.memo_skip` fixture. -/
theorem r15Heap_skip_execution :
    (r15HeapRunTrees 12 .app (.fork (.fork .leaf .leaf) memoSkipS) (.fork .leaf .leaf)).map
      (fun q => r15HeapExpand q.2.store q.1) = some (some (.stem .leaf)) ∧
    (r15HeapRunTrees 12 .app (.fork (.fork .leaf .leaf) memoSkipS) (.fork .leaf .leaf)).map
      (fun q => q.2.dispatches) = some 3 := by
  obtain ⟨t, he⟩ := r15HeapFixture_skip_ledger
  rw [he]
  exact ⟨rfl, rfl⟩

end Tree
end TreeCalculus
