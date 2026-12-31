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
      simp only [r15HeapMemoRead, if_pos hkey, List.length_cons]
      calc
        _ ≤ 5 * N + 10 := hhit
        _ ≤ (M.length + 1 + 1) * (5 * N + 10) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
    · simp only [r15HeapMemoRead, if_neg hkey, List.length_cons]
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

end Tree
end TreeCalculus
