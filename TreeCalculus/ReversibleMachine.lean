/-
# disp's paused machine, made reversible

`Tree.DispMachine` transliterates disp's paused machine (`lib/machine.disp`):
a state is a pending application under a stack of frames, and one step
(`mStep`, disp's `m_step`) settles free leaf and stem builds and then
dispatches one K, S or triage step, delivering values through the frames.
Several things in a step drop information: K drops its argument, triage drops
two branches, the K-discard and the C fast-path at an S frame drop a branch or
its argument, and delivery pops frames.

Here the step is cut into single moves (one build, one frame popped, or one
dispatch) over states that also include "delivering `v` to a stack" (`MS`),
each move leaves a record (`Rec`) saying which move it was and what it
dropped, and the move with its record is undone by `uback`. Pushing records on
a history gives a reversible machine (`rstep`, `rback`) whose step is
injective and whose backward step undoes it. The records of a complete run
contain exactly one dispatch per step of disp's count.

* `MS`, `Rec`, `Rec.isDispatch`, `kArg`, `ustep`, `uback`   the moves and their records
* `uback_ustep`, `ustep_of_uback`, `ustep_inj`   **a move is undone by its record, a
                                   consistent record is undone by a move, and moves are injective**
* `RState`, `rstep`, `rback`, `rback_rstep`, `rstep_rback`, `rstep_inj`   **the reversible
                                   machine: `back (step s) = s`, `step (back s) = s` where defined,
                                   and `step` is injective**
* `rstepN`, `rbackN`, `URun`, `URun.trans`, `URun.forward`, `URun.backward`   runs with their
                                   records, forwards and backwards ("time travel")
* `URun.prefix`, `URun.first`, `URun.done_inv`   the machine is deterministic
* `ndisp`, `urun_of_evalDisp`      every disp run `EvalDisp f x r k` is a run from `f x` to the
                                   value `r` under any stack, with `k` dispatch records and at most
                                   `5 k + 1` records
* `URun.cont`, `URun.evalDisp`     a run from `f x` that ends is a disp run
* `urun_start`, `rev_machine_iff`  **the machine started on `f x` ends with `r` iff disp's
                                   evaluator answers `r`**
* `rev_machine_count`              **every complete run has exactly `k` dispatch records for disp's
                                   count `k`, `k + 1 ≤ |history| ≤ 5 k + 2`, and `rbackN` returns
                                   from the end to the start with the empty history**
* `toMS`, `deliver_urun`, `settle_urun`, `dispatch_urun`, `mStep_urun`   **each step of disp's
                                   paused machine (`mStep`) is a segment of moves with one dispatch
                                   record, or none if it finishes while settling**

Not proved here. The reversible machine is defined on the fine-grained
states, not on `Machine`: I do not define a single reversible version of
`mStep` on `Machine` × history (it would need a marker between steps, since a
step's last moves and the next step's first moves cannot otherwise be told
apart going backwards); `mStep_urun` only shows that each `mStep` is a
segment of moves. The moves are not a transliteration of disp's text: the
dispatch and delivery cases follow `mDispatch` and `mDeliver` clause by clause
(`mStep_urun` checks this), but nothing in disp records a history. The
history's length is bounded by disp's count; its size in nodes is not,
since the dropped trees in the records can be arbitrarily large. Their total
is a separate measure from the erased volume of `Tree.Rev` (a module this one
does not import): the machine's moves can avoid copies and erasures that
`Tree.Rev`'s ledger counts. For `△ (△ (K (K △))) △` applied to `△`, `Tree.Rev`
erases volume 3 and this machine records trees of total size 2. No
quantitative relation between the two is proved. The S dispatch `dS` records no data: it
copies the argument into the S frame, and `uback` undoes the copy by checking
that the two copies agree.
-/
import TreeCalculus.DispMachine

namespace TreeCalculus
namespace Tree
namespace RevM

/-! ## The machine, one move at a time -/

/-- A state of the fine-grained machine: an application pending under a stack
(disp's `machine_run`), a value being delivered to a stack (the inside of
`m_deliver`), or the end (`machine_done`). -/
inductive MS where
  | run (f x : Tree) (st : List MFrame)
  | dlv (v : Tree) (st : List MFrame)
  | done (v : Tree)
  deriving DecidableEq, Repr

/-- What one move leaves behind: which move it was, and what it dropped. -/
inductive Rec where
  /-- free build at a leaf head -/
  | bLeaf
  /-- free build at a stem head -/
  | bStem
  /-- delivery to the empty stack -/
  | pDone
  /-- delivery into a `to` frame -/
  | pTo
  /-- delivery into a `res` frame -/
  | pRes
  /-- K-discard at an S frame: the second branch `b` and its argument `x` are dropped -/
  | pK (b x : Tree)
  /-- C fast-path at an S frame: the second branch is `△ △ u`, its argument `x` is dropped -/
  | pC (x : Tree)
  /-- the second branch is scheduled -/
  | pS
  /-- dispatch, K: the argument is dropped -/
  | dK (x : Tree)
  /-- dispatch, S with first branch `△ △ (△ △ w)`: answers `w`; `b` and `x` are dropped -/
  | dSKK (b x : Tree)
  /-- dispatch, S with branches `△ △ v` and `△ △ u`: runs `v u`; `x` is dropped -/
  | dSKC (x : Tree)
  /-- dispatch, S with first branch `△ △ v`: runs the second branch under `res v` -/
  | dSK
  /-- dispatch, S: runs the first branch under an S frame (the argument is copied) -/
  | dS
  /-- dispatch, triage on a leaf: the branches `x`, `y` are dropped -/
  | dTL (x y : Tree)
  /-- dispatch, triage on a stem: the branches `w`, `y` are dropped -/
  | dTS (w y : Tree)
  /-- dispatch, triage on a fork: the branches `w`, `x` are dropped -/
  | dTF (w x : Tree)
  deriving DecidableEq, Repr

/-- Whether a record is a counted dispatch. -/
def Rec.isDispatch : Rec → Bool
  | .dK _ | .dSKK _ _ | .dSKC _ | .dSK | .dS | .dTL _ _ | .dTS _ _ | .dTF _ _ => true
  | _ => false

/-- The body of a constant `△ △ w`. -/
def kArg : Tree → Tree
  | fork leaf w => w
  | t => t

theorem isKLit_iff {t : Tree} : isKLit t = true ↔ ∃ w, t = fork leaf w := by
  constructor
  · intro h; rcases isKLit_cases t with h' | h'
    · rw [h'] at h; exact absurd h (by simp)
    · exact h'
  · rintro ⟨w, rfl⟩; rfl

/-- One move. Builds are `m_settle`'s, deliveries are `m_deliver`'s one frame
at a time, and dispatches are `m_step`'s (`mDispatch`), clause for clause
(`ustep_dispatch`, `ustep_deliver`). -/
def ustep : MS → Option (MS × Rec)
  | .done _ => none
  | .run leaf x st => some (.dlv (stem x) st, .bLeaf)
  | .run (stem u) x st => some (.dlv (fork u x) st, .bStem)
  | .run (fork leaf b) x st => some (.dlv b st, .dK x)
  | .run (fork (stem c) b) x st =>
    if isKLit c then
      if isKLit (kArg c) then some (.dlv (kArg (kArg c)) st, .dSKK b x)
      else if isKLit b then some (.run (kArg c) (kArg b) st, .dSKC x)
      else some (.run b x (.res (kArg c) :: st), .dSK)
    else some (.run c x (.s b x :: st), .dS)
  | .run (fork (fork w a2) b) x st =>
    match x with
    | leaf => some (.dlv w st, .dTL a2 b)
    | stem u => some (.run a2 u st, .dTS w b)
    | fork u v => some (.run b u (.to v :: st), .dTF w a2)
  | .dlv v [] => some (.done v, .pDone)
  | .dlv v (.to arg :: rest) => some (.run v arg rest, .pTo)
  | .dlv v (.res func :: rest) => some (.run func v rest, .pRes)
  | .dlv v (.s b x :: rest) =>
    if isKLit v then some (.dlv (kArg v) rest, .pK b x)
    else if isKLit b then some (.run v (kArg b) rest, .pC x)
    else some (.run b x (.res v :: rest), .pS)

/-- One move back: from the record of a move and the state after it, the
state before, when the pair is consistent with a move (`ustep_of_uback`). -/
def uback : Rec → MS → Option MS
  | .bLeaf, .dlv (stem x) st => some (.run leaf x st)
  | .bStem, .dlv (fork u x) st => some (.run (stem u) x st)
  | .pDone, .done v => some (.dlv v [])
  | .pTo, .run v arg rest => some (.dlv v (.to arg :: rest))
  | .pRes, .run func v rest => some (.dlv v (.res func :: rest))
  | .pK b x, .dlv w rest => some (.dlv (fork leaf w) (.s b x :: rest))
  | .pC x, .run v u rest => if isKLit v then none else some (.dlv v (.s (fork leaf u) x :: rest))
  | .pS, .run b x (.res v :: rest) =>
    if isKLit v || isKLit b then none else some (.dlv v (.s b x :: rest))
  | .dK x, .dlv b st => some (.run (fork leaf b) x st)
  | .dSKK b x, .dlv w st => some (.run (fork (stem (fork leaf (fork leaf w))) b) x st)
  | .dSKC x, .run v u st =>
    if isKLit v then none else some (.run (fork (stem (fork leaf v)) (fork leaf u)) x st)
  | .dSK, .run b x (.res v :: st) =>
    if isKLit v || isKLit b then none else some (.run (fork (stem (fork leaf v)) b) x st)
  | .dS, .run c x (.s b x' :: st) =>
    if isKLit c || x != x' then none else some (.run (fork (stem c) b) x st)
  | .dTL a2 b, .dlv w st => some (.run (fork (fork w a2) b) leaf st)
  | .dTS w b, .run a2 u st => some (.run (fork (fork w a2) b) (stem u) st)
  | .dTF w a2, .run b u (.to v :: st) => some (.run (fork (fork w a2) b) (fork u v) st)
  | _, _ => none

/-- **One move back undoes one move.** -/
theorem uback_ustep {s t : MS} {r : Rec} (h : ustep s = some (t, r)) : uback r t = some s := by
  match s with
  | .done _ => simp [ustep] at h
  | .run leaf x st => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .run (stem u) x st => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .run (fork leaf b) x st => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .run (fork (stem c) b) x st =>
    simp only [ustep] at h
    split at h <;> rename_i h1
    · split at h <;> rename_i h2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, rfl⟩ := isKLit_iff.1 h1
        obtain ⟨w, rfl⟩ := isKLit_iff.1 h2
        rfl
      · split at h <;> rename_i h3 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h
        · obtain ⟨v, rfl⟩ := isKLit_iff.1 h1
          obtain ⟨u, rfl⟩ := isKLit_iff.1 h3
          simp only [kArg] at h2 ⊢
          simp [uback, h2]
        · obtain ⟨v, rfl⟩ := isKLit_iff.1 h1
          simp only [kArg] at h2 ⊢
          simp [uback, h2, h3]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [uback, h1]
  | .run (fork (fork w a2) b) x st =>
    match x with
    | leaf => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | stem u => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | fork u v => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .dlv v [] => simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .dlv v (.to arg :: rest) =>
    simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .dlv v (.res func :: rest) =>
    simp only [ustep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .dlv v (.s b x :: rest) =>
    simp only [ustep] at h
    split at h <;> rename_i h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w, rfl⟩ := isKLit_iff.1 h1
      rfl
    · split at h <;> rename_i h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · obtain ⟨u, rfl⟩ := isKLit_iff.1 h2
        simp [uback, h1, kArg]
      · simp [uback, h1, h2]

/-- **The move is injective**: the state after a move and its record
determine the state before. -/
theorem ustep_inj {s s' : MS} {p : MS × Rec} (h : ustep s = some p) (h' : ustep s' = some p) :
    s = s' := by
  obtain ⟨t, r⟩ := p
  have e := uback_ustep h
  rw [uback_ustep h'] at e
  exact (Option.some.inj e).symm

@[simp] theorem isKLit_fork_leaf (u : Tree) : isKLit (fork leaf u) = true := rfl
@[simp] theorem kArg_fork_leaf (u : Tree) : kArg (fork leaf u) = u := rfl

/-- **And a consistent move back is undone by a move**: `ustep` and `uback`
are inverse partial maps. -/
theorem ustep_of_uback {s t : MS} {r : Rec} (h : uback r t = some s) : ustep s = some (t, r) := by
  cases r with
  | bLeaf =>
    rcases t with ⟨f, x, st⟩ | ⟨_ | x | ⟨u, x⟩, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | bStem =>
    rcases t with ⟨f, x, st⟩ | ⟨_ | x | ⟨u, x⟩, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | pDone =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | pTo =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | pRes =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | pK b x =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | dK x =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | dSKK b x =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | dTL a2 b =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | dTS w b =>
    rcases t with ⟨f, x, st⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl
  | pC x =>
    rcases t with ⟨v, u, rest⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    obtain ⟨hv, rfl⟩ := h
    simp [ustep, hv]
  | dSKC x =>
    rcases t with ⟨v, u, rest⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    obtain ⟨hv, rfl⟩ := h
    simp [ustep, hv]
  | pS =>
    rcases t with ⟨b, x, _ | ⟨arg | v | ⟨b', x'⟩, rest⟩⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    obtain ⟨⟨hv, hb⟩, rfl⟩ := h
    simp [ustep, hv, hb]
  | dSK =>
    rcases t with ⟨b, x, _ | ⟨arg | v | ⟨b', x'⟩, rest⟩⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    obtain ⟨⟨hv, hb⟩, rfl⟩ := h
    simp [ustep, hv, hb]
  | dS =>
    rcases t with ⟨c, x, _ | ⟨arg | v | ⟨b, x'⟩, rest⟩⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    obtain ⟨⟨hc, rfl⟩, rfl⟩ := h
    simp [ustep, hc]
  | dTF w a2 =>
    rcases t with ⟨b, u, _ | ⟨v | func | ⟨b', x'⟩, rest⟩⟩ | ⟨v, st⟩ | v <;> simp [uback] at h
    subst h; rfl

/-! ## The reversible machine: a state and its history -/

/-- A state with its history, newest record first. -/
abbrev RState := MS × List Rec

/-- The reversible step: one move, its record pushed on the history. -/
def rstep : RState → Option RState
  | (s, h) =>
    match ustep s with
    | some (t, r) => some (t, r :: h)
    | none => none

/-- The backward step: pop a record and undo its move. -/
def rback : RState → Option RState
  | (_, []) => none
  | (t, r :: h) =>
    match uback r t with
    | some s => some (s, h)
    | none => none

/-- **`back (step s) = s`.** -/
theorem rback_rstep {p q : RState} (h : rstep p = some q) : rback q = some p := by
  obtain ⟨s, hs⟩ := p
  simp only [rstep] at h
  split at h
  · rename_i t r e
    simp only [Option.some.injEq] at h
    subst h
    simp [rback, uback_ustep e]
  · simp at h

/-- **`step (back s) = s`**, wherever the backward step is defined. -/
theorem rstep_rback {p q : RState} (h : rback q = some p) : rstep p = some q := by
  obtain ⟨t, _ | ⟨r, hs⟩⟩ := q
  · simp [rback] at h
  · simp only [rback] at h
    split at h
    · rename_i s e
      simp only [Option.some.injEq] at h
      subst h
      simp [rstep, ustep_of_uback e]
    · simp at h

/-- **The reversible step is injective.** -/
theorem rstep_inj {p p' q : RState} (h : rstep p = some q) (h' : rstep p' = some q) : p = p' := by
  have e := rback_rstep h
  rw [rback_rstep h'] at e
  exact (Option.some.inj e).symm

/-- `n` reversible steps forwards. -/
def rstepN : Nat → RState → Option RState
  | 0, p => some p
  | n + 1, p => (rstep p).bind (rstepN n)

/-- `n` steps backwards. -/
def rbackN : Nat → RState → Option RState
  | 0, p => some p
  | n + 1, p => (rbackN n p).bind rback

/-! ## Runs and their records -/

/-- `URun s rs u`: the moves from `s` reach `u` leaving the records `rs`,
newest first. -/
inductive URun : MS → List Rec → MS → Prop where
  | refl (s : MS) : URun s [] s
  | step {s t u : MS} {r : Rec} {rs : List Rec} :
      ustep s = some (t, r) → URun t rs u → URun s (rs ++ [r]) u

theorem URun.trans {s t u : MS} {rs1 rs2 : List Rec} (h1 : URun s rs1 t) (h2 : URun t rs2 u) :
    URun s (rs2 ++ rs1) u := by
  induction h1 with
  | refl => simpa using h2
  | step e _ ih => simpa [List.append_assoc] using URun.step e (ih h2)

theorem URun.single {s t : MS} {r : Rec} (e : ustep s = some (t, r)) : URun s [r] t := by
  simpa using URun.step e (.refl t)

/-- A run with its history, forwards: the history grows by the records. -/
theorem URun.forward {s u : MS} {rs : List Rec} (h : URun s rs u) :
    ∀ hist, rstepN rs.length (s, hist) = some (u, rs ++ hist) := by
  induction h with
  | refl => intro hist; rfl
  | @step s t u r rs e _ ih =>
    intro hist
    have : rstep (s, hist) = some (t, r :: hist) := by simp [rstep, e]
    simp only [List.length_append, List.length_singleton, RevM.rstepN, this, Option.bind_some]
    simpa using ih (r :: hist)

/-- **Time travel.** Backwards, the same number of steps returns the run's
start and the history it started with. -/
theorem URun.backward {s u : MS} {rs : List Rec} (h : URun s rs u) :
    ∀ hist, rbackN rs.length (u, rs ++ hist) = some (s, hist) := by
  induction h with
  | refl => intro hist; rfl
  | @step s t u r rs e _ ih =>
    intro hist
    simp only [List.length_append, List.length_singleton, RevM.rbackN, List.append_assoc,
      List.singleton_append]
    rw [ih (r :: hist)]
    simp [rback, uback_ustep e]

/-- The machine is deterministic: a run to the end passes through every state
another run from the same start reaches. -/
theorem URun.prefix {s t R : MS} {rs1 rs : List Rec} (h1 : URun s rs1 t) (h : URun s rs R)
    (hR : ustep R = none) : ∃ rs2, URun t rs2 R ∧ rs = rs2 ++ rs1 := by
  induction h1 generalizing rs with
  | refl => exact ⟨rs, h, by simp⟩
  | @step s t' t r rs1' e _ ih =>
    cases h with
    | refl => rw [e] at hR; exact absurd hR (by simp)
    | step e' h' =>
      rw [e] at e'
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using e'
      obtain ⟨rs2, h2, rfl⟩ := ih h'
      exact ⟨rs2, h2, by simp⟩

/-- The first move of a run that ends. -/
theorem URun.first {s t R : MS} {r : Rec} {rs : List Rec} (e : ustep s = some (t, r))
    (h : URun s rs R) (hR : ustep R = none) : ∃ rs', URun t rs' R ∧ rs = rs' ++ [r] := by
  obtain ⟨rs2, h2, rfl⟩ := URun.prefix (URun.single e) h hR
  exact ⟨rs2, h2, rfl⟩

/-- The number of counted dispatches among the records. -/
def ndisp (rs : List Rec) : Nat := rs.countP Rec.isDispatch

theorem ndisp_append (a b : List Rec) : ndisp (a ++ b) = ndisp a + ndisp b := by
  simp [ndisp, List.countP_append]

theorem ndisp_le_length (rs : List Rec) : ndisp rs ≤ rs.length := List.countP_le_length

/-! ## The count: one dispatch record per step of disp's count -/

section Eqns
variable (b x u v w : Tree) (st : List MFrame)

theorem ustep_s_nk {c : Tree} (hc : isKLit c = false) :
    ustep (.run (fork (stem c) b) x st) = some (.run c x (.s b x :: st), .dS) := by simp [ustep, hc]
theorem ustep_s_kk :
    ustep (.run (fork (stem (fork leaf (fork leaf w))) b) x st) = some (.dlv w st, .dSKK b x) := by
  simp [ustep]
theorem ustep_s_kc (hv : isKLit v = false) :
    ustep (.run (fork (stem (fork leaf v)) (fork leaf u)) x st) = some (.run v u st, .dSKC x) := by
  simp [ustep, hv]
theorem ustep_s_kn (hv : isKLit v = false) (hb : isKLit b = false) :
    ustep (.run (fork (stem (fork leaf v)) b) x st) = some (.run b x (.res v :: st), .dSK) := by
  simp [ustep, hv, hb]
theorem ustep_dlv_k : ustep (.dlv (fork leaf w) (.s b x :: st)) = some (.dlv w st, .pK b x) := by
  simp [ustep]
theorem ustep_dlv_c (hv : isKLit v = false) :
    ustep (.dlv v (.s (fork leaf u) x :: st)) = some (.run v u st, .pC x) := by simp [ustep, hv]
theorem ustep_dlv_s (hv : isKLit v = false) (hb : isKLit b = false) :
    ustep (.dlv v (.s b x :: st)) = some (.run b x (.res v :: st), .pS) := by simp [ustep, hv, hb]

end Eqns

@[simp] theorem kc_fork_leaf (v : Tree) (n : Nat) : kc (fork leaf v) n = 0 := rfl

theorem evalDisp_k_inv {v z r : Tree} {n : Nat} (h : EvalDisp (fork leaf v) z r n) : r = v ∧ n = 1 := by
  cases h; exact ⟨rfl, rfl⟩

theorem isKLit_false_of_ne {t : Tree} (h : ∀ w, t ≠ fork leaf w) : isKLit t = false := by
  rcases isKLit_cases t with e | ⟨w, rfl⟩
  · exact e
  · exact absurd rfl (h w)

/-- **Every disp run is a run of the reversible machine whose records hold
exactly `k` dispatches**, `k` being disp's count, under any stack; the
records number between `k` and `5 k + 1`. -/
theorem urun_of_evalDisp {f x r : Tree} {k : Nat} (h : EvalDisp f x r k) :
    ∀ st, ∃ rs, URun (.run f x st) rs (.dlv r st) ∧ ndisp rs = k ∧ rs.length ≤ 5 * k + 1 := by
  induction h with
  | leaf z => intro st; exact ⟨_, .single rfl, rfl, by simp⟩
  | stem u z => intro st; exact ⟨_, .single rfl, rfl, by simp⟩
  | k y z => intro st; exact ⟨_, .single rfl, rfl, by simp⟩
  | @sk x y z w n h1 ih =>
    intro st
    rcases isKLit_cases x with hx | ⟨v, rfl⟩
    · obtain ⟨rs1, r1, c1, l1⟩ := ih (.s y z :: st)
      rw [kc_of_false hx]
      refine ⟨_, URun.step (ustep_s_nk _ _ _ hx) (r1.trans (.single (ustep_dlv_k _ _ _ _))), ?_, ?_⟩
      · simp [ndisp, Rec.isDispatch] at c1 ⊢; omega
      · simp; omega
    · obtain ⟨rfl, rfl⟩ := evalDisp_k_inv h1
      exact ⟨_, .single (ustep_s_kk _ _ _ _), rfl, by simp⟩
  | @s x y z xz yz r n1 n2 n3 h1 hne h2 h3 ih1 ih2 ih3 =>
    intro st
    have hxz := isKLit_false_of_ne hne
    rcases isKLit_cases x with hx | ⟨v, rfl⟩
    · obtain ⟨rs1, r1, c1, l1⟩ := ih1 (.s y z :: st)
      rcases isKLit_cases y with hy | ⟨u, rfl⟩
      · obtain ⟨rs2, r2, c2, l2⟩ := ih2 (.res xz :: st)
        obtain ⟨rs3, r3, c3, l3⟩ := ih3 st
        rw [kc_of_false hx, kc_of_false hy]
        refine ⟨_, URun.step (ustep_s_nk _ _ _ hx) (r1.trans (URun.step (ustep_dlv_s _ _ _ _ hxz hy)
          (r2.trans (URun.step rfl r3)))), ?_, ?_⟩
        · simp [ndisp, Rec.isDispatch] at c1 c2 c3 ⊢; omega
        · simp; omega
      · obtain ⟨rfl, rfl⟩ := evalDisp_k_inv h2
        obtain ⟨rs3, r3, c3, l3⟩ := ih3 st
        rw [kc_of_false hx, kc_fork_leaf]
        refine ⟨_, URun.step (ustep_s_nk _ _ _ hx) (r1.trans (URun.step (ustep_dlv_c _ _ _ _ hxz) r3)),
          ?_, ?_⟩
        · simp [ndisp, Rec.isDispatch] at c1 c3 ⊢; omega
        · simp; omega
    · obtain ⟨rfl, rfl⟩ := evalDisp_k_inv h1
      rcases isKLit_cases y with hy | ⟨u, rfl⟩
      · obtain ⟨rs2, r2, c2, l2⟩ := ih2 (.res xz :: st)
        obtain ⟨rs3, r3, c3, l3⟩ := ih3 st
        rw [kc_fork_leaf, kc_of_false hy]
        refine ⟨_, URun.step (ustep_s_kn _ _ _ _ hxz hy) (r2.trans (URun.step rfl r3)), ?_, ?_⟩
        · simp [ndisp, Rec.isDispatch] at c2 c3 ⊢; omega
        · simp; omega
      · obtain ⟨rfl, rfl⟩ := evalDisp_k_inv h2
        obtain ⟨rs3, r3, c3, l3⟩ := ih3 st
        rw [kc_fork_leaf, kc_fork_leaf]
        refine ⟨_, URun.step (ustep_s_kc _ _ _ _ hxz) r3, ?_, ?_⟩
        · simp [ndisp, Rec.isDispatch] at c3 ⊢; omega
        · simp; omega
  | tleaf w x y => intro st; exact ⟨_, .single rfl, rfl, by simp⟩
  | tstem h1 ih =>
    intro st
    obtain ⟨rs1, r1, c1, l1⟩ := ih st
    refine ⟨_, URun.step rfl r1, ?_, ?_⟩
    · simp [ndisp, Rec.isDispatch] at c1 ⊢; omega
    · simp; omega
  | @tfork w x y u v yu r n1 n2 h1 h2 ih1 ih2 =>
    intro st
    obtain ⟨rs1, r1, c1, l1⟩ := ih1 (.to v :: st)
    obtain ⟨rs2, r2, c2, l2⟩ := ih2 st
    refine ⟨_, URun.step rfl (r1.trans (URun.step rfl r2)), ?_, ?_⟩
    · simp [ndisp, Rec.isDispatch] at c1 c2 ⊢; omega
    · simp; omega

theorem ne_of_isKLit_false {t : Tree} (h : isKLit t = false) : ∀ w, t ≠ fork leaf w := by
  rintro w rfl; simp at h

/-- After the run of `f x` has delivered its value, the rest of a run to the
end is shorter. -/
theorem URun.cont {f x r R : Tree} {st : List MFrame} {rs : List Rec} {k : Nat}
    (h : EvalDisp f x r k) (hr : URun (.run f x st) rs (.done R)) :
    ∃ rs2, URun (.dlv r st) rs2 (.done R) ∧ rs2.length < rs.length := by
  obtain ⟨rs1, r1, -, -⟩ := urun_of_evalDisp h st
  obtain ⟨rs2, h2, rfl⟩ := URun.prefix r1 hr rfl
  refine ⟨rs2, h2, ?_⟩
  cases r1 with
  | step _ _ => simp

/-- **A run of the reversible machine that ends is a disp run** (of the
program's application to its argument, under any stack). -/
theorem URun.evalDisp : ∀ (n : Nat) (f x : Tree) (st : List MFrame) (rs : List Rec) (R : Tree),
    rs.length < n → URun (.run f x st) rs (.done R) → ∃ r k, EvalDisp f x r k := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro f x st rs R hl hr
    match f with
    | leaf => exact ⟨_, _, .leaf x⟩
    | stem u => exact ⟨_, _, .stem u x⟩
    | fork leaf b => exact ⟨_, _, .k b x⟩
    | fork (fork w a2) b =>
      match x with
      | leaf => exact ⟨_, _, .tleaf w a2 b⟩
      | stem u =>
        obtain ⟨rs', h', rfl⟩ := URun.first rfl hr rfl
        obtain ⟨r, k, e⟩ := ih a2 u st rs' R (by simp only [List.length_append, List.length_singleton] at hl; omega) h'
        exact ⟨_, _, .tstem e⟩
      | fork u v =>
        obtain ⟨rs', h', rfl⟩ := URun.first rfl hr rfl
        obtain ⟨yu, k1, e1⟩ := ih _ _ _ rs' R (by simp only [List.length_append, List.length_singleton] at hl; omega) h'
        obtain ⟨rs2, h2, l2⟩ := URun.cont e1 h'
        obtain ⟨rs3, h3, rfl⟩ := URun.first rfl h2 rfl
        obtain ⟨r, k2, e2⟩ := ih _ _ _ rs3 R
          (by simp only [List.length_append, List.length_singleton] at hl l2; omega) h3
        exact ⟨_, _, .tfork e1 e2⟩
    | fork (stem c) b =>
      rcases isKLit_cases c with hc | ⟨v, rfl⟩
      · obtain ⟨rs', h', rfl⟩ := URun.first (ustep_s_nk _ _ _ hc) hr rfl
        obtain ⟨v, k1, e1⟩ := ih _ _ _ rs' R (by simp only [List.length_append, List.length_singleton] at hl; omega) h'
        obtain ⟨rs2, h2, l2⟩ := URun.cont e1 h'
        rcases isKLit_cases v with hv | ⟨w, rfl⟩
        · rcases isKLit_cases b with hb | ⟨u, rfl⟩
          · obtain ⟨rs3, h3, rfl⟩ := URun.first (ustep_dlv_s _ _ _ _ hv hb) h2 rfl
            obtain ⟨yz, k2, e2⟩ := ih _ _ _ rs3 R
              (by simp only [List.length_append, List.length_singleton] at hl l2; omega) h3
            obtain ⟨rs4, h4, l4⟩ := URun.cont e2 h3
            obtain ⟨rs5, h5, rfl⟩ := URun.first rfl h4 rfl
            obtain ⟨r, k3, e3⟩ := ih _ _ _ rs5 R
              (by simp only [List.length_append, List.length_singleton] at hl l2 l4; omega) h5
            exact ⟨_, _, .s e1 (ne_of_isKLit_false hv) e2 e3⟩
          · obtain ⟨rs3, h3, rfl⟩ := URun.first (ustep_dlv_c _ _ _ _ hv) h2 rfl
            obtain ⟨r, k3, e3⟩ := ih _ _ _ rs3 R
              (by simp only [List.length_append, List.length_singleton] at hl l2; omega) h3
            exact ⟨_, _, .s e1 (ne_of_isKLit_false hv) (.k u x) e3⟩
        · exact ⟨_, _, .sk e1⟩
      · rcases isKLit_cases v with hv | ⟨w, rfl⟩
        · rcases isKLit_cases b with hb | ⟨u, rfl⟩
          · obtain ⟨rs', h', rfl⟩ := URun.first (ustep_s_kn _ _ _ _ hv hb) hr rfl
            obtain ⟨yz, k2, e2⟩ := ih _ _ _ rs' R
              (by simp only [List.length_append, List.length_singleton] at hl; omega) h'
            obtain ⟨rs4, h4, l4⟩ := URun.cont e2 h'
            obtain ⟨rs5, h5, rfl⟩ := URun.first rfl h4 rfl
            obtain ⟨r, k3, e3⟩ := ih _ _ _ rs5 R
              (by simp only [List.length_append, List.length_singleton] at hl l4; omega) h5
            exact ⟨_, _, .s (.k v x) (ne_of_isKLit_false hv) e2 e3⟩
          · obtain ⟨rs', h', rfl⟩ := URun.first (ustep_s_kc _ _ _ _ hv) hr rfl
            obtain ⟨r, k3, e3⟩ := ih _ _ _ rs' R
              (by simp only [List.length_append, List.length_singleton] at hl; omega) h'
            exact ⟨_, _, .s (.k v x) (ne_of_isKLit_false hv) (.k u x) e3⟩
        · exact ⟨_, _, .sk (.k _ x)⟩

theorem URun.done_inv {v : Tree} {rs : List Rec} {u : MS} (h : URun (.done v) rs u) :
    u = .done v ∧ rs = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step e _ => simp [ustep] at e

/-- A run started on `f x` that reaches the end, with its records. -/
theorem urun_start {f x r : Tree} {k : Nat} (h : EvalDisp f x r k) :
    ∃ rs, URun (.run f x []) rs (.done r) ∧ ndisp rs = k ∧ k + 1 ≤ rs.length ∧ rs.length ≤ 5 * k + 2 := by
  obtain ⟨rs1, r1, c1, l1⟩ := urun_of_evalDisp h []
  have := ndisp_le_length rs1
  refine ⟨_, r1.trans (.single rfl), ?_, ?_, ?_⟩
  · rw [ndisp_append, c1]; simp [ndisp, Rec.isDispatch]
  · simp; omega
  · simp; omega

/-- **The reversible machine computes disp's evaluator.** Started on `f x`
with the empty stack, it reaches `done r` if and only if disp's evaluator
answers `r`. -/
theorem rev_machine_iff {f x r : Tree} :
    (∃ rs, URun (.run f x []) rs (.done r)) ↔ ∃ k, EvalDisp f x r k := by
  constructor
  · rintro ⟨rs, hr⟩
    obtain ⟨r', k, e⟩ := URun.evalDisp _ f x [] rs r (Nat.lt_succ_self _) hr
    obtain ⟨rs0, h0, -⟩ := urun_start e
    obtain ⟨rs2, h2, -⟩ := URun.prefix h0 hr rfl
    obtain ⟨e', -⟩ := h2.done_inv
    cases e'
    exact ⟨k, e⟩
  · rintro ⟨k, e⟩
    obtain ⟨rs, h, -⟩ := urun_start e
    exact ⟨rs, h⟩

/-- **The history counts disp's steps.** Every run of the reversible machine
from `f x` to the end leaves exactly `k` dispatch records, where `k` is disp's
count for `f x` (`EvalDisp`), and between `k + 1` and `5 k + 2` records in
all; the reversible step function takes `(f x, [])` to `(done r, rs)` in
`|rs|` steps, and the backward step takes it back in as many. -/
theorem rev_machine_count {f x r : Tree} {rs : List Rec} (hr : URun (.run f x []) rs (.done r)) :
    EvalDisp f x r (ndisp rs) ∧ ndisp rs + 1 ≤ rs.length ∧ rs.length ≤ 5 * ndisp rs + 2 ∧
      rstepN rs.length (.run f x [], []) = some (.done r, rs) ∧
      rbackN rs.length (.done r, rs) = some (.run f x [], []) := by
  obtain ⟨k, e⟩ := rev_machine_iff.1 ⟨rs, hr⟩
  obtain ⟨rs0, h0, c0, l0, u0⟩ := urun_start e
  obtain ⟨rs2, h2, rfl⟩ := URun.prefix h0 hr rfl
  obtain ⟨-, rfl⟩ := h2.done_inv
  simp only [List.nil_append]
  refine ⟨c0 ▸ e, by omega, by omega, ?_, ?_⟩
  · simpa using h0.forward []
  · simpa using h0.backward []

/-! ## Each move of disp's paused machine is a segment of reversible moves -/

/-- disp's machine states among the fine-grained ones. -/
def toMS : Machine → MS
  | .done v => .done v
  | .run f x st => .run f x st

theorem deliver_urun : ∀ (v : Tree) (st : List MFrame),
    ∃ rs, URun (.dlv v st) rs (toMS (mDeliver v st)) ∧ ndisp rs = 0
  | v, [] => ⟨_, .single rfl, rfl⟩
  | v, .to arg :: rest => ⟨_, .single rfl, rfl⟩
  | v, .res func :: rest => ⟨_, .single rfl, rfl⟩
  | v, .s b x :: rest => by
    rcases isKLit_cases v with hv | ⟨w, rfl⟩
    · rcases isKLit_cases b with hb | ⟨u, rfl⟩
      · rw [deliver_s_bnk hv hb]
        exact ⟨_, .single (ustep_dlv_s _ _ _ _ hv hb), rfl⟩
      · rw [deliver_s_bk hv]
        exact ⟨_, .single (ustep_dlv_c _ _ _ _ hv), rfl⟩
    · rw [deliver_s_k]
      obtain ⟨rs, h, c⟩ := deliver_urun w rest
      exact ⟨_, URun.step (ustep_dlv_k _ _ _ _) h, by rw [ndisp_append, c]; rfl⟩

theorem settle_urun : ∀ (n : Nat) (m : Machine),
    ∃ rs, URun (toMS m) rs (toMS (mSettleF n m)) ∧ ndisp rs = 0
  | 0, m => ⟨[], .refl _, rfl⟩
  | _ + 1, .done v => ⟨[], .refl _, rfl⟩
  | n + 1, .run leaf x st => by
    obtain ⟨rs1, h1, c1⟩ := deliver_urun (stem x) st
    obtain ⟨rs2, h2, c2⟩ := settle_urun n (mDeliver (stem x) st)
    exact ⟨_, URun.step rfl (h1.trans h2), by rw [ndisp_append, ndisp_append, c1, c2]; rfl⟩
  | n + 1, .run (stem u) x st => by
    obtain ⟨rs1, h1, c1⟩ := deliver_urun (fork u x) st
    obtain ⟨rs2, h2, c2⟩ := settle_urun n (mDeliver (fork u x) st)
    exact ⟨_, URun.step rfl (h1.trans h2), by rw [ndisp_append, ndisp_append, c1, c2]; rfl⟩
  | _ + 1, .run (fork _ _) _ _ => ⟨[], .refl _, rfl⟩

theorem dispatch_urun (a b x : Tree) (st : List MFrame) :
    ∃ rs, URun (.run (fork a b) x st) rs (toMS (mDispatch (.run (fork a b) x st))) ∧ ndisp rs = 1 := by
  match a with
  | leaf =>
    obtain ⟨rs, h, c⟩ := deliver_urun b st
    exact ⟨_, URun.step rfl h, by rw [ndisp_append, c]; rfl⟩
  | stem c =>
    rcases isKLit_cases c with hc | ⟨v, rfl⟩
    · rw [dispatch_nkc hc]
      exact ⟨_, .single (ustep_s_nk _ _ _ hc), rfl⟩
    · rw [dispatch_kc]
      rcases isKLit_cases v with hv | ⟨w, rfl⟩
      · rcases isKLit_cases b with hb | ⟨u, rfl⟩
        · rw [deliver_s_bnk hv hb]
          exact ⟨_, .single (ustep_s_kn _ _ _ _ hv hb), rfl⟩
        · rw [deliver_s_bk hv]
          exact ⟨_, .single (ustep_s_kc _ _ _ _ hv), rfl⟩
      · rw [deliver_s_k]
        obtain ⟨rs, h, c⟩ := deliver_urun w st
        exact ⟨_, URun.step (ustep_s_kk _ _ _ _) h, by rw [ndisp_append, c]; rfl⟩
  | fork w a2 =>
    match x with
    | leaf =>
      obtain ⟨rs, h, c⟩ := deliver_urun w st
      exact ⟨_, URun.step rfl h, by rw [ndisp_append, c]; rfl⟩
    | stem u => exact ⟨_, .single rfl, rfl⟩
    | fork u v => exact ⟨_, .single rfl, rfl⟩

/-- **One move of disp's paused machine (`mStep`, that is `m_step`) is a
segment of reversible moves**, with exactly one dispatch record, or none when
the machine finishes while settling. -/
theorem mStep_urun (m : Machine) :
    ∃ rs, URun (toMS m) rs (toMS (mStep m)) ∧
      ndisp rs = if mFinished (mSettle m) then 0 else 1 := by
  obtain ⟨rs1, h1, c1⟩ := settle_urun (m.weight + 1) m
  change URun (toMS m) rs1 (toMS (mSettle m)) at h1
  rcases mSettle_cases m with ⟨v, e⟩ | ⟨a, b, x, st, e⟩
  · refine ⟨rs1, ?_, ?_⟩
    · simpa [mStep, e, mDispatch] using h1
    · simp [e, c1, mFinished]
  · obtain ⟨rs2, h2, c2⟩ := dispatch_urun a b x st
    rw [e] at h1
    refine ⟨rs2 ++ rs1, ?_, ?_⟩
    · simpa [mStep, e] using h1.trans h2
    · rw [ndisp_append, c1, c2, e]; rfl

/-! ## Examples -/

/-- `S △ △` on `△`: one dispatch (the S step, which copies the argument and
records nothing else), six free moves; and back. -/
example : rstepN 7 (.run (fork (stem leaf) leaf) leaf [], []) =
    some (.done (fork leaf (stem leaf)),
      [.pDone, .bStem, .pRes, .bLeaf, .pS, .bLeaf, .dS]) := by decide

example : rbackN 7 (.done (fork leaf (stem leaf)), [.pDone, .bStem, .pRes, .bLeaf, .pS, .bLeaf, .dS]) =
    some (.run (fork (stem leaf) leaf) leaf [], []) := by decide

/-- Boolean negation on `tt`: a triage dispatch that drops the branches
`△ △` and `△`, then a K dispatch that drops the argument `△`. -/
example : rstepN 3 (.run notT tt [], []) =
    some (.done ff, [.pDone, .dK leaf, .dTS (stem leaf) leaf]) := by decide

example : rbackN 3 (.done ff, [.pDone, .dK leaf, .dTS (stem leaf) leaf]) = some (.run notT tt [], []) := by
  decide

end RevM
end Tree
end TreeCalculus
