/-
# disp's paused machine, and its count

`lib/machine.disp` is disp's eager evaluator as a value: the pending
application `f x` and a stack of frames saying what to do with its value, so a
run can be advanced a bounded number of steps, kept, and continued. One step
(`m_step`) is one K, S or triage dispatch on a fork head; leaf and stem heads
only build, and `m_settle` runs them for free. The file's header says the
number of steps is the eager evaluator's `steps` with the memo off, and disp's
`test/machine.test.ts` pins that against the TypeScript loop. Here the machine
is transliterated and the claim is proved against `EvalDisp`, the formal count:
the run of `f x` finishes, after settling, at exactly `k` steps, and at no
earlier step, if and only if `EvalDisp f x r k`. Both of disp's shortcuts are
in the machine as in `EvalDisp`: an S step whose first branch is written `△ △ v`
reads `v` off without an application, and the S tail keeps the eager
backends' K-discard (a first-branch value `△ △ w` answers `w` and the second
branch is never run) and the C fast-path (a second branch `△ △ u` is read off).

* `MFrame`, `Machine`, `mDeliver`, `mSettle`, `mStep`, `mAdvance`   disp's frames, states
                                    and functions, transliterated
* `mSettle_leaf`, `mSettle_stem`, `mSettle_fork`, `mSettle_done`   `m_settle`'s defining
                                    equations hold of the fuelled definition
* `dispatch_kc`                     the `kc` shortcut is a delivery into the S frame: `m_step`'s
                                    inlined tail is `m_deliver`'s
* `MReach`, `MReach.trans`          `m` reaches `m'` in exactly `n` steps, up to free settling,
                                    and is not finished before
* `MReach.ident`                    **the identity `△ (△ △ △) △` delivers its argument after
                                    one dispatch**, for every tree, up to free settling
* `EvalDisp.reach`                  **every disp run is a machine run at its count**, under any
                                    stack
* `reach_back`                      a machine run that finishes is a disp run, with a count no
                                    larger than the steps taken
* `evalDisp_iff_reach`              **`EvalDisp f x r k` iff the machine started on `f x`
                                    finishes with `r` after exactly `k` steps, and not before**
* `machine_iff`, `machine_count`    `m_advance` reaches `Done r` iff disp's evaluator answers
                                    `r`; at `k + 1` steps for count `k`, and it is not finished
                                    at fewer than `k`
* `machine_twoT`                    `f` (compiled here by `Expr.lam`) on `zero`: `Done 2` after
                                    four steps, as `runDisp` counts (disp's compiler builds a
                                    smaller tree, two steps: `disp_compiled_examples`)

Not proved here. The machine is a transliteration of the disp text at
`origin/main` as read on 14 Oct 2026, not of the TypeScript loop, which is
trusted only through disp's own test. Two differences of form: `m_settle` is
general recursion in disp and is defined here with fuel (`weight m + 1`), its
equations then proved; and `m_step` on a settled state with a leaf or stem
head (unreachable) returns the state. `m_advance` counts the final free settle
as a step when the last dispatch leaves a leaf or stem head pending, which is
why `Done r` appears at `k + 1` and not always at `k`; the count `k` is the
number of dispatches. Nothing here is about the memo.
-/
import TreeCalculus.SealingSplit

namespace TreeCalculus
namespace Tree

/-! ## The machine, transliterated -/

/-- A frame (`lib/machine.disp`, `fr_to`, `fr_res`, `fr_s`): what a value `r`
meets. `to arg`: apply `r` to `arg`; `res func`: apply `func` to `r`;
`s b x`: the S tail with `c x = r`. -/
inductive MFrame where
  | to (arg : Tree)
  | res (func : Tree)
  | s (b x : Tree)
  deriving DecidableEq, Repr

/-- A paused run (`machine_done`, `machine_run`). -/
inductive Machine where
  | done (v : Tree)
  | run (f x : Tree) (stack : List MFrame)
  deriving DecidableEq, Repr

/-- `m_finished`. -/
def mFinished : Machine → Bool
  | .done _ => true
  | .run _ _ _ => false

/-- `m_start`. -/
def mStart (f x : Tree) : Machine := .run f x []

/-- `m_deliver`: deliver a value through the stack, popping until an
application is pending. At an S frame, `k_shaped v` (that is, `isKLit v`)
answers `v`'s second child and drops the second branch (the K-discard);
otherwise `k_shaped b` reads `b`'s value off (the C fast-path); otherwise the
second branch is scheduled under a `res` frame. -/
def mDeliver : Tree → List MFrame → Machine
  | v, [] => .done v
  | v, .to arg :: rest => .run v arg rest
  | v, .res func :: rest => .run func v rest
  | v, .s b x :: rest =>
    match v with
    | fork leaf w => mDeliver w rest
    | _ =>
      match b with
      | fork leaf u => .run v u rest
      | _ => .run b x (.res v :: rest)
termination_by structural _ st => st

/-- The weight of a frame: an S frame may turn into a `res` frame. -/
def MFrame.w : MFrame → Nat
  | .s _ _ => 2
  | _ => 1

/-- The weight of a stack. -/
def stackW : List MFrame → Nat
  | [] => 0
  | fr :: rest => fr.w + stackW rest

/-- The weight of a state; free settling lowers it. -/
def Machine.weight : Machine → Nat
  | .done _ => 0
  | .run _ _ st => stackW st + 1

/-- `m_settle` with fuel. -/
def mSettleF : Nat → Machine → Machine
  | 0, m => m
  | _ + 1, .done v => .done v
  | n + 1, .run leaf x st => mSettleF n (mDeliver (stem x) st)
  | n + 1, .run (stem u) x st => mSettleF n (mDeliver (fork u x) st)
  | _ + 1, .run (fork a b) x st => .run (fork a b) x st

/-- `m_settle`: free work, leaf and stem heads only build; run them until a
fork head or `Done`. disp's definition is general recursion; this one has
fuel enough (`mSettle_leaf` and its siblings are disp's equations). -/
def mSettle (m : Machine) : Machine := mSettleF (m.weight + 1) m

/-- The dispatch of `m_step` on a settled state: K, S (with the `kc`
shortcut when the first branch is `△ △ v`, then the S tail inline), or
triage. A leaf or stem head does not occur after settling; the state is
returned. -/
def mDispatch : Machine → Machine
  | .done v => .done v
  | .run (fork leaf b) _ stack => mDeliver b stack
  | .run (fork (stem c) b) x stack =>
    match c with
    | fork leaf v =>
      match v with
      | fork leaf w => mDeliver w stack
      | _ =>
        match b with
        | fork leaf u => .run v u stack
        | _ => .run b x (.res v :: stack)
    | _ => .run c x (.s b x :: stack)
  | .run (fork (fork w a2) b) x stack =>
    match x with
    | leaf => mDeliver w stack
    | stem u => .run a2 u stack
    | fork u v => .run b u (.to v :: stack)
  | .run f x stack => .run f x stack

/-- `m_step`: settle, then one counted dispatch on a fork head. -/
def mStep (m : Machine) : Machine := mDispatch (mSettle m)

/-- `m_advance`: at most `n` steps, stopping when finished. -/
def mAdvance : Machine → Nat → Machine
  | m, 0 => m
  | m, n + 1 => if mFinished m then m else mAdvance (mStep m) n

/-! ## Settling: disp's equations -/

theorem mDeliver_weight : ∀ (v : Tree) (st : List MFrame), (mDeliver v st).weight ≤ stackW st
  | _, [] => by simp [mDeliver, Machine.weight, stackW]
  | _, .to _ :: _ => by simp [mDeliver, Machine.weight, stackW, MFrame.w]; omega
  | _, .res _ :: _ => by simp [mDeliver, Machine.weight, stackW, MFrame.w]; omega
  | v, .s b x :: rest => by
    have ih := fun w => mDeliver_weight w rest
    have key : ∀ (v : Tree), (mDeliver v (.s b x :: rest)).weight ≤ stackW rest + 2 := by
      intro v
      match v, b with
      | fork leaf w, _ => have := ih w; simp only [mDeliver]; omega
      | leaf, fork leaf _ | stem _, fork leaf _ | fork (stem _) _, fork leaf _
      | fork (fork _ _) _, fork leaf _ =>
        simp [mDeliver, Machine.weight]
      | leaf, leaf | stem _, leaf | fork (stem _) _, leaf | fork (fork _ _) _, leaf
      | leaf, stem _ | stem _, stem _ | fork (stem _) _, stem _ | fork (fork _ _) _, stem _
      | leaf, fork (stem _) _ | stem _, fork (stem _) _ | fork (stem _) _, fork (stem _) _
      | fork (fork _ _) _, fork (stem _) _
      | leaf, fork (fork _ _) _ | stem _, fork (fork _ _) _ | fork (stem _) _, fork (fork _ _) _
      | fork (fork _ _) _, fork (fork _ _) _ =>
        simp [mDeliver, Machine.weight, stackW, MFrame.w] <;> omega
    have := key v
    simpa [stackW, MFrame.w, Nat.add_comm] using this

theorem mSettleF_stable : ∀ (n n' : Nat) (m : Machine), m.weight < n → m.weight < n' →
    mSettleF n m = mSettleF n' m
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _ + 1, .done _, _, _ => rfl
  | n + 1, n' + 1, .run leaf x st, h, h' => by
    have := mDeliver_weight (stem x) st
    simp only [Machine.weight] at h h'
    exact mSettleF_stable n n' _ (by omega) (by omega)
  | n + 1, n' + 1, .run (stem u) x st, h, h' => by
    have := mDeliver_weight (fork u x) st
    simp only [Machine.weight] at h h'
    exact mSettleF_stable n n' _ (by omega) (by omega)
  | _ + 1, _ + 1, .run (fork _ _) _ _, _, _ => rfl

theorem mSettle_done (v : Tree) : mSettle (.done v) = .done v := rfl

theorem mSettle_fork (a b x : Tree) (st : List MFrame) :
    mSettle (.run (fork a b) x st) = .run (fork a b) x st := rfl

/-- `m_settle` at a leaf head. -/
theorem mSettle_leaf (x : Tree) (st : List MFrame) :
    mSettle (.run leaf x st) = mSettle (mDeliver (stem x) st) := by
  have := mDeliver_weight (stem x) st
  show mSettleF (stackW st + 1 + 1) _ = _
  simp only [mSettleF]
  exact mSettleF_stable _ _ _ (by omega) (by omega)

/-- `m_settle` at a stem head. -/
theorem mSettle_stem (u x : Tree) (st : List MFrame) :
    mSettle (.run (stem u) x st) = mSettle (mDeliver (fork u x) st) := by
  have := mDeliver_weight (fork u x) st
  show mSettleF (stackW st + 1 + 1) _ = _
  simp only [mSettleF]
  exact mSettleF_stable _ _ _ (by omega) (by omega)

/-- A settled state is finished or has a fork head. -/
theorem mSettle_cases (m : Machine) :
    (∃ v, mSettle m = .done v) ∨ ∃ a b x st, mSettle m = .run (fork a b) x st := by
  induction h : m.weight using Nat.strongRecOn generalizing m with
  | _ n ih =>
    match m with
    | .done v => exact .inl ⟨v, rfl⟩
    | .run leaf x st =>
      rw [mSettle_leaf]
      have := mDeliver_weight (stem x) st
      simp only [Machine.weight] at h
      exact ih _ (by omega) _ rfl
    | .run (stem u) x st =>
      rw [mSettle_stem]
      have := mDeliver_weight (fork u x) st
      simp only [Machine.weight] at h
      exact ih _ (by omega) _ rfl
    | .run (fork a b) x st => exact .inr ⟨a, b, x, st, rfl⟩

theorem mSettle_idem (m : Machine) : mSettle (mSettle m) = mSettle m := by
  rcases mSettle_cases m with ⟨v, h⟩ | ⟨a, b, x, st, h⟩ <;> rw [h] <;> rfl

theorem mStep_done (v : Tree) : mStep (.done v) = .done v := rfl

theorem mStep_fork (a b x : Tree) (st : List MFrame) :
    mStep (.run (fork a b) x st) = mDispatch (.run (fork a b) x st) := rfl

/-! ## The shortcuts are deliveries -/

/-- **The `kc` shortcut is a delivery into the S frame.** `m_step` inlines the S
tail for `c = △ △ v`; it is `m_deliver v` into `fr_s b x`. -/
theorem dispatch_kc (v b x : Tree) (st : List MFrame) :
    mDispatch (.run (fork (stem (fork leaf v)) b) x st) = mDeliver v (.s b x :: st) := by
  match v, b with
  | fork leaf _, _ => rfl
  | leaf, fork leaf _ | stem _, fork leaf _ | fork (stem _) _, fork leaf _
  | fork (fork _ _) _, fork leaf _ => rfl
  | leaf, leaf | stem _, leaf | fork (stem _) _, leaf | fork (fork _ _) _, leaf
  | leaf, stem _ | stem _, stem _ | fork (stem _) _, stem _ | fork (fork _ _) _, stem _
  | leaf, fork (stem _) _ | stem _, fork (stem _) _ | fork (stem _) _, fork (stem _) _
  | fork (fork _ _) _, fork (stem _) _
  | leaf, fork (fork _ _) _ | stem _, fork (fork _ _) _ | fork (stem _) _, fork (fork _ _) _
  | fork (fork _ _) _, fork (fork _ _) _ => rfl

theorem dispatch_nkc {c : Tree} (hc : isKLit c = false) (b x : Tree) (st : List MFrame) :
    mDispatch (.run (fork (stem c) b) x st) = .run c x (.s b x :: st) := by
  match c, hc with
  | leaf, _ | stem _, _ | fork (stem _) _, _ | fork (fork _ _) _, _ => rfl

theorem deliver_s_k (w b x : Tree) (st : List MFrame) :
    mDeliver (fork leaf w) (.s b x :: st) = mDeliver w st := rfl

theorem deliver_s_bk {v : Tree} (hv : isKLit v = false) (u x : Tree) (st : List MFrame) :
    mDeliver v (.s (fork leaf u) x :: st) = .run v u st := by
  match v, hv with
  | leaf, _ | stem _, _ | fork (stem _) _, _ | fork (fork _ _) _, _ => rfl

theorem deliver_s_bnk {v b : Tree} (hv : isKLit v = false) (hb : isKLit b = false) (x : Tree)
    (st : List MFrame) : mDeliver v (.s b x :: st) = .run b x (.res v :: st) := by
  match v, hv, b, hb with
  | leaf, _, leaf, _ | stem _, _, leaf, _ | fork (stem _) _, _, leaf, _
  | fork (fork _ _) _, _, leaf, _
  | leaf, _, stem _, _ | stem _, _, stem _, _ | fork (stem _) _, _, stem _, _
  | fork (fork _ _) _, _, stem _, _
  | leaf, _, fork (stem _) _, _ | stem _, _, fork (stem _) _, _
  | fork (stem _) _, _, fork (stem _) _, _ | fork (fork _ _) _, _, fork (stem _) _, _
  | leaf, _, fork (fork _ _) _, _ | stem _, _, fork (fork _ _) _, _
  | fork (stem _) _, _, fork (fork _ _) _, _ | fork (fork _ _) _, _, fork (fork _ _) _, _ => rfl

theorem isKLit_cases (t : Tree) : isKLit t = false ∨ ∃ w, t = fork leaf w := by
  match t with
  | leaf | stem _ | fork (stem _) _ | fork (fork _ _) _ => exact .inl rfl
  | fork leaf w => exact .inr ⟨w, rfl⟩

theorem kc_of_false {x : Tree} (h : isKLit x = false) (n : Nat) : kc x n = n := by
  simp [kc, h]

/-! ## Advancing -/

theorem mAdvance_done (v : Tree) : ∀ n, mAdvance (.done v) n = .done v
  | 0 => rfl
  | _ + 1 => rfl

theorem mAdvance_succ (m : Machine) (n : Nat) : mAdvance m (n + 1) = mAdvance (mStep m) n := by
  match m with
  | .done v => simp only [mAdvance, mFinished, ite_true, mStep_done, mAdvance_done]
  | .run _ _ _ => simp [mAdvance, mFinished]

theorem mAdvance_add (m : Machine) (a b : Nat) : mAdvance m (a + b) = mAdvance (mAdvance m a) b := by
  induction a generalizing m with
  | zero => simp [mAdvance]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, mAdvance_succ, mAdvance_succ, ih]

theorem mAdvance_congr {m m' : Machine} (h : mSettle m = mSettle m') :
    ∀ n, mSettle (mAdvance m n) = mSettle (mAdvance m' n)
  | 0 => h
  | n + 1 => by
    rw [mAdvance_succ, mAdvance_succ]
    show mSettle (mAdvance (mDispatch (mSettle m)) n) = mSettle (mAdvance (mDispatch (mSettle m')) n)
    rw [h]

/-- `m` reaches `m'` in exactly `n` steps, up to free settling, and is not
finished, even after settling, at any earlier step. -/
def MReach (m : Machine) (n : Nat) (m' : Machine) : Prop :=
  mSettle (mAdvance m n) = mSettle m' ∧ ∀ j < n, ∀ v, mSettle (mAdvance m j) ≠ .done v

theorem MReach.of_settle {m m' : Machine} (h : mSettle m = mSettle m') : MReach m 0 m' :=
  ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem MReach.refl (m : Machine) : MReach m 0 m := .of_settle rfl

/-- One counted step from a state that is not finished after settling. -/
theorem MReach.step {m : Machine} (h : ∀ v, mSettle m ≠ .done v) : MReach m 1 (mStep m) := by
  refine ⟨by rw [mAdvance_succ]; rfl, fun j hj v => ?_⟩
  obtain rfl : j = 0 := by omega
  exact h v

theorem MReach.trans {m m' m'' : Machine} {a b : Nat} (h1 : MReach m a m') (h2 : MReach m' b m'') :
    MReach m (a + b) m'' := by
  refine ⟨?_, fun j hj v => ?_⟩
  · rw [mAdvance_add, mAdvance_congr h1.1, h2.1]
  · by_cases hja : j < a
    · exact h1.2 j hja v
    · obtain ⟨i, rfl⟩ : ∃ i, j = a + i := ⟨j - a, by omega⟩
      rw [mAdvance_add, mAdvance_congr h1.1]
      exact h2.2 i (by omega) v

theorem MReach.settle_right {m m' m'' : Machine} {n : Nat} (h : MReach m n m')
    (e : mSettle m' = mSettle m'') : MReach m n m'' := ⟨h.1.trans e, h.2⟩

theorem MReach.eq_right {m m' m'' : Machine} {n : Nat} (h : MReach m n m') (e : m' = m'') :
    MReach m n m'' := e ▸ h

theorem MReach.cast {m m' : Machine} {n n' : Nat} (h : MReach m n m') (e : n = n') :
    MReach m n' m' := e ▸ h

/-- One dispatch on a fork head. -/
theorem MReach.fork (a b x : Tree) (st : List MFrame) :
    MReach (.run (Tree.fork a b) x st) 1 (mDispatch (.run (Tree.fork a b) x st)) :=
  MReach.step (m := .run (Tree.fork a b) x st) (fun v h => by rw [mSettle_fork] at h; cases h)

/-- **The identity passes its argument through in one dispatch.** disp compiles
the identity to the triage `△ (△ △ △) △`; on any argument it takes one
dispatch and then only builds (free settling): `△` answers `△`, `△ u` runs
`△ u`, `△ u v` runs `(△ u) v`. So it reaches the delivery of the argument
itself, up to settling, at count one for every tree. -/
theorem MReach.ident (x : Tree) (st : List MFrame) :
    MReach (.run (Tree.fork (Tree.fork leaf leaf) leaf) x st) 1 (mDeliver x st) := by
  refine (MReach.fork (Tree.fork leaf leaf) leaf x st).settle_right ?_
  cases x with
  | leaf => rfl
  | stem u => exact mSettle_leaf u st
  | fork u v =>
    show mSettle (.run leaf u (.to v :: st)) = _
    rw [mSettle_leaf]
    exact mSettle_stem u v st

/-- A state that reaches another finishes where that one does. -/
theorem MReach.done_of {m m' : Machine} {n N : Nat} {R : Tree} (h : MReach m n m')
    (hN : mSettle (mAdvance m N) = .done R) : n ≤ N ∧ mSettle (mAdvance m' (N - n)) = .done R := by
  have hle : n ≤ N := by
    rcases Nat.lt_or_ge N n with hc | hc
    · exact absurd hN (h.2 N hc R)
    · exact hc
  refine ⟨hle, ?_⟩
  rw [← mAdvance_congr h.1, ← mAdvance_add, show n + (N - n) = N by omega, hN]

/-! ## The machine computes disp's evaluator, at its count -/

/-- The first branch of an S step: with the `kc` shortcut when it is written
`△ △ v`, the S frame receives `c x` after `kc c n + 1` steps. -/
theorem reach_s_first {c b x cx : Tree} {n : Nat} (h : EvalDisp c x cx n)
    (ih : ∀ st, MReach (.run c x st) n (mDeliver cx st)) (st : List MFrame) :
    MReach (.run (fork (stem c) b) x st) (kc c n + 1) (mDeliver cx (.s b x :: st)) := by
  rcases isKLit_cases c with hc | ⟨v, rfl⟩
  · rw [kc_of_false hc, Nat.add_comm]
    have := MReach.fork (stem c) b x st
    rw [dispatch_nkc hc] at this
    exact this.trans (ih _)
  · cases h
    have := MReach.fork (stem (fork leaf cx)) b x st
    rw [dispatch_kc] at this
    simpa [kc, isKLit] using this

/-- **Every disp run is a machine run at its count**, under any stack: the
machine on `f x` delivers `r` after exactly `k` steps. -/
theorem EvalDisp.reach {f x r : Tree} {k : Nat} (h : EvalDisp f x r k) :
    ∀ st, MReach (.run f x st) k (mDeliver r st) := by
  induction h with
  | leaf z => intro st; exact .of_settle (mSettle_leaf z st)
  | stem u z => intro st; exact .of_settle (mSettle_stem u z st)
  | k y z => intro st; exact MReach.fork .leaf y z st
  | @sk c b z w n h1 ih =>
    intro st
    exact (reach_s_first h1 ih st).eq_right (deliver_s_k w b z st)
  | @s c b z cz bz r n1 n2 n3 h1 hne h2 _ ih1 ih2 ih3 =>
    intro st
    have hcz : isKLit cz = false := by
      rcases isKLit_cases cz with h | ⟨w, rfl⟩
      · exact h
      · exact absurd rfl (hne w)
    have first := reach_s_first h1 ih1 st (b := b)
    rcases isKLit_cases b with hb | ⟨u, rfl⟩
    · rw [deliver_s_bnk hcz hb] at first
      have h2' : MReach _ n2 (.run cz bz st) := ih2 (.res cz :: st)
      have := (first.trans h2').trans (ih3 st)
      rw [kc_of_false hb]
      exact this.cast (by omega)
    · cases h2
      rw [deliver_s_bk hcz] at first
      have := first.trans (ih3 st)
      exact this.cast (by simp [kc, isKLit]; omega)
  | tleaf w a y => intro st; exact MReach.fork (.fork w a) y .leaf st
  | @tstem w a y u r n _ ih =>
    intro st
    exact ((MReach.fork (.fork w a) y (.stem u) st).trans (ih st)).cast (by omega)
  | @tfork w a y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro st
    have h1' : MReach _ n1 (.run yu v st) := ih1 (.to v :: st)
    have := ((MReach.fork (.fork w a) y (.fork u v) st).trans h1').trans (ih2 st)
    exact this.cast (by omega)

/-- The S tail, backwards: a delivery of `cx` into `fr_s b x` that finishes is
the K-discard, the C fast-path followed by a run, or the second branch and a
run. -/
theorem tail_back {j : Nat}
    (ih : ∀ i < j, ∀ f x st R, mSettle (mAdvance (.run f x st) i) = .done R →
      ∃ r k, EvalDisp f x r k ∧ k ≤ i ∧ mSettle (mAdvance (mDeliver r st) (i - k)) = .done R)
    {i : Nat} (hi : i < j) {cx b x R : Tree} {st : List MFrame}
    (h : mSettle (mAdvance (mDeliver cx (.s b x :: st)) i) = .done R) :
    (∃ w, cx = fork leaf w ∧ mSettle (mAdvance (mDeliver w st) i) = .done R) ∨
    (isKLit cx = false ∧ ∃ bx r n2 n3, EvalDisp b x bx n2 ∧ EvalDisp cx bx r n3 ∧
      kc b n2 + n3 ≤ i ∧ mSettle (mAdvance (mDeliver r st) (i - (kc b n2 + n3))) = .done R) := by
  rcases isKLit_cases cx with hcx | ⟨w, rfl⟩
  · right
    refine ⟨hcx, ?_⟩
    rcases isKLit_cases b with hb | ⟨u, rfl⟩
    · rw [deliver_s_bnk hcx hb] at h
      obtain ⟨bx, n2, h2, hn2, h'⟩ := ih i hi _ _ _ _ h
      obtain ⟨r, n3, h3, hn3, h''⟩ := ih (i - n2) (by omega) _ _ _ _ h'
      refine ⟨bx, r, n2, n3, h2, h3, by rw [kc_of_false hb]; omega, ?_⟩
      rw [kc_of_false hb, show i - (n2 + n3) = i - n2 - n3 by omega]
      exact h''
    · rw [deliver_s_bk hcx] at h
      obtain ⟨r, n3, h3, hn3, h'⟩ := ih i hi _ _ _ _ h
      exact ⟨u, r, 1, n3, .k u x, h3, by simp [kc, isKLit]; omega, by simpa [kc, isKLit] using h'⟩
  · exact .inl ⟨w, rfl, h⟩

/-- **A machine run that finishes is a disp run**, at a count no larger than
the steps taken, after which the value is delivered. -/
theorem reach_back : ∀ j f x st R, mSettle (mAdvance (.run f x st) j) = .done R →
    ∃ r k, EvalDisp f x r k ∧ k ≤ j ∧ mSettle (mAdvance (mDeliver r st) (j - k)) = .done R := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro f x st R h
    match f with
    | leaf =>
      refine ⟨_, 0, .leaf x, Nat.zero_le _, ?_⟩
      rw [Nat.sub_zero, ← h]
      exact (mAdvance_congr (mSettle_leaf x st) j).symm
    | stem u =>
      refine ⟨_, 0, .stem u x, Nat.zero_le _, ?_⟩
      rw [Nat.sub_zero, ← h]
      exact (mAdvance_congr (mSettle_stem u x st) j).symm
    | fork a b =>
      match j with
      | 0 => simp [mAdvance, mSettle_fork] at h
      | j' + 1 =>
        rw [mAdvance_succ, mStep_fork] at h
        match a with
        | leaf => exact ⟨b, 1, .k b x, by omega, h⟩
        | stem c =>
          -- the first branch: read off, or run under the S frame
          have first : ∃ cx k1, EvalDisp c x cx k1 ∧ kc c k1 ≤ j' ∧
              mSettle (mAdvance (mDeliver cx (.s b x :: st)) (j' - kc c k1)) = .done R := by
            rcases isKLit_cases c with hc | ⟨v, rfl⟩
            · rw [dispatch_nkc hc] at h
              obtain ⟨cx, k1, h1, hk1, h'⟩ := ih j' (by omega) _ _ _ _ h
              exact ⟨cx, k1, h1, by rw [kc_of_false hc]; exact hk1, by rw [kc_of_false hc]; exact h'⟩
            · rw [dispatch_kc] at h
              exact ⟨v, 1, .k v x, by simp [kc, isKLit], by simpa [kc, isKLit] using h⟩
          obtain ⟨cx, k1, h1, hk1, h'⟩ := first
          rcases tail_back ih (by omega) h' with ⟨w, rfl, h''⟩ | ⟨hcx, bx, r, n2, n3, h2, h3, hk, h''⟩
          · exact ⟨w, kc c k1 + 1, .sk h1, by omega, by
              rw [show j' + 1 - (kc c k1 + 1) = j' - kc c k1 by omega]; exact h''⟩
          · refine ⟨r, kc c k1 + kc b n2 + n3 + 1,
              .s h1 (fun w e => by rw [e] at hcx; simp [isKLit] at hcx) h2 h3, by omega, ?_⟩
            rw [show j' + 1 - (kc c k1 + kc b n2 + n3 + 1) = j' - kc c k1 - (kc b n2 + n3) by omega]
            exact h''
        | fork w a2 =>
          match x with
          | leaf => exact ⟨w, 1, .tleaf w a2 b, by omega, h⟩
          | stem u =>
            obtain ⟨r, k, h1, hk, h'⟩ := ih j' (by omega) _ _ _ _ h
            exact ⟨r, k + 1, .tstem h1, by omega, by
              rw [show j' + 1 - (k + 1) = j' - k by omega]; exact h'⟩
          | fork u v =>
            obtain ⟨yu, k1, h1, hk1, h'⟩ := ih j' (by omega) _ _ _ _ h
            obtain ⟨r, k2, h2, hk2, h''⟩ := ih (j' - k1) (by omega) _ _ _ _ h'
            exact ⟨r, k1 + k2 + 1, .tfork h1 h2, by omega, by
              rw [show j' + 1 - (k1 + k2 + 1) = j' - k1 - k2 by omega]; exact h''⟩

/-- **The machine computes disp's evaluator at its count.** `EvalDisp f x r k`
holds exactly when the machine started on `f x` is, after settling, `Done r`
after `k` steps and not finished at any earlier step. -/
theorem evalDisp_iff_reach {f x r : Tree} {k : Nat} :
    EvalDisp f x r k ↔ MReach (mStart f x) k (.done r) := by
  constructor
  · intro h; exact h.reach []
  · intro h
    obtain ⟨r', k', h', hk', e⟩ := reach_back k f x [] r (h.1.trans (mSettle_done r))
    simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
    subst e
    rcases Nat.lt_or_ge k' k with hlt | hge
    · exact absurd ((h'.reach []).1.trans (mSettle_done _)) (h.2 k' hlt r')
    · rw [show k = k' by omega]; exact h'

/-- **`m_advance` finishes exactly when disp's evaluator does**, with the same
answer. -/
theorem machine_iff {f x r : Tree} : (∃ n, mAdvance (mStart f x) n = .done r) ↔ ∃ k, EvalDisp f x r k := by
  constructor
  · rintro ⟨n, hn⟩
    have h : mSettle (mAdvance (mStart f x) n) = .done r := by rw [hn]; rfl
    obtain ⟨r', k, h', _, e⟩ := reach_back n f x [] r h
    simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
    exact ⟨k, e ▸ h'⟩
  · rintro ⟨k, h⟩
    refine ⟨k + 1, ?_⟩
    rw [mAdvance_add, mAdvance_succ]
    show mDispatch (mSettle (mAdvance (mStart f x) k)) = _
    have hr : MReach (mStart f x) k (.done r) := h.reach []
    rw [hr.1]
    rfl

/-- **The count is disp's.** For `EvalDisp f x r k`, `m_advance` has finished
with `r` after `k + 1` steps, and has not finished after fewer than `k`. -/
theorem machine_count {f x r : Tree} {k : Nat} (h : EvalDisp f x r k) :
    mAdvance (mStart f x) (k + 1) = .done r ∧ ∀ j < k, mFinished (mAdvance (mStart f x) j) = false := by
  have hr : MReach (mStart f x) k (.done r) := h.reach []
  refine ⟨?_, fun j hj => ?_⟩
  · rw [mAdvance_add, mAdvance_succ]
    show mDispatch (mSettle (mAdvance (mStart f x) k)) = _
    rw [hr.1]
    rfl
  · cases e : mAdvance (mStart f x) j with
    | done v => exact absurd (by rw [e]; rfl) (hr.2 j hj v)
    | run _ _ _ => rfl

/-- `f`, compiled here by `Expr.lam`, on `zero` answers `2` in four steps, by
`runDisp` and by the machine. -/
theorem machine_twoT :
    runDisp 20 twoT leaf = some (twoD, 4) ∧ mAdvance (mStart twoT leaf) 5 = .done twoD ∧
    mFinished (mAdvance (mStart twoT leaf) 3) = false := by
  refine ⟨by decide, by decide, by decide⟩

end Tree
end TreeCalculus
