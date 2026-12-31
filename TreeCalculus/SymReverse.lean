/-
# The symbolic machine, backwards: the run lemma as a two-way correspondence

`SymMachine` proves the run lemma forwards: each symbolic step is matched by
every instance's concrete steps (`Sim`). disp's plan (STREAM_TYPES_PLAN,
Part 3) states it as a bisimulation, with "instantiate the symbols" as the
relation, and that is what a checker leans on when it reads a verdict off a
symbolic run: not only that the symbolic run stands for each instance, but that
it cannot be ahead of or behind the concrete run in a way that changes the
answer, and that it does not stall where the concrete run goes on. Here the
reverse direction is proved, and with the forward one it makes a stuttering
two-way correspondence, up to `Need` and `Stuck`, for a given filling and
given answers of the calls. It is a conditional correspondence, not a
bisimulation: its symbolic clauses and its lag-zero backward clause assume
the calls are answered (`Answers`), and no restricted transition system is
defined in which both directions are proved. A symbolic step that makes a
call whose concrete evaluation diverges has no concrete counterpart, and with
answers that are not disp's the two sides need not match. The concrete machine is deterministic,
so the reverse half is about the symbolic side's pace: a symbolic step either
does what the concrete machine does (a dispatch, or a call taken whole and
answered by `φ`), or costs nothing and lands strictly lighter (`weight`, the
settling fuel), or stops where the concrete machine stands, at `Need` (and the
instance then picks exactly one branch) or `Stuck` (on a function symbol, a
call answer or a quotient symbol, at a shape position). Since a step costing nothing is lighter and
a dispatch adds at most four, a symbolic run that is still going after `n`
steps has counted at least `(n - m.weight) / 5` dispatches; the instance pays
for each. So when the instance finishes within `N` steps, fuel above
`m.weight + 5 N` ends the symbolic run at `Done` (with the instance's answer),
`Need` or `Stuck`; and if every typed instance finishes within the same bound
`N`, the search, resumed branch by branch with the budget carried down, never
runs out of fuel in any branch (`everyLeaf_noFuel`).

The relation is indexed by a lag: `Lag σ φ m M j` says the concrete state `M`
reaches the instance of `m` in exactly `j` steps and is not finished before.
At lag `0` it is the plan's relation, the instance up to free settling. A
positive lag is a dispatch or a call in flight: the symbolic machine took it
whole, the concrete machine is still taking it. The brief asked for completeness
with fuel at least the concrete count `N`; that is false (`fuel_count_not_enough`:
disp's identity answers in one step and its symbolic run needs two), and the
bound proved is `m.weight + 5 N`, which is `5 N + 2` for a claim.

**The normalizer clause and quotient codes are covered.** The dispatch first
tries the normalizer clause (`nfCall`): a declared normalizer applied to a value
without a shape is a call, leaving the neutral `nf x`. It is one more live step
that counts no dispatch and lands one lighter (`sDispatch_weight`), is never
stuck (`sDispatch_stuck`), and is taken whole like every call: its concrete
counterpart is disp's evaluation of the normalizer on the instance, paid by
`charges` and answered by `φ`. So `smStep_weight`, `smStep_stuck` and
`smStep_reverse` cover it, and every result below holds with it. A quotient
code `quot base nf` has no split table and its symbols are not callable by
the machine, so a quotient
symbol where a shape is read is stuck (`smStep_stuck_quot`): `Stuck` names a
function symbol, a call answer or a quotient symbol (`StuckV`), where before
quotients it named only the first two (`callable`); `StuckOK`, `smStep_reverse`,
`smRun_reverse` and `lag_reverse` say `StuckV` where they said `callable`.

**The K split is covered.** A function symbol at the K-discard test with a
second branch not written `△ △ u` is now needed (`SymMachine.sDiscard_ksplit`),
and the search splits it by `Code.alts` (`△ △ w | nk f`). So a `Need` names a
symbol with a split table or a function symbol (`Code.hasAlts`), and the
search tree's levels split by `Code.alts`: `smStep_reverse`, `smRun_reverse`
and `lag_reverse` say `s.1.hasAlts = true` where they said
`s.1.splits = true`, and `need_branch`, `smStep_reverse`, `lag_split`,
`leafStep`, `branch_budget` and `search_path` say `s.1.alts` where they said
`s.1.table` (the same alternatives at every code but an arrow).

* `smStep_weight`, `smRun_weight`   **a step's weight**: a live step counts at most one
                                    dispatch and lands at most four heavier, strictly lighter
                                    when it counts none; a stopping step counts nothing and
                                    holds no heavier a state
* `StuckV`, `StuckOK`, `smStep_stuck`, `smRun_stuck`   **`Stuck` names an opaque value**: a
                                    function symbol, a call answer or a quotient symbol (no shape,
                                    no split table), met where a shape is read and no call is made
* `smStep_stuck_quot`               a quotient symbol applied as a head is stuck and is not
                                    callable by the symbolic machine
* `MReach.pred`, `MReach.zero_of_done`, `settle_done_mono`   the concrete side: a reach of
                                    `j + 1` steps starts with `m_step`; a finished state
                                    reaches only in zero steps; finished stays finished
* `smRun_fuel`                      **fuel suffices**: if an instance finishes within `N`
                                    steps, fuel above `m.weight + 5 N` does not run out; the
                                    calls are answered and the symbolic count plus their
                                    charges is at most `N`
* `smRun_reverse`                   **the reverse of a run**: it ends at `Done v` with
                                    `inst v` the instance's answer, at `Need` on a symbol with a
                                    table or a function symbol, or `Stuck` on an opaque value,
                                    the instance reaching
                                    the stopping state's instance at the symbolic cost
* `smRun_done_iff`, `smRun_evalDisp_iff`, `smRun_done_truthful`   **agreement**: given
                                    answers, a symbolic `Done v` at count `k` is the instance's
                                    only answer, finished exactly from step `k + charges`, and
                                    `EvalDisp` holds of `inst v` at that count and nothing else;
                                    with disp's answers, either that, or a call diverges and so
                                    does the instance
* `need_branch`, `smStep_reverse`   **the reverse simulation, per step**: a live step is
                                    free and lighter, or its first concrete step is the
                                    instance's `m_step`, which reaches the next instance in the
                                    rest of the cost; a `Need` is matched where it stops and the
                                    instance follows exactly one branch; a `Stuck` likewise
* `Lag`, `Bisim`, `lag_bisim`       **the run lemma both ways**: "instantiate the symbols",
                                    with its lag, is a stuttering correspondence between the two
                                    machines up to `Need` and `Stuck`, for every filling and given
                                    answers of the calls (a conditional correspondence, not a
                                    bisimulation)
* `lag_back`                        **the backward half at a concrete step**: the symbolic side
                                    stops where the concrete side stands, or steps free and
                                    lighter, or steps so that `m_step` of the concrete side is
                                    related to its successor
* `lag_split`, `lag_reverse`        a split keeps the relation, by exactly one branch; a related
                                    pair whose concrete side finishes is matched to the end
* `Leaf`, `EveryLeaf`, `everyLeaf_table`   the search tree's leaves, and no `Need` without
                                    alternatives (`Code.alts`)
* `branch_carry`, `branch_budget`, `everyLeaf_noFuel`   **no branch runs out of fuel**: if
                                    every typed instance finishes within `B` steps, fuel above
                                    `m.weight + 5 B` ends every branch at `Done`, `Stuck` or the
                                    depth bound
* `Path`, `search_path`             **each finishing typed instance follows one path** of the
                                    search tree, choosing one alternative at each `Need`, and a
                                    path that ends at `Done v` has the instance's answer as the
                                    branch filling's instance of `v`
* `everyLeaf_done`, `smSearch_of_leaves`, `checkClaim_noFuel`, `checkClaim_complete`
                                    **completeness relative to fuel**: with that fuel, if no
                                    branch is stuck or out of depth, every branch reaches
                                    `Done`; if the check accepts each `Done` value, the search
                                    proves the claim
* `fuel_count_not_enough`, `fuel_calls`   fuel equal to the concrete count is not enough: the
                                    identity on a symbol, and a call, which counts no dispatch

Not proved here. The depth is not bounded: "the depth exceeds the number of
`Need`s along every path" is a hypothesis on the search tree (no leaf out of
depth), not a quantity computed from `N`; a `Tree` symbol can be split again at
each child, and how many splits a run of `N` steps can make is not proved
here (see `SymProgress` for both). Nor is "never stuck" derived from anything: it is a hypothesis, and a
run that meets a function value or a quotient symbol at a shape position is
stuck whatever its instances do. The bound `m.weight + 5 N` is sufficient, not tight. The
reverse simulation holds per filling and per answers of the step's calls; with
a call that diverges there is no concrete counterpart of the symbolic step
(the instance diverges inside the call, `smRun_done_truthful`). Completeness
of `Proved` relative to a property is not proved and is false for a
syntactic check: the check must accept each `Done` value (`smSearch_of_leaves`),
and a check may reject a value all of whose instances have the property. The
hypotheses of `checkClaim_complete`: once the concrete bound and the fuel
inequality exclude leaves where fuel runs out, its hypotheses that every leaf
is accepted and none is stuck or out of depth are together equivalent to the
search returning `Proved`; what the theorem adds is that exclusion. Nothing here says a ground counterexample is
found (`Refuted` needs a ground input). That a stuck state's instance really
depends on the function's shape is not proved (see `head_reads_encoding` and
`kdiscard_inspects` for the head and the K-discard).
-/
import TreeCalculus.SymSearch

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## Weights: the symbolic machine never stutters for long -/

theorem sTail_machine_weight (v b x : Val) (rest : List SFrame) :
    (sTail v b x rest (.ret v (.s b x :: rest))).1.machine.weight ≤ sStackW rest + 5 := by
  unfold sTail
  split
  · simp [Outcome.machine, SMachine.weight]
  · simp [Outcome.machine, SMachine.weight, sStackW, SFrame.w]; omega
  · split
    · simp [Outcome.machine, SMachine.weight]
    · rw [Outcome.ofBlk_machine]; simp [SMachine.weight, sStackW, SFrame.w]; omega

theorem sDiscard_machine_weight (v b x : Val) (rest : List SFrame) (bl : Blk) :
    (sDiscard v b rest bl (.ret v (.s b x :: rest))).1.machine.weight ≤ sStackW rest + 5 := by
  unfold sDiscard
  split
  · split
    · simp [Outcome.machine, SMachine.weight]
    · rw [Outcome.ofBlk_machine]; simp [SMachine.weight, sStackW, SFrame.w]; omega
  · split
    · split
      · simp [Outcome.machine, SMachine.weight, sStackW, SFrame.w]; omega
      · rw [Outcome.ofBlk_machine]; simp [SMachine.weight, sStackW, SFrame.w]; omega
    · rw [Outcome.ofBlk_machine]; simp [SMachine.weight, sStackW, SFrame.w]; omega

/-- A delivery, however it ends, holds a state no heavier than the pending one. -/
theorem sDeliver_machine_weight : ∀ (st : List SFrame) (v : Val),
    (sDeliver v st).1.machine.weight ≤ sStackW st + 1
  | [], _ => by simp [sDeliver, Outcome.machine, SMachine.weight]
  | .to _ :: _, _ => by simp [sDeliver, Outcome.machine, SMachine.weight, sStackW, SFrame.w]; omega
  | .res _ :: _, _ => by simp [sDeliver, Outcome.machine, SMachine.weight, sStackW, SFrame.w]; omega
  | .s b x :: rest, v => by
    simp only [sDeliver, sStackW, SFrame.w]
    split
    · have := sDeliver_machine_weight rest ‹_›; omega
    · have := sTail_machine_weight v b x rest; omega
    · have := sDiscard_machine_weight v b x rest ‹_›; omega

/-- Settling, however it ends, holds a state no heavier than where it began. -/
theorem sSettleF_machine_weight : ∀ (n : Nat) (m : SMachine), (sSettleF n m).1.machine.weight ≤ m.weight
  | 0, _ => Nat.le_refl _
  | _ + 1, .done _ => Nat.le_refl _
  | n + 1, .ret v st => by
    have h1 := sDeliver_machine_weight st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' =>
      have := sSettleF_machine_weight n m'
      simp only [Outcome.machine] at h1
      show (sSettleF n m').1.machine.weight ≤ sStackW st + 1
      omega
    | need s m' => simpa [SMachine.weight] using h1
    | stuck w m' => simpa [SMachine.weight] using h1
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · have := sSettleF_machine_weight n (.ret (mkStem x) st)
      simp only [SMachine.weight] at this ⊢; omega
    · rename_i u _
      have := sSettleF_machine_weight n (.ret (mkFork u x) st)
      simp only [SMachine.weight] at this ⊢; omega
    · exact Nat.le_refl _

theorem Outcome.ofBlk_ne_live (b : Blk) (m m' : SMachine) : Outcome.ofBlk b m ≠ .live m' := by
  cases b <;> simp [Outcome.ofBlk]

/-- The rules of a dispatch either go on, at most one count, to a state at most
four heavier (and strictly lighter when they count nothing), or block where
they stand without counting. -/
theorem sDispatchR_weight (f x : Val) (st : List SFrame)
    (hs : ∀ a, view f ≠ some .leaf ∧ view f ≠ some (.stem a)) :
    (∃ m', (sDispatchR f x st).out = .live m' ∧ (sDispatchR f x st).steps ≤ 1 ∧
      m'.weight + 1 ≤ sStackW st + 2 + 5 * (sDispatchR f x st).steps) ∨
    ((sDispatchR f x st).steps = 0 ∧ (sDispatchR f x st).out.machine = .run f x st ∧
      ∀ m', (sDispatchR f x st).out ≠ .live m') := by
  unfold sDispatchR
  split
  · split
    · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight]⟩
    · right; exact ⟨rfl, Outcome.ofBlk_machine _ _, Outcome.ofBlk_ne_live _ _⟩
  · split
    · right; exact ⟨rfl, Outcome.ofBlk_machine _ _, Outcome.ofBlk_ne_live _ _⟩
    · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight] <;> omega⟩
    · split
      · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight, sStackW, SFrame.w] <;> omega⟩
      · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight, sStackW, SFrame.w] <;> omega⟩
      · split
        · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight, sStackW, SFrame.w] <;> omega⟩
        · right; exact ⟨rfl, Outcome.ofBlk_machine _ _, Outcome.ofBlk_ne_live _ _⟩
    · split
      · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight] <;> omega⟩
      · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight] <;> omega⟩
      · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight, sStackW, SFrame.w] <;> omega⟩
      · split
        · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight] <;> omega⟩
        · right; exact ⟨rfl, Outcome.ofBlk_machine _ _, Outcome.ofBlk_ne_live _ _⟩
  · rename_i sh hn hf
    exfalso
    cases sh with
    | leaf => exact (hs (.known .leaf)).1 hf
    | stem a => exact (hs a).2 hf
    | fork a b => exact hn a b rfl

/-- A dispatch either goes on, at most one count, to a state at most four
heavier (and strictly lighter when it counts nothing), or blocks where it
stands without counting. The normalizer clause is a call: it counts nothing
and lands on the pending answer, one lighter. -/
theorem sDispatch_weight (f x : Val) (st : List SFrame)
    (hs : ∀ a, view f ≠ some .leaf ∧ view f ≠ some (.stem a)) :
    (∃ m', (sDispatch f x st).out = .live m' ∧ (sDispatch f x st).steps ≤ 1 ∧
      m'.weight + 1 ≤ sStackW st + 2 + 5 * (sDispatch f x st).steps) ∨
    ((sDispatch f x st).steps = 0 ∧ (sDispatch f x st).out.machine = .run f x st ∧
      ∀ m', (sDispatch f x st).out ≠ .live m') := by
  unfold sDispatch
  split
  · left; exact ⟨_, rfl, by simp, by simp [SMachine.weight]⟩
  · exact sDispatchR_weight f x st hs

theorem weight_pos {m : SMachine} (hm : ∀ v, m ≠ .done v) : 1 ≤ m.weight := by
  cases m with
  | done v => exact absurd rfl (hm v)
  | run => simp [SMachine.weight]
  | ret => simp [SMachine.weight]

/-- **A step's weight.** A live step counts at most one dispatch and lands at
most four heavier, and strictly lighter when it counts none; a step that stops
counts nothing and holds a state no heavier than where it began. -/
theorem smStep_weight {m : SMachine} (hm : ∀ v, m ≠ .done v) :
    (∃ m', (smStep m).out = .live m' ∧ (smStep m).steps ≤ 1 ∧
      m'.weight + 1 ≤ m.weight + 5 * (smStep m).steps) ∨
    ((smStep m).steps = 0 ∧ (smStep m).out.machine.weight ≤ m.weight ∧
      ∀ m', (smStep m).out ≠ .live m') := by
  have hw : (sSettle m).1.machine.weight ≤ m.weight := sSettleF_machine_weight _ m
  have hset : ∀ m', (sSettle m).1 = .live m' → m'.Settled := fun _ h => sSettle_settled m h
  have hpos := weight_pos hm
  unfold smStep
  split
  · rename_i f x st cs e
    rw [e] at hw hset
    have hs := hset _ rfl
    have hw' : sStackW st + 2 ≤ m.weight := hw
    show (∃ m', (sDispatch f x st).out = .live m' ∧ (sDispatch f x st).steps ≤ 1 ∧
        m'.weight + 1 ≤ m.weight + 5 * (sDispatch f x st).steps) ∨
      ((sDispatch f x st).steps = 0 ∧ (sDispatch f x st).out.machine.weight ≤ m.weight ∧
        ∀ m', (sDispatch f x st).out ≠ .live m')
    rcases sDispatch_weight f x st hs with ⟨m', h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨m', h1, h2, by omega⟩
    · right
      refine ⟨h1, ?_, h3⟩
      show (sDispatch f x st).out.machine.weight ≤ _
      rw [h2]; show sStackW st + 2 ≤ _; omega
  · rename_i o cs hne e
    rw [e] at hw hset
    cases o with
    | live m' =>
      cases m' with
      | done v => left; exact ⟨_, rfl, Nat.zero_le _, by show 0 + 1 ≤ _; omega⟩
      | run f x st => exact absurd rfl (hne f x st)
      | ret v st => exact absurd (hset _ rfl) id
    | need s m' => right; exact ⟨rfl, hw, fun _ h => by cases h⟩
    | stuck w m' => right; exact ⟨rfl, hw, fun _ h => by cases h⟩

/-! ## Runs, one step at a time -/

theorem smRun_succ_live {n : Nat} {m m' : SMachine} {d : Nat} {cs : List SCall}
    (hm : ∀ v, m ≠ .done v) (h : smStep m = ⟨.live m', d, cs⟩) :
    smRun (n + 1) m = ⟨(smRun n m').out, d + (smRun n m').steps, cs ++ (smRun n m').calls⟩ := by
  cases m with
  | done v => exact absurd rfl (hm v)
  | run f x st => simp only [smRun, h]
  | ret v st => simp only [smRun, h]

theorem smRun_succ_stop {n : Nat} {m : SMachine} {o : Outcome} {d : Nat} {cs : List SCall}
    (hm : ∀ v, m ≠ .done v) (h : smStep m = ⟨o, d, cs⟩) (ho : ∀ m', o ≠ .live m') :
    smRun (n + 1) m = ⟨o, d, cs⟩ := by
  cases o with
  | live m' => exact absurd rfl (ho m')
  | need s m' =>
    cases m with
    | done v => exact absurd rfl (hm v)
    | run f x st => simp only [smRun, h]
    | ret v st => simp only [smRun, h]
  | stuck w m' =>
    cases m with
    | done v => exact absurd rfl (hm v)
    | run f x st => simp only [smRun, h]
    | ret v st => simp only [smRun, h]

/-- **A run's weight.** Where a run stops is at most five per counted dispatch
heavier than where it began; and a run that is still going after `n` steps,
not finished, has paid for each of them: its weight plus `n` is at most the
start's plus five per dispatch. So a run counting `k` dispatches from `m`
ends, or stops, within `m.weight + 5k` steps. -/
theorem smRun_weight : ∀ (n : Nat) (m : SMachine),
    (smRun n m).out.machine.weight ≤ m.weight + 5 * (smRun n m).steps ∧
    ∀ m', (smRun n m).out = .live m' → (∀ v, m' ≠ .done v) →
      m'.weight + n ≤ m.weight + 5 * (smRun n m).steps
  | 0, m => ⟨by simp [smRun, Outcome.machine], fun m' h _ => by
      simp only [smRun, Outcome.live.injEq] at h; subst h; simp [smRun]⟩
  | n + 1, m => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      refine ⟨by simp [smRun, Outcome.machine, SMachine.weight], fun m' h hm' => ?_⟩
      simp only [smRun, Outcome.live.injEq] at h
      exact absurd h.symm (hm' v)
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      have hw := smStep_weight hm
      rcases e : smStep m with ⟨o, d, cs⟩
      rw [e] at hw
      simp only at hw
      rcases hw with ⟨m1, h1, _, h3⟩ | ⟨h1, h2, h3⟩
      · subst h1
        rw [smRun_succ_live hm e]
        obtain ⟨ih1, ih2⟩ := smRun_weight n m1
        refine ⟨by simp only; omega, fun m' h hm' => ?_⟩
        have := ih2 m' h hm'
        simp only
        omega
      · rw [smRun_succ_stop hm e h3]
        refine ⟨by simp only at h2 ⊢; omega, fun m' h _ => absurd h (h3 m')⟩

/-! ## Stuck: an opaque value at a shape position -/

/-- A value a step can be stuck on: a value without a shape and without a
split table, so a function symbol or a call answer (`callable`), or a symbol of
a quotient code. -/
def StuckV (u : Val) : Prop := callable u = true ∨ ∃ b nf n, u = .sym (.quot b nf) n

/-- Why a step is stuck, as `Stuck` reports it: a value without a shape and
without a split table (`StuckV`). -/
def StuckOK : Outcome → Prop
  | .stuck w _ => ∃ u, w = .opaque u ∧ StuckV u
  | _ => True

theorem block_stuck {v : Val} (hv : view v = none) {w : Why} (h : block v = .stuck w) :
    w = .opaque v ∧ StuckV v := by
  cases v with
  | sym c n =>
    simp only [block] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Blk.stuck.injEq] at h
      refine ⟨h.symm, ?_⟩
      cases c with
      | arr _ _ => exact .inl rfl
      | quot b nf => exact .inr ⟨b, nf, n, rfl⟩
      | _ => simp [Code.splits] at hc
  | app f a => simp only [block, Blk.stuck.injEq] at h; exact ⟨h.symm, .inl rfl⟩
  | nk f => simp only [block, Blk.stuck.injEq] at h; exact ⟨h.symm, .inl rfl⟩
  | known t => cases t <;> simp [view] at hv
  | hstem _ => simp [view] at hv
  | hfork _ _ => simp [view] at hv

theorem kProbe_stuck {v : Val} {w : Why} (h : kProbe v = .blk (.stuck w)) :
    ∃ u, w = .opaque u ∧ StuckV u := by
  cases hv : view v with
  | none =>
    simp only [kProbe, hv] at h
    split at h
    · cases h
    · simp only [Probe.blk.injEq] at h
      exact ⟨v, block_stuck hv h⟩
  | some sh =>
    cases sh with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w' =>
      cases ha : view a with
      | none =>
        simp only [kProbe, hv, ha, Probe.blk.injEq] at h
        exact ⟨a, block_stuck ha h⟩
      | some sh' => cases sh' <;> simp [kProbe, hv, ha] at h

theorem stuckOK_ofBlk {b : Blk} {m : SMachine}
    (h : ∀ w, b = .stuck w → ∃ u, w = .opaque u ∧ StuckV u) : StuckOK (.ofBlk b m) := by
  cases b with
  | need _ => trivial
  | stuck w => exact h w rfl

theorem stuckOK_block {v : Val} (hv : view v = none) (m : SMachine) : StuckOK (.ofBlk (block v) m) :=
  stuckOK_ofBlk fun _ e => ⟨v, block_stuck hv e⟩

theorem sTail_stuck (v b x : Val) (rest : List SFrame) (back : SMachine) :
    StuckOK (sTail v b x rest back).1 := by
  unfold sTail
  split
  · trivial
  · trivial
  · rename_i bl hb
    split
    · trivial
    · exact stuckOK_ofBlk fun w e => by subst e; exact kProbe_stuck hb

theorem sDiscard_stuck (v b : Val) (rest : List SFrame) (bl : Blk) (back : SMachine)
    (hbl : ∀ w, bl = .stuck w → ∃ u, w = .opaque u ∧ StuckV u) :
    StuckOK (sDiscard v b rest bl back).1 := by
  unfold sDiscard
  split
  · split
    · trivial
    · exact stuckOK_ofBlk hbl
  · split
    · split
      · trivial
      · exact stuckOK_ofBlk hbl
    · exact stuckOK_ofBlk hbl

theorem sDeliver_stuck : ∀ (st : List SFrame) (v : Val), StuckOK (sDeliver v st).1
  | [], _ => trivial
  | .to _ :: _, _ => trivial
  | .res _ :: _, _ => trivial
  | .s b x :: rest, v => by
    simp only [sDeliver]
    split
    · exact sDeliver_stuck rest _
    · exact sTail_stuck v b x rest _
    · rename_i bl hv
      exact sDiscard_stuck v b rest bl _ fun w e => by subst e; exact kProbe_stuck hv

theorem sSettleF_stuck : ∀ (n : Nat) (m : SMachine), StuckOK (sSettleF n m).1
  | 0, _ => trivial
  | _ + 1, .done _ => trivial
  | n + 1, .ret v st => by
    have h1 := sDeliver_stuck st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact sSettleF_stuck n m'
    | need s m' => trivial
    | stuck w m' => exact h1
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · exact sSettleF_stuck n _
    · exact sSettleF_stuck n _
    · trivial

theorem sDispatchR_stuck (f x : Val) (st : List SFrame) : StuckOK (sDispatchR f x st).out := by
  unfold sDispatchR
  split
  · rename_i hf
    split
    · trivial
    · exact stuckOK_block hf _
  · split
    · rename_i ha
      exact stuckOK_block ha _
    · trivial
    · split
      · trivial
      · trivial
      · rename_i bl hc
        split
        · trivial
        · exact stuckOK_ofBlk fun w e => by subst e; exact kProbe_stuck hc
    · split
      · trivial
      · trivial
      · trivial
      · rename_i hx
        split
        · trivial
        · exact stuckOK_block hx _
  · trivial

/-- The normalizer clause is a call, never stuck; the rules are stuck only on
an opaque value. -/
theorem sDispatch_stuck (f x : Val) (st : List SFrame) : StuckOK (sDispatch f x st).out := by
  unfold sDispatch
  split
  · trivial
  · exact sDispatchR_stuck f x st

/-- **`Stuck` names an opaque value.** A step is stuck only at a function
symbol, a call answer or a quotient symbol (`StuckV`: no shape and no split
table) met where a shape is read and no call is made: the head (a quotient
symbol is not called), the head's left child, the first branch's left child at
the `kc` test, a triage argument outside the identity, the K-discard test with
a second branch not written `△ △ u` (on anything but a bare function symbol,
which is split there), the C fast-path test's left child. The
normalizer clause is a call and is never stuck. The concrete step there reads
the filling's or the answer's shape, which the symbolic state does not hold. -/
theorem smStep_stuck (m : SMachine) : StuckOK (smStep m).out := by
  unfold smStep
  have hs := sSettleF_stuck (m.weight + 1) m
  split
  · exact sDispatch_stuck _ _ _
  · rename_i o cs _ e
    unfold sSettle at e
    rw [e] at hs
    exact hs

/-- **A quotient symbol is stuck, and is not callable by the symbolic machine.** Applied as a
head, a symbol of a quotient code has no shape, no split table, and is not
called, so the step is stuck on it; this is why `StuckV` admits quotient
symbols beside `callable` values. -/
theorem smStep_stuck_quot (b : Code) (nf : Tree) (n : Nat) (x : Val) :
    (smStep (.run (.sym (.quot b nf) n) x [])).out =
      .stuck (.opaque (.sym (.quot b nf) n)) (.run (.sym (.quot b nf) n) x []) ∧
    callable (.sym (.quot b nf) n) = false := by
  refine ⟨?_, rfl⟩
  simp [smStep, sSettle, sSettleF, sDispatch, nfCall, sDispatchR, view, callable, block, Code.splits,
    Outcome.ofBlk]

theorem smRun_stuck : ∀ (n : Nat) (m : SMachine), StuckOK (smRun n m).out
  | 0, _ => trivial
  | _ + 1, .done _ => trivial
  | n + 1, .run f x st => by
    have h1 := smStep_stuck (.run f x st)
    simp only [smRun]
    rcases e : smStep (.run f x st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact smRun_stuck n m'
    | need s m' => trivial
    | stuck w m' => exact h1
  | n + 1, .ret v st => by
    have h1 := smStep_stuck (.ret v st)
    simp only [smRun]
    rcases e : smStep (.ret v st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact smRun_stuck n m'
    | need s m' => trivial
    | stuck w m' => exact h1

/-! ## The concrete side: one deterministic machine -/

/-- A finished concrete run stays finished. -/
theorem settle_done_mono {M : Machine} {a b : Nat} {R : Tree} (h : mSettle (mAdvance M a) = .done R)
    (hab : a ≤ b) : mSettle (mAdvance M b) = .done R := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [mAdvance_add, mAdvance_congr (m' := .done R) (by rw [h]; rfl), mAdvance_done]
  rfl

/-- `MReach` from a state that settles alike. -/
theorem MReach.of_settle_left {M M' X : Machine} {n : Nat} (e : mSettle M = mSettle M')
    (h : MReach M' n X) : MReach M n X :=
  ((MReach.of_settle e).trans h).cast (Nat.zero_add n)

/-- The first concrete step of a reach: the start is not finished, and its
step reaches the same state one step sooner. -/
theorem MReach.pred {M X : Machine} {j : Nat} (h : MReach M (j + 1) X) :
    (∀ v, mSettle M ≠ .done v) ∧ MReach (mStep M) j X := by
  refine ⟨fun v e => h.2 0 (Nat.succ_pos j) v e, ?_, fun i hi v e => h.2 (i + 1) (by omega) v ?_⟩
  · rw [← mAdvance_succ]; exact h.1
  · rw [mAdvance_succ]; exact e

/-- A finished state reaches only in zero steps. -/
theorem MReach.zero_of_done {M X : Machine} {n : Nat} {R : Tree} (h : MReach M n X)
    (hM : mSettle M = .done R) : n = 0 := by
  rcases n with _ | n
  · rfl
  · exact absurd hM (h.2 0 (Nat.succ_pos n) R)

/-! ## A run's reverse: the concrete run decides how the symbolic one ends -/

/-- **Fuel suffices.** If an instance (with disp's answers, or any truthful
ones) finishes within `N` concrete steps, a symbolic run from `m` with more than
`m.weight + 5 N` steps of fuel does not run out of fuel: it ends at `Done`, or
stops at `Need` or `Stuck`. Its calls are then answered, and the symbolic count
plus their charges is at most `N`: the symbolic run is never ahead of the
concrete one. -/
theorem smRun_fuel {n : Nat} {m : SMachine} {σ φ} (hT : Truthful φ) {N : Nat} {R : Tree}
    (hN : mSettle (mAdvance (instM σ φ m) N) = .done R) (hn : m.weight + 5 * N < n) :
    Answers σ φ (smRun n m).calls ∧ (smRun n m).steps + charges σ φ (smRun n m).calls ≤ N ∧
    ∀ m', (smRun n m).out = .live m' → ∃ v, m' = .done v := by
  obtain ⟨hs1, hs2⟩ := (smRun_sim n m) σ φ
  have hA := hs2 hT ⟨N, R, hN⟩
  have hle := ((hs1 hA).done_of hN).1
  refine ⟨hA, hle, fun m' hout => ?_⟩
  by_cases hd : ∃ v, m' = .done v
  · exact hd
  · have := (smRun_weight n m).2 m' hout fun v e => hd ⟨v, e⟩
    omega

/-- **The reverse of a run.** When an instance finishes, at `R` within `N`
steps, the symbolic run from `m` with fuel above `m.weight + 5 N` stops in one
of three ways, each matched by the instance: at `Done v` with `inst v = R`, at
`Need s` on a symbol with a split table or a function symbol, or `Stuck` on an opaque value
(`StuckV`); in
each case the instance reaches the instance of the stopping state in exactly
the symbolic count plus the charges, and not before. -/
theorem smRun_reverse {n : Nat} {m : SMachine} {σ φ} (hT : Truthful φ) {N : Nat} {R : Tree}
    (hN : mSettle (mAdvance (instM σ φ m) N) = .done R) (hn : m.weight + 5 * N < n) :
    Answers σ φ (smRun n m).calls ∧
    MReach (instM σ φ m) ((smRun n m).steps + charges σ φ (smRun n m).calls)
      (instM σ φ (smRun n m).out.machine) ∧
    ((∃ v, (smRun n m).out = .live (.done v) ∧ inst σ φ v = R) ∨
     (∃ s m', (smRun n m).out = .need s m' ∧ s ∈ m'.syms ∧ s.1.hasAlts = true) ∨
     (∃ u m', (smRun n m).out = .stuck (.opaque u) m' ∧ StuckV u)) := by
  obtain ⟨hA, _, hlive⟩ := smRun_fuel hT hN hn
  have hR := ((smRun_sim n m) σ φ).1 hA
  refine ⟨hA, hR, ?_⟩
  have hneed := smRun_need n m
  have hstuck := smRun_stuck n m
  cases ho : (smRun n m).out with
  | live m' =>
    obtain ⟨v, rfl⟩ := hlive m' ho
    left
    refine ⟨v, rfl, ?_⟩
    rw [ho] at hR
    have := (hR.done_of hN).2
    simp only [instM, Outcome.machine, mAdvance_done, mSettle_done, Machine.done.injEq] at this
    exact this
  | need s m' =>
    rw [ho] at hneed
    exact .inr (.inl ⟨s, m', rfl, hneed⟩)
  | stuck w m' =>
    rw [ho] at hstuck
    obtain ⟨u, rfl, hu⟩ := hstuck
    exact .inr (.inr ⟨u, m', rfl, hu⟩)

/-! ## Agreement: a symbolic `Done` is the instance's only answer -/

/-- **Agreement.** If the symbolic run reaches `Done v` at count `k` with calls
`cs`, then for answers `φ` of the calls, the instance is finished (after
settling) at concrete step `N` exactly when `N ≥ k + charges`, and then with
`inst v` and no other tree; `m_advance` holds `Done (inst v)` one step later. -/
theorem smRun_done_iff {n : Nat} {m : SMachine} {v : Val} {k : Nat} {cs : List SCall}
    (h : smRun n m = ⟨.live (.done v), k, cs⟩) {σ φ} (hA : Answers σ φ cs) :
    (∀ N R, mSettle (mAdvance (instM σ φ m) N) = .done R ↔ k + charges σ φ cs ≤ N ∧ R = inst σ φ v) ∧
    mAdvance (instM σ φ m) (k + charges σ φ cs + 1) = .done (inst σ φ v) := by
  have hR := smRun_sound n m (σ := σ) (φ := φ) (by rw [h]; exact hA)
  rw [h] at hR
  change MReach (instM σ φ m) (k + charges σ φ cs) (.done (inst σ φ v)) at hR
  refine ⟨fun N R => ⟨fun hN => ?_, fun ⟨hle, e⟩ => ?_⟩, ?_⟩
  · obtain ⟨hle, e⟩ := hR.done_of hN
    simp only [mAdvance_done, mSettle_done, Machine.done.injEq] at e
    exact ⟨hle, e.symm⟩
  · subst e
    exact settle_done_mono (hR.1.trans (mSettle_done _)) hle
  · rw [mAdvance_add, mAdvance_succ]
    show mDispatch (mSettle (mAdvance _ _)) = _
    rw [hR.1]
    rfl

/-- **Agreement against `EvalDisp`.** From a start `f x`, a symbolic `Done v`
at count `k` is the instance's only evaluation, given answers for the calls. -/
theorem smRun_evalDisp_iff {n : Nat} {f x v : Val} {k : Nat} {cs : List SCall}
    (h : smRun n (.run f x []) = ⟨.live (.done v), k, cs⟩) {σ φ} (hA : Answers σ φ cs) (R : Tree)
    (K : Nat) : EvalDisp (inst σ φ f) (inst σ φ x) R K ↔ R = inst σ φ v ∧ K = k + charges σ φ cs := by
  have hE := smRun_evalDisp h hA
  constructor
  · intro h'; exact h'.det hE
  · rintro ⟨rfl, rfl⟩; exact hE

/-- **Agreement with disp's answers.** If the symbolic run reaches `Done v`, then
for truthful answers either every call is answered and the instance finishes
with `inst v`, first finishing at the symbolic count plus the charges and
staying finished after (its `EvalDisp` count is unique, `smRun_evalDisp_iff`), or one of the calls has no evaluation and the instance
never finishes. A symbolic `Done` never stands for a different answer. -/
theorem smRun_done_truthful {n : Nat} {m : SMachine} {v : Val} {k : Nat} {cs : List SCall}
    (h : smRun n m = ⟨.live (.done v), k, cs⟩) {σ φ} (hT : Truthful φ) :
    (Answers σ φ cs ∧ ∀ N R, mSettle (mAdvance (instM σ φ m) N) = .done R ↔
      k + charges σ φ cs ≤ N ∧ R = inst σ φ v) ∨
    (¬ Terminates (instM σ φ m) ∧ ∃ c ∈ cs, ∀ r j, ¬ EvalDisp (c.F σ φ) (c.X σ φ) r j) := by
  by_cases hall : ∀ c ∈ cs, ∃ r j, EvalDisp (c.F σ φ) (c.X σ φ) r j
  · have hA : Answers σ φ cs := fun c hc => by
      obtain ⟨r, j, hE⟩ := hall c hc
      exact hT.answer hE
    exact .inl ⟨hA, (smRun_done_iff h hA).1⟩
  · right
    have hbad : ∃ c ∈ cs, ∀ r j, ¬ EvalDisp (c.F σ φ) (c.X σ φ) r j :=
      Classical.byContradiction fun hn => hall fun c hc => Classical.byContradiction fun hn' =>
        hn ⟨c, hc, fun r j hE => hn' ⟨r, j, hE⟩⟩
    refine ⟨fun hM => ?_, hbad⟩
    have hA := ((smRun_sim n m) σ φ).2 hT hM
    rw [h] at hA
    obtain ⟨c, hc, hno⟩ := hbad
    exact hno _ _ (hA c hc)

/-! ## The reverse simulation, one step -/

/-- **A `Need` is followed by exactly one branch.** For a typed filling, the
instance of a needing state is the instance of one resumed branch (by a filling
that fills the alternative as the symbol was filled), and of no other
alternative. -/
theorem need_branch {σ φ} (hσ : Typed σ) {s : SymId} (m' : SMachine) {alts : List Val}
    (ht : s.1.alts (freshK m') = some alts) :
    ∃ alt ∈ alts, ∃ σ', BranchInst σ φ s (freshK m') alt σ' ∧
      instM σ' φ (substM s alt m') = instM σ φ m' ∧
      ∀ alt' ∈ alts, ∀ σ'', BranchInst σ φ s (freshK m') alt' σ'' → alt' = alt := by
  obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hσ ht (φ := φ)
  exact ⟨alt, ha, σ', hb, split_inst (fresh_freshK m') hb,
    fun alt' ha' σ'' hb' => split_unique_alts ht ha' ha hb' hb⟩

/-- **The reverse simulation, per step.** Take a symbolic state that is not
finished and answers `φ` for the calls its step makes. The symbolic step is one
of three:

* live, to `m'`: either it costs the instance nothing (a free step: the
  instance and the instance of `m'` settle alike, and `m'` is strictly lighter,
  so such steps cannot go on forever), or it costs `j + 1` concrete steps, the
  instance is not finished, and the concrete successor `m_step` of the instance
  reaches the instance of `m'` in the remaining `j`;
* `Need s`, counting nothing: `s` is a symbol of the held state with a split
  table, the instance reaches the held state's instance at the calls' charges,
  and for a typed filling exactly one alternative's branch has it as an
  instance;
* `Stuck` on an opaque value `u` (a function symbol, a call answer or a
  quotient symbol, `StuckV`), counting nothing, the instance reaching the held
  state's instance likewise.

So whatever the concrete machine does from an instance, the symbolic machine
either does it too (a dispatch, or a call answered at once, the normalizer
clause included), or stops where the concrete machine stands. -/
theorem smStep_reverse {m : SMachine} (hm : ∀ v, m ≠ .done v) {σ φ}
    (hA : Answers σ φ (smStep m).calls) :
    (∃ m', (smStep m).out = .live m' ∧
      (((smStep m).steps + charges σ φ (smStep m).calls = 0 ∧
          mSettle (instM σ φ m) = mSettle (instM σ φ m') ∧ m'.weight < m.weight) ∨
       ∃ j, (smStep m).steps + charges σ φ (smStep m).calls = j + 1 ∧
          (∀ v, mSettle (instM σ φ m) ≠ .done v) ∧ MReach (mStep (instM σ φ m)) j (instM σ φ m'))) ∨
    (∃ s m', (smStep m).out = .need s m' ∧ (smStep m).steps = 0 ∧ s ∈ m'.syms ∧ s.1.hasAlts = true ∧
      MReach (instM σ φ m) (charges σ φ (smStep m).calls) (instM σ φ m') ∧
      (Typed σ → ∀ alts, s.1.alts (freshK m') = some alts →
        ∃ alt ∈ alts, ∃ σ', BranchInst σ φ s (freshK m') alt σ' ∧
          instM σ' φ (substM s alt m') = instM σ φ m' ∧
          ∀ alt' ∈ alts, ∀ σ'', BranchInst σ φ s (freshK m') alt' σ'' → alt' = alt)) ∨
    (∃ u m', (smStep m).out = .stuck (.opaque u) m' ∧ StuckV u ∧ (smStep m).steps = 0 ∧
      MReach (instM σ φ m) (charges σ φ (smStep m).calls) (instM σ φ m')) := by
  have hS := ((smStep_sim m) σ φ).1 hA
  have hw := smStep_weight hm
  have hneed := smStep_need m
  have hstuck := smStep_stuck m
  cases ho : (smStep m).out with
  | live m' =>
    rw [ho] at hS hw
    rcases hw with ⟨m1, h1, _, h3⟩ | ⟨_, _, h3⟩
    · cases h1
      left
      refine ⟨m', rfl, ?_⟩
      rcases Nat.eq_zero_or_pos ((smStep m).steps + charges σ φ (smStep m).calls) with hz | hz
      · refine .inl ⟨hz, ?_, by omega⟩
        have := hS.1
        rw [hz] at this
        exact this
      · obtain ⟨j, hj⟩ : ∃ j, (smStep m).steps + charges σ φ (smStep m).calls = j + 1 :=
          ⟨(smStep m).steps + charges σ φ (smStep m).calls - 1, by omega⟩
        rw [hj] at hS
        exact .inr ⟨j, hj, MReach.pred hS⟩
    · exact absurd rfl (h3 m')
  | need s m' =>
    rw [ho] at hS hw hneed
    have h0 : (smStep m).steps = 0 := by
      rcases hw with ⟨_, h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · exact h1
    rw [h0, Nat.zero_add] at hS
    exact .inr (.inl ⟨s, m', rfl, h0, hneed.1, hneed.2, hS, fun hσ alts ht => need_branch hσ m' ht⟩)
  | stuck w m' =>
    rw [ho] at hS hw hstuck
    have h0 : (smStep m).steps = 0 := by
      rcases hw with ⟨_, h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · exact h1
    rw [h0, Nat.zero_add] at hS
    obtain ⟨u, rfl, hu⟩ := hstuck
    exact .inr (.inr ⟨u, m', rfl, hu, h0, hS⟩)

/-! ## The two-way correspondence -/

/-- **"Instantiate the symbols", with a lag.** The concrete state `M` reaches
the instance of the symbolic state `m` in exactly `j` concrete steps, and is
not finished before. At lag `0` this is the plan's relation: `M` is the
instance of `m`, up to free settling. A positive lag is a dispatch or a call
in flight: the symbolic machine has taken it whole, the concrete machine is
still taking it. -/
def Lag (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat) (m : SMachine) (M : Machine)
    (j : Nat) : Prop :=
  MReach M j (instM σ φ m)

/-- A stuttering correspondence between the symbolic machine and the concrete
one, up to `Need` and `Stuck`, with calls taken whole on the symbolic side, for
one filling `σ` and answers `φ`. The symbolic clauses assume the step's calls
are answered (`Answers`); it is a conditional correspondence, not a
bisimulation (the name is kept for the shape of its clauses). -/
structure Bisim (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat)
    (L : SMachine → Machine → Nat → Prop) : Prop where
  /-- The concrete machine steps while the symbolic one waits: a pair with a
  positive lag is not finished, and its concrete step is one lag closer. -/
  conc : ∀ m M j, L m M (j + 1) → (∀ v, mSettle M ≠ .done v) ∧ L m (mStep M) j
  /-- The symbolic machine steps while the concrete one waits: a live step from
  a pair with no lag adds its count and its calls' charges to the lag. -/
  sym : ∀ m M m', L m M 0 → (smStep m).out = .live m' → Answers σ φ (smStep m).calls →
    L m' M ((smStep m).steps + charges σ φ (smStep m).calls)
  /-- A live step counting no dispatch lands strictly lighter, so the symbolic
  machine cannot stutter forever. -/
  stutter : ∀ m m', (∀ v, m ≠ .done v) → (smStep m).out = .live m' → (smStep m).steps = 0 →
    m'.weight < m.weight
  /-- A symbolic stop (`Need`, `Stuck`) counts nothing and is matched where it
  stops. -/
  stop : ∀ m M, L m M 0 → (∀ v, m ≠ .done v) → (∀ m', (smStep m).out ≠ .live m') →
    Answers σ φ (smStep m).calls →
    (smStep m).steps = 0 ∧ L (smStep m).out.machine M (charges σ φ (smStep m).calls)
  /-- Finished states correspond, with the instance of the value. -/
  done : ∀ v M, L (.done v) M 0 ↔ mSettle M = .done (inst σ φ v)
  /-- A finished concrete state has no step in flight. -/
  fin : ∀ m M j R, L m M j → mSettle M = .done R → j = 0

theorem lag_zero_iff {σ φ} {m : SMachine} {M : Machine} :
    Lag σ φ m M 0 ↔ mSettle M = mSettle (instM σ φ m) :=
  ⟨fun h => h.1, fun h => .of_settle h⟩

theorem lag_inst (σ φ) (m : SMachine) : Lag σ φ m (instM σ φ m) 0 := MReach.refl _

/-- **The run lemma both ways.** For every filling and all answers,
"instantiate the symbols", with its lag, is a stuttering correspondence between
the symbolic machine and the concrete one, up to `Need` and `Stuck`, for steps
whose calls are answered: the
forward half is `smStep_sim`, the backward half is concrete determinism
(`MReach.pred`) and the step's weight (`smStep_weight`). -/
theorem lag_bisim (σ φ) : Bisim σ φ (Lag σ φ) where
  conc _ _ _ h := MReach.pred h
  sym m M m' h ho hA := by
    have hS := ((smStep_sim m) σ φ).1 hA
    rw [ho] at hS
    exact MReach.of_settle_left h.1 hS
  stutter m m' hm ho h0 := by
    rcases smStep_weight hm with ⟨m1, h1, _, h3⟩ | ⟨_, _, h3⟩
    · rw [ho] at h1; cases h1; rw [h0] at h3; omega
    · exact absurd ho (h3 m')
  stop m M h hm hno hA := by
    have h0 : (smStep m).steps = 0 := by
      rcases smStep_weight hm with ⟨m1, h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 (hno m1)
      · exact h1
    refine ⟨h0, ?_⟩
    have hS := ((smStep_sim m) σ φ).1 hA
    rw [h0, Nat.zero_add] at hS
    exact MReach.of_settle_left h.1 hS
  done v M := by
    rw [lag_zero_iff]
    rfl
  fin _ _ _ _ h hM := MReach.zero_of_done h hM

/-- **The backward half, at a concrete step.** If a pair is related with no lag
and the concrete side takes a step (it is not finished), then the symbolic side
either stops (`Need` or `Stuck`) where the concrete side stands, or takes a live
step that is free and lighter (still related to the same concrete state), or
one whose cost is `j + 1`, the concrete successor `m_step M` being related to
the symbolic successor with lag `j`. -/
theorem lag_back {σ φ} {m : SMachine} {M : Machine} (h : Lag σ φ m M 0)
    (hM : ∀ v, mSettle M ≠ .done v) (hA : Answers σ φ (smStep m).calls) :
    (∃ m', (smStep m).out = .live m' ∧
      (((smStep m).steps + charges σ φ (smStep m).calls = 0 ∧ Lag σ φ m' M 0 ∧ m'.weight < m.weight) ∨
       ∃ j, (smStep m).steps + charges σ φ (smStep m).calls = j + 1 ∧ Lag σ φ m' (mStep M) j)) ∨
    ((∀ m', (smStep m).out ≠ .live m') ∧
      Lag σ φ (smStep m).out.machine M (charges σ φ (smStep m).calls)) := by
  have hm : ∀ v, m ≠ .done v := by
    rintro v rfl
    exact hM _ (((lag_bisim σ φ).done v M).1 h)
  by_cases hl : ∃ m', (smStep m).out = .live m'
  · obtain ⟨m', ho⟩ := hl
    have hL := (lag_bisim σ φ).sym m M m' h ho hA
    left
    refine ⟨m', ho, ?_⟩
    rcases Nat.eq_zero_or_pos ((smStep m).steps + charges σ φ (smStep m).calls) with hz | hz
    · rw [hz] at hL
      exact .inl ⟨hz, hL, (lag_bisim σ φ).stutter m m' hm ho (by omega)⟩
    · obtain ⟨j, hj⟩ : ∃ j, (smStep m).steps + charges σ φ (smStep m).calls = j + 1 :=
        ⟨(smStep m).steps + charges σ φ (smStep m).calls - 1, by omega⟩
      rw [hj] at hL
      exact .inr ⟨j, hj, ((lag_bisim σ φ).conc m' M j hL).2⟩
  · have hno : ∀ m', (smStep m).out ≠ .live m' := fun m' e => hl ⟨m', e⟩
    exact .inr ⟨hno, ((lag_bisim σ φ).stop m M h hm hno hA).2⟩

/-- **A split keeps the relation.** If a pair with no lag stops at `Need s`,
then for a typed filling exactly one alternative's resumed branch is related,
by its branch filling, to where the concrete machine stands. -/
theorem lag_split {σ φ} (hσ : Typed σ) {m : SMachine} {M : Machine} (h : Lag σ φ m M 0)
    {s : SymId} {m' : SMachine} (ho : (smStep m).out = .need s m') (hA : Answers σ φ (smStep m).calls)
    {alts : List Val} (ht : s.1.alts (freshK m') = some alts) :
    ∃ alt ∈ alts, ∃ σ', BranchInst σ φ s (freshK m') alt σ' ∧
      Lag σ' φ (substM s alt m') M (charges σ φ (smStep m).calls) ∧
      ∀ alt' ∈ alts, ∀ σ'', BranchInst σ φ s (freshK m') alt' σ'' → alt' = alt := by
  have hm : ∀ v, m ≠ .done v := by
    rintro v rfl
    simp [smStep, sSettle, sSettleF] at ho
  obtain ⟨-, hL⟩ := (lag_bisim σ φ).stop m M h hm (by rw [ho]; intro _ e; cases e) hA
  rw [ho] at hL
  obtain ⟨alt, ha, σ', hb, e, huniq⟩ := need_branch hσ m' ht (φ := φ)
  refine ⟨alt, ha, σ', hb, ?_, huniq⟩
  unfold Lag
  rw [e]
  exact hL

/-- **The correspondence, run to the end.** A pair related with no lag, whose
concrete side finishes at `R` within `N` steps, is matched by the symbolic run
with fuel above `m.weight + 5 N`: it ends at `Done v` with `inst v = R`, or
stops at `Need` or `Stuck`, the concrete side reaching the stopping state's
instance at the symbolic count plus the charges. -/
theorem lag_reverse {σ φ} (hT : Truthful φ) {m : SMachine} {M : Machine} (h : Lag σ φ m M 0)
    {N : Nat} {R : Tree} (hN : mSettle (mAdvance M N) = .done R) {n : Nat}
    (hn : m.weight + 5 * N < n) :
    Lag σ φ (smRun n m).out.machine M ((smRun n m).steps + charges σ φ (smRun n m).calls) ∧
    ((∃ v, (smRun n m).out = .live (.done v) ∧ inst σ φ v = R) ∨
     (∃ s m', (smRun n m).out = .need s m' ∧ s ∈ m'.syms ∧ s.1.hasAlts = true) ∨
     (∃ u m', (smRun n m).out = .stuck (.opaque u) m' ∧ StuckV u)) := by
  have hN' : mSettle (mAdvance (instM σ φ m) N) = .done R := by
    have e : mSettle M = mSettle (instM σ φ m) := h.1
    rw [← mAdvance_congr e N]; exact hN
  obtain ⟨_, hR, hcases⟩ := smRun_reverse hT hN' hn
  exact ⟨MReach.of_settle_left h.1 hR, hcases⟩

/-! ## The search, relative to fuel -/

/-- How a branch of the search ends: `Done` (with the calls of its last run),
`Stuck`, out of fuel, out of depth, or a `Need` with no table (which does not
happen, `everyLeaf_table`). -/
inductive Leaf where
  | done (v : Val) (calls : List SCall)
  | stuck (w : Why)
  | fuel
  | depth
  | noTable (s : SymId)

/-- One level of the search tree, as `smSearch` walks it: a run's result, with
`K` for each resumed branch and `P` for each leaf. -/
def leafStep (K : SMachine → Prop) (P : Leaf → Prop) : SRun → Prop
  | ⟨.live (.done v), _, calls⟩ => P (.done v calls)
  | ⟨.need s m', _, _⟩ =>
    match s.1.alts (freshK m') with
    | some alts => ∀ alt ∈ alts, K (substM s alt m')
    | none => P (.noTable s)
  | ⟨.stuck w _, _, _⟩ => P (.stuck w)
  | ⟨.live _, _, _⟩ => P .fuel

/-- **Every branch of the search tree** of depth `d` from `m`, with `fuel` per
run, split and resumed as `smSearch` does, ends in a leaf satisfying `P`. -/
def EveryLeaf (fuel : Nat) (P : Leaf → Prop) : Nat → SMachine → Prop
  | 0, _ => P .depth
  | d + 1, m => leafStep (EveryLeaf fuel P d) P (smRun fuel m)

theorem leafStep_mono {K K' : SMachine → Prop} {P Q : Leaf → Prop} (hK : ∀ m, K m → K' m)
    (hP : ∀ l, P l → Q l) (r : SRun) (h : leafStep K P r) : leafStep K' Q r := by
  rcases r with ⟨o, k, cs⟩
  cases o with
  | live m =>
    cases m with
    | done v => exact hP _ h
    | run f x st => exact hP _ h
    | ret v st => exact hP _ h
  | need s m' =>
    simp only [leafStep] at h ⊢
    split
    · rename_i alts ht
      rw [ht] at h
      exact fun alt ha => hK _ (h alt ha)
    · rename_i ht
      rw [ht] at h
      exact hP _ h
  | stuck w m' => exact hP _ h

theorem EveryLeaf.mono {fuel : Nat} {P Q : Leaf → Prop} (hP : ∀ l, P l → Q l) :
    ∀ (d : Nat) (m : SMachine), EveryLeaf fuel P d m → EveryLeaf fuel Q d m
  | 0, _, h => hP _ h
  | d + 1, _, h => leafStep_mono (EveryLeaf.mono hP d) hP _ h

theorem leafStep_and {K K' : SMachine → Prop} {P Q : Leaf → Prop} (r : SRun)
    (h : leafStep K P r) (h' : leafStep K' Q r) : leafStep (fun m => K m ∧ K' m) (fun l => P l ∧ Q l) r := by
  rcases r with ⟨o, k, cs⟩
  cases o with
  | live m =>
    cases m with
    | done v => exact ⟨h, h'⟩
    | run f x st => exact ⟨h, h'⟩
    | ret v st => exact ⟨h, h'⟩
  | need s m' =>
    simp only [leafStep] at h h' ⊢
    split
    · rename_i alts ht
      rw [ht] at h h'
      exact fun alt ha => ⟨h alt ha, h' alt ha⟩
    · rename_i ht
      rw [ht] at h h'
      exact ⟨h, h'⟩
  | stuck w m' => exact ⟨h, h'⟩

theorem EveryLeaf.and {fuel : Nat} {P Q : Leaf → Prop} :
    ∀ (d : Nat) (m : SMachine), EveryLeaf fuel P d m → EveryLeaf fuel Q d m →
      EveryLeaf fuel (fun l => P l ∧ Q l) d m
  | 0, _, h, h' => ⟨h, h'⟩
  | d + 1, _, h, h' =>
    leafStep_mono (fun m' hm => EveryLeaf.and d m' hm.1 hm.2) (fun _ hl => hl) _
      (leafStep_and _ h h')

/-- A `Need` always has alternatives (`Code.alts`): no branch ends at `noTable`. -/
theorem everyLeaf_table (fuel : Nat) :
    ∀ (d : Nat) (m : SMachine), EveryLeaf fuel (fun l => ∀ s, l ≠ .noTable s) d m
  | 0, _ => fun _ h => by cases h
  | d + 1, m => by
    have hneed := smRun_need fuel m
    show leafStep _ _ (smRun fuel m)
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hneed
    cases o with
    | live m' =>
      cases m' with
      | done v => exact fun _ h => by cases h
      | run f x st => exact fun _ h => by cases h
      | ret v st => exact fun _ h => by cases h
    | need s m' =>
      simp only [leafStep]
      split
      · exact fun alt _ => everyLeaf_table fuel d _
      · rename_i ht
        obtain ⟨alts, ha⟩ := Code.alts_some (k := freshK m') hneed.2
        rw [ha] at ht
        cases ht
    | stuck w m' => exact fun _ h => by cases h

theorem substM_weight (s : SymId) (alt : Val) (m : SMachine) : (substM s alt m).weight = m.weight := by
  have hst : ∀ st : List SFrame, sStackW (st.map (substF s alt)) = sStackW st := by
    intro st
    induction st with
    | nil => rfl
    | cons fr rest ih => cases fr <;> simp [sStackW, SFrame.w, substF, ih]
  cases m <;> simp [substM, SMachine.weight, hst]

/-- A typed filling: the default member of each code. -/
theorem typed_dflt : Typed (fun c _ => c.dflt) := fun c _ => Code.mem_dflt c

/-- **An instance carries into its branch.** If an instance of `m` finishes at
`R` within `B` steps and the run stops at `Need` after `k` dispatches, then any
branch state whose instance is the instance of the held state finishes at `R`
within `B - k` steps. -/
theorem branch_carry {fuel : Nat} {m : SMachine} {B : Nat} {σ} {R : Tree}
    (hR : mSettle (mAdvance (instM σ dispAns m) B) = .done R) (hw : m.weight + 5 * B < fuel)
    {s : SymId} {m' : SMachine} {k : Nat} {cs : List SCall}
    (e : smRun fuel m = ⟨.need s m', k, cs⟩) {mb : SMachine} {σ'}
    (eb : instM σ' dispAns mb = instM σ dispAns m') :
    mSettle (mAdvance (instM σ' dispAns mb) (B - k)) = .done R := by
  obtain ⟨hA, _, _⟩ := smRun_fuel dispAns_truthful hR hw
  have hS := ((smRun_sim fuel m) σ dispAns).1 hA
  rw [e] at hS
  obtain ⟨hle, hR'⟩ := hS.done_of hR
  rw [eb]
  exact settle_done_mono hR' (by simp only at hle ⊢; omega)

/-- **A resumed branch keeps the budget.** If every typed instance of `m`
finishes within `B` steps and the fuel is above `m.weight + 5 B`, then after a
run that needs `s` at count `k`, every typed instance of each resumed branch
finishes within `B - k` steps, and the fuel is above the branch's weight plus
`5 (B - k)`. -/
theorem branch_budget {fuel : Nat} {m : SMachine} {B : Nat}
    (hfin : ∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R)
    (hw : m.weight + 5 * B < fuel) {s : SymId} {m' : SMachine} {k : Nat} {cs : List SCall}
    (e : smRun fuel m = ⟨.need s m', k, cs⟩) {alts : List Val} (ht : s.1.alts (freshK m') = some alts)
    {alt : Val} (ha : alt ∈ alts) :
    (∀ σ', Typed σ' → ∃ R, mSettle (mAdvance (instM σ' dispAns (substM s alt m')) (B - k)) = .done R) ∧
    (substM s alt m').weight + 5 * (B - k) < fuel := by
  obtain ⟨R0, h0⟩ := hfin _ typed_dflt
  obtain ⟨_, hle0, _⟩ := smRun_fuel dispAns_truthful h0 hw
  have hW := (smRun_weight fuel m).1
  rw [e] at hle0 hW
  refine ⟨fun σ' hσ' => ?_, ?_⟩
  · obtain ⟨σ, hσ, e2⟩ := split_back_alts hσ' ht ha m' (φ := dispAns)
    obtain ⟨R, hR⟩ := hfin σ hσ
    exact ⟨R, branch_carry hR hw e e2.symm⟩
  · rw [substM_weight]
    simp only [Outcome.machine] at hW hle0
    omega

/-- **No branch runs out of fuel.** If every typed instance of `m` (with
disp's answers) finishes within `B` concrete steps, then with fuel above
`m.weight + 5 B` per run, no branch of the search tree, at any depth, ends out
of fuel: each ends at `Done`, `Stuck`, or the depth bound. The bound holds down
every branch: a branch resumed after `k` dispatches is at most `5 k` heavier
and its instances, which are instances of the original, have at most `B - k`
concrete steps left (`branch_budget`). -/
theorem everyLeaf_noFuel {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (B : Nat),
    (∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R) →
    m.weight + 5 * B < fuel → EveryLeaf fuel (· ≠ .fuel) d m
  | 0, _, _, _, _ => fun h => by cases h
  | d + 1, m, B, hfin, hw => by
    obtain ⟨R0, h0⟩ := hfin _ typed_dflt
    obtain ⟨_, _, hlive⟩ := smRun_fuel dispAns_truthful h0 hw
    show leafStep _ _ (smRun fuel m)
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hlive
    cases o with
    | live m' =>
      obtain ⟨v, rfl⟩ := hlive m' rfl
      exact fun h => by cases h
    | need s m' =>
      simp only [leafStep]
      split
      · rename_i alts ht
        intro alt ha
        obtain ⟨h1, h2⟩ := branch_budget hfin hw e ht ha
        exact everyLeaf_noFuel d _ (B - k) h1 h2
      · exact fun h => by cases h
    | stuck w m' => exact fun h => by cases h

/-- **The path of an instance through the search tree.** `Path fuel d m σ R`:
the instance of `m` under `σ` (with disp's answers), which finishes at `R`,
follows one path of the depth-`d` search tree from `m`: at each `Need` the one
alternative whose branch has it as an instance (by the branch filling), and no
other; the path ends out of depth, `Stuck`, or at `Done v` with `inst v = R`. -/
inductive Path (fuel : Nat) : Nat → SMachine → (Code → Nat → Tree) → Tree → Prop
  | depth (m σ R) : Path fuel 0 m σ R
  | done {d m σ R v k cs} : smRun fuel m = ⟨.live (.done v), k, cs⟩ → inst σ dispAns v = R →
      Path fuel (d + 1) m σ R
  | stuck {d m σ R w m' k cs} : smRun fuel m = ⟨.stuck w m', k, cs⟩ → Path fuel (d + 1) m σ R
  | split {d m σ R s m' k cs alts alt σ'} : smRun fuel m = ⟨.need s m', k, cs⟩ →
      s.1.alts (freshK m') = some alts → alt ∈ alts → BranchInst σ dispAns s (freshK m') alt σ' →
      (∀ alt' ∈ alts, ∀ σ'', BranchInst σ dispAns s (freshK m') alt' σ'' → alt' = alt) →
      Path fuel d (substM s alt m') σ' R → Path fuel (d + 1) m σ R

/-- **Every finishing typed instance has its path, ending at its own answer.**
If every typed instance of `m` finishes within `B` steps and the fuel is above
`m.weight + 5 B`, each typed instance follows exactly one path of the search
tree, and if the path ends at `Done v`, the branch filling's instance of `v`
is the instance's answer: the search never reports for an instance a value it
does not compute. -/
theorem search_path {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (B : Nat),
    (∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R) →
    m.weight + 5 * B < fuel → ∀ σ, Typed σ → ∀ R,
    mSettle (mAdvance (instM σ dispAns m) B) = .done R → Path fuel d m σ R
  | 0, m, _, _, _, σ, _, R, _ => .depth m σ R
  | d + 1, m, B, hfin, hw, σ, hσ, R, hR => by
    obtain ⟨_, _, hcases⟩ := smRun_reverse dispAns_truthful hR hw
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hcases
    rcases hcases with ⟨v, ho, hv⟩ | ⟨s, m', ho, hs⟩ | ⟨u, m', ho, _⟩
    · cases ho; exact .done e hv
    · cases ho
      obtain ⟨alts, ht⟩ := Code.alts_some (k := freshK m') hs.2
      obtain ⟨alt, ha, σ', hb, eb, huniq⟩ := need_branch hσ m' ht (φ := dispAns)
      obtain ⟨h1, h2⟩ := branch_budget hfin hw e ht ha
      exact .split e ht ha hb huniq
        (search_path d _ (B - k) h1 h2 σ' hb.1 R (branch_carry hR hw e eb))
    · cases ho; exact .stuck e

/-- **Completeness relative to fuel.** If every typed instance finishes within
`B` concrete steps, the fuel per run is above `m.weight + 5 B`, and no branch of
the depth-`d` search tree is stuck or out of depth (the depth exceeds the
number of `Need`s along every path), then every branch reaches `Done`. -/
theorem everyLeaf_done {fuel d : Nat} {m : SMachine} {B : Nat}
    (hfin : ∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R)
    (hw : m.weight + 5 * B < fuel)
    (hns : EveryLeaf fuel (fun l => (∀ w, l ≠ .stuck w) ∧ l ≠ .depth) d m) :
    EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs) d m := by
  have h := (everyLeaf_noFuel d m B hfin hw).and d m ((everyLeaf_table fuel d m).and d m hns)
  refine h.mono (fun l hl => ?_) d m
  obtain ⟨hf, ht, hs, hd⟩ := hl
  cases l with
  | done v cs => exact ⟨v, cs, rfl⟩
  | stuck w => exact absurd rfl (hs w)
  | fuel => exact absurd rfl hf
  | depth => exact absurd rfl hd
  | noTable s => exact absurd rfl (ht s)

theorem combine_all_proved : ∀ {vs : List Verdict}, (∀ v ∈ vs, ∃ b, v = .proved b) →
    ∃ b, combine vs = .proved b
  | [], _ => ⟨true, rfl⟩
  | v :: vs, h => by
    obtain ⟨b, rfl⟩ := h v (List.mem_cons_self ..)
    obtain ⟨b', e⟩ := combine_all_proved fun w hw => h w (List.mem_cons_of_mem _ hw)
    exact ⟨b && b', by simp [combine, e]⟩

/-- **The verdict is the leaves'.** If every branch of the depth-`d` search
tree reaches `Done` at a value the check accepts, the search proves the
claim. -/
theorem smSearch_of_leaves {chk : Val → Bool} {fuel : Nat} {f : Tree} {c : Code} :
    ∀ (d : Nat) (m : SMachine) (inp : Val),
    EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs ∧ chk v = true) d m →
    ∃ b, smSearch chk fuel f c d m inp = .proved b
  | 0, _, _, h => by obtain ⟨_, _, e, _⟩ := h; cases e
  | d + 1, m, inp, h => by
    change leafStep _ _ (smRun fuel m) at h
    simp only [smSearch]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m' =>
      cases m' with
      | done v =>
        obtain ⟨_, _, e', hv⟩ := h
        cases e'
        exact ⟨cs.isEmpty, by simp [onDone, hv]⟩
      | run f x st => obtain ⟨_, _, e', _⟩ := h; cases e'
      | ret v st => obtain ⟨_, _, e', _⟩ := h; cases e'
    | need s m' =>
      simp only [leafStep] at h
      simp only
      split
      · rename_i alts ht
        rw [ht] at h
        obtain ⟨b, hb⟩ := combine_all_proved (vs := alts.map fun alt =>
          smSearch chk fuel f c d (substM s alt m') (substV s alt inp)) (by
            intro v hv
            obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 hv
            exact smSearch_of_leaves d _ _ (h alt ha))
        exact ⟨_, by rw [hb]; rfl⟩
      · rename_i ht
        rw [ht] at h
        obtain ⟨_, _, e', _⟩ := h; cases e'
    | stuck w m' => obtain ⟨_, _, e', _⟩ := h; cases e'

/-! ### The claim -/

theorem instM_claimRoot (σ φ) (f : Tree) (c : Code) :
    instM σ φ (.run (.known f) (.sym c 0) []) = mStart f (σ c 0) := by
  simp [instM, inst, instSt, mStart]

/-- **No branch of a claim's search runs out of fuel** when `f` finishes within
`N` steps on every member of `c` and the fuel per run is above `5 N + 2`. -/
theorem checkClaim_noFuel {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hw : 5 * N + 2 < fuel) :
    EveryLeaf fuel (· ≠ .fuel) depth (.run (.known f) (.sym c 0) []) := by
  refine everyLeaf_noFuel depth _ N (fun σ hσ => ?_) (by simp [SMachine.weight, sStackW]; omega)
  obtain ⟨R, K, hE, hK⟩ := hfin _ (hσ c 0)
  refine ⟨R, ?_⟩
  rw [instM_claimRoot]
  exact settle_done_mono ((evalDisp_iff_reach.1 hE).1.trans (mSettle_done R)) hK

/-- **A claim's search is complete relative to fuel.** If `f` finishes within
`N` steps on every member of `c`, the fuel per run is above `5 N + 2`, no branch
is stuck or out of depth, and the check accepts every branch's `Done` value,
then `checkClaim` proves the claim. The last two hypotheses are about the same
search tree and, once fuel leaves are excluded, together are equivalent to
`Proved`; the content is that the concrete bound excludes running out of fuel. -/
theorem checkClaim_complete {chk : Val → Bool} {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hw : 5 * N + 2 < fuel)
    (hns : EveryLeaf fuel (fun l => (∀ w, l ≠ .stuck w) ∧ l ≠ .depth) depth
      (.run (.known f) (.sym c 0) []))
    (hacc : EveryLeaf fuel (fun l => ∀ v cs, l = .done v cs → chk v = true) depth
      (.run (.known f) (.sym c 0) [])) :
    ∃ b, checkClaim chk fuel depth f c = .proved b := by
  have h := ((checkClaim_noFuel hfin hw (depth := depth)).and _ _
    ((everyLeaf_table fuel depth _).and _ _ (hns.and _ _ hacc)))
  refine smSearch_of_leaves depth _ _ (h.mono (fun l hl => ?_) depth _)
  obtain ⟨hf, ht, ⟨hs, hd⟩, ha⟩ := hl
  cases l with
  | done v cs => exact ⟨v, cs, rfl, ha v cs rfl⟩
  | stuck w => exact absurd rfl (hs w)
  | fuel => exact absurd rfl hf
  | depth => exact absurd rfl hd
  | noTable s => exact absurd rfl (ht s)

/-! ## Fuel equal to the concrete count is not enough -/

/-- **Fuel `N` does not suffice.** disp's identity answers every tree in one
step (`dispI_eval`), but the symbolic run on a `Nat` symbol with one step of
fuel is still live and unfinished: the identity pass leaves the delivery of the
argument pending, and delivering it to the empty stack is a second symbolic
step that counts nothing. With two steps of fuel it is `Done`. So the fuel a
symbolic run needs is not bounded by the concrete count; `smRun_fuel` bounds it
by the weight and five per dispatch. -/
theorem fuel_count_not_enough :
    (∀ t, EvalDisp dispI t t 1) ∧
    smRun 1 (.run (.known dispI) (.sym .nat 0) []) = ⟨.live (.ret (.sym .nat 0) []), 1, []⟩ ∧
    smRun 2 (.run (.known dispI) (.sym .nat 0) []) = ⟨.live (.done (.sym .nat 0)), 1, []⟩ :=
  ⟨dispI_eval, by decide, by decide⟩

/-- A call counts no dispatch, so calls make a symbolic run longer than its
count in steps: `{f} => f t` on a `Nat → Nat` symbol takes three symbolic steps
to `Done`, while on `△ △ 2` its concrete count is two. -/
theorem fuel_calls :
    smRun 2 (.run (.known dispApply) fNN []) =
      ⟨.live (.ret (.sym (.arr .nat .nat) 0) [.s (.known (.fork .leaf .leaf)) fNN]), 2, []⟩ ∧
    smRun 3 (.run (.known dispApply) fNN []) =
      ⟨.live (.done (.app fNN (.known .leaf))), 2, [⟨fNN, .known .leaf, true⟩]⟩ ∧
    runDisp 20 dispApply (.fork .leaf twoD) = some (twoD, 2) := by
  decide

end SymM
end Tree
end TreeCalculus
