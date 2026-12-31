/-
# Progress of the symbolic run: never stuck from the search, and a depth from the step count

`SymReverse` and `SymBisim` leave two things open. The bisimulation
(`instR_wfBisim`) relates only configurations whose run under the filling is
never stuck (`NeverStuck`), and that is a hypothesis, derived from nothing.
And the depth of the search is not bounded from the concrete step count: the
measure `sMeas` bounds the splits between two costing steps, not along a run,
and completeness (`checkClaim_complete`) assumes no leaf is out of depth. Here
both are closed for claims whose instances finish within a uniform bound.

**Never stuck, from the search tree.** The run under a filling never leaves
the symbolic search tree: each of its steps is a step of the symbolic machine,
a split it follows is one of the search's branches, and a step with a call that
is not answered leads to a pending configuration, which only waits. So a stuck
configuration reachable from `(σ, m)` lies beyond where the symbolic run from
`m` ends: that run ends at `Stuck`, or the stuck configuration is reached from
its live end, or from a branch of its `Need` (`stuck_beyond`). Hence, if every
leaf of the search tree is `Done` (`stuckFree`, decided), the run under
**every** filling, typed or not, and every answers is never stuck
(`neverStuck_of_everyLeaf`, `neverStuck_of_stuckFree`), and under a typed
filling the start is related to its instance (`instR_of_stuckFree`). A search
with no `Stuck` leaf (`noStuckLeaf`, decided) may still have leaves out of fuel
or depth, beyond which nothing is known; for a claim whose function finishes
within `N` steps on every member, fuel above `5 N + 2` (`checkClaim_noFuel`)
and depth above `24 N + 14` (below) exclude them, and then no `Stuck` leaf
means every leaf is `Done` (`claim_stuckFree`), so never stuck
(`claim_neverStuck`), and `checkClaim_complete` holds with its stuck and depth
hypotheses replaced by the decided check (`checkClaim_complete_bounded`).

**Splits along a run.** The potential of a state (`pot`) is five per unit of
weight plus what the state can still ask where it reads next (`readW`, at most
four): two for a symbol with a split table that `k_shaped` tests (its shape and
its head child's), one for a fork whose head child is one, one for a function
symbol at the K-discard test (the K split), and at a dispatch the head, its
head child, and then the stem's `k_shaped` test or the triage's argument. A
`Need` either stands where the state reads, and then every alternative asks
strictly less there and no more anywhere else it reads (`probeW_dec`,
`discW_dec`, `discW_ksplit`, `sDispatchR_needAt`, with `AltOK` collecting what
an alternative is), or it stands deeper, at a lighter state. So a split lowers
the potential by at least one (`smStep_pot`), a step that counts no dispatch
does not raise it, and a dispatch raises it by at most `24` (`smStep_pot_live`,
`smRun_pot`). An S step copies its argument, so `sMeas` can grow, but a copied
symbol is the same symbol, and a split substitutes every copy at once: copying
creates no new split. Along the run under a filling, counted (`SRunN`), the
splits are at most the start's potential plus `24` per dispatch
(`srunN_splits`); the dispatches and the calls' charges are concrete steps of
the instance (`srunN_reach`), so a run matched by `n` concrete steps makes at
most `pot m + 24 n` splits (`srunN_splits_reach`), and at most `pot m + 24 N`
when the instance finishes within `N` (`srunN_splits_le`). A claim's start has
potential at most `14` (`pot_claim`), so the bound is in `N` alone:
`24 N + 14`. For the search, a depth above `pot m + 24 B` leaves no branch
out of depth when every typed instance finishes within `B`, whatever the fuel
(`everyLeaf_noDepth`); for a claim, a depth above `24 N + 14`
(`checkClaim_noDepth`).

* `stuckFree`, `noStuckLeaf`, `stuckFree_iff`, `noStuckLeaf_iff`   **decided checks on the
                                    search tree**: every leaf is `Done`; no leaf is `Stuck`
* `pend_star_eq`, `done_star`, `StuckBeyond`, `stuck_beyond`   a pending configuration only
                                    waits, a finished one has no successor, and **a stuck
                                    configuration lies beyond the symbolic run's end**
* `neverStuck_of_everyLeaf`, `neverStuck_of_stuckFree`, `instR_of_stuckFree`   **never stuck,
                                    derived**, for every filling and every answers, and the start
                                    of the bisimulation
* `not_neverStuck_of_stuck`         a stuck first step under answered calls refutes
                                    `NeverStuck`
* `isSplitSym`, `isArrSym`, `probeW`, `discW`, `headW`, `readW`, `pot`   **the potential**
* `AltOK`, `altOK_of_mem`, `probeW_substV`, `probeW_dec`, `discW_substV`, `discW_dec`,
  `discW_ksplit`                    what an alternative is; substituting one asks no more, and
                                    strictly less where `k_shaped` or the K split needs it
* `sTail_needAt`, `sDiscard_needAt`, `sDeliver_pot`, `sDispatchR_needAt`, `sDispatch_needAt`,
  `sSettleF_pot`, `smStep_pot`      **a split lowers the potential**: where the `Need` stands,
                                    and what the alternative leaves there
* `smStep_pot_live`, `smRun_pot`    a dispatch raises it by at most `24`, a free step does not
                                    raise it
* `SRunN`, `potC`, `star_iff_srunN`   the run under a filling, counting dispatches and splits;
                                    every run is counted
* `srunN_splits`, `srunN_pend`, `srunN_reach`, `srunN_splits_reach`, `srunN_splits_le`
                                    **splits along a run of `n` concrete steps**: at most
                                    `pot m + 24 n`
* `branch_budget'`, `everyLeaf_noDepth`   **a depth that suffices**: above `pot m + 24 B`
* `pot_claim`, `claim_fin`, `checkClaim_noDepth`   for a claim: above `24 N + 14`
* `claim_stuckFree`, `claim_neverStuck`, `checkClaim_complete_bounded`   **from the concrete
                                    bound and the decided `noStuckLeaf`**: every leaf `Done`,
                                    never stuck, and completeness relative to fuel and depth
* `claimRoot`, `stuckFree_examples`, `dispApply_neverStuck`, `dispTwice_neverStuck`   `{f} => f t`
                                    and `{f} => f (f t)` on a `Nat → Nat` symbol: every leaf
                                    `Done`, so never stuck; at too small a depth `stuckFree` says
                                    no although no leaf is `Stuck`
* `triageT`, `stuck_examples`, `triage_not_neverStuck`   a triage on a function symbol or a
                                    quotient symbol: a `Stuck` leaf, and `NeverStuck` is false
                                    under a typed filling

Not proved here. The criterion is sufficient, not necessary. `stuckFree` needs
every branch to finish symbolically within the fuel and depth, so a run that
never stops is not covered, even when it is never stuck. `stuckFree` asks
finite symbolic completion, not concrete termination: a call left unanswered
goes pending, so it covers claims whose instances diverge (`dispApply` on a
never-finishing `f`). The bound theorems (`claim_neverStuck`,
`checkClaim_noDepth`) need a uniform bound `N` on the instances, which for a
claim calling an arbitrary function hypothesis is in general unavailable (the
calls cost what the filling costs); the decided check still applies
(`dispApply_neverStuck`). "Never stuck for every filling" is not progress:
under an untyped filling a run may stop at a `Need` that no alternative
instantiates to (no successor, yet not `Stuck`); progress, and the
bisimulation of `SymBisim`, need a typed filling. The converse is not proved: that a `Stuck` leaf is
reached by the run under some typed filling with answered calls (a call that
diverges leads to a pending configuration instead, which is never stuck) is
shown only for the examples (`triage_not_neverStuck`). No criterion on the
claim alone is given: whether a function value, a call answer or a quotient
symbol reaches a shape position depends on the run (a program can build a
declared normalizer and apply it to a symbol, leaving a neutral), and the
check is the search. The constants `24` and `14` are what this potential
gives; they are not tight, and no lower bound is proved. The bound counts the
splits along one run, one path of the search tree; the number of branches of
the tree is not bounded here. Only `Need` splits are counted: a search that also
splits the symbols of a rejected answer (`SymTermination`) is not covered, and
there a bounded cost need not close the search tree (`rsp_bool_unbounded`, shown
for the first levels). The depth theorems assume every typed instance
finishes within the bound, with disp's answers.
-/
import TreeCalculus.SymBisim

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## Never stuck, from the search tree -/

/-- **Every leaf of the search tree is `Done`**, decided: the search of depth
`d` from `m`, with `fuel` per run, split and resumed as `smSearch` does, ends
every branch at `Done` (no `Stuck`, no fuel or depth leaf, no `Need` without
alternatives). -/
def stuckFree (fuel : Nat) : Nat → SMachine → Bool
  | 0, _ => false
  | d + 1, m =>
    match smRun fuel m with
    | ⟨.live (.done _), _, _⟩ => true
    | ⟨.need s m', _, _⟩ =>
      match s.1.alts (freshK m') with
      | some alts => alts.all fun alt => stuckFree fuel d (substM s alt m')
      | none => false
    | _ => false

/-- **No leaf of the search tree is `Stuck`**, decided: leaves out of fuel or
depth are allowed. -/
def noStuckLeaf (fuel : Nat) : Nat → SMachine → Bool
  | 0, _ => true
  | d + 1, m =>
    match smRun fuel m with
    | ⟨.need s m', _, _⟩ =>
      match s.1.alts (freshK m') with
      | some alts => alts.all fun alt => noStuckLeaf fuel d (substM s alt m')
      | none => true
    | ⟨.stuck _ _, _, _⟩ => false
    | _ => true

theorem everyLeaf_of_stuckFree {fuel : Nat} : ∀ (d : Nat) (m : SMachine),
    stuckFree fuel d m = true → EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs) d m
  | 0, _, h => by simp [stuckFree] at h
  | d + 1, m, h => by
    show leafStep _ _ (smRun fuel m)
    simp only [stuckFree] at h
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m' =>
      cases m' with
      | done v => exact ⟨v, cs, rfl⟩
      | run => simp at h
      | ret => simp at h
    | need s m' =>
      simp only at h
      simp only [leafStep]
      split
      · rename_i alts ht
        rw [ht] at h
        simp only [List.all_eq_true] at h
        exact fun alt ha => everyLeaf_of_stuckFree d _ (h alt ha)
      · rename_i ht
        rw [ht] at h
        simp at h
    | stuck w m' => simp at h

theorem stuckFree_of_everyLeaf {fuel : Nat} : ∀ (d : Nat) (m : SMachine),
    EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs) d m → stuckFree fuel d m = true
  | 0, _, h => by obtain ⟨_, _, e⟩ := h; cases e
  | d + 1, m, h => by
    change leafStep _ _ (smRun fuel m) at h
    simp only [stuckFree]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m' =>
      cases m' with
      | done v => rfl
      | run => obtain ⟨_, _, e'⟩ := h; cases e'
      | ret => obtain ⟨_, _, e'⟩ := h; cases e'
    | need s m' =>
      simp only [leafStep] at h
      simp only
      split
      · rename_i alts ht
        rw [ht] at h
        simp only [List.all_eq_true]
        exact fun alt ha => stuckFree_of_everyLeaf d _ (h alt ha)
      · rename_i ht
        rw [ht] at h
        obtain ⟨_, _, e'⟩ := h; cases e'
    | stuck w m' => obtain ⟨_, _, e'⟩ := h; cases e'

/-- `stuckFree` decides "every leaf is `Done`". -/
theorem stuckFree_iff {fuel d : Nat} {m : SMachine} :
    stuckFree fuel d m = true ↔ EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs) d m :=
  ⟨everyLeaf_of_stuckFree d m, stuckFree_of_everyLeaf d m⟩

theorem everyLeaf_of_noStuckLeaf {fuel : Nat} : ∀ (d : Nat) (m : SMachine),
    noStuckLeaf fuel d m = true → EveryLeaf fuel (fun l => ∀ w, l ≠ .stuck w) d m
  | 0, _, _ => fun _ h => by cases h
  | d + 1, m, h => by
    show leafStep _ _ (smRun fuel m)
    simp only [noStuckLeaf] at h
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m' =>
      cases m' with
      | done v => exact fun _ h => by cases h
      | run => exact fun _ h => by cases h
      | ret => exact fun _ h => by cases h
    | need s m' =>
      simp only at h
      simp only [leafStep]
      split
      · rename_i alts ht
        rw [ht] at h
        simp only [List.all_eq_true] at h
        exact fun alt ha => everyLeaf_of_noStuckLeaf d _ (h alt ha)
      · exact fun _ h => by cases h
    | stuck w m' => simp at h

theorem noStuckLeaf_of_everyLeaf {fuel : Nat} : ∀ (d : Nat) (m : SMachine),
    EveryLeaf fuel (fun l => ∀ w, l ≠ .stuck w) d m → noStuckLeaf fuel d m = true
  | 0, _, _ => rfl
  | d + 1, m, h => by
    change leafStep _ _ (smRun fuel m) at h
    simp only [noStuckLeaf]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m' => cases m' <;> rfl
    | need s m' =>
      simp only [leafStep] at h
      simp only
      split
      · rename_i alts ht
        rw [ht] at h
        simp only [List.all_eq_true]
        exact fun alt ha => noStuckLeaf_of_everyLeaf d _ (h alt ha)
      · rfl
    | stuck w m' => exact absurd rfl (h w)

/-- `noStuckLeaf` decides "no leaf is `Stuck`". -/
theorem noStuckLeaf_iff {fuel d : Nat} {m : SMachine} :
    noStuckLeaf fuel d m = true ↔ EveryLeaf fuel (fun l => ∀ w, l ≠ .stuck w) d m :=
  ⟨everyLeaf_of_noStuckLeaf d m, noStuckLeaf_of_everyLeaf d m⟩

section
variable {φ : Tree → Tree → Tree × Nat}

/-- A pending configuration only waits. -/
theorem pend_star_eq {σ : Code → Nat → Tree} {m : SMachine} {c' : SCfg}
    (h : Star (SStep φ) (.pend σ m) c') : c' = .pend σ m := by
  generalize e : SCfg.pend σ m = c at h
  induction h with
  | refl => rfl
  | step hs _ ih =>
    subst e
    cases hs
    exact ih rfl

theorem smStep_done (v : Val) : smStep (.done v) = ⟨.live (.done v), 0, []⟩ := rfl

/-- A finished configuration has no successor. -/
theorem done_star {σ : Code → Nat → Tree} {v : Val} {c' : SCfg}
    (h : Star (SStep φ) (.sm σ (.done v)) c') : c' = .sm σ (.done v) := by
  cases h with
  | refl => rfl
  | step hs _ =>
    exfalso
    cases hs with
    | live hm => exact hm v rfl
    | split ho => simp [smStep_done] at ho
    | call hA => exact hA (by rw [smStep_done]; exact answers_nil _ _)

theorem not_sStuck_done (σ : Code → Nat → Tree) (v : Val) : ¬ SStuck φ (.sm σ (.done v)) := by
  rintro ⟨_, w, m', h⟩
  simp [smStep_done] at h

theorem not_sStuck_pend (σ : Code → Nat → Tree) (m : SMachine) : ¬ SStuck φ (.pend σ m) := id

/-- Where a stuck configuration reachable from `(σ, m)` must lie, given how the
run of `n` steps from `m` ends: after a live end, beyond it under the same
filling; after a `Need`, beyond one of its branches, under a branch filling;
after `Stuck`, anywhere. -/
def StuckBeyond (φ : Tree → Tree → Tree × Nat) (σ : Code → Nat → Tree) (c' : SCfg) : Outcome → Prop
  | .live m'' => Star (SStep φ) (.sm σ m'') c'
  | .need s m' => ∃ alts alt σ', s.1.alts (freshK m') = some alts ∧ alt ∈ alts ∧
      Star (SStep φ) (.sm σ' (substM s alt m')) c'
  | .stuck _ _ => True

/-- **A stuck configuration lies beyond the run.** If the run under a filling
from `(σ, m)` reaches a stuck configuration, then the symbolic run of `n` steps
from `m` ends at `Stuck`, or the stuck configuration is reached from where it
ends (its live end, or a branch of its `Need`). Every intermediate step of the
symbolic run is live, and a step with an unanswered call leads to a pending
configuration, which is never stuck. -/
theorem stuck_beyond : ∀ (n : Nat) (m : SMachine) (σ : Code → Nat → Tree) (c' : SCfg),
    Star (SStep φ) (.sm σ m) c' → SStuck φ c' → StuckBeyond φ σ c' (smRun n m).out
  | 0, m, σ, c', h, _ => h
  | n + 1, m, σ, c', h, hs => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      exact h
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      rcases e : smStep m with ⟨o, j, cs⟩
      cases h with
      | refl =>
        obtain ⟨_, w, m', ho⟩ := hs
        rw [e] at ho
        simp only at ho
        subst ho
        rw [smRun_succ_stop hm e (fun _ h => by cases h)]
        trivial
      | step hst hrest =>
        cases hst with
        | @live _ _ m1 _ ho _ =>
          rw [e] at ho
          simp only at ho
          subst ho
          rw [smRun_succ_live hm e]
          exact stuck_beyond n m1 σ c' hrest hs
        | @split _ σ' _ m1 s alts alt ho _ ht ha _ =>
          rw [e] at ho
          simp only at ho
          subst ho
          rw [smRun_succ_stop hm e (fun _ h => by cases h)]
          exact ⟨alts, alt, σ', ht, ha, hrest⟩
        | call _ =>
          rw [pend_star_eq hrest] at hs
          exact absurd hs (not_sStuck_pend _ _)

/-- **Every leaf `Done` means never stuck, for every filling.** If every leaf of
the depth-`d` search tree from `m` is `Done`, the run under every filling `σ`
(typed or not) and every answers `φ` never reaches a stuck configuration. Under an
untyped filling this is not progress: the run may stop at a `Need` that no alternative
instantiates to; `instR_of_stuckFree` asks a typed filling. -/
theorem neverStuck_of_everyLeaf {fuel : Nat} : ∀ (d : Nat) (m : SMachine),
    EveryLeaf fuel (fun l => ∃ v cs, l = .done v cs) d m → ∀ σ, NeverStuck φ (.sm σ m)
  | 0, _, h, _ => by obtain ⟨_, _, e⟩ := h; cases e
  | d + 1, m, h, σ => by
    intro c' hr hs
    have hb := stuck_beyond fuel m σ c' hr hs
    change leafStep _ _ (smRun fuel m) at h
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at h hb
    cases o with
    | live m' =>
      cases m' with
      | done v =>
        have := done_star (φ := φ) hb
        subst this
        exact not_sStuck_done σ v hs
      | run => obtain ⟨_, _, e'⟩ := h; cases e'
      | ret => obtain ⟨_, _, e'⟩ := h; cases e'
    | need s m' =>
      obtain ⟨alts, alt, σ', ht, ha, hr'⟩ := hb
      simp only [leafStep, ht] at h
      exact neverStuck_of_everyLeaf d _ (h alt ha) σ' c' hr' hs
    | stuck w m' => obtain ⟨_, _, e'⟩ := h; cases e'

/-- **The decided criterion**: `stuckFree` gives "never stuck" for every
filling and every answers (for an untyped filling, not progress; see
`neverStuck_of_everyLeaf`). -/
theorem neverStuck_of_stuckFree {fuel d : Nat} {m : SMachine} (h : stuckFree fuel d m = true)
    (σ : Code → Nat → Tree) : NeverStuck φ (.sm σ m) :=
  neverStuck_of_everyLeaf d m (everyLeaf_of_stuckFree d m h) σ

/-- **The start of the bisimulation, from the decided criterion**: under a typed
filling, `stuckFree` relates a state to its instance (`InstR`), so
`instR_wfBisim`, `instR_result` and `instR_diverge` apply to it. -/
theorem instR_of_stuckFree {fuel d : Nat} {m : SMachine} (h : stuckFree fuel d m = true)
    {σ : Code → Nat → Tree} (hσ : Typed σ) : InstR φ (.sm σ m) (instM σ φ m) :=
  instR_inst hσ (neverStuck_of_stuckFree h σ)

end

/-- A stuck root: the run under the filling is stuck at once. -/
theorem not_neverStuck_of_stuck {φ : Tree → Tree → Tree × Nat} {σ : Code → Nat → Tree}
    {m : SMachine} {w : Why} {m' : SMachine} (ho : (smStep m).out = .stuck w m')
    (hA : Answers σ φ (smStep m).calls) : ¬ NeverStuck φ (.sm σ m) :=
  fun h => h _ (.refl _) ⟨hA, w, m', ho⟩

/-! ## Splits along a run: a potential -/

/-- A symbol with a split table. -/
def isSplitSym : Val → Bool
  | .sym c _ => c.splits
  | _ => false

/-- A function symbol. -/
def isArrSym : Val → Bool
  | .sym c _ => c.isArr
  | _ => false

/-- The splits `k_shaped` can still ask of a value: its shape, and its head
child's (two for a symbol with a split table, one for a fork whose head child
is one). -/
def probeW (v : Val) : Nat :=
  match view v with
  | none => if isSplitSym v then 2 else 0
  | some (.fork a _) => if isSplitSym a then 1 else 0
  | some _ => 0

/-- The splits the K-discard test can still ask of the delivered value: those
of `k_shaped`, and one for the K split of a function symbol. -/
def discW (v : Val) : Nat := probeW v + if isArrSym v then 1 else 0

/-- The splits a dispatch of `f` on `x` can still ask: the head's shape, its
head child's, then the stem's `k_shaped` test or the triage's argument. -/
def headW (f x : Val) : Nat :=
  match view f with
  | none => if isSplitSym f then 4 else 0
  | some (.fork a b) =>
    match view a with
    | none => if isSplitSym a then 3 else 0
    | some .leaf => 0
    | some (.stem c) => probeW c
    | some (.fork a1 a2) => if isSplitSym x && !idBranches a1 a2 b then 1 else 0
  | some _ => 0

/-- The splits a state can still ask where it reads next (at most four). -/
def readW : SMachine → Nat
  | .run f x _ => headW f x
  | .ret v (.s b _ :: _) => discW v + probeW b
  | _ => 0

/-- **The potential**: five per unit of weight, plus what the state can still
ask where it reads. -/
def pot (m : SMachine) : Nat := 5 * m.weight + readW m

theorem probeW_le (v : Val) : probeW v ≤ 2 := by
  unfold probeW; split <;> (try split) <;> omega

theorem discW_le (v : Val) : discW v ≤ 2 := by
  cases v <;> simp [discW, probeW, view, isArrSym, isSplitSym] <;> (try split) <;> (try split) <;>
    simp_all [Code.splits, Code.isArr] <;> (try split) <;> simp_all

theorem headW_le (f x : Val) : headW f x ≤ 4 := by
  unfold headW
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega
    · exact Nat.le_trans (probeW_le _) (by omega)
    · split <;> omega
  · omega

theorem headW_le_shape {f x : Val} (h : view f ≠ none) : headW f x ≤ 3 := by
  unfold headW
  split
  · exact absurd ‹_› h
  · split
    · split <;> omega
    · omega
    · exact Nat.le_trans (probeW_le _) (by omega)
    · split <;> omega
  · omega

theorem headW_le_head {f a b x : Val} (hf : view f = some (.fork a b)) (ha : view a ≠ none) :
    headW f x ≤ 2 := by
  have := probeW_le
  unfold headW; rw [hf]; simp only
  split
  · exact absurd ‹_› ha
  · omega
  · exact this _
  · split <;> omega

theorem readW_le (m : SMachine) : readW m ≤ 4 := by
  match m with
  | .done _ => simp [readW]
  | .run f x _ => exact headW_le f x
  | .ret v [] => simp [readW]
  | .ret v (.to _ :: _) => simp [readW]
  | .ret v (.res _ :: _) => simp [readW]
  | .ret v (.s b _ :: _) =>
    have := discW_le v; have := probeW_le b
    simp only [readW]; omega

theorem pot_le (m : SMachine) : pot m ≤ 5 * m.weight + 4 := by
  have := readW_le m; unfold pot; omega

theorem le_pot (m : SMachine) : 5 * m.weight ≤ pot m := by unfold pot; omega

/-! ### Substitution and shapes -/

/-- A value that is not a symbol. -/
def NotSym (alt : Val) : Prop := ∀ c n, alt ≠ .sym c n

theorem view_mkStem (a : Val) : view (mkStem a) = some (.stem a) := by
  cases a with
  | known t => rfl
  | _ => rfl

theorem view_mkFork (a b : Val) : view (mkFork a b) = some (.fork a b) := by
  cases a <;> cases b <;> rfl

section
variable {s : SymId} {alt : Val}

theorem view_substV_leaf {v : Val} (h : view v = some .leaf) : view (substV s alt v) = some .leaf := by
  cases v with
  | known t => cases t <;> simp_all [view, substV]
  | _ => simp_all [view]

theorem view_substV_stem {v a : Val} (h : view v = some (.stem a)) :
    view (substV s alt v) = some (.stem (substV s alt a)) := by
  cases v with
  | known t => cases t <;> simp_all [view, substV]; subst h; rfl
  | hstem a' => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; exact view_mkStem _
  | _ => simp_all [view]

theorem view_substV_fork {v a b : Val} (h : view v = some (.fork a b)) :
    view (substV s alt v) = some (.fork (substV s alt a) (substV s alt b)) := by
  cases v with
  | known t => cases t <;> simp_all [view, substV]; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | hfork a' b' =>
    simp only [view, Option.some.injEq, VShape.fork.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact view_mkFork _ _
  | _ => simp_all [view]

theorem substV_sym (hn : NotSym alt) {v : Val} {c : Code} {n : Nat} (h : substV s alt v = .sym c n) :
    v = .sym c n := by
  cases v with
  | known t => simp [substV] at h
  | sym c' n' =>
    simp only [substV] at h
    split at h
    · exact absurd h (hn c n)
    · exact h
  | hstem a =>
    simp only [substV] at h
    have := view_mkStem (substV s alt a); rw [h] at this; simp [view] at this
  | hfork a b =>
    simp only [substV] at h
    have := view_mkFork (substV s alt a) (substV s alt b); rw [h] at this; simp [view] at this
  | app f a => simp [substV] at h
  | nk f => simp [substV] at h

theorem isSplitSym_eq {v : Val} (h : isSplitSym v = true) : ∃ c n, v = .sym c n ∧ c.splits = true := by
  cases v <;> simp_all [isSplitSym]

theorem isArrSym_eq {v : Val} (h : isArrSym v = true) : ∃ c n, v = .sym c n ∧ c.isArr = true := by
  cases v <;> simp_all [isArrSym]

theorem isSplitSym_substV (hn : NotSym alt) {v : Val} (h : isSplitSym (substV s alt v) = true) :
    isSplitSym v = true := by
  obtain ⟨c, n, e, hc⟩ := isSplitSym_eq h
  rw [substV_sym hn e]; exact hc

theorem isArrSym_substV (hn : NotSym alt) {v : Val} (h : isArrSym (substV s alt v) = true) :
    isArrSym v = true := by
  obtain ⟨c, n, e, hc⟩ := isArrSym_eq h
  rw [substV_sym hn e]; exact hc

theorem isSplitSym_notSym (hn : NotSym alt) : isSplitSym alt = false := by
  cases alt <;> simp_all [isSplitSym, NotSym]

theorem probeW_fork {v a b : Val} (h : view v = some (.fork a b)) :
    probeW v = if isSplitSym a then 1 else 0 := by
  unfold probeW; rw [h]

theorem probeW_none {v : Val} (h : view v = none) : probeW v = if isSplitSym v then 2 else 0 := by
  unfold probeW; rw [h]

theorem probeW_leaf {v : Val} (h : view v = some .leaf) : probeW v = 0 := by
  unfold probeW; rw [h]

theorem probeW_stem {v a : Val} (h : view v = some (.stem a)) : probeW v = 0 := by
  unfold probeW; rw [h]

end

/-- What a split alternative of `s` is: not a symbol, asking `k_shaped` at
most what `s` asks (at most one more split), with a shape when `s` has a split
table, and nothing left for the K-discard test when `s` is a function symbol. -/
structure AltOK (s : SymId) (alt : Val) : Prop where
  notSym : NotSym alt
  probe : probeW alt ≤ 1
  probe_le : probeW alt ≤ probeW (.sym s.1 s.2)
  shape : s.1.splits = true → view alt ≠ none
  arr : s.1.isArr = true → discW alt = 0

set_option linter.unusedSimpArgs false in
theorem altOK_of_mem {s : SymId} {k : Nat} {alts : List Val} (h : s.1.alts k = some alts)
    {alt : Val} (ha : alt ∈ alts) : AltOK s alt := by
  obtain ⟨c, n⟩ := s
  cases c with
  | nat =>
    simp only [Code.alts, Code.table, Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [view]), (by simp [Code.isArr])⟩
  | bool =>
    simp only [Code.alts, Code.table, Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [view]), (by simp [Code.isArr])⟩
  | tree =>
    simp only [Code.alts, Code.table, Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [view]), (by simp [Code.isArr])⟩
  | arr d c =>
    simp only [Code.alts, Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]), (by simp [Code.splits]), (fun _ => (by simp [probeW, discW, view, isSplitSym, isArrSym, Code.splits, Code.isArr]))⟩
  | quot b nf => simp [Code.alts, Code.table] at h

theorem block_eq {v : Val} {s : SymId} (h : block v = .need s) : v = .sym s.1 s.2 ∧ s.1.splits = true := by
  cases v with
  | sym c n =>
    simp only [block] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | _ => simp [block] at h

section
variable {s : SymId} {alt : Val}

/-- `k_shaped` asks no more of a substituted value. -/
theorem probeW_substV (ha : AltOK s alt) (v : Val) : probeW (substV s alt v) ≤ probeW v := by
  cases v with
  | known t => exact Nat.le_refl _
  | sym c n =>
    simp only [substV]
    split
    · rename_i e; rw [← e] at ha; exact ha.probe_le
    · exact Nat.le_refl _
  | hstem a => rw [probeW_stem (view_substV_stem (a := a) rfl), probeW_stem (a := a) rfl]; exact Nat.le_refl _
  | hfork a b =>
    rw [probeW_fork (view_substV_fork (a := a) (b := b) rfl), probeW_fork (a := a) (b := b) rfl]
    split
    · rename_i h; rw [isSplitSym_substV ha.notSym h]; exact Nat.le_refl _
    · exact Nat.zero_le _
  | app f a => exact Nat.le_refl _
  | nk f => exact Nat.le_refl _

/-- **Where `k_shaped` needs `s`, substituting an alternative of `s` asks
strictly less.** -/
theorem probeW_dec (ha : AltOK s alt) {v : Val} (hk : kProbe v = .blk (.need s)) :
    probeW (substV s alt v) < probeW v := by
  unfold kProbe at hk
  rcases hv : view v with _ | sh
  · rw [hv] at hk
    simp only at hk
    split at hk
    · cases hk
    · simp only [Probe.blk.injEq] at hk
      obtain ⟨rfl, hs⟩ := block_eq hk
      have h1 : probeW (.sym s.1 s.2) = 2 := by simp [probeW, view, isSplitSym, hs]
      rw [h1, substV]; simp only [↓reduceIte]
      have := ha.probe; omega
  · rw [hv] at hk
    simp only at hk
    cases sh with
    | leaf => cases hk
    | stem _ => cases hk
    | fork a w =>
      simp only at hk
      rcases hva : view a with _ | sha
      · rw [hva] at hk
        simp only [Probe.blk.injEq] at hk
        obtain ⟨rfl, hs⟩ := block_eq hk
        rw [probeW_fork (view_substV_fork hv), probeW_fork hv]
        simp only [substV, ↓reduceIte]
        rw [isSplitSym_notSym ha.notSym]
        simp [isSplitSym, hs]
      · rw [hva] at hk; cases sha <;> cases hk

theorem isArr_substV_le (ha : AltOK s alt) (v : Val) :
    (if isArrSym (substV s alt v) then 1 else 0) ≤ (if isArrSym v then 1 else 0) := by
  split
  · rename_i h; rw [isArrSym_substV ha.notSym h]; exact Nat.le_refl _
  · exact Nat.zero_le _

theorem discW_substV (ha : AltOK s alt) (v : Val) : discW (substV s alt v) ≤ discW v := by
  have := probeW_substV ha v; have := isArr_substV_le ha v
  unfold discW; omega

theorem discW_dec (ha : AltOK s alt) {v : Val} (hk : kProbe v = .blk (.need s)) :
    discW (substV s alt v) < discW v := by
  have := probeW_dec ha hk; have := isArr_substV_le ha v
  unfold discW; omega

/-- The K split of a function symbol leaves nothing for the K-discard test. -/
theorem discW_ksplit (ha : AltOK s alt) (hs : s.1.isArr = true) :
    discW (substV s alt (.sym s.1 s.2)) < discW (.sym s.1 s.2) := by
  have hns : s.1.splits = false := by
    obtain ⟨c, n⟩ := s; cases c <;> simp_all [Code.isArr, Code.splits]
  simp only [substV, ↓reduceIte, ha.arr hs]
  simp [discW, probeW, view, isSplitSym, isArrSym, hns, hs]

end

/-! ### Where a `Need` stands, and what a split leaves -/

theorem sTail_needAt {v b x : Val} {rest : List SFrame} {back back' : SMachine} {s : SymId}
    (h : (sTail v b x rest back).1 = .need s back') : back' = back ∧ kProbe b = .blk (.need s) := by
  unfold sTail at h
  rcases hk : kProbe b with u | _ | bl
  · simp [hk] at h
  · simp [hk] at h
  · simp only [hk] at h
    split at h
    · simp at h
    · cases bl with
      | need s0 => simp only [Outcome.ofBlk, Outcome.need.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
      | stuck w => simp [Outcome.ofBlk] at h

theorem sDiscard_needAt {v b : Val} {rest : List SFrame} {bl : Blk} {back back' : SMachine} {s : SymId}
    (h : (sDiscard v b rest bl back).1 = .need s back') :
    back' = back ∧ (bl = .need s ∨ (v = .sym s.1 s.2 ∧ s.1.isArr = true)) := by
  have hb : ∀ {bl : Blk}, (Outcome.ofBlk bl back) = .need s back' → back' = back ∧ bl = .need s := by
    intro bl h
    cases bl with
    | need s0 => simp only [Outcome.ofBlk, Outcome.need.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | stuck w => simp [Outcome.ofBlk] at h
  unfold sDiscard at h
  rcases hk : kProbe b with u | _ | bl'
  · simp only [hk] at h
    split at h
    · simp at h
    · exact ⟨(hb h).1, .inl (hb h).2⟩
  all_goals
    simp only [hk] at h
    split at h
    · rename_i c n
      split at h
      · rename_i hc
        simp only [Outcome.need.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, .inr ⟨rfl, hc⟩⟩
      · exact ⟨(hb h).1, .inl (hb h).2⟩
    · exact ⟨(hb h).1, .inl (hb h).2⟩

theorem readW_ret_s (s : SymId) (alt v b x : Val) (rest : List SFrame) :
    readW (substM s alt (.ret v (.s b x :: rest))) = discW (substV s alt v) + probeW (substV s alt b) := rfl

theorem pot_ret_s (v b x : Val) (rest : List SFrame) :
    pot (.ret v (.s b x :: rest)) = 5 * (sStackW rest + 5) + (discW v + probeW b) := by
  simp [pot, readW, SMachine.weight, sStackW, SFrame.w]; omega

/-- **A `Need` met while delivering leaves less potential, for every
alternative**: at the frame where it stands, the substitution asks less there;
deeper, the state is lighter. -/
theorem sDeliver_pot : ∀ (st : List SFrame) (v : Val) {s : SymId} {back : SMachine} {alt : Val},
    (sDeliver v st).1 = .need s back → AltOK s alt → pot (substM s alt back) < pot (.ret v st)
  | [], _, _, _, _, h, _ => by simp [sDeliver] at h
  | .to _ :: _, _, _, _, _, h, _ => by simp [sDeliver] at h
  | .res _ :: _, _, _, _, _, h, _ => by simp [sDeliver] at h
  | .s b x :: rest, v, s, back, alt, h, ha => by
    simp only [sDeliver] at h
    rcases hk : kProbe v with w | _ | bl
    · simp only [hk] at h
      have := sDeliver_pot rest w h ha
      have := pot_le (.ret w rest)
      have := le_pot (.ret v (.s b x :: rest))
      simp only [SMachine.weight, sStackW, SFrame.w] at *
      omega
    · simp only [hk] at h
      obtain ⟨rfl, hb⟩ := sTail_needAt h
      rw [pot, substM_weight, readW_ret_s, pot_ret_s]
      have := discW_substV ha v
      have := probeW_dec ha hb
      simp only [SMachine.weight, sStackW, SFrame.w]
      omega
    · simp only [hk] at h
      obtain ⟨rfl, hb⟩ := sDiscard_needAt h
      rw [pot, substM_weight, readW_ret_s, pot_ret_s]
      have := probeW_substV ha b
      simp only [SMachine.weight, sStackW, SFrame.w]
      rcases hb with rfl | ⟨rfl, harr⟩
      · have := discW_dec ha hk; omega
      · have := discW_ksplit ha harr; omega

theorem headW_sym_split {s : SymId} (hs : s.1.splits = true) (x : Val) :
    headW (.sym s.1 s.2) x = 4 := by
  simp [headW, view, isSplitSym, hs]

/-- **A `Need` met at a dispatch stands at the dispatched state, and every
alternative asks less there.** -/
theorem sDispatchR_needAt {f x : Val} {st : List SFrame} {s : SymId} {back : SMachine} {alt : Val}
    (h : (sDispatchR f x st).out = .need s back) (ha : AltOK s alt) :
    back = .run f x st ∧ headW (substV s alt f) (substV s alt x) < headW f x := by
  have hb : ∀ {bl : Blk}, Outcome.ofBlk bl (.run f x st) = .need s back →
      back = .run f x st ∧ bl = .need s := by
    intro bl h
    cases bl with
    | need s0 => simp only [Outcome.ofBlk, Outcome.need.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | stuck w => simp [Outcome.ofBlk] at h
  unfold sDispatchR at h
  rcases hf : view f with _ | sh
  · simp only [hf] at h
    split at h
    · simp at h
    · obtain ⟨rfl, hbl⟩ := hb h
      obtain ⟨rfl, hs⟩ := block_eq hbl
      refine ⟨rfl, ?_⟩
      rw [headW_sym_split hs]
      simp only [substV, ↓reduceIte]
      have := headW_le_shape (x := substV s alt x) (ha.shape hs)
      omega
  · simp only [hf] at h
    cases sh with
    | leaf => simp at h
    | stem _ => simp at h
    | fork a b =>
      simp only at h
      have hf' := view_substV_fork (s := s) (alt := alt) hf
      rcases hva : view a with _ | sha
      · simp only [hva] at h
        obtain ⟨rfl, hbl⟩ := hb h
        obtain ⟨rfl, hs⟩ := block_eq hbl
        refine ⟨rfl, ?_⟩
        have h3 : headW f x = 3 := by unfold headW; rw [hf]; simp [view, isSplitSym, hs]
        simp only [substV, ↓reduceIte] at hf'
        have := headW_le_head (x := substV s alt x) hf' (ha.shape hs)
        omega
      · simp only [hva] at h
        cases sha with
        | leaf => simp at h
        | stem c =>
          simp only at h
          rcases hk : kProbe c with u | _ | bl
          · simp [hk] at h
          · simp [hk] at h
          · simp only [hk] at h
            split at h
            · simp at h
            · obtain ⟨rfl, rfl⟩ := hb h
              refine ⟨rfl, ?_⟩
              have hva' := view_substV_stem (s := s) (alt := alt) hva
              have e1 : headW f x = probeW c := by simp [headW, hf, hva]
              have e2 : headW (substV s alt f) (substV s alt x) = probeW (substV s alt c) := by
                simp [headW, hf', hva']
              rw [e1, e2]
              exact probeW_dec ha hk
        | fork a1 a2 =>
          simp only at h
          rcases hvx : view x with _ | shx
          · simp only [hvx] at h
            split at h
            · simp at h
            · rename_i hid
              obtain ⟨rfl, hbl⟩ := hb h
              obtain ⟨rfl, hs⟩ := block_eq hbl
              refine ⟨rfl, ?_⟩
              have hva' := view_substV_fork (s := s) (alt := alt) hva
              have e1 : headW f (.sym s.1 s.2) = 1 := by simp [headW, hf, hva, isSplitSym, hs, hid]
              have e2 : headW (substV s alt f) (substV s alt (.sym s.1 s.2)) = 0 := by
                simp only [headW, hf', hva']
                simp only [substV, ↓reduceIte, isSplitSym_notSym ha.notSym]
                simp
              rw [e1, e2]; omega
          · simp only [hvx] at h
            cases shx <;> simp at h

theorem sDispatch_needAt {f x : Val} {st : List SFrame} {s : SymId} {back : SMachine} {alt : Val}
    (h : (sDispatch f x st).out = .need s back) (ha : AltOK s alt) :
    back = .run f x st ∧ headW (substV s alt f) (substV s alt x) < headW f x := by
  unfold sDispatch at h
  split at h
  · simp at h
  · exact sDispatchR_needAt h ha

theorem pot_lt_of_lighter {m m' : SMachine} (h : m'.weight < m.weight) : pot m' < pot m := by
  have := pot_le m'; have := le_pot m; omega

theorem pot_run_subst (s : SymId) (alt f x : Val) (st : List SFrame) :
    pot (substM s alt (.run f x st)) = 5 * (SMachine.run f x st).weight + headW (substV s alt f) (substV s alt x) := by
  rw [pot, substM_weight]; rfl

/-- **Settling, for the potential**: it stays put or lands lighter, and a
`Need` met while settling leaves less potential for every alternative. -/
theorem sSettleF_pot : ∀ (n : Nat) (m : SMachine),
    (∀ m', (sSettleF n m).1 = .live m' → m' = m ∨ m'.weight < m.weight) ∧
    (∀ s back alt, (sSettleF n m).1 = .need s back → AltOK s alt → pot (substM s alt back) < pot m)
  | 0, m => ⟨fun m' h => by simp only [sSettleF, Outcome.live.injEq] at h; exact .inl h.symm,
      fun _ _ _ h => by simp [sSettleF] at h⟩
  | _ + 1, .done v => ⟨fun m' h => by simp only [sSettleF, Outcome.live.injEq] at h; exact .inl h.symm,
      fun _ _ _ h => by simp [sSettleF] at h⟩
  | n + 1, .ret v st => by
    rcases e : sDeliver v st with ⟨o, cs⟩
    have hw : ∀ m'', o = .live m'' → m''.weight < (SMachine.ret v st).weight := by
      intro m'' ho; subst ho
      have := sDeliver_weight st v (m' := m'') (by rw [e])
      simpa [SMachine.weight] using this
    cases o with
    | live m'' =>
      have ih := sSettleF_pot n m''
      have h1 := hw m'' rfl
      simp only [sSettleF, e]
      refine ⟨fun m' h => ?_, fun s back alt h ha => ?_⟩
      · rcases ih.1 m' h with rfl | h2
        · exact .inr h1
        · exact .inr (by omega)
      · exact Nat.lt_trans (ih.2 s back alt h ha) (pot_lt_of_lighter h1)
    | need s0 back0 =>
      simp only [sSettleF, e]
      refine ⟨(fun m' h => by cases h), fun s back alt h ha => ?_⟩
      simp only [Outcome.need.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sDeliver_pot st v (by rw [e]) ha
    | stuck w m0 =>
      simp only [sSettleF, e]
      exact ⟨(fun m' h => by cases h), (fun s back alt h _ => by cases h)⟩
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · have ih := sSettleF_pot n (.ret (mkStem x) st)
      have h1 : (SMachine.ret (mkStem x) st).weight < (SMachine.run f x st).weight := by
        simp [SMachine.weight]
      refine ⟨fun m' h => ?_, fun s back alt h ha => ?_⟩
      · rcases ih.1 m' h with rfl | h2
        · exact .inr h1
        · exact .inr (by omega)
      · exact Nat.lt_trans (ih.2 s back alt h ha) (pot_lt_of_lighter h1)
    · rename_i u _
      have ih := sSettleF_pot n (.ret (mkFork u x) st)
      have h1 : (SMachine.ret (mkFork u x) st).weight < (SMachine.run f x st).weight := by
        simp [SMachine.weight]
      refine ⟨fun m' h => ?_, fun s back alt h ha => ?_⟩
      · rcases ih.1 m' h with rfl | h2
        · exact .inr h1
        · exact .inr (by omega)
      · exact Nat.lt_trans (ih.2 s back alt h ha) (pot_lt_of_lighter h1)
    · exact ⟨fun m' h => by simp only [Outcome.live.injEq] at h; exact .inl h.symm,
        fun _ _ _ h => by cases h⟩

/-- **A `Need` step leaves less potential, for every alternative**: the split
asks strictly less where the state reads, or the state where the `Need` stands
is lighter than the step's start. -/
theorem smStep_pot {m : SMachine} {s : SymId} {back : SMachine} {alt : Val}
    (h : (smStep m).out = .need s back) (ha : AltOK s alt) : pot (substM s alt back) < pot m := by
  have hset := sSettleF_pot (m.weight + 1) m
  unfold smStep at h
  split at h
  · rename_i f x st cs e
    have hs : sSettleF (m.weight + 1) m = (.live (.run f x st), cs) := e
    rw [hs] at hset
    obtain ⟨rfl, hdec⟩ := sDispatch_needAt (st := st) h ha
    have hlt : pot (substM s alt (.run f x st)) < pot (.run f x st) := by
      rw [pot_run_subst, pot]; simp only [readW]; omega
    rcases hset.1 _ rfl with e' | e'
    · rw [← e']; exact hlt
    · exact Nat.lt_trans hlt (pot_lt_of_lighter e')
  · rename_i o cs _ e
    have hs : sSettleF (m.weight + 1) m = (o, cs) := e
    rw [hs] at hset
    simp only at h
    subst h
    exact hset.2 s back alt rfl ha

/-- **The potential along a run**: a live run counting `k` dispatches lands at
most `24 k` higher; a run ending at a `Need`, after substituting any
alternative, at least one lower than that. -/
theorem smRun_pot : ∀ (n : Nat) (m : SMachine),
    (∀ m', (smRun n m).out = .live m' → pot m' ≤ pot m + 24 * (smRun n m).steps) ∧
    (∀ s back alt, (smRun n m).out = .need s back → AltOK s alt →
      pot (substM s alt back) + 1 ≤ pot m + 24 * (smRun n m).steps)
  | 0, m => ⟨fun m' h => by simp only [smRun, Outcome.live.injEq] at h; subst h; simp [smRun],
      fun _ _ _ h => by simp [smRun] at h⟩
  | n + 1, m => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      exact ⟨fun m' h => by simp only [smRun, Outcome.live.injEq] at h; subst h; simp [smRun],
        fun _ _ _ h => by simp [smRun] at h⟩
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      have hw := smStep_weight hm
      rcases e : smStep m with ⟨o, j, cs⟩
      rw [e] at hw
      simp only at hw
      rcases hw with ⟨m1, rfl, hj, h3⟩ | ⟨rfl, _, h3⟩
      · rw [smRun_succ_live hm e]
        obtain ⟨ih1, ih2⟩ := smRun_pot n m1
        have hp : pot m1 ≤ pot m + 24 * j := by
          have := pot_le m1; have := le_pot m; omega
        refine ⟨fun m' h => ?_, fun s back alt h ha => ?_⟩
        · have := ih1 m' h; simp only at this ⊢; omega
        · have := ih2 s back alt h ha; simp only at this ⊢; omega
      · rw [smRun_succ_stop hm e h3]
        refine ⟨fun m' h => absurd h (h3 m'), fun s back alt h ha => ?_⟩
        have := smStep_pot (m := m) (by rw [e]; exact h) ha
        simp only; omega

/-- A live step lands at most `24` higher per dispatch it counts. -/
theorem smStep_pot_live {m m' : SMachine} (hm : ∀ v, m ≠ .done v) (h : (smStep m).out = .live m') :
    pot m' ≤ pot m + 24 * (smStep m).steps := by
  rcases smStep_weight hm with ⟨m1, h1, hj, h3⟩ | ⟨_, _, h3⟩
  · rw [h1] at h
    cases h
    have := pot_le m'; have := le_pot m; omega
  · exact absurd h (h3 m')

/-! ### Splits along the run under a filling -/

section
variable (φ : Tree → Tree → Tree × Nat)

/-- **The run under a filling, counted**: `SRunN φ c D S c'` is a run of
`SStep φ` from `c` to `c'` (its constructors are `SStep`'s) counting `D`
symbolic dispatches and `S` splits. -/
inductive SRunN : SCfg → Nat → Nat → SCfg → Prop where
  | refl (c : SCfg) : SRunN c 0 0 c
  | live {σ : Code → Nat → Tree} {m m' : SMachine} {D S : Nat} {c : SCfg} : (∀ v, m ≠ .done v) →
      (smStep m).out = .live m' → Answers σ φ (smStep m).calls →
      SRunN (.sm σ m') D S c → SRunN (.sm σ m) ((smStep m).steps + D) S c
  | split {σ σ' : Code → Nat → Tree} {m m' : SMachine} {s : SymId} {alts : List Val} {alt : Val}
      {D S : Nat} {c : SCfg} :
      (smStep m).out = .need s m' → Answers σ φ (smStep m).calls →
      s.1.alts (freshK m') = some alts → alt ∈ alts → BranchInst σ φ s (freshK m') alt σ' →
      SRunN (.sm σ' (substM s alt m')) D S c → SRunN (.sm σ m) D (S + 1) c
  | call {σ : Code → Nat → Tree} {m : SMachine} {D S : Nat} {c : SCfg} :
      ¬ Answers σ φ (smStep m).calls → SRunN (.pend σ m) D S c → SRunN (.sm σ m) D S c
  | wait {σ : Code → Nat → Tree} {m : SMachine} {D S : Nat} {c : SCfg} :
      SRunN (.pend σ m) D S c → SRunN (.pend σ m) D S c

/-- The potential of a configuration. -/
def potC : SCfg → Nat
  | .sm _ m => pot m
  | .pend _ m => pot m

end

section
variable {φ : Tree → Tree → Tree × Nat}

/-- **Every run under a filling is counted**, and every counted run is one. -/
theorem star_iff_srunN {c c' : SCfg} : Star (SStep φ) c c' ↔ ∃ D S, SRunN φ c D S c' := by
  constructor
  · intro h
    induction h with
    | refl c => exact ⟨0, 0, .refl c⟩
    | step hs _ ih =>
      obtain ⟨D, S, hr⟩ := ih
      cases hs with
      | live hm ho hA => exact ⟨_, _, .live hm ho hA hr⟩
      | split ho hA ht ha hb => exact ⟨_, _, .split ho hA ht ha hb hr⟩
      | call hA => exact ⟨_, _, .call hA hr⟩
      | wait => exact ⟨_, _, .wait hr⟩
  · rintro ⟨D, S, h⟩
    induction h with
    | refl c => exact .refl c
    | live hm ho hA _ ih => exact .step (.live hm ho hA) ih
    | split ho hA ht ha hb _ ih => exact .step (.split ho hA ht ha hb) ih
    | call hA _ ih => exact .step (.call hA) ih
    | wait _ ih => exact .step .wait ih

/-- **Splits along a run are paid for by its dispatches**: a run under a
filling counting `D` dispatches makes at most `pot` of its start plus `24 D`
splits. -/
theorem srunN_splits {c c' : SCfg} {D S : Nat} (h : SRunN φ c D S c') : S + potC c' ≤ potC c + 24 * D := by
  induction h with
  | refl c => simp
  | live hm ho _ _ ih =>
    have := smStep_pot_live hm ho
    simp only [potC] at ih ⊢; omega
  | split ho _ ht ha _ _ ih =>
    have := smStep_pot ho (altOK_of_mem ht ha)
    simp only [potC] at ih ⊢; omega
  | call _ _ ih => simpa [potC] using ih
  | wait _ ih => exact ih

theorem srunN_pend {σ : Code → Nat → Tree} {m : SMachine} {D S : Nat} {c : SCfg}
    (h : SRunN φ (.pend σ m) D S c) : c = .pend σ m := by
  generalize e : SCfg.pend σ m = c0 at h
  induction h with
  | refl => rfl
  | live => cases e
  | split => cases e
  | call => cases e
  | wait _ ih => exact ih e

/-- A counted run between symbolic configurations is matched by the instance:
its dispatches plus its calls' charges. -/
theorem srunN_reach {σ σ' : Code → Nat → Tree} {m m' : SMachine} {D S : Nat}
    (h : SRunN φ (.sm σ m) D S (.sm σ' m')) : ∃ C, MReach (instM σ φ m) (D + C) (instM σ' φ m') := by
  generalize e1 : SCfg.sm σ m = c1 at h
  generalize e2 : SCfg.sm σ' m' = c2 at h
  induction h generalizing σ m with
  | refl c =>
    subst e2; cases e1
    exact ⟨0, MReach.refl _⟩
  | @live σ0 m0 m1 D0 S0 c0 hm ho hA _ ih =>
    cases e1
    obtain ⟨C, hC⟩ := ih rfl e2
    refine ⟨charges σ0 φ (smStep m0).calls + C, ?_⟩
    have := (tgt_live hA ho).trans hC
    unfold stepCost at this
    rw [show (smStep m0).steps + charges σ0 φ (smStep m0).calls + (D0 + C) =
      (smStep m0).steps + D0 + (charges σ0 φ (smStep m0).calls + C) by omega] at this
    exact this
  | @split σ0 σ1 m0 m1 s alts alt D0 S0 c0 ho hA ht ha hb _ ih =>
    cases e1
    obtain ⟨C, hC⟩ := ih rfl e2
    refine ⟨stepCost φ σ0 m0 + C, ?_⟩
    have := (tgt_split hA ho hb).trans hC
    rw [show stepCost φ σ0 m0 + (D0 + C) = D0 + (stepCost φ σ0 m0 + C) by omega] at this
    exact this
  | call _ hr _ =>
    subst e2; cases e1
    exact absurd (srunN_pend hr) (by simp)
  | wait => cases e1

/-- **Splits along a run of `n` concrete steps.** A run under a filling from
`(σ, m)` to `(σ', m')` with `S` splits corresponds to `n` concrete steps of the
instance (its dispatches and its calls' charges, `srunN_reach`), and
`S ≤ pot m + 24 n`. -/
theorem srunN_splits_reach {σ σ' : Code → Nat → Tree} {m m' : SMachine} {D S : Nat}
    (h : SRunN φ (.sm σ m) D S (.sm σ' m')) :
    ∃ n, MReach (instM σ φ m) n (instM σ' φ m') ∧ S ≤ pot m + 24 * n := by
  obtain ⟨C, hC⟩ := srunN_reach h
  have := srunN_splits h
  simp only [potC] at this
  exact ⟨D + C, hC, by omega⟩

/-- **When the instance finishes within `N` steps, any run under the filling
makes at most `pot m + 24 N` splits.** -/
theorem srunN_splits_le {σ σ' : Code → Nat → Tree} {m m' : SMachine} {D S N : Nat} {R : Tree}
    (h : SRunN φ (.sm σ m) D S (.sm σ' m')) (hN : mSettle (mAdvance (instM σ φ m) N) = .done R) :
    S ≤ pot m + 24 * N := by
  obtain ⟨n, hn, hS⟩ := srunN_splits_reach h
  have := (hn.done_of hN).1
  omega

end

/-! ### A depth for the search -/

/-- The budget of a branch, without a fuel bound: if every typed instance of
`m` finishes within `B` steps and a run from `m` stops at `Need` after `k`
dispatches, every typed instance of each branch finishes within `B - k`, and
`k ≤ B`. -/
theorem branch_budget' {fuel : Nat} {m : SMachine} {B : Nat}
    (hfin : ∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R)
    {s : SymId} {m' : SMachine} {k : Nat} {cs : List SCall}
    (e : smRun fuel m = ⟨.need s m', k, cs⟩) {alts : List Val} (ht : s.1.alts (freshK m') = some alts)
    {alt : Val} (ha : alt ∈ alts) :
    k ≤ B ∧
    ∀ σ', Typed σ' → ∃ R, mSettle (mAdvance (instM σ' dispAns (substM s alt m')) (B - k)) = .done R := by
  have hcut : ∀ σ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R →
      k ≤ B ∧ mSettle (mAdvance (instM σ dispAns m') (B - k)) = .done R := by
    intro σ R hR
    obtain ⟨h1, h2⟩ := (smRun_sim fuel m) σ dispAns
    have hA := h2 dispAns_truthful ⟨B, R, hR⟩
    have hS := h1 hA
    rw [e] at hS
    obtain ⟨hle, hR'⟩ := hS.done_of hR
    exact ⟨by simp only at hle; omega, settle_done_mono hR' (by simp only at hle ⊢; omega)⟩
  obtain ⟨R0, h0⟩ := hfin _ typed_dflt
  refine ⟨(hcut _ _ h0).1, fun σ' hσ' => ?_⟩
  obtain ⟨σ, hσ, e2⟩ := split_back_alts hσ' ht ha m' (φ := dispAns)
  obtain ⟨R, hR⟩ := hfin σ hσ
  exact ⟨R, by rw [← e2]; exact (hcut σ R hR).2⟩

/-- **A depth that suffices.** If every typed instance of `m` (with disp's
answers) finishes within `B` concrete steps, a search deeper than
`pot m + 24 B` has no leaf out of depth, whatever the fuel: along each path,
each split lowers the potential by one, and each dispatch, which the instance
pays for, raises it by at most `24`. -/
theorem everyLeaf_noDepth {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (B : Nat),
    (∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R) →
    pot m + 24 * B < d → EveryLeaf fuel (· ≠ .depth) d m
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, m, B, hfin, hd => by
    show leafStep _ _ (smRun fuel m)
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    cases o with
    | live m' => cases m' <;> exact fun h => by cases h
    | need s m' =>
      simp only [leafStep]
      split
      · rename_i alts ht
        intro alt ha
        obtain ⟨hk, h1⟩ := branch_budget' hfin e ht ha
        have hp := (smRun_pot fuel m).2 s m' alt (by rw [e]) (altOK_of_mem ht ha)
        rw [e] at hp
        simp only at hp
        exact everyLeaf_noDepth d _ (B - k) h1 (by omega)
      · exact fun h => by cases h
    | stuck w m' => exact fun h => by cases h

/-- A claim's start has potential at most `14`. -/
theorem pot_claim (f : Tree) (c : Code) : pot (.run (.known f) (.sym c 0) []) ≤ 14 := by
  have := pot_le (.run (.known f) (.sym c 0) [])
  simpa [SMachine.weight, sStackW] using this

theorem claim_fin {N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) :
    ∀ σ, Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns (.run (.known f) (.sym c 0) [])) N) = .done R := by
  intro σ hσ
  obtain ⟨R, K, hE, hK⟩ := hfin _ (hσ c 0)
  refine ⟨R, ?_⟩
  rw [instM_claimRoot]
  exact settle_done_mono ((evalDisp_iff_reach.1 hE).1.trans (mSettle_done R)) hK

/-- **No leaf of a claim's search is out of depth** when `f` finishes within
`N` steps on every member of `c` and the depth is above `24 N + 14`. -/
theorem checkClaim_noDepth {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hd : 24 * N + 14 < depth) :
    EveryLeaf fuel (· ≠ .depth) depth (.run (.known f) (.sym c 0) []) :=
  everyLeaf_noDepth depth _ N (claim_fin hfin) (by have := pot_claim f c; omega)

/-! ### Together: never stuck and complete from the bounds and a decided check -/

/-- **From the concrete bound and a decided check, every leaf is `Done`.** If
`f` finishes within `N` steps on every member of `c`, the fuel is above
`5 N + 2`, the depth above `24 N + 14`, and the search reports no `Stuck` leaf
(`noStuckLeaf`, decided), then every leaf is `Done` (`stuckFree`). -/
theorem claim_stuckFree {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hw : 5 * N + 2 < fuel)
    (hd : 24 * N + 14 < depth) (hns : noStuckLeaf fuel depth (.run (.known f) (.sym c 0) []) = true) :
    stuckFree fuel depth (.run (.known f) (.sym c 0) []) = true := by
  have h := (checkClaim_noFuel hfin hw (depth := depth)).and _ _
    ((checkClaim_noDepth hfin hd (fuel := fuel)).and _ _
      ((everyLeaf_table fuel depth _).and _ _ (everyLeaf_of_noStuckLeaf depth _ hns)))
  refine stuckFree_of_everyLeaf depth _ (h.mono (fun l hl => ?_) depth _)
  obtain ⟨hf, hdp, ht, hs⟩ := hl
  cases l with
  | done v cs => exact ⟨v, cs, rfl⟩
  | stuck w => exact absurd rfl (hs w)
  | fuel => exact absurd rfl hf
  | depth => exact absurd rfl hdp
  | noTable s => exact absurd rfl (ht s)

/-- **Never stuck, derived**: under the same hypotheses, the run under every
filling and every answers from the claim's start is never stuck; so, under a
typed filling, the start is related to its instance (`InstR`) and
`instR_wfBisim` applies from it. -/
theorem claim_neverStuck {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hw : 5 * N + 2 < fuel)
    (hd : 24 * N + 14 < depth) (hns : noStuckLeaf fuel depth (.run (.known f) (.sym c 0) []) = true)
    (φ : Tree → Tree → Tree × Nat) (σ : Code → Nat → Tree) :
    NeverStuck φ (.sm σ (.run (.known f) (.sym c 0) [])) :=
  neverStuck_of_stuckFree (claim_stuckFree hfin hw hd hns) σ

/-- **Completeness relative to fuel, with the depth and stuck hypotheses
discharged**: if `f` finishes within `N` steps on every member of `c`, the fuel
is above `5 N + 2`, the depth above `24 N + 14`, the search reports no `Stuck`
leaf (decided), and the check accepts every `Done` value, `checkClaim` proves
the claim. -/
theorem checkClaim_complete_bounded {chk : Val → Bool} {fuel depth N : Nat} {f : Tree} {c : Code}
    (hfin : ∀ t, c.Mem t → ∃ R K, EvalDisp f t R K ∧ K ≤ N) (hw : 5 * N + 2 < fuel)
    (hd : 24 * N + 14 < depth) (hns : noStuckLeaf fuel depth (.run (.known f) (.sym c 0) []) = true)
    (hacc : EveryLeaf fuel (fun l => ∀ v cs, l = .done v cs → chk v = true) depth
      (.run (.known f) (.sym c 0) [])) :
    ∃ b, checkClaim chk fuel depth f c = .proved b :=
  checkClaim_complete hfin hw
    (((everyLeaf_of_noStuckLeaf depth _ hns).and _ _ (checkClaim_noDepth hfin hd)).mono
      (fun _ hl => hl) depth _) hacc

/-! ### Examples -/

/-- The start of a claim. -/
def claimRoot (f : Tree) (c : Code) : SMachine := .run (.known f) (.sym c 0) []

/-- **Where the criterion holds**: `{f} => f t` and `{f} => f (f t)` on a
`Nat → Nat` symbol. Every leaf of their search trees is `Done` (for
`{f} => f (f t)` after the K split), so the run under every filling is never
stuck. At depth `1` the second has a leaf out of depth: no leaf is `Stuck`,
but not every leaf is `Done`, and `stuckFree` says no. -/
theorem stuckFree_examples :
    stuckFree 10 1 (claimRoot dispApply (.arr .nat .nat)) = true ∧
    stuckFree 10 2 (claimRoot dispTwice (.arr .nat .nat)) = true ∧
    stuckFree 10 1 (claimRoot dispTwice (.arr .nat .nat)) = false ∧
    noStuckLeaf 10 1 (claimRoot dispTwice (.arr .nat .nat)) = true := by
  decide

theorem dispApply_neverStuck (φ : Tree → Tree → Tree × Nat) (σ : Code → Nat → Tree) :
    NeverStuck φ (.sm σ (claimRoot dispApply (.arr .nat .nat))) :=
  neverStuck_of_stuckFree (fuel := 10) (d := 1) stuckFree_examples.1 σ

theorem dispTwice_neverStuck (φ : Tree → Tree → Tree × Nat) (σ : Code → Nat → Tree) :
    NeverStuck φ (.sm σ (claimRoot dispTwice (.arr .nat .nat))) :=
  neverStuck_of_stuckFree (fuel := 10) (d := 2) stuckFree_examples.2.1 σ

/-- A triage that is not the identity: `△ (△ △ △) (△ △)`. -/
def triageT : Tree := .fork (.fork .leaf .leaf) (.stem .leaf)

/-- **Where the criterion fails, and so does "never stuck"**: the triage
`triageT` on a function symbol, or on a quotient symbol, is stuck at once, so
the search reports a `Stuck` leaf; and the run under a typed filling is stuck
at its start, so `NeverStuck` is false there. -/
theorem stuck_examples :
    noStuckLeaf 10 3 (claimRoot triageT (.arr .nat .nat)) = false ∧
    noStuckLeaf 10 3 (claimRoot triageT (.quot .nat .leaf)) = false ∧
    smStep (claimRoot triageT (.arr .nat .nat)) =
      ⟨.stuck (.opaque (.sym (.arr .nat .nat) 0)) (claimRoot triageT (.arr .nat .nat)), 0, []⟩ ∧
    smStep (claimRoot triageT (.quot .nat .leaf)) =
      ⟨.stuck (.opaque (.sym (.quot .nat .leaf) 0)) (claimRoot triageT (.quot .nat .leaf)), 0, []⟩ := by
  decide

theorem triage_not_neverStuck (φ : Tree → Tree → Tree × Nat) :
    ¬ NeverStuck φ (.sm (fun c _ => c.dflt) (claimRoot triageT (.arr .nat .nat))) ∧
    ¬ NeverStuck φ (.sm (fun c _ => c.dflt) (claimRoot triageT (.quot .nat .leaf))) := by
  refine ⟨not_neverStuck_of_stuck (by rw [stuck_examples.2.2.1]) ?_,
    not_neverStuck_of_stuck (by rw [stuck_examples.2.2.2]) ?_⟩ <;>
  · rw [show (smStep _).calls = [] by
      first | rw [stuck_examples.2.2.1] | rw [stuck_examples.2.2.2]]
    exact answers_nil _ _

end SymM
end Tree
end TreeCalculus
