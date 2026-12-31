/-
# The search's branches and the run under a filling

`SymBisim` proves the run under a typed filling (`SStep`) stuttering
bisimilar to its instance, and leaves open how that run relates to the search
(`smSearch`), which runs every branch of the split tree. Here the two are
related one filling at a time. **The branch a filling follows** (`Branch`) is a
path of the search tree as `smSearch` walks it: one run of `fuel` symbolic
steps per level, and at a `Need` the alternative the filling follows, under a
branch filling (`BranchInst`), down to a leaf (`Done`, out of fuel, `Stuck`,
out of depth). It records whether `φ` answers the calls of every level's run.

A level of the search is a stretch of the run under the filling: the symbolic
steps of `smRun fuel` are live steps of `SStep` while their calls are answered,
and a step whose calls are not answered sends the run pending (`smRun_sStep`).
So a branch whose calls are answered is a prefix of the run under the filling,
cut into the search's levels (`branch_run`); one with an unanswered call is a
prefix up to that call, where the run goes pending. Conversely, the run under
the filling takes the step the search takes, and at a `Need` only the branch
the filling follows (`sStep_need`, by `split_unique_alts`); a run that reaches
`Done v` is the projection of a branch ending with the run's final filling, and
a run that goes pending gives a branch with a call left unanswered, at every
fuel and depth from some point on (`run_done_branch`,
`run_pend_branch`). With the bisimulation (truthful answers, a typed filling,
a run never stuck), the leaf of the branch agrees with the instance: the
instance finishes with `R` exactly when, at every large enough fuel and depth,
the filling follows an answered branch ending at a `Done v` leaf whose branch
filling's instance of `v` is `R` (`branch_result`; at a small budget the
branch may end out of fuel instead), and the instance diverges
exactly when every branch the filling follows, at every fuel and depth, ends
out of fuel, out of depth, or at a call `φ` does not answer, where the run goes
pending (`branch_diverge`).

* `Branch`, `branch_exists`        **the branch a filling follows**, as `smSearch` walks the
                                    tree; every typed filling follows one at every fuel and depth
* `LiveN`, `smRun_liveN`, `smRun_sStep`   live steps of the run under a filling; **a level of
                                    the search is a stretch of the run**: answered, its live steps;
                                    unanswered, the run goes pending at the unanswered step
* `branch_run`                      **search to run**: an answered branch is a prefix of the run
                                    under the filling, ending at the leaf's state (a stuck leaf:
                                    at a stuck configuration); an unanswered one goes pending
* `sStep_live`, `sStep_need`, `sStep_stuck`   **run to search, per step**: the run takes the
                                    step the search takes; at a `Need`, only the alternative the
                                    filling follows, which is unique; a stuck step only goes pending
* `run_done_branch`, `run_pend_branch`   **run to search**: a run reaching `Done v`, or pending,
                                    is the projection of a branch, at every fuel and depth from
                                    some point on, with the run's own branch fillings
* `EveryLeaf.branch`, `Path.branch`, `smSearch_proved_branch`   the branch is a path of the
                                    search tree: its leaf is one of the tree's leaves; an
                                    instance's `Path` is a branch; under `Proved` its leaf is an
                                    accepted `Done`
* `branch_leaf`, `branch_done_answer`   **leaves agree with the instance**: an answered branch
                                    ends at a configuration related to a state of the instance's
                                    run, never stuck; an unanswered one means divergence; an
                                    answered `Done v` leaf means the instance finishes with
                                    `inst σ' v`
* `branch_result`, `branch_diverge`   **termination, results and divergence, read off the
                                    branches**
* `smSearch_proved_run`             under `Proved`, the instance finishes with the branch's
                                    accepted value, or the branch has an unanswered call and the
                                    instance diverges
* `run_lemma`                       **the run lemma of STREAM_TYPES_PLAN Part 3, as it holds**:
                                    for each typed filling, the run under it is stuttering
                                    bisimilar to its instance (`instR_wfBisim`), and every branch
                                    of the search the filling follows is that run cut into levels,
                                    each answered leaf related to a state of the instance's run

Not proved here. Branch fillings are not unique: `BranchInst` fixes a branch
filling below the fresh names and on the alternative's instance only (for the K
split's `nk f` alternative, the fresh function symbol only up to `kfree`). So
"the branch σ follows" is unique alternative by alternative, given the filling
at each split (`sStep_need`); `run_done_branch` gives a branch ending with the
run's final filling, and `run_pend_branch` only a branch with an unanswered
call, with no statement aligning the intermediate fillings; that two
choices of branch filling select the same later alternatives, and so the same
symbolic states, is not proved (they have the same instance, `split_inst`, so
the same concrete behaviour). No relation between the search tree's nodes and
concrete states is proved a bisimulation on its own: `run_lemma` is the
bisimulation of `SymBisim` between the run under the filling and the instance,
together with the statement that each branch is a prefix of that run; the
branch is not a transition system here. The run-to-search direction is proved
for runs that reach `Done` or go pending; of an infinite run that never goes
pending, `branch_diverge` says only that every branch ends out of fuel, out of
depth, or at an unanswered call, not which (a run with infinitely many splits,
given fuel enough for each finite prefix, ends out of depth at every depth, and
the depth is not bounded); so what is proved equivalent to divergence is
"out of fuel or depth, or unanswered, on every branch", not "out of fuel at every
fuel". The leaf correspondences (`branch_leaf` and after)
assume what `instR_wfBisim` assumes: `Truthful φ`, a typed filling, and a run
never stuck (`NeverStuck`, a hypothesis); the search-to-run and run-to-search
lemmas hold for every `φ` (`run_pend_branch` asks a typed filling). `Branch` is defined as `smSearch` walks the tree, not
extracted from it; it is linked to the search by `EveryLeaf.branch`,
`smSearch_proved_branch` and `Path.branch`, and nothing here is said about the
`Refuted` verdict (a concrete re-run) or which `Open` a search reports.
-/
import TreeCalculus.SymBisim
import TreeCalculus.SymTermination

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## The branch a filling follows -/

section Defs
variable (fuel : Nat) (φ : Tree → Tree → Tree × Nat)

/-- **The branch of the search tree a filling follows.** `Branch fuel φ d m σ σ' l mE A`:
from `m` under `σ`, the depth-`d` search tree with `fuel` steps per run, as `smSearch`
walks it, has a path to the leaf `l`, reached under the branch filling `σ'`, the last run
holding `mE` (at the depth bound, the node itself); at each `Need` it takes an alternative
the current filling follows (`BranchInst`). `A` says `φ` answers the calls of every run
along it, each under its level's filling. -/
inductive Branch : Nat → SMachine → (Code → Nat → Tree) → (Code → Nat → Tree) → Leaf →
    SMachine → Prop → Prop
  | depth (m : SMachine) (σ : Code → Nat → Tree) : Branch 0 m σ σ .depth m True
  | done {d m σ v k cs} : smRun fuel m = ⟨.live (.done v), k, cs⟩ →
      Branch (d + 1) m σ σ (.done v cs) (.done v) (Answers σ φ cs)
  | outFuel {d m σ m' k cs} : smRun fuel m = ⟨.live m', k, cs⟩ → (∀ v, m' ≠ .done v) →
      Branch (d + 1) m σ σ .fuel m' (Answers σ φ cs)
  | stuck {d m σ w m' k cs} : smRun fuel m = ⟨.stuck w m', k, cs⟩ →
      Branch (d + 1) m σ σ (.stuck w) m' (Answers σ φ cs)
  | split {d m σ σ1 σ' l mE A s m' k cs alts alt} : smRun fuel m = ⟨.need s m', k, cs⟩ →
      s.1.alts (freshK m') = some alts → alt ∈ alts → BranchInst σ φ s (freshK m') alt σ1 →
      Branch d (substM s alt m') σ1 σ' l mE A → Branch (d + 1) m σ σ' l mE (Answers σ φ cs ∧ A)

/-- `j` live steps of the run under `σ`, from `m` to `m'`, each with its calls answered. -/
inductive LiveN (σ : Code → Nat → Tree) : SMachine → Nat → SMachine → Prop
  | refl (m : SMachine) : LiveN σ m 0 m
  | step {m m1 m' : SMachine} {j : Nat} : (∀ v, m ≠ .done v) → (smStep m).out = .live m1 →
      Answers σ φ (smStep m).calls → LiveN σ m1 j m' → LiveN σ m (j + 1) m'

end Defs

/-! ## A level of the search is a stretch of the run -/

section
variable {φ : Tree → Tree → Tree × Nat}

theorem LiveN.star {σ : Code → Nat → Tree} {m m' : SMachine} {j : Nat} (h : LiveN φ σ m j m') :
    Star (SStep φ) (.sm σ m) (.sm σ m') := by
  induction h with
  | refl => exact .refl _
  | step hm ho hA _ ih => exact .step (.live hm ho hA) ih

theorem LiveN.snoc {σ : Code → Nat → Tree} {m m1 m2 : SMachine} {j : Nat} (h : LiveN φ σ m j m1)
    (hm : ∀ v, m1 ≠ .done v) (ho : (smStep m1).out = .live m2) (hA : Answers σ φ (smStep m1).calls) :
    LiveN φ σ m (j + 1) m2 := by
  induction h with
  | refl => exact .step hm ho hA (.refl _)
  | step hm' ho' hA' _ ih => exact .step hm' ho' hA' (ih hm ho hA)

/-- Live steps are a prefix of every longer run: the run from `m` with `j` more steps of
fuel goes on from where they land, after their answered calls. -/
theorem smRun_liveN {σ : Code → Nat → Tree} {m m' : SMachine} {j : Nat} (h : LiveN φ σ m j m') :
    ∃ k cs, Answers σ φ cs ∧ ∀ F, smRun (j + F) m =
      ⟨(smRun F m').out, k + (smRun F m').steps, cs ++ (smRun F m').calls⟩ := by
  induction h with
  | refl m =>
    refine ⟨0, [], answers_nil _ _, fun F => ?_⟩
    rw [Nat.zero_add]
    generalize smRun F m = r
    cases r
    simp
  | @step m m1 m' j hm ho hA _ ih =>
    obtain ⟨k, cs, hcs, e⟩ := ih
    rcases es : smStep m with ⟨o, d, cs0⟩
    rw [es] at ho hA
    dsimp only at ho hA
    subst ho
    refine ⟨d + k, cs0 ++ cs, answers_append.2 ⟨hA, hcs⟩, fun F => ?_⟩
    rw [show j + 1 + F = (j + F) + 1 by omega, smRun_succ_live hm es, e F]
    simp only [Nat.add_assoc, List.append_assoc]

theorem smStep_done_calls (v : Val) : (smStep (.done v)).calls = [] := rfl

theorem smRun_succ_need {n : Nat} {m m' : SMachine} {s : SymId} (ho : (smStep m).out = .need s m') :
    smRun (n + 1) m = smStep m := by
  have hm := need_not_done ho
  rcases e : smStep m with ⟨o, d, cs⟩
  rw [e] at ho
  dsimp only at ho
  subst ho
  exact smRun_succ_stop hm e (fun _ h => by cases h)

theorem smRun_succ_calls {n : Nat} {m : SMachine} (hm : ∀ v, m ≠ .done v) :
    ∃ ds, (smRun (n + 1) m).calls = (smStep m).calls ++ ds := by
  rcases e : smStep m with ⟨o, d, cs⟩
  cases o with
  | live m1 => rw [smRun_succ_live hm e]; exact ⟨_, rfl⟩
  | need s m1 => rw [smRun_succ_stop hm e (fun _ h => by cases h)]; exact ⟨[], by simp⟩
  | stuck w m1 => rw [smRun_succ_stop hm e (fun _ h => by cases h)]; exact ⟨[], by simp⟩

/-- **A level of the search is a stretch of the run under a filling.** If `φ` answers
the calls of `smRun n m` under `σ`, the run under `σ` takes its steps as live steps:
to where it lands, if it is live, or else to a state whose step stops as it stops,
answered. If not, the run under `σ` reaches, by live steps, a state whose step makes a
call `φ` does not answer, and goes pending there (`SStep.call`). -/
theorem smRun_sStep (φ : Tree → Tree → Tree × Nat) (σ : Code → Nat → Tree) :
    ∀ (n : Nat) (m : SMachine),
    (Answers σ φ (smRun n m).calls →
      (∀ m', (smRun n m).out = .live m' → ∃ j, LiveN φ σ m j m') ∧
      ((∀ m', (smRun n m).out ≠ .live m') → ∃ j m0, LiveN φ σ m j m0 ∧ (∀ v, m0 ≠ .done v) ∧
        (smStep m0).out = (smRun n m).out ∧ Answers σ φ (smStep m0).calls)) ∧
    (¬ Answers σ φ (smRun n m).calls → ∃ j m0, LiveN φ σ m j m0 ∧ (∀ v, m0 ≠ .done v) ∧
      ¬ Answers σ φ (smStep m0).calls)
  | 0, m => by
    refine ⟨fun _ => ⟨fun m' h => ?_, fun h => absurd rfl (h m)⟩,
      fun h => absurd (answers_nil σ φ) h⟩
    simp only [smRun, Outcome.live.injEq] at h
    subst h
    exact ⟨0, .refl _⟩
  | n + 1, m => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      rw [smRun_done_eq]
      refine ⟨fun _ => ⟨fun m' h => ?_, fun h => absurd rfl (h _)⟩,
        fun h => absurd (answers_nil σ φ) h⟩
      simp only [Outcome.live.injEq] at h
      subst h
      exact ⟨0, .refl _⟩
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      rcases e : smStep m with ⟨o, d, cs⟩
      have hs0 : (smStep m).calls = cs := by rw [e]
      cases o with
      | live m1 =>
        have ho : (smStep m).out = .live m1 := by rw [e]
        rw [smRun_succ_live hm e]
        dsimp only
        have ih := smRun_sStep φ σ n m1
        refine ⟨fun hA => ?_, fun hnA => ?_⟩
        · obtain ⟨h1, h2⟩ := answers_append.1 hA
          have hs1 : Answers σ φ (smStep m).calls := hs0 ▸ h1
          refine ⟨fun m' h => ?_, fun h => ?_⟩
          · obtain ⟨j, hj⟩ := (ih.1 h2).1 m' h
            exact ⟨j + 1, .step hm ho hs1 hj⟩
          · obtain ⟨j, m0, hj, h0, h3, h4⟩ := (ih.1 h2).2 h
            exact ⟨j + 1, m0, .step hm ho hs1 hj, h0, h3, h4⟩
        · by_cases h1 : Answers σ φ cs
          · have h2 : ¬ Answers σ φ (smRun n m1).calls := fun h2 => hnA (answers_append.2 ⟨h1, h2⟩)
            obtain ⟨j, m0, hj, h0, h3⟩ := ih.2 h2
            exact ⟨j + 1, m0, .step hm ho (hs0 ▸ h1) hj, h0, h3⟩
          · exact ⟨0, m, .refl _, hm, hs0 ▸ h1⟩
      | need s m1 =>
        rw [smRun_succ_stop hm e (fun _ h => by cases h)]
        exact ⟨fun hA => ⟨fun _ h => (by cases h), fun _ => ⟨0, m, .refl _, hm, by rw [e], hs0 ▸ hA⟩⟩,
          fun hnA => ⟨0, m, .refl _, hm, hs0 ▸ hnA⟩⟩
      | stuck w m1 =>
        rw [smRun_succ_stop hm e (fun _ h => by cases h)]
        exact ⟨fun hA => ⟨fun _ h => (by cases h), fun _ => ⟨0, m, .refl _, hm, by rw [e], hs0 ▸ hA⟩⟩,
          fun hnA => ⟨0, m, .refl _, hm, hs0 ▸ hnA⟩⟩

/-! ## Every typed filling follows a branch -/

variable {fuel : Nat}

/-- **Every typed filling follows a branch** of the search tree, at every fuel and
depth: at each `Need` some alternative's branch has it as an instance
(`split_cover_alts`). -/
theorem branch_exists : ∀ (d : Nat) (m : SMachine) (σ : Code → Nat → Tree), Typed σ →
    ∃ σ' l mE A, Branch fuel φ d m σ σ' l mE A
  | 0, m, σ, _ => ⟨σ, _, _, _, .depth m σ⟩
  | d + 1, m, σ, hσ => by
    have hneed := smRun_need fuel m
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hneed
    cases o with
    | live m' =>
      by_cases hd : ∃ v, m' = .done v
      · obtain ⟨v, rfl⟩ := hd
        exact ⟨_, _, _, _, .done e⟩
      · exact ⟨_, _, _, _, .outFuel e fun v h => hd ⟨v, h⟩⟩
    | need s m' =>
      obtain ⟨alts, ht⟩ := Code.alts_some (k := freshK m') hneed.2
      obtain ⟨alt, ha, σ1, hb⟩ := split_cover_alts hσ ht (φ := φ)
      obtain ⟨σ', l, mE, A, hbr⟩ := branch_exists d (substM s alt m') σ1 hb.1
      exact ⟨_, _, _, _, .split e ht ha hb hbr⟩
    | stuck w m' => exact ⟨_, _, _, _, .stuck e⟩

/-- A first level with a call `φ` does not answer: every typed filling follows a branch
from it that is not answered. -/
theorem branch_unans {σ : Code → Nat → Tree} (hσ : Typed σ) {m : SMachine}
    (hn : ¬ Answers σ φ (smRun fuel m).calls) (d : Nat) :
    ∃ σ' l mE A, Branch fuel φ (d + 1) m σ σ' l mE A ∧ ¬ A := by
  have hneed := smRun_need fuel m
  rcases e : smRun fuel m with ⟨o, k, cs⟩
  rw [e] at hneed hn
  cases o with
  | live m' =>
    by_cases hd : ∃ v, m' = .done v
    · obtain ⟨v, rfl⟩ := hd
      exact ⟨_, _, _, _, .done e, hn⟩
    · exact ⟨_, _, _, _, .outFuel e fun v h => hd ⟨v, h⟩, hn⟩
  | need s m' =>
    obtain ⟨alts, ht⟩ := Code.alts_some (k := freshK m') hneed.2
    obtain ⟨alt, ha, σ1, hb⟩ := split_cover_alts hσ ht (φ := φ)
    obtain ⟨σ', l, mE, A, hbr⟩ := branch_exists d (substM s alt m') σ1 hb.1 (fuel := fuel) (φ := φ)
    exact ⟨_, _, _, _, .split e ht ha hb hbr, fun h => hn h.1⟩
  | stuck w m' => exact ⟨_, _, _, _, .stuck e, hn⟩

/-- The leaf of a branch is never a `Need` without alternatives, and a `Done v` leaf holds
`Done v`. -/
theorem branch_leaf_shape {d : Nat} {m : SMachine} {σ σ' : Code → Nat → Tree} {l : Leaf}
    {mE : SMachine} {A : Prop} (h : Branch fuel φ d m σ σ' l mE A) :
    (∀ s, l ≠ .noTable s) ∧ ∀ v cs, l = .done v cs → mE = .done v := by
  induction h with
  | depth => exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩
  | done => exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h; rfl⟩
  | outFuel => exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩
  | stuck => exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩
  | split _ _ _ _ _ ih => exact ih

/-! ## Search to run -/

/-- **Search to run.** A branch whose calls are answered is a prefix of the run under the
filling, cut into the search's levels: the run reaches the leaf's state under the branch
filling (at a `Stuck` leaf, a configuration whose step is answered and stuck). A branch
with a call `φ` does not answer is a prefix up to that call, where the run goes pending. -/
theorem branch_run {d : Nat} {m : SMachine} {σ σ' : Code → Nat → Tree} {l : Leaf} {mE : SMachine}
    {A : Prop} (h : Branch fuel φ d m σ σ' l mE A) :
    (A → (∀ w, l ≠ .stuck w) → Star (SStep φ) (.sm σ m) (.sm σ' mE)) ∧
    (A → ∀ w, l = .stuck w → ∃ m0, Star (SStep φ) (.sm σ m) (.sm σ' m0) ∧ SStuck φ (.sm σ' m0)) ∧
    (¬ A → ∃ σ0 m0, Star (SStep φ) (.sm σ m) (.pend σ0 m0)) := by
  induction h with
  | depth m σ => exact ⟨fun _ _ => .refl _, fun _ _ h => (by cases h), fun h => absurd trivial h⟩
  | @done d m σ v k cs e =>
    have hr := smRun_sStep φ σ fuel m
    rw [e] at hr
    refine ⟨fun hA _ => ?_, fun _ _ h => (by cases h), fun hnA => ?_⟩
    · obtain ⟨j, hj⟩ := (hr.1 hA).1 _ rfl
      exact hj.star
    · obtain ⟨j, m0, hj, _, h3⟩ := hr.2 hnA
      exact ⟨σ, m0, hj.star.trans (.step (.call h3) (.refl _))⟩
  | @outFuel d m σ m' k cs e _ =>
    have hr := smRun_sStep φ σ fuel m
    rw [e] at hr
    refine ⟨fun hA _ => ?_, fun _ _ h => (by cases h), fun hnA => ?_⟩
    · obtain ⟨j, hj⟩ := (hr.1 hA).1 _ rfl
      exact hj.star
    · obtain ⟨j, m0, hj, _, h3⟩ := hr.2 hnA
      exact ⟨σ, m0, hj.star.trans (.step (.call h3) (.refl _))⟩
  | @stuck d m σ w m' k cs e =>
    have hr := smRun_sStep φ σ fuel m
    rw [e] at hr
    refine ⟨fun _ h => absurd rfl (h w), fun hA _ _ => ?_, fun hnA => ?_⟩
    · obtain ⟨j, m0, hj, _, h3, h4⟩ := (hr.1 hA).2 (fun _ h => by cases h)
      exact ⟨m0, hj.star, h4, w, m', h3⟩
    · obtain ⟨j, m0, hj, _, h3⟩ := hr.2 hnA
      exact ⟨σ, m0, hj.star.trans (.step (.call h3) (.refl _))⟩
  | @split d m σ σ1 σ' l mE A s m' k cs alts alt e ht ha hb _ ih =>
    have hr := smRun_sStep φ σ fuel m
    rw [e] at hr
    have hstep : Answers σ φ cs → Star (SStep φ) (.sm σ m) (.sm σ1 (substM s alt m')) := fun hA => by
      obtain ⟨j, m0, hj, _, h3, h4⟩ := (hr.1 hA).2 (fun _ h => by cases h)
      exact hj.star.trans (.step (.split h3 h4 ht ha hb) (.refl _))
    refine ⟨fun hA hl => (hstep hA.1).trans (ih.1 hA.2 hl), fun hA w hw => ?_, fun hnA => ?_⟩
    · obtain ⟨m0, h1, h2⟩ := ih.2.1 hA.2 w hw
      exact ⟨m0, (hstep hA.1).trans h1, h2⟩
    · by_cases h1 : Answers σ φ cs
      · obtain ⟨σ0, m0, h2⟩ := ih.2.2 fun h2 => hnA ⟨h1, h2⟩
        exact ⟨σ0, m0, (hstep h1).trans h2⟩
      · obtain ⟨j, m0, hj, _, h3⟩ := hr.2 h1
        exact ⟨σ, m0, hj.star.trans (.step (.call h3) (.refl _))⟩

/-! ## Run to search -/

/-- A live step of the search is the run's only step: taken when answered, else pending. -/
theorem sStep_live {σ : Code → Nat → Tree} {m m' : SMachine} {c : SCfg}
    (ho : (smStep m).out = .live m') (h : SStep φ (.sm σ m) c) :
    (Answers σ φ (smStep m).calls ∧ c = .sm σ m') ∨ (¬ Answers σ φ (smStep m).calls ∧ c = .pend σ m) := by
  cases h with
  | live _ ho' hA =>
    rw [ho] at ho'
    simp only [Outcome.live.injEq] at ho'
    subst ho'
    exact .inl ⟨hA, rfl⟩
  | split ho' => rw [ho] at ho'; cases ho'
  | call hA => exact .inr ⟨hA, rfl⟩

/-- **At a `Need`, the run takes only the branch the filling follows**: an answered
step goes to the alternative `σ` follows, under a branch filling, and that alternative is
the only one any branch filling of `σ` follows (`split_unique_alts`); an unanswered one
goes pending. -/
theorem sStep_need {σ : Code → Nat → Tree} {m m' : SMachine} {s : SymId} {c : SCfg}
    (ho : (smStep m).out = .need s m') (h : SStep φ (.sm σ m) c) :
    (¬ Answers σ φ (smStep m).calls ∧ c = .pend σ m) ∨
    (Answers σ φ (smStep m).calls ∧ ∃ alts alt σ', s.1.alts (freshK m') = some alts ∧ alt ∈ alts ∧
      BranchInst σ φ s (freshK m') alt σ' ∧ c = .sm σ' (substM s alt m') ∧
      ∀ alt' ∈ alts, ∀ σ'', BranchInst σ φ s (freshK m') alt' σ'' → alt' = alt) := by
  cases h with
  | live _ ho' => rw [ho] at ho'; cases ho'
  | split ho' hA ht ha hb =>
    rw [ho] at ho'
    simp only [Outcome.need.injEq] at ho'
    obtain ⟨rfl, rfl⟩ := ho'
    exact .inr ⟨hA, _, _, _, ht, ha, hb, rfl, fun alt' ha' σ'' hb' => split_unique_alts ht ha' ha hb' hb⟩
  | call hA => exact .inl ⟨hA, rfl⟩

/-- A stuck step has no successor but pending, when its calls are not answered. -/
theorem sStep_stuck {σ : Code → Nat → Tree} {m m' : SMachine} {w : Why} {c : SCfg}
    (ho : (smStep m).out = .stuck w m') (h : SStep φ (.sm σ m) c) :
    ¬ Answers σ φ (smStep m).calls ∧ c = .pend σ m := by
  cases h with
  | live _ ho' => rw [ho] at ho'; cases ho'
  | split ho' => rw [ho] at ho'; cases ho'
  | call hA => exact ⟨hA, rfl⟩

theorem pend_star {c c' : SCfg} (h : Star (SStep φ) c c') :
    ∀ σ m, c = .pend σ m → c' = .pend σ m := by
  induction h with
  | refl => exact fun _ _ e => e
  | step hs _ ih =>
    intro σ m e
    subst e
    cases hs
    exact ih σ m rfl

theorem run_done_aux {σ' : Code → Nat → Tree} {v : Val} {c c' : SCfg} (h : Star (SStep φ) c c') :
    c' = .sm σ' (.done v) → ∀ σ m, c = .sm σ m → ∀ mp j, LiveN φ σ mp j m →
    ∃ N, ∀ F, N + j ≤ F → ∀ d, N ≤ d →
      ∃ cs A, Branch F φ d mp σ σ' (.done v cs) (.done v) A ∧ A := by
  induction h with
  | refl c =>
    intro e σ m e2 mp j hj
    subst e
    cases e2
    obtain ⟨k, cs, hcs, hrun⟩ := smRun_liveN hj
    refine ⟨1, fun F hF d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have e3 := hrun (F - j)
    rw [show j + (F - j) = F by omega, smRun_done_eq] at e3
    simp only [Nat.add_zero, List.append_nil] at e3
    exact ⟨cs, _, .done e3, hcs⟩
  | step hs hrest ih =>
    intro e σ m e2 mp j hj
    subst e2
    cases hs with
    | live hm ho hA =>
      obtain ⟨N, hN⟩ := ih e _ _ rfl mp (j + 1) (hj.snoc hm ho hA)
      exact ⟨N + 1, fun F hF d hd => hN F (by omega) d (by omega)⟩
    | split ho hA ht ha hb =>
      obtain ⟨N, hN⟩ := ih e _ _ rfl _ 0 (.refl _)
      obtain ⟨k, cs, hcs, hrun⟩ := smRun_liveN hj
      refine ⟨N + 1, fun F hF d hd => ?_⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨cs', A, hbr, hA'⟩ := hN F (by omega) d' (by omega)
      obtain ⟨F', hF'⟩ : ∃ F', F - j = F' + 1 := ⟨F - j - 1, by omega⟩
      have e3 := hrun (F - j)
      rw [show j + (F - j) = F by omega, hF', smRun_succ_need ho, ho] at e3
      exact ⟨cs', _, .split e3 ht ha hb hbr, answers_append.2 ⟨hcs, hA⟩, hA'⟩
    | call hA =>
      have := pend_star hrest _ _ rfl
      rw [e] at this
      cases this

/-- **Run to search, to `Done`.** If the run under `σ` reaches `Done v` under a branch
filling `σ'`, then at every fuel and depth from some point on, `σ` follows a branch with
final filling `σ'` ending at an answered `Done v` leaf. -/
theorem run_done_branch {σ σ' : Code → Nat → Tree} {m : SMachine} {v : Val}
    (h : Star (SStep φ) (.sm σ m) (.sm σ' (.done v))) :
    ∃ N, ∀ F, N ≤ F → ∀ d, N ≤ d → ∃ cs A, Branch F φ d m σ σ' (.done v cs) (.done v) A ∧ A := by
  obtain ⟨N, hN⟩ := run_done_aux h rfl σ m rfl m 0 (.refl _)
  exact ⟨N, fun F hF d hd => hN F (by omega) d hd⟩

theorem run_pend_aux {c c' : SCfg} (h : Star (SStep φ) c c') :
    (∃ σ0 m0, c' = .pend σ0 m0) → ∀ σ m, c = .sm σ m → Typed σ → ∀ mp j, LiveN φ σ mp j m →
    ∃ N, ∀ F, N + j ≤ F → ∀ d, N ≤ d → ∃ σ' l mE A, Branch F φ d mp σ σ' l mE A ∧ ¬ A := by
  induction h with
  | refl c =>
    rintro ⟨σ0, m0, rfl⟩ σ m e
    cases e
  | step hs hrest ih =>
    intro e σ m e2 hσ mp j hj
    subst e2
    cases hs with
    | live hm ho hA =>
      obtain ⟨N, hN⟩ := ih e _ _ rfl hσ mp (j + 1) (hj.snoc hm ho hA)
      exact ⟨N + 1, fun F hF d hd => hN F (by omega) d (by omega)⟩
    | split ho hA ht ha hb =>
      obtain ⟨N, hN⟩ := ih e _ _ rfl hb.1 _ 0 (.refl _)
      obtain ⟨k, cs, hcs, hrun⟩ := smRun_liveN hj
      refine ⟨N + 1, fun F hF d hd => ?_⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨σ', l, mE, A, hbr, hA'⟩ := hN F (by omega) d' (by omega)
      obtain ⟨F', hF'⟩ : ∃ F', F - j = F' + 1 := ⟨F - j - 1, by omega⟩
      have e3 := hrun (F - j)
      rw [show j + (F - j) = F by omega, hF', smRun_succ_need ho, ho] at e3
      exact ⟨σ', l, mE, _, .split e3 ht ha hb hbr, fun h => hA' h.2⟩
    | @call σ m hA =>
      have hm : ∀ v, m ≠ .done v := by
        rintro v rfl
        exact hA (by rw [smStep_done_calls]; exact answers_nil _ _)
      obtain ⟨k, cs, hcs, hrun⟩ := smRun_liveN hj
      refine ⟨1, fun F hF d hd => ?_⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨F', hF'⟩ : ∃ F', F - j = F' + 1 := ⟨F - j - 1, by omega⟩
      have e3 := hrun (F - j)
      rw [show j + (F - j) = F by omega, hF'] at e3
      obtain ⟨ds, eds⟩ := smRun_succ_calls (n := F') hm
      have hn : ¬ Answers σ φ (smRun F mp).calls := by
        rw [e3]
        dsimp only
        rw [eds]
        exact fun h => hA (answers_append.1 (answers_append.1 h).2).1
      exact branch_unans hσ hn d'

/-- **Run to search, pending.** If the run under a typed `σ` goes pending, then at every
fuel and depth from some point on, `σ` follows a branch that has a call `φ` does not
answer. -/
theorem run_pend_branch {σ σ0 : Code → Nat → Tree} {m m0 : SMachine} (hσ : Typed σ)
    (h : Star (SStep φ) (.sm σ m) (.pend σ0 m0)) :
    ∃ N, ∀ F, N ≤ F → ∀ d, N ≤ d → ∃ σ' l mE A, Branch F φ d m σ σ' l mE A ∧ ¬ A := by
  obtain ⟨N, hN⟩ := run_pend_aux h ⟨σ0, m0, rfl⟩ σ m rfl hσ m 0 (.refl _)
  exact ⟨N, fun F hF d hd => hN F (by omega) d hd⟩

/-! ## The branch is a path of the search tree -/

/-- The leaf of a branch is a leaf of the search tree. -/
theorem EveryLeaf.branch {P : Leaf → Prop} {d : Nat} {m : SMachine} {σ σ' : Code → Nat → Tree}
    {l : Leaf} {mE : SMachine} {A : Prop} (h : Branch fuel φ d m σ σ' l mE A) :
    EveryLeaf fuel P d m → P l := by
  induction h with
  | depth => exact id
  | done e =>
    intro hE
    change leafStep _ _ (smRun fuel _) at hE
    rw [e] at hE
    exact hE
  | @outFuel d m σ m' k cs e hne =>
    intro hE
    change leafStep _ _ (smRun fuel _) at hE
    rw [e] at hE
    cases m' with
    | done v => exact absurd rfl (hne v)
    | run => exact hE
    | ret => exact hE
  | stuck e =>
    intro hE
    change leafStep _ _ (smRun fuel _) at hE
    rw [e] at hE
    exact hE
  | split e ht ha _ _ ih =>
    intro hE
    change leafStep _ _ (smRun fuel _) at hE
    rw [e] at hE
    simp only [leafStep, ht] at hE
    exact ih (hE _ ha)

/-- An instance's path through the search tree (`Path`, disp's answers) is a branch it
follows, not out of fuel, its `Done` leaf holding a value whose instance is the answer. -/
theorem Path.branch {d : Nat} {m : SMachine} {σ : Code → Nat → Tree} {R : Tree}
    (h : Path fuel d m σ R) : ∃ σ' l mE A, Branch fuel dispAns d m σ σ' l mE A ∧ l ≠ .fuel ∧
      ∀ v cs, l = .done v cs → inst σ' dispAns v = R := by
  induction h with
  | depth m σ R => exact ⟨σ, _, _, _, .depth m σ, fun h => (by cases h), fun _ _ h => by cases h⟩
  | done e hv => exact ⟨_, _, _, _, .done e, fun h => (by cases h), fun _ _ h => by cases h; exact hv⟩
  | stuck e => exact ⟨_, _, _, _, .stuck e, fun h => (by cases h), fun _ _ h => by cases h⟩
  | split e ht ha hb _ _ ih =>
    obtain ⟨σ', l, mE, A, hbr, h1, h2⟩ := ih
    exact ⟨σ', l, mE, _, .split e ht ha hb hbr, h1, h2⟩

/-- **Under `Proved`, every branch ends at an accepted `Done`.** -/
theorem smSearch_proved_branch {chk : Val → Bool} {f : Tree} {c : Code} {d : Nat} {m : SMachine}
    {σ σ' : Code → Nat → Tree} {l : Leaf} {mE : SMachine} {A : Prop}
    (h : Branch fuel φ d m σ σ' l mE A) :
    ∀ inp b, smSearch chk fuel f c d m inp = .proved b → ∃ v cs, l = .done v cs ∧ chk v = true := by
  induction h with
  | depth => intro inp b h; simp [smSearch] at h
  | done e =>
    intro inp b h
    simp only [smSearch, e] at h
    exact ⟨_, _, rfl, (onDone_proved h).1⟩
  | @outFuel d m σ m' k cs e hne =>
    intro inp b h
    cases m' with
    | done v => exact absurd rfl (hne v)
    | run => simp [smSearch, e] at h
    | ret => simp [smSearch, e] at h
  | stuck e => intro inp b h; simp [smSearch, e] at h
  | @split d m σ σ1 σ' l mE A s m' k cs alts alt e ht ha _ _ ih =>
    intro inp b h
    simp only [smSearch, e, ht] at h
    obtain ⟨b1, h1, _⟩ := andFree_proved h
    obtain ⟨b2, h2, _⟩ := combine_proved h1 _ (List.mem_map_of_mem (f := fun alt =>
      smSearch chk fuel f c d (substM s alt m') (substV s alt inp)) ha)
    exact ih _ _ h2

/-! ## Leaves agree with the instance -/

/-- **Every leaf, against the instance.** For truthful answers, a typed filling and a run
never stuck: an answered branch does not end `Stuck`, and the run under the filling
reaches its leaf's configuration, related (`InstR`) to a state of the instance's run;
a branch with an unanswered call means the run goes pending and the instance diverges. -/
theorem branch_leaf (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} (hσ : Typed σ)
    (hs : NeverStuck φ (.sm σ m)) {d : Nat} {σ' : Code → Nat → Tree} {l : Leaf} {mE : SMachine}
    {A : Prop} (h : Branch fuel φ d m σ σ' l mE A) :
    (A → (∀ w, l ≠ .stuck w) ∧ Star (SStep φ) (.sm σ m) (.sm σ' mE) ∧
      ∃ M, Star CStep (instM σ φ m) M ∧ InstR φ (.sm σ' mE) M) ∧
    (¬ A → (∃ σ0 m0, Star (SStep φ) (.sm σ m) (.pend σ0 m0)) ∧ ¬ Terminates (instM σ φ m)) := by
  have hR := instR_inst hσ hs (φ := φ)
  obtain ⟨h1, h2, h3⟩ := branch_run h
  refine ⟨fun hA => ?_, fun hnA => ?_⟩
  · have hl : ∀ w, l ≠ .stuck w := fun w hw => by
      obtain ⟨m0, hr, hst⟩ := h2 hA w hw
      exact hs _ hr hst
    have hr := h1 hA hl
    exact ⟨hl, hr, (instR_wfBisim hT).reach_fwd hr hR⟩
  · obtain ⟨σ0, m0, hr⟩ := h3 hnA
    exact ⟨⟨σ0, m0, hr⟩, instR_pend hT hR hr⟩

/-- **A `Done` leaf never stands for a different answer.** On the branch a typed filling
follows (truthful answers, a run never stuck), an answered `Done v` leaf means the
instance finishes with the branch filling's instance of `v`; an unanswered one means it
diverges. -/
theorem branch_done_answer (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} (hσ : Typed σ)
    (hs : NeverStuck φ (.sm σ m)) {d : Nat} {σ' : Code → Nat → Tree} {v : Val} {cs : List SCall}
    {mE : SMachine} {A : Prop} (h : Branch fuel φ d m σ σ' (.done v cs) mE A) :
    (A → ∃ N, mSettle (mAdvance (instM σ φ m) N) = .done (inst σ' φ v)) ∧
    (¬ A → ¬ Terminates (instM σ φ m)) := by
  have hmE := (branch_leaf_shape h).2 v cs rfl
  subst hmE
  refine ⟨fun hA => ?_, fun hnA => ((branch_leaf hT hσ hs h).2 hnA).2⟩
  have hr := (branch_run h).1 hA (fun _ h => by cases h)
  exact (instR_result hT (instR_inst hσ hs) _).2 ⟨σ', v, hr, rfl⟩

/-- **Termination and results, read off the branches.** For truthful answers, a typed
filling and a run never stuck, the instance finishes with `R` exactly when, at every
fuel and depth from some point on, the filling follows a branch ending at an answered
`Done v` leaf with `inst σ' v = R`, `σ'` its branch filling. -/
theorem branch_result (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} (hσ : Typed σ)
    (hs : NeverStuck φ (.sm σ m)) (R : Tree) :
    (∃ N, mSettle (mAdvance (instM σ φ m) N) = .done R) ↔
      ∃ N, ∀ F, N ≤ F → ∀ d, N ≤ d → ∃ σ' v cs A,
        Branch F φ d m σ σ' (.done v cs) (.done v) A ∧ A ∧ inst σ' φ v = R := by
  constructor
  · intro hN
    obtain ⟨σ', v, hr, hv⟩ := (instR_result hT (instR_inst hσ hs) R).1 hN
    obtain ⟨N, hB⟩ := run_done_branch hr
    exact ⟨N, fun F hF d hd => by
      obtain ⟨cs, A, hb, hA⟩ := hB F hF d hd
      exact ⟨σ', v, cs, A, hb, hA, hv⟩⟩
  · rintro ⟨N, hB⟩
    obtain ⟨σ', v, cs, A, hb, hA, rfl⟩ := hB N (Nat.le_refl _) N (Nat.le_refl _)
    exact (branch_done_answer hT hσ hs hb).1 hA

/-- **Divergence, read off the branches.** For truthful answers, a typed filling and a run
never stuck, the instance never finishes, equivalently the run under the filling has an
infinite path, exactly when every branch the filling follows, at every fuel and depth,
ends out of fuel, out of depth, or with a call `φ` does not answer (where the run goes
pending, `branch_run`). -/
theorem branch_diverge (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} (hσ : Typed σ)
    (hs : NeverStuck φ (.sm σ m)) :
    (¬ Terminates (instM σ φ m) ↔ ∀ F d σ' l mE A, Branch F φ d m σ σ' l mE A →
      l = .fuel ∨ l = .depth ∨ ¬ A) ∧
    (InfPath (SStep φ) (.sm σ m) ↔ ∀ F d σ' l mE A, Branch F φ d m σ σ' l mE A →
      l = .fuel ∨ l = .depth ∨ ¬ A) := by
  have key : ¬ Terminates (instM σ φ m) ↔ ∀ F d σ' l mE A, Branch F φ d m σ σ' l mE A →
      l = .fuel ∨ l = .depth ∨ ¬ A := by
    constructor
    · intro hnt F d σ' l mE A hb
      by_cases hA : A
      · obtain ⟨hl, _, _⟩ := (branch_leaf hT hσ hs hb).1 hA
        cases l with
        | done v cs =>
          obtain ⟨N, hN⟩ := (branch_done_answer hT hσ hs hb).1 hA
          exact absurd ⟨N, _, hN⟩ hnt
        | stuck w => exact absurd rfl (hl w)
        | fuel => exact .inl rfl
        | depth => exact .inr (.inl rfl)
        | noTable s => exact absurd rfl ((branch_leaf_shape hb).1 s)
      · exact .inr (.inr hA)
    · rintro hall ⟨N, R, hN⟩
      obtain ⟨N0, hB⟩ := (branch_result hT hσ hs R).1 ⟨N, hN⟩
      obtain ⟨σ', v, cs, A, hb, hA, _⟩ := hB N0 (Nat.le_refl _) N0 (Nat.le_refl _)
      rcases hall _ _ _ _ _ _ hb with h | h | h
      · cases h
      · cases h
      · exact h hA
  exact ⟨key, by rw [← instR_diverge hT (instR_inst hσ hs)]; exact key⟩

/-- **A proof, against the instance.** If the search proves its claim, then for truthful
answers, a typed filling and a run never stuck, every branch the filling follows ends at
`Done v` with `v` accepted, and the instance finishes with the branch filling's instance
of `v`, or the branch has a call `φ` does not answer and the instance diverges. -/
theorem smSearch_proved_run (hT : Truthful φ) {chk : Val → Bool} {f : Tree} {c : Code} {d : Nat}
    {m : SMachine} {inp : Val} {b : Bool} (hp : smSearch chk fuel f c d m inp = .proved b)
    {σ : Code → Nat → Tree} (hσ : Typed σ) (hs : NeverStuck φ (.sm σ m)) {σ' : Code → Nat → Tree}
    {l : Leaf} {mE : SMachine} {A : Prop} (h : Branch fuel φ d m σ σ' l mE A) :
    ∃ v cs, l = .done v cs ∧ chk v = true ∧
      ((A ∧ ∃ N, mSettle (mAdvance (instM σ φ m) N) = .done (inst σ' φ v)) ∨
        (¬ A ∧ ¬ Terminates (instM σ φ m))) := by
  obtain ⟨v, cs, rfl, hv⟩ := smSearch_proved_branch h inp b hp
  have hd := branch_done_answer hT hσ hs h
  refine ⟨v, cs, rfl, hv, ?_⟩
  by_cases hA : A
  · exact .inl ⟨hA, hd.1 hA⟩
  · exact .inr ⟨hA, hd.2 hA⟩

/-! ## The run lemma, as it holds -/

/-- **The run lemma of STREAM_TYPES_PLAN Part 3, for each typed filling, as it holds.**
For truthful answers (disp's), a typed filling `σ` and a run under it that is never
stuck: the run under `σ` is stuttering bisimilar, in well-founded form, to the instance
(`instR_wfBisim`, related at the start); `σ` follows a branch of the search tree at every
fuel and depth; and each such branch is that run cut into the search's levels: if its
calls are answered it is not stuck, the run reaches its leaf's configuration, and that
configuration is related to a state of the instance's run; if not, the run goes pending
and the instance diverges. The bisimulation is the run's, not the branch's. -/
theorem run_lemma (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} (hσ : Typed σ)
    (hs : NeverStuck φ (.sm σ m)) :
    WFBisim (SStep φ) CStep (sobs φ) cobs (Prod.Lex (· < ·) (· < ·)) (InstR φ) (bisimRank φ) ∧
    InstR φ (.sm σ m) (instM σ φ m) ∧
    (∀ F d, ∃ σ' l mE A, Branch F φ d m σ σ' l mE A) ∧
    ∀ F d σ' l mE A, Branch F φ d m σ σ' l mE A →
      (A → (∀ w, l ≠ .stuck w) ∧ Star (SStep φ) (.sm σ m) (.sm σ' mE) ∧
        ∃ M, Star CStep (instM σ φ m) M ∧ InstR φ (.sm σ' mE) M) ∧
      (¬ A → (∃ σ0 m0, Star (SStep φ) (.sm σ m) (.pend σ0 m0)) ∧ ¬ Terminates (instM σ φ m)) :=
  ⟨instR_wfBisim hT, instR_inst hσ hs, fun _ d => branch_exists d m σ hσ,
    fun _ _ _ _ _ _ hb => branch_leaf hT hσ hs hb⟩

end

end SymM
end Tree
end TreeCalculus
