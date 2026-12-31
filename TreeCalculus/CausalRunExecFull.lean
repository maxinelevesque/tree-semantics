/-
# Causal schedules of a net run execute, unconditionally

`CausalRunExec` proved that a causal plan of a finishing run's events executes
as an actual net run, conditional on `Ix.Event.EnabledAfterCauses`. F3 has
since proved that hypothesis for every well-formed deterministic table and
well-formed net with a finishing run (`Ix.Event.enabledAfterCauses`). This
module discharges it.

**`run_ordered`**: every tie-breaking of a plan that respects its round order is
the event list of a finishing run to the same normal form. **`run_serialization`**:
the plan's own serialization is such a run. **`enabled_in_round`**: at a round
boundary, every remaining event of that round is enabled. **`greedy_runs`**: for
every positive processor count there is a greedy plan meeting Graham's bound
`p · rounds ≤ work + (p − 1) · span` whose serialization is a finishing run.

Not proved here. Execution is sequential: a plan's round is executed as a
sequence of steps, not as one simultaneous rewrite (F3's `MaximalRounds` treats
the maximal-parallel case). Processor-local cost, communication and hardware
rounds are not modelled.
-/
import TreeCalculus.CausalRunExec
import TreeCalculus.IxEventEnable

namespace TreeCalculus.Causal.Run

variable {S : Ix.Signature} {T : Ix.Table S} {N : Ix.Net S}
variable (c : Ix.Event.Finishing T N)
variable (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N)
variable {p : Nat}

/-- Every round-respecting tie-breaking of a plan is a finishing run. -/
theorem run_ordered (s : Plan c ht hd hw p) (es : List Ix.Event.Label)
    (hp : es.Perm c.events)
    (hs : es.Pairwise (fun a b => labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b)) :
    Ix.Event.Run T N es c.target :=
  execute_ordered c ht hd hw (Ix.Event.enabledAfterCauses c ht hd hw) s es hp hs

/-- **A plan's serialization is a finishing run** to the same normal form. -/
theorem run_serialization (s : Plan c ht hd hw p) :
    Ix.Event.Run T N (serialization c ht hd hw s) c.target :=
  execute_serialization c ht hd hw (Ix.Event.enabledAfterCauses c ht hd hw) s

/-- At a round boundary every remaining event of the round is enabled. -/
theorem enabled_in_round (s : Plan c ht hd hw p) {pre : List Ix.Event.Label}
    {M : Ix.Net S} (hr : Ix.Event.Run T N pre M) (e : Ix.Event.Events T N)
    (he : e.val ∉ pre)
    (hearlier : ∀ d : Ix.Event.Events T N,
      s.layering.stage d < s.layering.stage e → d.val ∈ pre) :
    ∃ F, Ix.Event.LStep T M e.val F :=
  enabled_at_round c ht hd hw (Ix.Event.enabledAfterCauses c ht hd hw) s hr e he hearlier

/-- **Greedy plans exist, meet Graham's bound, and execute.** -/
theorem greedy_runs (p : Nat) (hp : 0 < p) :
    ∃ s : Plan c ht hd hw p, Sched.Greedy s ∧
      p * s.rounds ≤ c.work ht hd hw + (p - 1) * c.span ht hd hw ∧
      Ix.Event.Run T N (serialization c ht hd hw s) c.target :=
  executable_greedy_exists c ht hd hw (Ix.Event.enabledAfterCauses c ht hd hw) p hp

end TreeCalculus.Causal.Run
