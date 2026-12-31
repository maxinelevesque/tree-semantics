/-
# N5 push H: bounded repair synthesis with an explicit progress boundary

Finite grammar: the two permitted paid repairs of GatFormationPushRepair
(`closeCA`, `flipAB`), each consuming one token and permitted only from its
literal original rule. Success: zero cycle parity (zero obstruction class).

* `gfpSynth` (host-side, unpriced) returns `some []` at success, a one-step
  permitted schedule when one exists, and `none` otherwise.
* `gfp_synth_sound`: every returned schedule is a permitted, funded action
  sequence reaching zero parity. `gfp_synth_complete`: if ANY permitted funded
  schedule reaches zero parity, synthesis does not return `none`.
* `gfp_synth_exec`: the synthesized schedule is executed by the fixed compiled
  loop `gfpLoop gfpRepair` on a runtime message list; the loop's exact
  overhead is priced separately from synthesis (GatFormationPushSession).
* Progress boundary: every step debits one token and toggles parity
  (`gfp_step_parity`), so activity is bounded by the allowance; but token
  descent alone does NOT imply success (`gfp_tokens_not_success`), and success
  is not absorbing under the grammar (`gfp_success_not_absorbing`). Dead ends
  (odd parity, no permitted action) are exactly the `none` outputs.

Not proved here: synthesis for general graphs/grammars, a compiled
synthesizer, strategic choice between repairs, or physical cost.
-/
import TreeCalculus.GatFormationPushRepair

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

inductive gfpRepairAct where
  | closeCA
  | flipAB
  deriving DecidableEq, Repr

structure gfpNet where
  f0 : Bool
  f1 : Bool
  f2 : Bool
  tokens : Nat
  deriving DecidableEq, Repr

def gfpNetState (s : gfpNet) : Tree := gfpNetCode s.f0 s.f1 s.f2 s.tokens

def gfpActMsg : gfpRepairAct → Tree
  | .closeCA => gfpRepairMsg false
  | .flipAB => gfpRepairMsg true

def gfpStep (s : gfpNet) : gfpRepairAct → Option gfpNet
  | .closeCA =>
    match s.f2, s.tokens with
    | true, n + 1 => some ⟨s.f0, s.f1, false, n⟩
    | _, _ => none
  | .flipAB =>
    match s.f0, s.tokens with
    | false, n + 1 => some ⟨true, s.f1, s.f2, n⟩
    | _, _ => none

def gfpParity3 (f0 f1 f2 : Bool) : Bool := r15AffineTriangleParity (r15AffineTriple f0 f1 f2)

def gfpParity (s : gfpNet) : Bool := gfpParity3 s.f0 s.f1 s.f2

theorem gfp_parity_class (s : gfpNet) :
    r15AffineClass r15AffineTriangle (r15AffineTriple s.f0 s.f1 s.f2) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ↔ gfpParity s = false :=
  r15AffineTriangle_class_iff _

theorem gfp_close_exec (f0 f1 : Bool) (n : Nat) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 true (n + 1)) (gfpRepairMsg false))
      (gfpNetCode f0 f1 false n) k :=
  gnpEntry_exec gfp_repair_dispatch_slot
    (gfp_repair_dispatch_close _ (gfp_repair_close_run f0 f1 n (gtBool false)))

theorem gfp_open_exec (f1 f2 : Bool) (n : Nat) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode false f1 f2 (n + 1)) (gfpRepairMsg true))
      (gfpNetCode true f1 f2 n) k :=
  gnpEntry_exec gfp_repair_dispatch_slot
    (gfp_repair_dispatch_open _ (gfp_repair_open_run f1 f2 n (gtBool true)))

/-- Every native permitted step is an actual compiled repair run. -/
theorem gfp_step_exec (s : gfpNet) (a : gfpRepairAct) (t : gfpNet) (h : gfpStep s a = some t) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetState s) (gfpActMsg a)) (gfpNetState t) k := by
  obtain ⟨f0, f1, f2, n⟩ := s
  cases a with
  | closeCA =>
    cases f2 with
    | false => change (none : Option gfpNet) = some t at h; cases h
    | true =>
      cases n with
      | zero => change (none : Option gfpNet) = some t at h; cases h
      | succ n =>
        change some ⟨f0, f1, false, n⟩ = some t at h
        injection h with h'
        subst h'
        exact gfp_close_exec f0 f1 n
  | flipAB =>
    cases f0 with
    | true => change (none : Option gfpNet) = some t at h; cases h
    | false =>
      cases n with
      | zero => change (none : Option gfpNet) = some t at h; cases h
      | succ n =>
        change some ⟨true, f1, f2, n⟩ = some t at h
        injection h with h'
        subst h'
        exact gfp_open_exec f1 f2 n

/-- Each step toggles parity and debits exactly one token. -/
theorem gfp_step_parity (s : gfpNet) (a : gfpRepairAct) (t : gfpNet) (h : gfpStep s a = some t) :
    gfpParity t = !gfpParity s ∧ t.tokens + 1 = s.tokens := by
  obtain ⟨f0, f1, f2, n⟩ := s
  cases a with
  | closeCA =>
    cases f2 with
    | false => change (none : Option gfpNet) = some t at h; cases h
    | true =>
      cases n with
      | zero => change (none : Option gfpNet) = some t at h; cases h
      | succ n =>
        change some ⟨f0, f1, false, n⟩ = some t at h
        injection h with h'
        subst h'
        refine ⟨?_, rfl⟩
        change gfpParity3 f0 f1 false = !gfpParity3 f0 f1 true
        cases f0 <;> cases f1 <;> decide
  | flipAB =>
    cases f0 with
    | true => change (none : Option gfpNet) = some t at h; cases h
    | false =>
      cases n with
      | zero => change (none : Option gfpNet) = some t at h; cases h
      | succ n =>
        change some ⟨true, f1, f2, n⟩ = some t at h
        injection h with h'
        subst h'
        refine ⟨?_, rfl⟩
        change gfpParity3 true f1 f2 = !gfpParity3 false f1 f2
        cases f1 <;> cases f2 <;> decide

inductive gfpReach : gfpNet → List gfpRepairAct → gfpNet → Prop where
  | nil (s : gfpNet) : gfpReach s [] s
  | cons {s t u : gfpNet} {a : gfpRepairAct} {acts : List gfpRepairAct} :
      gfpStep s a = some t → gfpReach t acts u → gfpReach s (a :: acts) u

theorem gfp_reach_session {s u : gfpNet} {acts : List gfpRepairAct} (h : gfpReach s acts u) :
    ∃ k, gfpSession gfpRepair (gfpNetState s) (acts.map gfpActMsg) (gfpNetState u) k := by
  induction h with
  | nil s => exact ⟨33, gfpSession.nil _⟩
  | cons hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := gfp_step_exec _ _ _ hs
    exact ⟨j + k + 100, gfpSession.cons hj hk⟩

theorem gfp_reach_tokens {s u : gfpNet} {acts : List gfpRepairAct} (h : gfpReach s acts u) :
    u.tokens + acts.length = s.tokens := by
  induction h with
  | nil s => simp
  | cons hs _ ih =>
    have hp := (gfp_step_parity _ _ _ hs).2
    simp only [List.length_cons]
    omega

/-! ## Synthesis -/

def gfpSynth (s : gfpNet) : Option (List gfpRepairAct) :=
  if gfpParity s = false then some []
  else if s.f2 = true ∧ 0 < s.tokens then some [.closeCA]
  else if s.f0 = false ∧ 0 < s.tokens then some [.flipAB]
  else none

theorem gfp_synth_sound (s : gfpNet) (acts : List gfpRepairAct) (h : gfpSynth s = some acts) :
    ∃ u, gfpReach s acts u ∧ gfpParity u = false := by
  obtain ⟨f0, f1, f2, n⟩ := s
  unfold gfpSynth at h
  split at h
  · rename_i hp
    cases h
    exact ⟨_, .nil _, hp⟩
  · split at h
    · rename_i hp hc
      cases h
      obtain ⟨h2, hn⟩ := hc
      change f2 = true at h2
      change 0 < n at hn
      subst h2
      cases n with
      | zero => exact absurd hn (by omega)
      | succ n =>
        refine ⟨⟨f0, f1, false, n⟩, .cons rfl (.nil _), ?_⟩
        change ¬ gfpParity3 f0 f1 true = false at hp
        change gfpParity3 f0 f1 false = false
        revert hp
        cases f0 <;> cases f1 <;> decide
    · split at h
      · rename_i hp hc hf
        cases h
        obtain ⟨h0, hn⟩ := hf
        change f0 = false at h0
        change 0 < n at hn
        subst h0
        cases n with
        | zero => exact absurd hn (by omega)
        | succ n =>
          refine ⟨⟨true, f1, f2, n⟩, .cons rfl (.nil _), ?_⟩
          change ¬ gfpParity3 false f1 f2 = false at hp
          change gfpParity3 true f1 f2 = false
          revert hp
          cases f1 <;> cases f2 <;> decide
      · cases h

theorem gfp_step_close_none (s : gfpNet) (h : ¬ (s.f2 = true ∧ 0 < s.tokens)) :
    gfpStep s .closeCA = none := by
  obtain ⟨f0, f1, f2, n⟩ := s
  cases f2 with
  | false => rfl
  | true =>
    cases n with
    | zero => rfl
    | succ n => exact (h ⟨rfl, Nat.succ_pos n⟩).elim

theorem gfp_step_flip_none (s : gfpNet) (h : ¬ (s.f0 = false ∧ 0 < s.tokens)) :
    gfpStep s .flipAB = none := by
  obtain ⟨f0, f1, f2, n⟩ := s
  cases f0 with
  | true => rfl
  | false =>
    cases n with
    | zero => rfl
    | succ n => exact (h ⟨rfl, Nat.succ_pos n⟩).elim

theorem gfp_reach_stuck {s u : gfpNet} {acts : List gfpRepairAct}
    (hc : gfpStep s .closeCA = none) (hf : gfpStep s .flipAB = none) (h : gfpReach s acts u) : u = s := by
  cases h with
  | nil => rfl
  | @cons _ t _ a acts' hs _ =>
    cases a with
    | closeCA =>
      rw [hc] at hs
      cases hs
    | flipAB =>
      rw [hf] at hs
      cases hs

/-- Completeness for the allowed actions and budget: `none` is returned only
at a genuine dead end, from which no permitted funded schedule succeeds. -/
theorem gfp_synth_complete (s : gfpNet)
    (h : ∃ acts u, gfpReach s acts u ∧ gfpParity u = false) : gfpSynth s ≠ none := by
  obtain ⟨acts, u, hr, hu⟩ := h
  intro hn
  unfold gfpSynth at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · split at hn
      · cases hn
      · rename_i hp hc hf
        have he := gfp_reach_stuck (gfp_step_close_none s hc) (gfp_step_flip_none s hf) hr
        subst he
        exact hp hu

/-- The synthesized schedule is executed by one fixed compiled loop. -/
theorem gfp_synth_exec (s : gfpNet) (acts : List gfpRepairAct) (h : gfpSynth s = some acts) :
    ∃ u k, Tree.EvalC (gfpLoop gfpRepair) (.fork (gfpNetState s) (Tree.encEnv (acts.map gfpActMsg)))
      (gfpNetState u) k ∧ gfpParity u = false := by
  obtain ⟨u, hr, hu⟩ := gfp_synth_sound s acts h
  obtain ⟨k, hk⟩ := gfp_reach_session hr
  exact ⟨u, k + 3, gfp_loop_exec hk, hu⟩

/-- On the actual obstructed network with one token, synthesis closes C–A. -/
theorem gfp_synth_original : gfpSynth ⟨false, false, true, 1⟩ = some [.closeCA] := rfl

theorem gfp_synth_dead_end (n : Nat) : gfpSynth ⟨true, false, false, n⟩ = none := by
  cases n <;> rfl

/-! ## Progress boundary controls -/

/-- Spending tokens is not progress: two permitted paid steps return to an
obstructed network with the allowance exhausted. -/
theorem gfp_tokens_not_success :
    gfpReach ⟨false, false, true, 2⟩ [.closeCA, .flipAB] ⟨true, false, false, 0⟩ ∧
      gfpParity ⟨true, false, false, 0⟩ = true :=
  ⟨.cons rfl (.cons rfl (.nil _)), rfl⟩

/-- Success is not absorbing under the action grammar. -/
theorem gfp_success_not_absorbing :
    gfpParity ⟨false, false, false, 1⟩ = false ∧
      gfpStep ⟨false, false, false, 1⟩ .flipAB = some ⟨true, false, false, 0⟩ ∧
      gfpParity ⟨true, false, false, 0⟩ = true :=
  ⟨rfl, rfl, rfl⟩

end Gat
end TreeCalculus
