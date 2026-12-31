/-
# Internally generated finite update histories and subsequent installed use

One fixed recursive tree consumes the allowance in its current serialized
state. Each iteration receives the complete previous output, migrates its
actual current proof, and conses the labelled old proof onto retained history.
The history records its own public value per entry, so later communications
need not reinterpret an old certificate at a newly received value.

Not proved here: an infinite funded execution, monotone unbounded signature
growth, all-raw history authentication, arbitrary update policies, heap bounds
or two-party deformation. All source in this continuation is UNCOMPILED;
the four cycle-2 modules are unchanged.
-/
import TreeCalculus.GatNetworkPushRepeat

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure gnpRepeatData where
  phase : Bool
  bit : Bool
  certificate : Deriv
  history : List gnpRepeatEvidence

def gnpRepeatDataCode (tokens : Nat) (s : gnpRepeatData) : Tree :=
  gnpRepeatConfig s.phase s.bit tokens s.certificate s.history

def gnpRepeatAdvance (s : gnpRepeatData) : gnpRepeatData :=
  ⟨!s.phase, s.bit, gnpRepeatD s.phase s.bit s.certificate,
    (s.phase, s.bit, s.certificate) :: s.history⟩

def gnpRepeatIterate : Nat → gnpRepeatData → gnpRepeatData
  | 0, s => s
  | n + 1, s => gnpRepeatIterate n (gnpRepeatAdvance s)

/-- Independently stated validity of current and historical evidence. The
machine validates the current proof; history validity is established along
generated executions, not assumed for arbitrary supplied raw history. -/
def gnpRepeatInvariant (s : gnpRepeatData) : Prop :=
  check (gnpRepeatPres s.phase) (gnpReceivedJ s.bit) s.certificate = true ∧
  ∀ e ∈ s.history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true

theorem gnpRepeat_advance_invariant (s : gnpRepeatData) (h : gnpRepeatInvariant s) :
    gnpRepeatInvariant (gnpRepeatAdvance s) := by
  constructor
  · exact gnpRepeatD_checked s.phase s.bit s.certificate h.1
  · intro e he
    change e ∈ (s.phase, s.bit, s.certificate) :: s.history at he
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact h.2 e he

theorem gnpRepeat_iterate_invariant (n : Nat) :
    ∀ s, gnpRepeatInvariant s → gnpRepeatInvariant (gnpRepeatIterate n s) := by
  induction n with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    exact ih (gnpRepeatAdvance s) (gnpRepeat_advance_invariant s h)

theorem gnpRepeat_history_length (n : Nat) :
    ∀ s, (gnpRepeatIterate n s).history.length = s.history.length + n := by
  induction n with
  | zero => intro s; simp [gnpRepeatIterate]
  | succ n ih =>
    intro s
    rw [gnpRepeatIterate, ih]
    simp only [gnpRepeatAdvance, List.length_cons]
    omega

theorem gnpRepeat_bit_preserved (n : Nat) :
    ∀ s, (gnpRepeatIterate n s).bit = s.bit := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; exact ih (gnpRepeatAdvance s)

/-- The recursion is in the executed FO program. No host constructs a list
of future states or supplies the translated certificates for later steps. -/
theorem gnpRepeat_loop_run (n : Nat) : ∀ s : gnpRepeatData,
    check (gnpRepeatPres s.phase) (gnpReceivedJ s.bit) s.certificate = true →
    Tree.Run gnpRepeatProg [gnpRepeatDataCode n s] gnpRepeatLoopF
      (gnpRepeatDataCode 0 (gnpRepeatIterate n s)) := by
  induction n with
  | zero =>
    intro s hc
    unfold gnpRepeatLoopF
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.var rfl)
  | succ n ih =>
    intro s hc
    have hs := gnpRepeat_select_run s.phase s.bit n s.certificate s.history hc
    have hn := ih (gnpRepeatAdvance s) (gnpRepeatD_checked s.phase s.bit s.certificate hc)
    unfold gnpRepeatLoopF
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    apply Tree.Run.caseStem (Tree.Run.var rfl)
    exact Tree.Run.call
      (Tree.Run.call (Tree.Run.var rfl) gnpRepeat_select_slot hs) gnpRepeat_loop_slot hn

theorem gnpRepeat_loop_exec (n : Nat) (s : gnpRepeatData)
    (hc : check (gnpRepeatPres s.phase) (gnpReceivedJ s.bit) s.certificate = true) :
    ∃ k, Tree.EvalC gnpRepeatLoop (gnpRepeatDataCode n s)
      (gnpRepeatDataCode 0 (gnpRepeatIterate n s)) k :=
  gnpEntry_exec gnpRepeat_loop_slot (gnpRepeat_loop_run n s hc)

/-- Every generated prefix is protected and its retained evidence is valid
at the presentation/value with which that evidence was actually checked. -/
theorem gnpRepeat_finite_history (n : Nat) (s : gnpRepeatData)
    (h : gnpRepeatInvariant s) :
    ∃ k, Tree.EvalC gnpRepeatLoop (gnpRepeatDataCode n s)
        (gnpRepeatDataCode 0 (gnpRepeatIterate n s)) k ∧
      gnpRepeatInvariant (gnpRepeatIterate n s) ∧
      (gnpRepeatIterate n s).history.length = s.history.length + n ∧
      (gnpRepeatIterate n s).bit = s.bit ∧
      ¬ Derivable (gnpRepeatPres (gnpRepeatIterate n s).phase)
        (.tmEq [] (gnpReceiverTerm false) (gnpReceiverTerm true) gnpSort) := by
  obtain ⟨k, hk⟩ := gnpRepeat_loop_exec n s h.1
  exact ⟨k, hk, gnpRepeat_iterate_invariant n s h,
    gnpRepeat_history_length n s, gnpRepeat_bit_preserved n s,
    gnpRepeat_semantic_distinction _⟩

def gnpRepeatSeed (phase bit : Bool) : gnpRepeatData :=
  ⟨phase, bit, gnpRepeatReceivedD phase bit, []⟩

theorem gnpRepeat_seed_valid (phase bit : Bool) : gnpRepeatInvariant (gnpRepeatSeed phase bit) := by
  constructor
  · exact gnpRepeat_received_checked phase bit
  · intro e he
    cases he

/-- Nonvacuous family at every finite allowance and both semantic values. -/
theorem gnpRepeat_generated (n : Nat) (phase bit : Bool) :
    ∃ k, Tree.EvalC gnpRepeatLoop (gnpRepeatDataCode n (gnpRepeatSeed phase bit))
        (gnpRepeatDataCode 0 (gnpRepeatIterate n (gnpRepeatSeed phase bit))) k ∧
      gnpRepeatInvariant (gnpRepeatIterate n (gnpRepeatSeed phase bit)) ∧
      (gnpRepeatIterate n (gnpRepeatSeed phase bit)).history.length = n := by
  obtain ⟨k, hk, hi, hl, _, _⟩ := gnpRepeat_finite_history n (gnpRepeatSeed phase bit)
    (gnpRepeat_seed_valid phase bit)
  exact ⟨k, hk, hi, by simpa [gnpRepeatSeed] using hl⟩

def gnpRepeatGetMeta : Tree := gfbComp Tree.fstT Tree.fstT

theorem gnpRepeat_get_meta (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) :
    Tree.EvalC gnpRepeatGetMeta (gnpRepeatConfig phase bit tokens d history) (gnpRepeatMeta phase) 8 :=
  r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)

def gnpRepeatGetReceipt : Tree :=
  gfbComp (gfbComp Tree.fstT (gfbComp Tree.sndT Tree.sndT)) gnpRepeatGetMeta

def gnpRepeatGetExchange : Tree :=
  gfbComp (gfbComp Tree.sndT (gfbComp Tree.sndT Tree.sndT)) gnpRepeatGetMeta

theorem gnpRepeat_get_receipt (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) :
    Tree.EvalC gnpRepeatGetReceipt (gnpRepeatConfig phase bit tokens d history) (gnpRepeatReceipt phase) 29 :=
  r15NetCompose_cost (gnpRepeat_get_meta phase bit tokens d history)
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _))

theorem gnpRepeat_get_exchange (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) :
    Tree.EvalC gnpRepeatGetExchange (gnpRepeatConfig phase bit tokens d history) (gnpRepeatExchange phase) 32 :=
  r15NetCompose_cost (gnpRepeat_get_meta phase bit tokens d history)
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcSnd _ _))

def gnpRepeatGetPair : Tree := gfbComp Tree.fstT Tree.sndT

theorem gnpRepeat_get_pair (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) :
    Tree.EvalC gnpRepeatGetPair (gnpRepeatConfig phase bit tokens d history)
      (r15NetProofPair (gnpReceivedJ bit) d) 11 :=
  r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)

def gnpRepeatCheckCurrent : Tree := .fork (.stem gnpRepeatGetReceipt) gnpRepeatGetPair

theorem gnpRepeat_check_current (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    ∃ u, Tree.EvalC gnpRepeatCheckCurrent (gnpRepeatConfig phase bit tokens d history) Tree.tt (u + 41) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres phase)
    gnpForeignMorph (gnpRepeatForeignDs phase) (gnpReceivedJ bit) d
  rw [hc] at hu
  exact ⟨u, (Tree.EvalC.s (gnpRepeat_get_receipt phase bit tokens d history)
    (gnpRepeat_get_pair phase bit tokens d history) hu).cast (by omega)⟩

def gnpRepeatObserveCurrent : Tree :=
  gfbComp gnpTaskCode (gfbComp gnpRepeatGetPair (gnpCheckKeep gnpRepeatCheckCurrent))

theorem gnpRepeat_observe_current (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    ∃ u, Tree.EvalC gnpRepeatObserveCurrent (gnpRepeatConfig phase bit tokens d history)
      (gnpAnswer bit) (u + gnpTaskCost bit + 74) := by
  obtain ⟨u, hu⟩ := gnpRepeat_check_current phase bit tokens d history hc
  exact ⟨u, (r15NetCompose_cost
    (r15NetCompose_cost (gnpCheckKeep_yes hu) (gnpRepeat_get_pair phase bit tokens d history))
    (gnpTask_exec bit d)).cast (by omega)⟩

def gnpRepeatUseExchange : Tree :=
  .fork (.stem (gfbComp gnpRepeatGetExchange Tree.fstT)) Tree.sndT

theorem gnpRepeat_use_exchange (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) {input output : Tree} {n : Nat}
    (h : Tree.EvalC (gnpRepeatExchange phase) input output n) :
    Tree.EvalC gnpRepeatUseExchange (.fork (gnpRepeatConfig phase bit tokens d history) input)
      output (n + 44) := by
  have hf := r15NetCompose_cost
    (Tree.gcFst (gnpRepeatConfig phase bit tokens d history) input)
    (gnpRepeat_get_exchange phase bit tokens d history)
  exact (Tree.EvalC.s hf (Tree.gcSnd _ _) h).cast (by omega)

def gnpRepeatUseReceipt : Tree :=
  .fork (.stem (gfbComp gnpRepeatGetReceipt Tree.fstT)) Tree.sndT

theorem gnpRepeat_use_receipt (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) {input output : Tree} {n : Nat}
    (h : Tree.EvalC (gnpRepeatReceipt phase) input output n) :
    Tree.EvalC gnpRepeatUseReceipt (.fork (gnpRepeatConfig phase bit tokens d history) input)
      output (n + 41) := by
  have hf := r15NetCompose_cost
    (Tree.gcFst (gnpRepeatConfig phase bit tokens d history) input)
    (gnpRepeat_get_receipt phase bit tokens d history)
  exact (Tree.EvalC.s hf (Tree.gcSnd _ _) h).cast (by omega)

def gnpRepeatHistoryThenExchange : Tree :=
  gfbComp gnpRepeatUseExchange (gnpPairPrograms (gfbComp gnpRepeatLoop Tree.fstT) Tree.sndT)

/-- The history-generating run's actual final installed program handles the
new payload. The terminal configuration is never replaced by a chosen seed. -/
theorem gnpRepeat_history_then_exchange (n : Nat) (s : gnpRepeatData)
    (h : gnpRepeatInvariant s) (next : Bool) (privateHistory : Tree) :
    ∃ u v,
      Tree.EvalC gnpRepeatLoop (gnpRepeatDataCode n s)
        (gnpRepeatDataCode 0 (gnpRepeatIterate n s)) u ∧
      Tree.EvalC (gnpRepeatExchange (gnpRepeatIterate n s).phase)
        (gnpPrivateInput next privateHistory) (gnpAnswer next) v ∧
      Tree.EvalC gnpRepeatHistoryThenExchange
        (.fork (gnpRepeatDataCode n s) (gnpPrivateInput next privateHistory))
        (gnpAnswer next) (u + v + 62) := by
  obtain ⟨u, hu⟩ := gnpRepeat_loop_exec n s h.1
  obtain ⟨v, w, hv⟩ := gnpRepeat_exchange_exec (gnpRepeatIterate n s).phase next privateHistory
  have hp := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gnpRepeatDataCode n s) (gnpPrivateInput next privateHistory)) hu)
    (Tree.gcSnd (gnpRepeatDataCode n s) (gnpPrivateInput next privateHistory))
  exact ⟨u, v + w + gnpTaskCost next + 33, hu, hv, (r15NetCompose_cost hp
    (gnpRepeat_use_exchange (gnpRepeatIterate n s).phase (gnpRepeatIterate n s).bit 0
      (gnpRepeatIterate n s).certificate (gnpRepeatIterate n s).history hv)).cast (by omega)⟩

end Gat
end TreeCalculus
