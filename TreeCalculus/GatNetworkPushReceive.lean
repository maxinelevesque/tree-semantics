/-
# Reduced protected messages received into the actual installed frame

Sending checks and observes the sender's current certificate, then constructs
a canonical public certificate. Receiving selects the real foreign translator
from authenticated installed metadata, checks the translated certificate with
the receiver's stored checker, and preserves the receiver's actual frame and
allowance. The previous current proof is retained with its original judgement.

Not proved here: all-raw historical authentication, strategic cooperation,
authentication of a sender's identity, secrecy against timing observations,
heap costs or external communication correspondence. This continuation source is UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushHistory

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpRepeatReifyRows (reply : Bool → Bool) : List (Tree × Tree) :=
  [(gnpAnswer false, gnpSourcePair (reply false)), (gnpAnswer true, gnpSourcePair (reply true))]

def gnpRepeatReify (reply : Bool → Bool) : Tree := r15NetTableCode (gnpRepeatReifyRows reply)

theorem gnpRepeat_reify_exec (reply : Bool → Bool) (bit : Bool) :
    Tree.EvalC (gnpRepeatReify reply) (gnpAnswer bit) (gnpSourcePair (reply bit))
      (r15NetTableW (gnpRepeatReifyRows reply) (gnpAnswer bit) + 18) := by
  have h := r15NetTable_evalC (gnpRepeatReifyRows reply) (gnpAnswer bit)
  have hv : r15NetLookup (gnpRepeatReifyRows reply) (gnpAnswer bit) = gnpSourcePair (reply bit) := by
    cases bit <;> rfl
  rw [hv] at h
  exact h

def gnpRepeatEmit (reply : Bool → Bool) : Tree := gfbComp (gnpRepeatReify reply) gnpRepeatObserveCurrent

/-- The actual sender checker runs before this public certificate is emitted. -/
theorem gnpRepeat_emit_exec (reply : Bool → Bool) (s : gnpRepeatData) (tokens : Nat)
    (h : gnpRepeatInvariant s) :
    ∃ e, Tree.EvalC (gnpRepeatEmit reply) (gnpRepeatDataCode tokens s)
      (gnpSourcePair (reply s.bit)) e := by
  obtain ⟨u, hu⟩ := gnpRepeat_observe_current s.phase s.bit tokens s.certificate s.history h.1
  exact ⟨_, r15NetCompose_cost hu (gnpRepeat_reify_exec reply s.bit)⟩

def gnpRepeatIngestRows : List (Tree × Tree) :=
  [(gnpRepeatMeta false, .stem (gnpRepeatForeign false)),
   (gnpRepeatMeta true, .stem (gnpRepeatForeign true))]

def gnpRepeatIngestRoute : Tree :=
  gfbComp gnpRouteUnwrap (r15NetTableCode gnpRepeatIngestRows)

theorem gnpRepeat_ingest_route (phase : Bool) :
    ∃ r, Tree.EvalC gnpRepeatIngestRoute (gnpRepeatMeta phase) (gnpRepeatForeign phase) r := by
  have ht := r15NetTable_evalC gnpRepeatIngestRows (gnpRepeatMeta phase)
  have hm : r15NetLookup gnpRepeatIngestRows (gnpRepeatMeta phase) = .stem (gnpRepeatForeign phase) := by
    cases phase
    · change (if gnpRepeatMeta false = gnpRepeatMeta false then
          Tree.stem (gnpRepeatForeign false)
          else if gnpRepeatMeta false = gnpRepeatMeta true then Tree.stem (gnpRepeatForeign true)
          else Tree.leaf) = Tree.stem (gnpRepeatForeign false)
      exact ite_eq_left rfl
    · have hn : gnpRepeatMeta true ≠ gnpRepeatMeta false := by
        intro he
        have hh := congrArg (fun t => match t with | .fork tag _ => tag | _ => .leaf) he
        cases hh
      change (if gnpRepeatMeta true = gnpRepeatMeta false then Tree.stem (gnpRepeatForeign false)
        else if gnpRepeatMeta true = gnpRepeatMeta true then Tree.stem (gnpRepeatForeign true)
        else Tree.leaf) = Tree.stem (gnpRepeatForeign true)
      rw [ite_eq_right hn, ite_eq_left rfl]
  rw [hm] at ht
  exact ⟨_, r15NetCompose_cost ht (gnpRoute_unwrap _)⟩

def gnpRepeatIngestTranslate : Tree :=
  .fork (.stem (gfbComp gnpRepeatIngestRoute (gfbComp gnpRepeatGetMeta Tree.fstT))) Tree.sndT

theorem gnpRepeat_ingest_translate (s : gnpRepeatData) (tokens : Nat) (bit : Bool) :
    ∃ r u,
      Tree.EvalC gnpRepeatIngestRoute (gnpRepeatMeta s.phase) (gnpRepeatForeign s.phase) r ∧
      Tree.EvalC gnpRepeatIngestTranslate (.fork (gnpRepeatDataCode tokens s) (gnpSourcePair bit))
        (r15NetProofPair (gnpReceivedJ bit) (gnpRepeatReceivedD s.phase bit)) (r + u + 22) := by
  obtain ⟨r, hr⟩ := gnpRepeat_ingest_route s.phase
  obtain ⟨u, hu⟩ := r15NetTranslate_total gnpSourcePres (gnpRepeatPres s.phase)
    gnpForeignMorph (gnpRepeatForeignDs s.phase) (gnpSourceJ bit) gnpSourceD
    (gnpSource_checked bit) (gnpRepeat_foreign_checked s.phase) (gnpRepeat_foreign_regular s.phase)
  have hm := r15NetCompose_cost
    (Tree.gcFst (gnpRepeatDataCode tokens s) (gnpSourcePair bit))
    (gnpRepeat_get_meta s.phase s.bit tokens s.certificate s.history)
  exact ⟨r, u, hr, (Tree.EvalC.s (r15NetCompose_cost hm hr) (Tree.gcSnd _ _) hu).cast (by omega)⟩

/-- Input: delivered translated pair, actual receiver configuration. -/
def gnpRepeatCheckDelivered : Tree :=
  .fork (.stem (gfbComp gnpRepeatGetReceipt Tree.sndT)) Tree.fstT

theorem gnpRepeat_check_delivered (s : gnpRepeatData) (tokens : Nat) (bit : Bool) (d : Deriv)
    (hc : check (gnpRepeatPres s.phase) (gnpReceivedJ bit) d = true) :
    ∃ w, Tree.EvalC gnpRepeatCheckDelivered
      (.fork (r15NetProofPair (gnpReceivedJ bit) d) (gnpRepeatDataCode tokens s)) Tree.tt (w + 41) := by
  obtain ⟨w, hw⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres s.phase)
    gnpForeignMorph (gnpRepeatForeignDs s.phase) (gnpReceivedJ bit) d
  rw [hc] at hw
  have hf := r15NetCompose_cost
    (Tree.gcSnd (r15NetProofPair (gnpReceivedJ bit) d) (gnpRepeatDataCode tokens s))
    (gnpRepeat_get_receipt s.phase s.bit tokens s.certificate s.history)
  exact ⟨w, (Tree.EvalC.s hf (Tree.gcFst _ _) hw).cast (by omega)⟩

/-- Pure packaging reads the original frame and history; it never chooses a
replacement allowance or a fresh installed-code state. -/
def gnpRepeatRefreshF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 3) .leaf .leaf
          (.case (.var 1) .leaf .leaf
            (.fork (.var 7) (.fork (.var 9) (.fork (.fork (.var 1) (.var 5)) (.var 4))))))))

def gnpRepeatRefresh : Tree := Tree.fxEntry [gnpRepeatRefreshF] 0

def gnpRepeatReceiveData (s : gnpRepeatData) (bit : Bool) : gnpRepeatData :=
  ⟨s.phase, bit, gnpRepeatReceivedD s.phase bit,
    (s.phase, s.bit, s.certificate) :: s.history⟩

theorem gnpRepeat_refresh_exec (s : gnpRepeatData) (tokens : Nat) (bit : Bool) :
    ∃ p, Tree.EvalC gnpRepeatRefresh
      (.fork (r15NetProofPair (gnpReceivedJ bit) (gnpRepeatReceivedD s.phase bit)) (gnpRepeatDataCode tokens s))
      (gnpRepeatDataCode tokens (gnpRepeatReceiveData s bit)) p := by
  apply gnpEntry_exec (P := [gnpRepeatRefreshF]) (f := 0) (body := gnpRepeatRefreshF) rfl
  unfold gnpRepeatRefreshF gnpRepeatDataCode gnpRepeatConfig gnpRepeatReceiveData
  simp only [gnpRepeatHistoryCode, List.map_cons, Tree.encEnv]
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl)
      (Tree.Run.fork (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) (Tree.Run.var rfl)))

def gnpRepeatIngest : Tree :=
  gfbComp gnpRepeatRefresh
    (gfbComp (gnpCheckKeep gnpRepeatCheckDelivered) (gnpPairPrograms gnpRepeatIngestTranslate Tree.fstT))

theorem gnpRepeat_ingest_exec (s : gnpRepeatData) (tokens : Nat) (bit : Bool) :
    ∃ c, Tree.EvalC gnpRepeatIngest (.fork (gnpRepeatDataCode tokens s) (gnpSourcePair bit))
      (gnpRepeatDataCode tokens (gnpRepeatReceiveData s bit)) c := by
  obtain ⟨r, u, _, ht⟩ := gnpRepeat_ingest_translate s tokens bit
  obtain ⟨w, hw⟩ := gnpRepeat_check_delivered s tokens bit (gnpRepeatReceivedD s.phase bit)
    (gnpRepeat_received_checked s.phase bit)
  obtain ⟨p, hp⟩ := gnpRepeat_refresh_exec s tokens bit
  have hf := gnpPairPrograms_exec ht
    (Tree.gcFst (gnpRepeatDataCode tokens s) (gnpSourcePair bit))
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost hf (gnpCheckKeep_yes hw)) hp⟩

theorem gnpRepeat_receive_invariant (s : gnpRepeatData) (h : gnpRepeatInvariant s) (bit : Bool) :
    gnpRepeatInvariant (gnpRepeatReceiveData s bit) := by
  constructor
  · exact gnpRepeat_received_checked s.phase bit
  · intro e he
    change e ∈ (s.phase, s.bit, s.certificate) :: s.history at he
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact h.2 e he

/-- Both checks concern the actual endpoint vocabulary at that cut. Old
history's provenance is not substituted for either of these current checks. -/
theorem gnpRepeat_received_endpoints (s : gnpRepeatData) (bit : Bool) :
    check (gnpRepeatPres s.phase) (gnpReceivedJ bit) (gnpRepeatReceiveData s bit).certificate = true ∧
    check (gnpRepeatPres (!s.phase)) (gnpReceivedJ bit)
      (gnpRepeatAdvance (gnpRepeatReceiveData s bit)).certificate = true :=
  ⟨gnpRepeat_received_checked s.phase bit,
   gnpRepeatD_checked s.phase bit (gnpRepeatReceivedD s.phase bit) (gnpRepeat_received_checked s.phase bit)⟩

/-- Logical observation is re-certified at the actual installed receiver,
then that same returned configuration undergoes the next private change. -/
def gnpRepeatReceiveAndChange : Tree := gfbComp gnpRepeatStep gnpRepeatIngest

theorem gnpRepeat_receive_and_change (s : gnpRepeatData) (n : Nat) (bit : Bool) :
    ∃ c k,
      Tree.EvalC gnpRepeatIngest (.fork (gnpRepeatDataCode (n + 1) s) (gnpSourcePair bit))
        (gnpRepeatDataCode (n + 1) (gnpRepeatReceiveData s bit)) c ∧
      Tree.EvalC gnpRepeatStep (gnpRepeatDataCode (n + 1) (gnpRepeatReceiveData s bit))
        (gnpRepeatDataCode n (gnpRepeatAdvance (gnpRepeatReceiveData s bit))) k ∧
      Tree.EvalC gnpRepeatReceiveAndChange (.fork (gnpRepeatDataCode (n + 1) s) (gnpSourcePair bit))
        (gnpRepeatDataCode n (gnpRepeatAdvance (gnpRepeatReceiveData s bit))) (c + k + 2) := by
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec s (n + 1) bit
  obtain ⟨k, hk⟩ := gnpRepeat_step_exec s.phase bit n (gnpRepeatReceivedD s.phase bit)
    ((s.phase, s.bit, s.certificate) :: s.history) (gnpRepeat_received_checked s.phase bit)
  exact ⟨c, k, hc, hk, r15NetCompose_cost hc hk⟩

/-- Receiving a valid message cannot recreate an exhausted change allowance. -/
theorem gnpRepeat_receive_no_allowance (s : gnpRepeatData) (bit : Bool) :
    ∃ c k,
      Tree.EvalC gnpRepeatIngest (.fork (gnpRepeatDataCode 0 s) (gnpSourcePair bit))
        (gnpRepeatDataCode 0 (gnpRepeatReceiveData s bit)) c ∧
      Tree.EvalC gnpRepeatReceiveAndChange (.fork (gnpRepeatDataCode 0 s) (gnpSourcePair bit))
        .leaf (c + k + 2) := by
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec s 0 bit
  obtain ⟨k, hk⟩ := gnpRepeat_no_token s.phase bit (gnpRepeatReceivedD s.phase bit)
    ((s.phase, s.bit, s.certificate) :: s.history)
  exact ⟨c, k, hc, r15NetCompose_cost hc hk⟩

end Gat
end TreeCalculus
