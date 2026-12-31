/-
# N5 push G∘C: the recurrent Signal session's returned state selects the N2 repair

One fixed tree `gfpCompose` takes the Signal session input and a separate N2
network state. It runs the frozen recurrent driver `gfpDriver`, then applies
A's ACTUAL returned stored checker to the private request `true`
(`gnpSignalRequest true`). Its output `gtBool (decide (c = true))` is
literally the repair message `gfpRepairMsg c` for A's final installed choice
`c`, which drives the frozen compiled repair `gfpRepair`.

Kept apart, as required: the recurrent Signal states are returned unchanged
by the repair stage (they spend only Signal allowance); the one-way N2 repair
spends only the network's own unary allowance and is not part of the Signal
recurrence. The selection is a host-free executed read of a returned checker,
not a schedule chosen by the host.

`gfp_session_then_repair`: one counted run (existential count) for every
funded session. `gfp_session_then_repair_outcome`: the repaired network has
zero obstruction class and its returned codes accept a reconstructed profile.
`gfp_session_then_repair_example`: two rounds whose last B request selects
the repair; the two possible last requests give disjoint repaired networks.

The composition does not justify a strategic choice of repair, authenticate
the parties or measure physical cost.
-/
import TreeCalculus.GatFormationPushRepair

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Input `fork sessionInput network` ↦ `fork sessionOutput network`. -/
def gfpComposeSession : Tree := gnpPairPrograms (gfbComp gfpDriver Tree.fstT) Tree.sndT

/-- Query A's returned stored checker with private request `true`. -/
def gfpComposeSelect : Tree := gfbComp (gnpSignalRequest true) (gfbComp Tree.fstT Tree.fstT)

/-- `fork sessionOutput network` ↦ `fork sessionOutput repairedNetwork`. -/
def gfpComposeRepair : Tree :=
  gnpPairPrograms Tree.fstT (gfbComp gfpRepair (gnpPairPrograms Tree.sndT gfpComposeSelect))

def gfpCompose : Tree := gfbComp gfpComposeRepair gfpComposeSession

theorem gfp_msg_of_query (c : Bool) : gtBool (decide (c = true)) = gfpRepairMsg c := by
  cases c <;> rfl

def gfpComposeInput (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) : Tree :=
  .fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))

def gfpComposeSessionOut (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) : Tree :=
  .fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
    (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)

theorem gfp_session_then_repair (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n k : Nat) :
    ∃ q u c,
      Tree.EvalC gfpDriver (gfpComposeInput pA pB a1 b1 rs m n) (gfpComposeSessionOut pA pB a1 b1 rs m n) q ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpSessionFinal pA pB a1 b1 rs).1.choice) u ∧
      Tree.EvalC gfpCompose
        (.fork (gfpComposeInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
        (.fork (gfpComposeSessionOut pA pB a1 b1 rs m n)
          (gfpNetCode (gfpSessionFinal pA pB a1 b1 rs).1.choice false
            (gfpSessionFinal pA pB a1 b1 rs).1.choice k)) c := by
  obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
  rw [gfp_msg_of_query] at hu
  obtain ⟨j, hj⟩ := gfp_repair_exec (gfpSessionFinal pA pB a1 b1 rs).1.choice k
  have hS := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (gfpComposeInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1))) hd)
    (Tree.gcSnd (gfpComposeInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
  have hsel := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (gfpComposeSessionOut pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
      (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
    hu
  have hpair := gnpPairPrograms_exec
    (Tree.gcSnd (gfpComposeSessionOut pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1))) hsel
  have hR := gnpPairPrograms_exec
    (Tree.gcFst (gfpComposeSessionOut pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
    (r15NetCompose_cost hpair hj)
  exact ⟨r1 + s + 45, u + 31, _, hd, hu, r15NetCompose_cost hS hR⟩

/-- The repaired network selected by the returned Signal state is obstruction-
free, and its returned codes accept a reconstructed compatible profile. -/
theorem gfp_session_then_repair_outcome (c seed : Bool) (k : Nat) :
    r15AffineClass r15AffineTriangle (r15AffineTriple c false c) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ∧
    (∃ j, Tree.EvalC (gfpCheckProfile (gfpRepairedProfile c seed)) (gfpNetCode c false c k)
      (.fork Tree.tt (.fork Tree.tt Tree.tt)) j) :=
  ⟨gfp_repaired_class c, gfp_check_profile_exec c false c k _ (gfp_repaired_solution c seed)⟩

/-- Two rounds from seeds: B's LAST request (installed at A) selects the repair. -/
theorem gfp_session_then_repair_example (a1 b1 a2 b2 : Bool) (m n k : Nat) :
    (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed false) a1 b1 [(a2, b2)]).1.choice = b2 ∧
    ∃ c, Tree.EvalC gfpCompose
      (.fork (gfpComposeInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed false) a1 b1 [(a2, b2)] m n)
        (gfpNetCode false false true (k + 1)))
      (.fork (gfpComposeSessionOut (gnpSignalPeerSeed false) (gnpSignalPeerSeed false) a1 b1 [(a2, b2)] m n)
        (gfpNetCode b2 false b2 k)) c := by
  obtain ⟨q, u, c, _, _, hc⟩ := gfp_session_then_repair (gnpSignalPeerSeed false) (gnpSignalPeerSeed false)
    (gnpSignal_peer_seed_valid false) (gnpSignal_peer_seed_valid false) a1 b1 [(a2, b2)] m n k
  exact ⟨rfl, c, hc⟩

/-- The two possible last requests yield repaired networks with disjoint
compatible profile sets: the session's message content is consequential. -/
theorem gfp_session_selection_consequential (x : r15NetProfile) :
    ¬ (gfpNetExtract false false false x ∧ gfpNetExtract true false true x) :=
  gfp_repairs_disjoint x

end Gat
end TreeCalculus
