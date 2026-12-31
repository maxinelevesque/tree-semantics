/-
# N5 push C: two rounds of the three-context cycle on literal returned states

The accepted SignalCycle performs A→B→C→A once, from base metadata. Here one
fixed tree `gfpCycleTwo` runs TWO rounds with independent per-round requests
`(a1,b1,c1)` and `(a2,b2,c2)`:

round 1: each context loads its own request (checked ingest), then the
accepted `gnpSignalCycle` runs; A installs C's request, B installs A's and
C installs B's.

round 2: all three ACTUAL installed states are retracted through the paid,
checked retraction of GatFormationPushRetract (one token each, actual
allowance tails, current-presentation revalidation), the new own requests
are loaded, and the same accepted cycle runs again on those literal states.

Allowances go p+3 → p+2 (round 1) → p+1 (retract) → p (round 2) per context.
The terminal theorem checks the independently specified derivability task
for round 2 (and round 1 at the intermediate states) through the accepted
`gnpSignalCycleTask` and the actual returned checkers.

Not proved here: an arbitrary-length cycle session (the two-party driver in
GatFormationPushSession is the runtime-length loop), holonomy repair,
strategic cooperation or the necessity of a central controller.
-/
import TreeCalculus.GatFormationPushRetract

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gfpTripleReq (a b c : Bool) : Tree :=
  gnpSignalTriple (gnpSourcePair a) (gnpSourcePair b) (gnpSourcePair c)

def gfpLoadAll : Tree :=
  gnpPairPrograms
    (gfbComp gnpRepeatIngest
      (gnpPairPrograms (gfbComp gnpSignalTripleA Tree.fstT) (gfbComp gnpSignalTripleA Tree.sndT)))
    (gnpPairPrograms
      (gfbComp gnpRepeatIngest
        (gnpPairPrograms (gfbComp gnpSignalTripleB Tree.fstT) (gfbComp gnpSignalTripleB Tree.sndT)))
      (gfbComp gnpRepeatIngest
        (gnpPairPrograms (gfbComp gnpSignalTripleC Tree.fstT) (gfbComp gnpSignalTripleC Tree.sndT))))

def gfpRetractAll : Tree :=
  gnpPairPrograms
    (gnpPairPrograms (gfbComp gfpRetract (gfbComp gnpSignalTripleA Tree.fstT))
      (gnpPairPrograms (gfbComp gfpRetract (gfbComp gnpSignalTripleB Tree.fstT))
        (gfbComp gfpRetract (gfbComp gnpSignalTripleC Tree.fstT))))
    Tree.sndT

def gfpCycleRound1 : Tree := gfbComp gnpSignalCycle gfpLoadAll

def gfpCycleRoundN : Tree := gfbComp gfpCycleRound1 gfpRetractAll

/-- Input `fork states (fork round1 round2)`. -/
def gfpCycleTwo : Tree :=
  gfbComp gfpCycleRoundN
    (gnpPairPrograms (gfbComp gfpCycleRound1 (gnpPairPrograms Tree.fstT (gfbComp Tree.fstT Tree.sndT)))
      (gfbComp Tree.sndT Tree.sndT))

theorem gfp_load_all_exec (pA pB pC : gnpSignalPeer) (tA tB tC : Nat) (a b c : Bool) :
    ∃ k, Tree.EvalC gfpLoadAll
      (.fork (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
        (gfpTripleReq a b c))
      (gnpSignalTriple (gnpSignalPeerCode tA (gfpLoadPeer pA a)) (gnpSignalPeerCode tB (gfpLoadPeer pB b))
        (gnpSignalPeerCode tC (gfpLoadPeer pC c))) k := by
  obtain ⟨cA, hcA⟩ := gfp_load_exec pA tA a
  obtain ⟨cB, hcB⟩ := gfp_load_exec pB tB b
  obtain ⟨cC, hcC⟩ := gfp_load_exec pC tC c
  have hSA := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_a (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
  have hQA := r15NetCompose_cost
    (Tree.gcSnd (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_a (gnpSourcePair a) (gnpSourcePair b) (gnpSourcePair c))
  have hSB := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_b (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
  have hQB := r15NetCompose_cost
    (Tree.gcSnd (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_b (gnpSourcePair a) (gnpSourcePair b) (gnpSourcePair c))
  have hSC := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_c (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
  have hQC := r15NetCompose_cost
    (Tree.gcSnd (gnpSignalTriple (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB) (gnpSignalPeerCode tC pC))
      (gfpTripleReq a b c))
    (gnpSignal_triple_c (gnpSourcePair a) (gnpSourcePair b) (gnpSourcePair c))
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hSA hQA) hcA)
    (gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hSB hQB) hcB)
      (r15NetCompose_cost (gnpPairPrograms_exec hSC hQC) hcC))⟩

theorem gfp_retract_all_exec (sA sB sC : gnpSignalData) (tA tB tC : Nat) (R : Tree)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) (hC : gnpSignalInvariant sC) :
    ∃ k, Tree.EvalC gfpRetractAll
      (.fork (gnpSignalTriple (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB)
        (gnpSignalDataCode (tC + 1) sC)) R)
      (.fork (gnpSignalTriple (gnpSignalPeerCode tA (gfpRetractPeer sA)) (gnpSignalPeerCode tB (gfpRetractPeer sB))
        (gnpSignalPeerCode tC (gfpRetractPeer sC))) R) k := by
  obtain ⟨rA, hrA⟩ := gfp_retract_data_exec sA tA hA.1
  obtain ⟨rB, hrB⟩ := gfp_retract_data_exec sB tB hB.1
  obtain ⟨rC, hrC⟩ := gfp_retract_data_exec sC tC hC.1
  have hgA := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB)
      (gnpSignalDataCode (tC + 1) sC)) R)
    (gnpSignal_triple_a (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB) (gnpSignalDataCode (tC + 1) sC))
  have hgB := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB)
      (gnpSignalDataCode (tC + 1) sC)) R)
    (gnpSignal_triple_b (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB) (gnpSignalDataCode (tC + 1) sC))
  have hgC := r15NetCompose_cost
    (Tree.gcFst (gnpSignalTriple (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB)
      (gnpSignalDataCode (tC + 1) sC)) R)
    (gnpSignal_triple_c (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB) (gnpSignalDataCode (tC + 1) sC))
  exact ⟨_, gnpPairPrograms_exec
    (gnpPairPrograms_exec (r15NetCompose_cost hgA hrA)
      (gnpPairPrograms_exec (r15NetCompose_cost hgB hrB) (r15NetCompose_cost hgC hrC)))
    (Tree.gcSnd (gnpSignalTriple (gnpSignalDataCode (tA + 1) sA) (gnpSignalDataCode (tB + 1) sB)
      (gnpSignalDataCode (tC + 1) sC)) R)⟩

/-- Native result of one cycle round from three base peers. -/
def gfpCycleFirst (pA pB pC : gnpSignalPeer) (a b c : Bool) :
    gnpSignalData × gnpSignalData × gnpSignalData :=
  (gnpSignalPeerResult (gfpLoadPeer pA a) c, gnpSignalPeerResult (gfpLoadPeer pB b) a,
    gnpSignalPeerResult (gfpLoadPeer pC c) b)

/-- Native result of a later cycle round from three installed states. -/
def gfpCycleAdvance (st : gnpSignalData × gnpSignalData × gnpSignalData) (a b c : Bool) :
    gnpSignalData × gnpSignalData × gnpSignalData :=
  (gfpAdvance st.1 a c, gfpAdvance st.2.1 b a, gfpAdvance st.2.2 c b)

theorem gfp_cycle_round1_exec (pA pB pC : gnpSignalPeer) (m n p : Nat) (a b c : Bool)
    (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB) (hC : gnpSignalPeerValid pC) :
    ∃ k, Tree.EvalC gfpCycleRound1
      (.fork (gnpSignalTriple (gnpSignalPeerCode (m + 1) pA) (gnpSignalPeerCode (n + 1) pB)
        (gnpSignalPeerCode (p + 1) pC)) (gfpTripleReq a b c))
      (gnpSignalTriple (gnpSignalDataCode m (gfpCycleFirst pA pB pC a b c).1)
        (gnpSignalDataCode n (gfpCycleFirst pA pB pC a b c).2.1)
        (gnpSignalDataCode p (gfpCycleFirst pA pB pC a b c).2.2)) k ∧
      gnpSignalInvariant (gfpCycleFirst pA pB pC a b c).1 ∧
      gnpSignalInvariant (gfpCycleFirst pA pB pC a b c).2.1 ∧
      gnpSignalInvariant (gfpCycleFirst pA pB pC a b c).2.2 := by
  obtain ⟨l, hl⟩ := gfp_load_all_exec pA pB pC (m + 1) (n + 1) (p + 1) a b c
  obtain ⟨u, v, w, _, _, _, hm, hiA, hiB, hiC⟩ := gnpSignal_cycle_exec
    (gfpLoadPeer pA a) (gfpLoadPeer pB b) (gfpLoadPeer pC c) m n p
    (gfp_load_valid pA hA a) (gfp_load_valid pB hB b) (gfp_load_valid pC hC c)
  exact ⟨_, r15NetCompose_cost hl hm, hiA, hiB, hiC⟩

theorem gfp_cycle_roundN_exec (sA sB sC : gnpSignalData) (m n p : Nat) (a b c : Bool)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) (hC : gnpSignalInvariant sC) :
    ∃ k, Tree.EvalC gfpCycleRoundN
      (.fork (gnpSignalTriple (gnpSignalDataCode (m + 1 + 1) sA) (gnpSignalDataCode (n + 1 + 1) sB)
        (gnpSignalDataCode (p + 1 + 1) sC)) (gfpTripleReq a b c))
      (gnpSignalTriple (gnpSignalDataCode m (gfpCycleAdvance (sA, sB, sC) a b c).1)
        (gnpSignalDataCode n (gfpCycleAdvance (sA, sB, sC) a b c).2.1)
        (gnpSignalDataCode p (gfpCycleAdvance (sA, sB, sC) a b c).2.2)) k ∧
      gnpSignalInvariant (gfpCycleAdvance (sA, sB, sC) a b c).1 ∧
      gnpSignalInvariant (gfpCycleAdvance (sA, sB, sC) a b c).2.1 ∧
      gnpSignalInvariant (gfpCycleAdvance (sA, sB, sC) a b c).2.2 := by
  obtain ⟨r, hr⟩ := gfp_retract_all_exec sA sB sC (m + 1) (n + 1) (p + 1) (gfpTripleReq a b c) hA hB hC
  obtain ⟨k, hk, hiA, hiB, hiC⟩ := gfp_cycle_round1_exec (gfpRetractPeer sA) (gfpRetractPeer sB)
    (gfpRetractPeer sC) m n p a b c
    (gfp_retract_peer_valid sA hA) (gfp_retract_peer_valid sB hB) (gfp_retract_peer_valid sC hC)
  exact ⟨_, r15NetCompose_cost hr hk, hiA, hiB, hiC⟩

/-- Two rounds, one fixed program, literal returned states throughout. -/
theorem gfp_cycle_two_rounds (pA pB pC : gnpSignalPeer)
    (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB) (hC : gnpSignalPeerValid pC)
    (a1 b1 c1 a2 b2 c2 : Bool) (m n p : Nat) :
    ∃ k,
      Tree.EvalC gfpCycleTwo
        (.fork (gnpSignalTriple (gnpSignalPeerCode (m + 2 + 1) pA) (gnpSignalPeerCode (n + 2 + 1) pB)
          (gnpSignalPeerCode (p + 2 + 1) pC))
          (.fork (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2)))
        (gnpSignalTriple
          (gnpSignalDataCode m (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).1)
          (gnpSignalDataCode n (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.1)
          (gnpSignalDataCode p (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.2)) k ∧
      gnpSignalCycleTask a1 b1 c1 (gfpCycleFirst pA pB pC a1 b1 c1).1
        (gfpCycleFirst pA pB pC a1 b1 c1).2.1 (gfpCycleFirst pA pB pC a1 b1 c1).2.2 ∧
      gnpSignalCycleTask a2 b2 c2 (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).1
        (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.1
        (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.2 ∧
      gnpSignalInvariant (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).1 ∧
      gnpSignalInvariant (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.1 ∧
      gnpSignalInvariant (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.2 := by
  obtain ⟨k1, h1, hiA, hiB, hiC⟩ := gfp_cycle_round1_exec pA pB pC (m + 2) (n + 2) (p + 2) a1 b1 c1 hA hB hC
  obtain ⟨k2, h2, hfA, hfB, hfC⟩ := gfp_cycle_roundN_exec (gfpCycleFirst pA pB pC a1 b1 c1).1
    (gfpCycleFirst pA pB pC a1 b1 c1).2.1 (gfpCycleFirst pA pB pC a1 b1 c1).2.2 m n p a2 b2 c2 hiA hiB hiC
  have hS0 := Tree.gcFst
    (gnpSignalTriple (gnpSignalPeerCode (m + 2 + 1) pA) (gnpSignalPeerCode (n + 2 + 1) pB)
      (gnpSignalPeerCode (p + 2 + 1) pC))
    (.fork (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2))
  have hR1 := r15NetCompose_cost
    (Tree.gcSnd
      (gnpSignalTriple (gnpSignalPeerCode (m + 2 + 1) pA) (gnpSignalPeerCode (n + 2 + 1) pB)
        (gnpSignalPeerCode (p + 2 + 1) pC))
      (.fork (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2)))
    (Tree.gcFst (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2))
  have hR2 := r15NetCompose_cost
    (Tree.gcSnd
      (gnpSignalTriple (gnpSignalPeerCode (m + 2 + 1) pA) (gnpSignalPeerCode (n + 2 + 1) pB)
        (gnpSignalPeerCode (p + 2 + 1) pC))
      (.fork (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2)))
    (Tree.gcSnd (gfpTripleReq a1 b1 c1) (gfpTripleReq a2 b2 c2))
  have hstage := gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hS0 hR1) h1) hR2
  refine ⟨_, r15NetCompose_cost hstage h2,
    (gnpSignal_cycle_task_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩,
    (gnpSignal_cycle_task_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩, hfA, hfB, hfC⟩

/-- The checked task queries at the round-2 returned states, through the
actual stored checkers. Round-2 requests differ from round-1 requests. -/
theorem gfp_cycle_two_rounds_queries (pA pB pC : gnpSignalPeer) (a1 b1 c1 a2 b2 c2 : Bool) (m n p : Nat) :
    ∃ k, Tree.EvalC (gnpSignalCycleQueries a2 b2 c2)
      (gnpSignalTriple
        (gnpSignalDataCode m (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).1)
        (gnpSignalDataCode n (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.1)
        (gnpSignalDataCode p (gfpCycleAdvance (gfpCycleFirst pA pB pC a1 b1 c1) a2 b2 c2).2.2))
      (gnpSignalTriple Tree.tt Tree.tt Tree.tt) k :=
  gnpSignal_cycle_queries a2 b2 c2 _ _ _ m n p ((gnpSignal_cycle_task_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩)

/-- Every context's capability changes between the rounds in this instance. -/
theorem gfp_cycle_two_rounds_example (pA pB pC : gnpSignalPeer) :
    (gfpCycleFirst pA pB pC false true false).1.choice = false ∧
    (gfpCycleAdvance (gfpCycleFirst pA pB pC false true false) true false true).1.choice = true ∧
    (gfpCycleFirst pA pB pC false true false).2.1.choice = false ∧
    (gfpCycleAdvance (gfpCycleFirst pA pB pC false true false) true false true).2.1.choice = true ∧
    (gfpCycleFirst pA pB pC false true false).2.2.choice = true ∧
    (gfpCycleAdvance (gfpCycleFirst pA pB pC false true false) true false true).2.2.choice = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gat
end TreeCalculus
