/-
# N5 lane 2: refusal behaviour of the composed formation → repair run

Part 1 proves what the FROZEN `gfpFormRepair` actually does when the paid
repair stage refuses: an exhausted network allowance, or a selection the
declared grammar does not admit. Any refusal outcome of the specified
receiver counts. Nothing in the program checks the refusal, so:
- the network slot becomes `leaf`, and the ORIGINAL network state is not in
  the output;
- the realizer still runs on `leaf` and terminates with
  `gfpRealizeLeafOut`: profile `leaf`, and each "test" is `stem` of a junk
  edge input, not a verdict;
- `gfp_realize_leaf` gives its exact count (table term + 18 + 207), which is
  part of the composite's exact count.

Part 2 defines a DISTINCT guarded program `gfpFormRepairGuarded`. The frozen
program is not modified. The repair runs under the compiled retaining wrapper
`gfpRetain`, and an executed dispatcher on the wrapper's tag selects the
continuation:
- success (`stem N'`) selects `gfpGuardSucc`, which unwraps `N'` and runs the
  realizer;
- refusal (`fork N leaf`) selects literally `Tree.idT`, which contains no
  realizer (`gfp_guard_dispatch_refuse`).

Evidence:
- success-path agreement: the guarded program returns exactly the frozen
  program's output (`gfp_guarded_success_agrees`);
- refusal: the guarded program returns `fork SO (fork N leaf)`, with the
  ORIGINAL network retained and tagged, at exact count `q+qu+j+82`;
- on the same refused input the frozen run costs `q+qu+j+rl+78`, where
  `rl ≥ 225` is the exact count of its realization subrun
  (`gfp_refusal_cost_comparison`); counts are unique by EvalC determinism.

Not a rollback. The Signal session has already run in both programs. The
returned peer states are the advanced post-session states, whose allowances
differ from the input (`gfp_refusal_peers_advanced`). Retention concerns the
network state only.

Limits: canonical network states only; no authentication; a central program.
Imports the compiled RealizeFamily; outside the Family closure. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushRealizeFamily

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Part 1: the frozen realizer on a refused (`leaf`) network slot -/

theorem gfp_fst_leaf : Tree.EvalC Tree.fstT .leaf .leaf 1 := Tree.EvalC.tleaf .leaf .leaf (.stem .leaf)

theorem gfp_snd_leaf : Tree.EvalC Tree.sndT .leaf .leaf 1 :=
  Tree.EvalC.tleaf .leaf .leaf (.fork .leaf Tree.idT)

theorem gfp_getT_leaf :
    Tree.EvalC gfpGetT0 .leaf .leaf 4 ∧ Tree.EvalC gfpGetT1 .leaf .leaf 7 ∧
      Tree.EvalC gfpGetT2 .leaf .leaf 7 :=
  ⟨r15NetCompose_cost gfp_fst_leaf gfp_fst_leaf,
   r15NetCompose_cost (r15NetCompose_cost gfp_fst_leaf gfp_snd_leaf) gfp_fst_leaf,
   r15NetCompose_cost (r15NetCompose_cost gfp_fst_leaf gfp_snd_leaf) gfp_snd_leaf⟩

def gfpLeafProbe : Tree := .stem gfpProbeInput

def gfpLeafReadout : Tree := .fork gfpLeafProbe (.fork gfpLeafProbe gfpLeafProbe)

theorem gfp_run_edge_leaf {get : Tree} {g : Nat} (h : Tree.EvalC get .leaf .leaf g) :
    Tree.EvalC (gfpRunEdge get gfpProbeInput) .leaf gfpLeafProbe (g + 3) :=
  (Tree.EvalC.s h (Tree.EvalC.k gfpProbeInput .leaf) (Tree.EvalC.leaf gfpProbeInput)).cast (by omega)

theorem gfp_read_offset_leaf : Tree.EvalC gfpReadOffset .leaf gfpLeafReadout 37 := by
  obtain ⟨g0, g1, g2⟩ := gfp_getT_leaf
  exact (gnpPairPrograms_exec (gfp_run_edge_leaf g0)
    (gnpPairPrograms_exec (gfp_run_edge_leaf g1) (gfp_run_edge_leaf g2))).cast (by omega)

theorem gfp_profile_lookup_leaf : r15NetLookup gfpProfileRows gfpLeafReadout = .leaf := by rfl

def gfpLeafEdge : Tree := .fork (.fork .leaf .leaf) .leaf

theorem gfp_edge_inputs_leaf :
    Tree.EvalC gfpEdgeIn01 .leaf gfpLeafEdge 16 ∧ Tree.EvalC gfpEdgeIn12 .leaf gfpLeafEdge 22 ∧
      Tree.EvalC gfpEdgeIn20 .leaf gfpLeafEdge 19 := by
  have hA : Tree.EvalC gfpPA .leaf .leaf 1 := gfp_fst_leaf
  have hB : Tree.EvalC gfpPB .leaf .leaf 4 := r15NetCompose_cost gfp_snd_leaf gfp_fst_leaf
  have hC : Tree.EvalC gfpPC .leaf .leaf 4 := r15NetCompose_cost gfp_snd_leaf gfp_snd_leaf
  exact ⟨gnpPairPrograms_exec (gnpPairPrograms_exec hA hB) hA,
    gnpPairPrograms_exec (gnpPairPrograms_exec hB hC) hB,
    gnpPairPrograms_exec (gnpPairPrograms_exec hC hA) hC⟩

/-- Output of the frozen realizer on `leaf`: no profile and no test verdicts. -/
def gfpRealizeLeafOut : Tree :=
  .fork .leaf (.fork (.stem gfpLeafEdge) (.fork (.stem gfpLeafEdge) (.stem gfpLeafEdge)))

theorem gfp_realize_leaf :
    Tree.EvalC gfpRealize .leaf gfpRealizeLeafOut
      (r15NetTableW gfpProfileRows gfpLeafReadout + 18 + 207) := by
  have htb := r15NetTable_evalC gfpProfileRows gfpLeafReadout
  rw [gfp_profile_lookup_leaf] at htb
  obtain ⟨g0, g1, g2⟩ := gfp_getT_leaf
  obtain ⟨e01, e12, e20⟩ := gfp_edge_inputs_leaf
  have hA := gnpPairPrograms_exec (gtiI_run .leaf) gfp_read_offset_leaf
  have hB := gnpPairPrograms_exec (Tree.gcFst .leaf gfpLeafReadout)
    (r15NetCompose_cost (Tree.gcSnd .leaf gfpLeafReadout) htb)
  have h0 := Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst .leaf .leaf) g0)
    (r15NetCompose_cost (Tree.gcSnd .leaf .leaf) e01) (Tree.EvalC.leaf gfpLeafEdge)
  have h1 := Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst .leaf .leaf) g1)
    (r15NetCompose_cost (Tree.gcSnd .leaf .leaf) e12) (Tree.EvalC.leaf gfpLeafEdge)
  have h2 := Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst .leaf .leaf) g2)
    (r15NetCompose_cost (Tree.gcSnd .leaf .leaf) e20) (Tree.EvalC.leaf gfpLeafEdge)
  have hC := gnpPairPrograms_exec (Tree.gcSnd .leaf .leaf)
    (gnpPairPrograms_exec h0 (gnpPairPrograms_exec h1 h2))
  exact (r15NetCompose_cost (r15NetCompose_cost hA hB) hC).cast (by omega)

/-- Refusal outcomes of the specified receiver: exhaustion and non-admission. -/
theorem gfp_out_exhausted (f0 f1 f2 c : Bool) : gfpRepairOut (f0, f1, f2) 0 c = .leaf := by
  cases f0 <;> cases f2 <;> cases c <;> rfl

theorem gfp_out_not_admitted (f0 f1 f2 c : Bool) (t : Nat) (hsel : gfpSelChange (f0, f1, f2) c = none) :
    gfpRepairOut (f0, f1, f2) (t + 1) c = .leaf := by
  rw [gfp_repair_out_of_sel]
  unfold gfpSelOutcome
  rw [hsel]
  try rfl

/-- The frozen composite on a refused repair: the network slot is lost, the
realizer runs on `leaf`, and the exact count includes that realization run. -/
theorem gfp_form_repair_refusal_actual (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat)
    (hout : gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf) :
    ∃ q qu j,
      Tree.EvalC gfpDriver (gfpFRInput pA pB a1 b1 rs m n) (gfpFRSession pA pB a1 b1 rs m n) q ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpLastPair (a1, b1) rs).2) qu ∧
      Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 t) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        .leaf j ∧
      Tree.EvalC gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork .leaf gfpRealizeLeafOut))
        (q + qu + j + (r15NetTableW gfpProfileRows gfpLeafReadout + 18 + 207) + 78) := by
  obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
  rw [cA, gfp_fr_msg_of_query] at hu
  obtain ⟨j, hj⟩ := gfp_repair_canonical_exec f0 f1 f2 t (gfpLastPair (a1, b1) rs).2
  rw [hout] at hj
  have hS := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t)) hd)
    (Tree.gcSnd (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
  have hsel := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
      (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
    hu
  have hR := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
    (r15NetCompose_cost
      (gnpPairPrograms_exec (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t)) hsel)
      hj)
  have hT := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) .leaf)
    (gnpPairPrograms_exec
      (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) .leaf)
      (r15NetCompose_cost (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) .leaf) gfp_realize_leaf))
  exact ⟨r1 + s + 45, u + 31, j, hd, hu, hj,
    (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)⟩

/-- The frozen refusal output loses the original network: its network slot is
`leaf`, never a network state. -/
theorem gfp_frozen_refusal_loses_network (f0 f1 f2 : Bool) (t : Nat) :
    (Tree.leaf : Tree) ≠ gfpNetCode f0 f1 f2 t := by
  intro h
  have h' : (Tree.leaf : Tree) =
      Tree.fork (.fork (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))) (Tree.num t) := h
  cases h'

/-! ## Part 2: a distinct guarded program (frozen `gfpFormRepair` unchanged) -/

def gfpGuardNet : Tree := gfbComp gnpRouteUnwrap Tree.sndT

/-- Success continuation: unwrap the repaired network, keep it, realize it. -/
def gfpGuardSucc : Tree :=
  gnpPairPrograms Tree.fstT (gnpPairPrograms gfpGuardNet (gfbComp gfpRealize gfpGuardNet))

/-- Executed tag dispatch: `stem` selects the success continuation; `fork`
(the retaining refusal) selects literally `Tree.idT`. -/
def gfpGuardDispatch : Tree :=
  .fork (.fork Tree.idT (.fork .leaf gfpGuardSucc)) (.fork .leaf (.fork .leaf Tree.idT))

def gfpGuardStage2 : Tree :=
  gnpPairPrograms Tree.fstT (gfbComp (gfpRetain gfpRepair) (gnpPairPrograms Tree.sndT gfpFRSelect))

def gfpGuardStage3 : Tree := .fork (.stem (gfbComp gfpGuardDispatch Tree.sndT)) Tree.idT

def gfpFormRepairGuarded : Tree := gfbComp gfpGuardStage3 (gfbComp gfpGuardStage2 gfpFRStage1)

theorem gfp_guard_dispatch_succ (u : Tree) : Tree.EvalC gfpGuardDispatch (.stem u) gfpGuardSucc 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k gfpGuardSucc u)

theorem gfp_guard_dispatch_refuse (a b : Tree) : Tree.EvalC gfpGuardDispatch (.fork a b) Tree.idT 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf Tree.idT) a) (Tree.EvalC.k Tree.idT b)

/-- Guarded refusal: the ORIGINAL network is retained and tagged, the
continuation selected is `Tree.idT`, and the exact count is `q+qu+j+82`. -/
theorem gfp_guarded_refusal (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat)
    (hout : gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf) :
    ∃ q qu j,
      Tree.EvalC gfpDriver (gfpFRInput pA pB a1 b1 rs m n) (gfpFRSession pA pB a1 b1 rs m n) q ∧
      Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 t) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        .leaf j ∧
      Tree.EvalC gfpGuardDispatch (.fork (gfpNetCode f0 f1 f2 t) .leaf) Tree.idT 3 ∧
      Tree.EvalC gfpFormRepairGuarded (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf))
        (q + qu + j + 82) ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpLastPair (a1, b1) rs).2) qu := by
  obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
  rw [cA, gfp_fr_msg_of_query] at hu
  obtain ⟨j, hj⟩ := gfp_repair_canonical_exec f0 f1 f2 t (gfpLastPair (a1, b1) rs).2
  rw [hout] at hj
  have hS := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t)) hd)
    (Tree.gcSnd (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
  have hsel := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
      (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
    hu
  have hR := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
    (r15NetCompose_cost
      (gnpPairPrograms_exec (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t)) hsel)
      (gfp_retain_refusal hj))
  have hD := gfp_guard_dispatch_refuse (gfpNetCode f0 f1 f2 t) .leaf
  have hT := Tree.EvalC.s
    (r15NetCompose_cost
      (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)) hD)
    (gtiI_run (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)))
    (gtiI_run (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)))
  exact ⟨r1 + s + 45, u + 31, j, hd, hj, hD,
    (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega), hu⟩

/-- Same refused input: exact counts of both programs, and the frozen count
exceeds the guarded one by its realization subrun count minus 4. -/
theorem gfp_refusal_cost_comparison (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat)
    (hout : gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf) :
    ∃ cf cg,
      Tree.EvalC gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork .leaf gfpRealizeLeafOut)) cf ∧
      Tree.EvalC gfpFormRepairGuarded (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)) cg ∧
      cf + 4 = cg + (r15NetTableW gfpProfileRows gfpLeafReadout + 18 + 207) ∧
      225 ≤ r15NetTableW gfpProfileRows gfpLeafReadout + 18 + 207 := by
  obtain ⟨q, qu, j, hd, hu, hj, hf⟩ := gfp_form_repair_refusal_actual pA pB hA hB a1 b1 rs m n f0 f1 f2 t hout
  obtain ⟨q', qu', j', hd', hj', _, hg, hu'⟩ := gfp_guarded_refusal pA pB hA hB a1 b1 rs m n f0 f1 f2 t hout
  have e1 := (Tree.EvalC.det hd hd').2
  have e2 := (Tree.EvalC.det hu hu').2
  have e3 := (Tree.EvalC.det hj hj').2
  refine ⟨_, _, hf, hg, ?_, by omega⟩
  omega

/-- Success-path agreement: whenever the selected change is admitted, the
guarded program returns exactly the frozen program's output. -/
theorem gfp_guarded_success_agrees (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2)) :
    Tree.Eval gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    Tree.Eval gfpFormRepairGuarded (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) := by
  obtain ⟨⟨q, qu, j, r, hd, hu, hj, hr, hf⟩, _, _, _⟩ :=
    gfp_form_repair_family pA pB hA hB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel
  refine ⟨hf.eval, ?_⟩
  obtain ⟨w, hw⟩ := gfp_retain_success hj
  have hS := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1))) hd)
    (Tree.gcSnd (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
  have hsel' := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
    hu
  have hR := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
    (r15NetCompose_cost
      (gnpPairPrograms_exec
        (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1))) hsel')
      hw)
  have hG := r15NetCompose_cost
    (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (.stem (gfpNetCode g0 g1 g2 t)))
    (gnpRoute_unwrap (gfpNetCode g0 g1 g2 t))
  have hSucc := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (.stem (gfpNetCode g0 g1 g2 t)))
    (gnpPairPrograms_exec hG (r15NetCompose_cost hG hr))
  have hT := Tree.EvalC.s
    (r15NetCompose_cost
      (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (.stem (gfpNetCode g0 g1 g2 t)))
      (gfp_guard_dispatch_succ (gfpNetCode g0 g1 g2 t)))
    (gtiI_run (.fork (gfpFRSession pA pB a1 b1 rs m n) (.stem (gfpNetCode g0 g1 g2 t))))
    hSucc
  exact (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).eval

/-- Not a rollback: the returned peer states are the ADVANCED post-session
states; their allowance fields differ from the input peers'. -/
theorem gfp_refusal_peers_advanced (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool))
    (m n : Nat) :
    gfpFRSession pA pB a1 b1 rs m n ≠
      .fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB) := by
  intro h
  have h1 := congrArg
    (fun t => match t with | .fork (.fork (.fork _ tok) _) _ => r15FormNatDecode tok | _ => none) h
  change r15FormNatDecode (Tree.num m) = r15FormNatDecode (Tree.num (m + 2 * rs.length + 1)) at h1
  rw [r15Form_nat_decode_code, r15Form_nat_decode_code] at h1
  injection h1 with h2
  omega

end Gat
end TreeCalculus
