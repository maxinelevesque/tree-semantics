/-
N2 dependency axiom-audit artifact for `GatAffinePushRecordWeightedHistory`
(follow-up to au-diagnostic1). Not a mathematical layer: no definition, theorem
or API is added. Not imported by the root. Each line asks Lean to print the
axioms that one ALREADY COMPILED dependency declaration depends on
(transitively). Nothing here asserts what the output is. The printed results
cover these 30 declarations and their dependencies only.

Purpose: bisect where `Classical.choice` (observed by au-diagnostic1 in 14 of
the 23 WeightedHistory declarations) enters, along two DISTINCT routes:
* Route A, from `r15APWHGuard_rejected`, whose direct project dependencies are
  `r15APQCInput_run`, `r15APIVQ_hyp'`, `garCCL`, `r15APRLe`, `gcEntry_sim`;
* Route B, from `r15APWHRecvLog_run`, whose direct project dependencies are
  `r15APRRecv_accepted`, `r15APHS_recvOut`, `r15APRRecvLog_nil/_cons`,
  `r15APCG_okSize`, `r15APPVStep_ok` (and recursion).
Observed in au-diagnostic1 (not re-asserted): `r15APWH_logSize` and
`r15APWHWrap_leaf` print [propext, Quot.sound]; both routes' heads print
[propext, Classical.choice, Quot.sound].

Groups (30 names):
F  shared foundation combinators/simulation used on the routes (7):
   garCVF, garCCS, garCCL (GatArenaProg), gcEntry_sim (GatCostSim, Route A only),
   garEq_run (GatArenaProg, under r15APREq_run), r15APRRun_append, r15APRLe.
S  helpers shared by both routes (2): r15APREq_run, r15APRValid_run.
A  Route A (12): r15APRIsNum_run, r15APRCmp_run, r15APRContentLt_run,
   r15APQCRecDom_run, r15APQCEntry_run (uses `by_cases`), r15APQCSnap_run,
   r15APQCRow_run, r15APQCIns_run, r15APQCChecks_run, r15APQCInput_run,
   r15APIVInput_run (the unweighted twin, as a comparator), r15APIVQ_hyp'.
B  Route B (9): r15APRMerge_run, r15APRRecv_accepted, r15APRRecvLog_nil,
   r15APRRecvLog_cons, r15APHS_recvOut, r15APPVStep_ok, r15APCG_okSize,
   r15APCG_merge (uses `by_cases`, `Nat.lt_trichotomy`, `simpa`),
   r15APHSRecvLog_run (the unweighted twin, as a comparator).
-/
import TreeCalculus.GatAffinePushRecordWeightedHistory

set_option autoImplicit false

-- F: shared foundation
#print axioms TreeCalculus.Gat.garCVF
#print axioms TreeCalculus.Gat.garCCS
#print axioms TreeCalculus.Gat.garCCL
#print axioms TreeCalculus.Gat.gcEntry_sim
#print axioms TreeCalculus.Gat.garEq_run
#print axioms TreeCalculus.Gat.r15APRRun_append
#print axioms TreeCalculus.Gat.r15APRLe
-- S: shared helpers
#print axioms TreeCalculus.Gat.r15APREq_run
#print axioms TreeCalculus.Gat.r15APRValid_run
-- A: route from r15APWHGuard_rejected
#print axioms TreeCalculus.Gat.r15APRIsNum_run
#print axioms TreeCalculus.Gat.r15APRCmp_run
#print axioms TreeCalculus.Gat.r15APRContentLt_run
#print axioms TreeCalculus.Gat.r15APQCRecDom_run
#print axioms TreeCalculus.Gat.r15APQCEntry_run
#print axioms TreeCalculus.Gat.r15APQCSnap_run
#print axioms TreeCalculus.Gat.r15APQCRow_run
#print axioms TreeCalculus.Gat.r15APQCIns_run
#print axioms TreeCalculus.Gat.r15APQCChecks_run
#print axioms TreeCalculus.Gat.r15APQCInput_run
#print axioms TreeCalculus.Gat.r15APIVInput_run
#print axioms TreeCalculus.Gat.r15APIVQ_hyp'
-- B: route from r15APWHRecvLog_run
#print axioms TreeCalculus.Gat.r15APRMerge_run
#print axioms TreeCalculus.Gat.r15APRRecv_accepted
#print axioms TreeCalculus.Gat.r15APRRecvLog_nil
#print axioms TreeCalculus.Gat.r15APRRecvLog_cons
#print axioms TreeCalculus.Gat.r15APHS_recvOut
#print axioms TreeCalculus.Gat.r15APPVStep_ok
#print axioms TreeCalculus.Gat.r15APCG_okSize
#print axioms TreeCalculus.Gat.r15APCG_merge
#print axioms TreeCalculus.Gat.r15APHSRecvLog_run
