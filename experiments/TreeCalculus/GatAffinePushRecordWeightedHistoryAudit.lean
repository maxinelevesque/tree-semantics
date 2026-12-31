/-
N2 axiom-audit artifact for `GatAffinePushRecordWeightedHistory` (review WH1).
Not a mathematical layer: no definition, theorem or API is added. Not imported by
the root. Each line below asks Lean to print the axioms that one compiled
WeightedHistory declaration depends on (transitively). The printed union covers
these 23 declarations and their dependencies only, not the whole N2 stack.
Nothing here asserts what the output is.

Declarations (all 23 top-level declarations of the source file, in source order):
1 `r15APWHOut` (abbrev), 2 `r15APWH_logSize`, 3 `r15APWHRecvLog_run`,
4 `r15APWHRound_run`, 5 `r15APWHAllRound_run`, 6 `r15APWHSched_run`,
7 `r15APWHPipe`, 8 `r15APWHGuard_run`, 9 `r15APWHGuard_rejected`,
10 `r15APWHWrap_leaf`, 11 `r15APWHWrap_stem`, 12 `r15APWHGuard_every`,
13 `r15APWHWrap_every`, 14 `r15APWH_ctl_run`, 15 `r15APWH_ctl_precedence`,
16 `r15APWHLearnA` (def), 17 `r15APWHLearnC` (def), 18 `r15APWHLearnRaw` (def),
19 `r15APWH_learnWF`, 20 `r15APWH_ctl_learning`, 21 `r15APWHCoverRaw` (def),
22 `r15APWH_coverWF`, 23 `r15APWH_ctl_coverRefusal`.
-/
import TreeCalculus.GatAffinePushRecordWeightedHistory

set_option autoImplicit false

#print axioms TreeCalculus.Gat.r15APWHOut
#print axioms TreeCalculus.Gat.r15APWH_logSize
#print axioms TreeCalculus.Gat.r15APWHRecvLog_run
#print axioms TreeCalculus.Gat.r15APWHRound_run
#print axioms TreeCalculus.Gat.r15APWHAllRound_run
#print axioms TreeCalculus.Gat.r15APWHSched_run
#print axioms TreeCalculus.Gat.r15APWHPipe
#print axioms TreeCalculus.Gat.r15APWHGuard_run
#print axioms TreeCalculus.Gat.r15APWHGuard_rejected
#print axioms TreeCalculus.Gat.r15APWHWrap_leaf
#print axioms TreeCalculus.Gat.r15APWHWrap_stem
#print axioms TreeCalculus.Gat.r15APWHGuard_every
#print axioms TreeCalculus.Gat.r15APWHWrap_every
#print axioms TreeCalculus.Gat.r15APWH_ctl_run
#print axioms TreeCalculus.Gat.r15APWH_ctl_precedence
#print axioms TreeCalculus.Gat.r15APWHLearnA
#print axioms TreeCalculus.Gat.r15APWHLearnC
#print axioms TreeCalculus.Gat.r15APWHLearnRaw
#print axioms TreeCalculus.Gat.r15APWH_learnWF
#print axioms TreeCalculus.Gat.r15APWH_ctl_learning
#print axioms TreeCalculus.Gat.r15APWHCoverRaw
#print axioms TreeCalculus.Gat.r15APWH_coverWF
#print axioms TreeCalculus.Gat.r15APWH_ctl_coverRefusal
