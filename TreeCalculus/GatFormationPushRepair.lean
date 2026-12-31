/-
# N5 push G: a permitted, message-selected paid repair of the accepted N2 network

Start: the accepted N2 triangle A→B→C→A whose local checkers are the ACTUAL
executable tests `r15NetTest f` (`r15NetTableCode` tables). With flips
(false,false,true) it has no funded profile and a nonzero obstruction class
(`r15NetNegative`, `r15AffineNetwork_negative`).

Protected specification (explicit). The graph, the Boolean vertex domain and
the middle edge B–C test are protected. Exactly two paid rule changes are
permitted, each consuming one unary token:
* close (`message = gtBool false`): replace the closing C–A test, ONLY if it
  is literally `r15NetTest true`, by `r15NetTest false`;
* open (`message = gtBool true`): replace the A–B test, ONLY if it is
  literally `r15NetTest false`, by `r15NetTest true`.
Both repairs change the cycle parity. They are private alternatives selected
by an accessible message; they produce DIFFERENT compatible profile sets.

`gfpRepair` is a compiled FO program: it dispatches on the message, scans and
decrements the actual allowance, compares the actual installed test code with
the permitted original (`gtEq`), and rebuilds the network state with the new
code. The new constraint instance is then EXTRACTED BY EXECUTING the returned
codes on a fixed probe (`gfp_read_offset`), its class is computed natively
(zero), a compatible assignment is reconstructed, and the returned codes
actually accept it (`gfp_check_profile_exec`).

Negative controls: relabeling (gauge) cannot change the original class;
the original unchanged equations stay unsolvable; an unpermitted second
repair, exhaustion and malformed messages are refused (and `gfpRetain`
retains the state); the two repairs' solution sets are disjoint, so a
deterministic policy that does not receive the selection fails at B
(`gfp_repair_message_necessary`). Edge deletion or target identification is
not expressible in this grammar; the protected middle code is unchanged.

Not proved here: authentication of the repair message, a holonomy theorem for
general graphs, an N2 owner draft dependency, strategic agreement on WHICH
repair to choose, or physical cost. New source; UNCOMPILED.
-/
import TreeCalculus.GatFormationPushSession
import TreeCalculus.GatAffine15Network

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## Network state with actual installed test codes -/

def gfpNetCode (f0 f1 f2 : Bool) (tokens : Nat) : Tree :=
  .fork (.fork (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))) (Tree.num tokens)

def gfpRepairMsg (sel : Bool) : Tree := gtBool sel

/-- The funded extraction relation of the accepted network, for any flips. -/
def gfpNetExtract (f0 f1 f2 : Bool) (x : r15NetProfile) : Prop :=
  r15NetPaid (r15NetTest f0) (r15NetTestInput x.1 x.2.1 (gtBool x.1)) Tree.tt r15NetTestBudget ∧
  r15NetPaid (r15NetTest f1) (r15NetTestInput x.2.1 x.2.2 (gtBool x.2.1)) Tree.tt r15NetTestBudget ∧
  r15NetPaid (r15NetTest f2) (r15NetTestInput x.2.2 x.1 (gtBool x.2.2)) Tree.tt r15NetTestBudget

theorem gfp_net_extract_original (lastFlip : Bool) (x : r15NetProfile) :
    gfpNetExtract false false lastFlip x ↔ r15NetExtract lastFlip x := Iff.rfl

theorem gfp_net_extract_iff (f0 f1 f2 : Bool) (x : r15NetProfile) :
    gfpNetExtract f0 f1 f2 x ↔
      r15AffineCompatible r15AffineTriangle (r15AffineTriple f0 f1 f2) (r15AffineNetworkAssignment x) := by
  simp only [gfpNetExtract, r15NetTest_funded]
  rw [r15AffineTriangleCompatible_iff]
  obtain ⟨a, b, c⟩ := x
  unfold r15NetRelation
  cases f0 <;> cases f1 <;> cases f2 <;> cases a <;> cases b <;> cases c <;> decide

theorem gfp_test_ne : r15NetTest false ≠ r15NetTest true := by
  intro h
  have h0 := (r15NetTest_spec false false false (gtBool false)).2 ⟨rfl, rfl⟩
  rw [h] at h0
  have h1 : false ≠ false := ((r15NetTest_spec true false false (gtBool false)).1 h0).1
  exact h1 rfl

/-! ## The compiled repair receiver -/

def gfpRepairCloseT : Tree.FO :=
  .case (.call 0 (.fork (.var 0) (Tree.quoteFO (r15NetTest true)))) .leaf
    (.fork (.fork (.var 4) (.fork (.var 2) (Tree.quoteFO (r15NetTest false)))) (.var 6)) .leaf

def gfpRepairOpenT : Tree.FO :=
  .case (.call 0 (.fork (.var 3) (Tree.quoteFO (r15NetTest false)))) .leaf
    (.fork (.fork (Tree.quoteFO (r15NetTest true)) (.fork (.var 2) (.var 1))) (.var 6)) .leaf

/-- Shared shell: input `fork (fork (fork t0 (fork t1 t2)) tokens) message`.
Before `T`, the environment is t2, t1, (t1,t2), t0, leaf, tail, tokens,
codes, message, state, input. -/
def gfpRepairShellF (T : Tree.FO) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf
        (.case (.call gnpRepeatBase (.var 0)) .leaf
          (.case (.var 3) .leaf .leaf
            (.case (.var 0) .leaf .leaf T))
          .leaf)
        .leaf))

def gfpRepairDispatchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.call (gnpRepeatBase + 1) (.var 2))
      (.case (.var 0) (.call (gnpRepeatBase + 2) (.var 3)) .leaf .leaf) .leaf)

def gfpRepairProg : List Tree.FO :=
  guProg ++ [gnpRepeatScanF, gfpRepairShellF gfpRepairCloseT, gfpRepairShellF gfpRepairOpenT,
    gfpRepairDispatchF]

def gfpRepair : Tree := Tree.fxEntry gfpRepairProg (gnpRepeatBase + 3)

theorem gfp_repair_lift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run guProg env e r) : Tree.Run gfpRepairProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold gfpRepairProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem gfp_repair_scan_slot : gfpRepairProg[gnpRepeatBase]? = some gnpRepeatScanF := by rfl

theorem gfp_repair_close_slot :
    gfpRepairProg[gnpRepeatBase + 1]? = some (gfpRepairShellF gfpRepairCloseT) := by rfl

theorem gfp_repair_open_slot :
    gfpRepairProg[gnpRepeatBase + 2]? = some (gfpRepairShellF gfpRepairOpenT) := by rfl

theorem gfp_repair_dispatch_slot : gfpRepairProg[gnpRepeatBase + 3]? = some gfpRepairDispatchF := by rfl

theorem gfp_repair_scan_run (n : Nat) : Tree.Run gfpRepairProg [Tree.num n] gnpRepeatScanF Tree.tt := by
  induction n with
  | zero => exact .caseLeaf (.var rfl) (.stem .leaf)
  | succ n ih => exact .caseStem (.var rfl) (.call (.var rfl) gfp_repair_scan_slot ih)

theorem gfp_repair_close_run (f0 f1 : Bool) (n : Nat) (m : Tree) :
    Tree.Run gfpRepairProg [.fork (gfpNetCode f0 f1 true (n + 1)) m] (gfpRepairShellF gfpRepairCloseT)
      (gfpNetCode f0 f1 false n) := by
  have he := gfp_repair_lift (gu_lift (gtEq_run (r15NetTest true) (r15NetTest true)))
  rw [decide_eq_true (rfl : r15NetTest true = r15NetTest true)] at he
  unfold gfpRepairShellF gfpRepairCloseT gfpNetCode
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gfp_repair_scan_slot (gfp_repair_scan_run n))
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he)
  exact Tree.Run.fork
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)))
    (Tree.Run.var rfl)

theorem gfp_repair_open_run (f1 f2 : Bool) (n : Nat) (m : Tree) :
    Tree.Run gfpRepairProg [.fork (gfpNetCode false f1 f2 (n + 1)) m] (gfpRepairShellF gfpRepairOpenT)
      (gfpNetCode true f1 f2 n) := by
  have he := gfp_repair_lift (gu_lift (gtEq_run (r15NetTest false) (r15NetTest false)))
  rw [decide_eq_true (rfl : r15NetTest false = r15NetTest false)] at he
  unfold gfpRepairShellF gfpRepairOpenT gfpNetCode
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gfp_repair_scan_slot (gfp_repair_scan_run n))
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he)
  exact Tree.Run.fork
    (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)))
    (Tree.Run.var rfl)

theorem gfp_repair_dispatch_close (S : Tree) {r : Tree}
    (h : Tree.Run gfpRepairProg [.fork S (gtBool false)] (gfpRepairShellF gfpRepairCloseT) r) :
    Tree.Run gfpRepairProg [.fork S (gtBool false)] gfpRepairDispatchF r := by
  unfold gfpRepairDispatchF
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.call (Tree.Run.var rfl) gfp_repair_close_slot h)

theorem gfp_repair_dispatch_open (S : Tree) {r : Tree}
    (h : Tree.Run gfpRepairProg [.fork S (gtBool true)] (gfpRepairShellF gfpRepairOpenT) r) :
    Tree.Run gfpRepairProg [.fork S (gtBool true)] gfpRepairDispatchF r := by
  unfold gfpRepairDispatchF
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.call (Tree.Run.var rfl) gfp_repair_open_slot h)

/-- The message-selected paid repair of the actual incompatible network. -/
theorem gfp_repair_exec (sel : Bool) (n : Nat) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode false false true (n + 1)) (gfpRepairMsg sel))
      (gfpNetCode sel false sel n) k := by
  cases sel
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_close _ (gfp_repair_close_run false false n (gtBool false)))
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_open _ (gfp_repair_open_run false true n (gtBool true)))

/-! ## Executed refusals -/

theorem gfp_repair_shell_zero (T : Tree.FO) (f0 f1 f2 : Bool) (m : Tree) :
    Tree.Run gfpRepairProg [.fork (gfpNetCode f0 f1 f2 0) m] (gfpRepairShellF T) .leaf := by
  unfold gfpRepairShellF gfpNetCode
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gfp_repair_no_allowance (sel f0 f1 f2 : Bool) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 0) (gfpRepairMsg sel)) .leaf k := by
  cases sel
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_close _ (gfp_repair_shell_zero _ f0 f1 f2 (gtBool false)))
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_open _ (gfp_repair_shell_zero _ f0 f1 f2 (gtBool true)))

theorem gfp_repair_close_refused_run (f0 f1 : Bool) (n : Nat) (m : Tree) :
    Tree.Run gfpRepairProg [.fork (gfpNetCode f0 f1 false (n + 1)) m] (gfpRepairShellF gfpRepairCloseT)
      .leaf := by
  have he := gfp_repair_lift (gu_lift (gtEq_run (r15NetTest false) (r15NetTest true)))
  rw [decide_eq_false gfp_test_ne] at he
  unfold gfpRepairShellF gfpRepairCloseT gfpNetCode
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gfp_repair_scan_slot (gfp_repair_scan_run n))
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf
    (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he) Tree.Run.leaf

theorem gfp_repair_open_refused_run (f1 f2 : Bool) (n : Nat) (m : Tree) :
    Tree.Run gfpRepairProg [.fork (gfpNetCode true f1 f2 (n + 1)) m] (gfpRepairShellF gfpRepairOpenT)
      .leaf := by
  have he := gfp_repair_lift (gu_lift (gtEq_run (r15NetTest true) (r15NetTest false)))
  rw [decide_eq_false (Ne.symm gfp_test_ne)] at he
  unfold gfpRepairShellF gfpRepairOpenT gfpNetCode
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gfp_repair_scan_slot (gfp_repair_scan_run n))
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf
    (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he) Tree.Run.leaf

/-- Permission is checked against the ACTUAL installed rule: repeating either
repair on the repaired network is refused, whatever allowance remains. -/
theorem gfp_repair_repeat_refused (sel : Bool) (n : Nat) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode sel false sel (n + 1)) (gfpRepairMsg sel)) .leaf k := by
  cases sel
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_close _ (gfp_repair_close_refused_run false false n (gtBool false)))
  · exact gnpEntry_exec gfp_repair_dispatch_slot
      (gfp_repair_dispatch_open _ (gfp_repair_open_refused_run false true n (gtBool true)))

theorem gfp_repair_malformed (S a b : Tree) :
    ∃ k, Tree.EvalC gfpRepair (.fork S (.fork a b)) .leaf k := by
  apply gnpEntry_exec gfp_repair_dispatch_slot
  unfold gfpRepairDispatchF
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseFork (Tree.Run.var rfl) Tree.Run.leaf

/-- Failure-aware form: refusals retain the network state; success is tagged. -/
theorem gfp_repair_retained (sel : Bool) (n : Nat) :
    Tree.Eval (gfpRetain gfpRepair) (.fork (gfpNetCode false false true (n + 1)) (gfpRepairMsg sel))
      (.stem (gfpNetCode sel false sel n)) ∧
    Tree.Eval (gfpRetain gfpRepair) (.fork (gfpNetCode sel false sel (n + 1)) (gfpRepairMsg sel))
      (.fork (gfpNetCode sel false sel (n + 1)) .leaf) ∧
    Tree.Eval (gfpRetain gfpRepair) (.fork (gfpNetCode false false true 0) (gfpRepairMsg sel))
      (.fork (gfpNetCode false false true 0) .leaf) := by
  obtain ⟨k1, h1⟩ := gfp_repair_exec sel n
  obtain ⟨k2, h2⟩ := gfp_repair_repeat_refused sel n
  obtain ⟨k3, h3⟩ := gfp_repair_no_allowance sel false false true
  obtain ⟨j, hj⟩ := gfp_retain_success h1
  exact ⟨hj.eval, (gfp_retain_refusal h2).eval, (gfp_retain_refusal h3).eval⟩

/-! ## Extraction of the new constraint instance from the returned codes -/

def gfpProbeInput : Tree := r15NetTestInput false false (gtBool false)

theorem gfp_test_probe (f : Bool) :
    ∃ k, Tree.EvalC (r15NetTest f) gfpProbeInput (gtBool (!f)) k := by
  have h := r15NetTable_evalC (r15NetTestRows f) gfpProbeInput
  have hv : r15NetLookup (r15NetTestRows f) gfpProbeInput = gtBool (!f) := by
    cases f <;> rfl
  rw [hv] at h
  exact ⟨_, h⟩

def gfpGetT0 : Tree := gfbComp Tree.fstT Tree.fstT
def gfpGetT1 : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT)
def gfpGetT2 : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT Tree.fstT)

theorem gfp_get_codes (f0 f1 f2 : Bool) (t : Nat) :
    Tree.EvalC gfpGetT0 (gfpNetCode f0 f1 f2 t) (r15NetTest f0) 8 ∧
    Tree.EvalC gfpGetT1 (gfpNetCode f0 f1 f2 t) (r15NetTest f1) 16 ∧
    Tree.EvalC gfpGetT2 (gfpNetCode f0 f1 f2 t) (r15NetTest f2) 19 := by
  refine ⟨?_, ?_, ?_⟩
  · exact r15NetCompose_cost
      (Tree.gcFst (.fork (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))) (Tree.num t))
      (Tree.gcFst (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2)))
  · exact r15NetCompose_cost
      (r15NetCompose_cost
        (Tree.gcFst (.fork (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))) (Tree.num t))
        (Tree.gcSnd (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))))
      (Tree.gcFst (r15NetTest f1) (r15NetTest f2))
  · exact r15NetCompose_cost
      (r15NetCompose_cost
        (Tree.gcFst (.fork (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))) (Tree.num t))
        (Tree.gcSnd (r15NetTest f0) (.fork (r15NetTest f1) (r15NetTest f2))))
      (Tree.gcSnd (r15NetTest f1) (r15NetTest f2))

/-- Apply the code stored at one edge of the state to a fixed input. -/
def gfpRunEdge (get input : Tree) : Tree := .fork (.stem get) (.fork .leaf input)

def gfpReadOffset : Tree :=
  gnpPairPrograms (gfpRunEdge gfpGetT0 gfpProbeInput)
    (gnpPairPrograms (gfpRunEdge gfpGetT1 gfpProbeInput) (gfpRunEdge gfpGetT2 gfpProbeInput))

/-- The flips are read by EXECUTING the codes in the returned state. -/
theorem gfp_read_offset (f0 f1 f2 : Bool) (t : Nat) :
    ∃ k, Tree.EvalC gfpReadOffset (gfpNetCode f0 f1 f2 t)
      (.fork (gtBool (!f0)) (.fork (gtBool (!f1)) (gtBool (!f2)))) k := by
  obtain ⟨g0, g1, g2⟩ := gfp_get_codes f0 f1 f2 t
  obtain ⟨p0, h0⟩ := gfp_test_probe f0
  obtain ⟨p1, h1⟩ := gfp_test_probe f1
  obtain ⟨p2, h2⟩ := gfp_test_probe f2
  exact ⟨_, gnpPairPrograms_exec
    (Tree.EvalC.s g0 (Tree.EvalC.k gfpProbeInput (gfpNetCode f0 f1 f2 t)) h0)
    (gnpPairPrograms_exec
      (Tree.EvalC.s g1 (Tree.EvalC.k gfpProbeInput (gfpNetCode f0 f1 f2 t)) h1)
      (Tree.EvalC.s g2 (Tree.EvalC.k gfpProbeInput (gfpNetCode f0 f1 f2 t)) h2))⟩

def gfpCheckProfile (x : r15NetProfile) : Tree :=
  gnpPairPrograms (gfpRunEdge gfpGetT0 (r15NetTestInput x.1 x.2.1 (gtBool x.1)))
    (gnpPairPrograms (gfpRunEdge gfpGetT1 (r15NetTestInput x.2.1 x.2.2 (gtBool x.2.1)))
      (gfpRunEdge gfpGetT2 (r15NetTestInput x.2.2 x.1 (gtBool x.2.2))))

/-- A profile accepted by the funded relation is accepted by running the codes
actually stored in the state. -/
theorem gfp_check_profile_exec (f0 f1 f2 : Bool) (t : Nat) (x : r15NetProfile)
    (hx : gfpNetExtract f0 f1 f2 x) :
    ∃ k, Tree.EvalC (gfpCheckProfile x) (gfpNetCode f0 f1 f2 t)
      (.fork Tree.tt (.fork Tree.tt Tree.tt)) k := by
  obtain ⟨⟨s0, h0, _⟩, ⟨s1, h1, _⟩, ⟨s2, h2, _⟩⟩ := hx
  obtain ⟨g0, g1, g2⟩ := gfp_get_codes f0 f1 f2 t
  exact ⟨_, gnpPairPrograms_exec
    (Tree.EvalC.s g0 (Tree.EvalC.k (r15NetTestInput x.1 x.2.1 (gtBool x.1)) (gfpNetCode f0 f1 f2 t)) h0)
    (gnpPairPrograms_exec
      (Tree.EvalC.s g1 (Tree.EvalC.k (r15NetTestInput x.2.1 x.2.2 (gtBool x.2.1)) (gfpNetCode f0 f1 f2 t)) h1)
      (Tree.EvalC.s g2 (Tree.EvalC.k (r15NetTestInput x.2.2 x.1 (gtBool x.2.2)) (gfpNetCode f0 f1 f2 t)) h2))⟩

/-! ## Obstruction before and after, and the resulting coordinated run -/

theorem gfp_original_obstructed :
    r15AffineClass r15AffineTriangle (r15AffineTriple false false true) ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ∧
    ¬ ∃ x, gfpNetExtract false false true x :=
  ⟨r15AffineNetwork_negative, r15NetNegative⟩

theorem gfp_repaired_class (sel : Bool) :
    r15AffineClass r15AffineTriangle (r15AffineTriple sel false sel) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) :=
  (r15AffineTriangle_class_iff _).2 (by cases sel <;> decide)

def gfpRepairedProfile (sel seed : Bool) : r15NetProfile :=
  r15AffineNetworkProfile (r15AffineTriangleReconstruct (r15AffineTriple sel false sel) seed)

theorem gfp_repaired_solution (sel seed : Bool) :
    gfpNetExtract sel false sel (gfpRepairedProfile sel seed) := by
  apply (gfp_net_extract_iff _ _ _ _).2
  unfold gfpRepairedProfile
  rw [r15AffineNetworkAssignment_profile]
  exact (r15AffineTriangleReconstruct_iff _ seed).2 (by cases sel <;> decide)

/-- G headline: from the actual obstructed network, the message selects a
permitted paid repair; the compiled receiver installs the new code; executing
the returned codes recovers the new offset; its class is zero; the protected
middle code and graph are unchanged; and the returned codes accept a
reconstructed compatible profile. -/
theorem gfp_permitted_repair (sel seed : Bool) (n : Nat) :
    (∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode false false true (n + 1)) (gfpRepairMsg sel))
      (gfpNetCode sel false sel n) k) ∧
    (∃ k, Tree.EvalC gfpReadOffset (gfpNetCode sel false sel n)
      (.fork (gtBool (!sel)) (.fork (gtBool true) (gtBool (!sel)))) k) ∧
    r15AffineClass r15AffineTriangle (r15AffineTriple sel false sel) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ∧
    (∃ k, Tree.EvalC (gfpCheckProfile (gfpRepairedProfile sel seed)) (gfpNetCode sel false sel n)
      (.fork Tree.tt (.fork Tree.tt Tree.tt)) k) ∧
    r15AffineClass r15AffineTriangle (r15AffineTriple false false true) ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) := by
  refine ⟨gfp_repair_exec sel n, gfp_read_offset sel false sel n, gfp_repaired_class sel,
    gfp_check_profile_exec sel false sel n _ (gfp_repaired_solution sel seed), r15AffineNetwork_negative⟩

/-! ## Negative controls and message necessity -/

/-- Invertible relabeling (gauge) cannot remove the original obstruction. -/
theorem gfp_relabel_cannot_repair (a : r15AffineAssignment 3) :
    r15AffineClass r15AffineTriangle (r15AffineGauge r15AffineTriangle a (r15AffineNetworkOffset true)) ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) := by
  rw [r15AffineClass_gauge]
  exact r15AffineNetwork_negative

/-- Repair changes the system; the original unchanged equations stay unsolvable. -/
theorem gfp_original_still_unsolvable (sel seed : Bool) :
    gfpNetExtract sel false sel (gfpRepairedProfile sel seed) ∧ ¬ ∃ x, r15NetExtract true x :=
  ⟨gfp_repaired_solution sel seed, r15NetNegative⟩

/-- The two permitted repairs admit disjoint profile sets. -/
theorem gfp_repairs_disjoint (x : r15NetProfile) :
    ¬ (gfpNetExtract false false false x ∧ gfpNetExtract true false true x) := by
  rintro ⟨⟨h0, _, _⟩, ⟨h1, _, _⟩⟩
  have e0 : x.1 = x.2.1 := (r15NetTest_funded false x.1 x.2.1).1 h0
  have e1 : x.1 ≠ x.2.1 := (r15NetTest_funded true x.1 x.2.1).1 h1
  exact e1 e0

/-- B's value relative to A's must depend on the selected repair: any fixed
policy not receiving the selection is rejected by an actual edge code in one
of the two repaired networks. With the selection, a policy succeeds in both. -/
theorem gfp_repair_message_necessary (policy : Bool → Bool) (a : Bool) :
    ∃ sel, ¬ Tree.Eval (r15NetTest sel) (r15NetTestInput a (policy a) (gtBool a)) Tree.tt := by
  by_cases hb : policy a = a
  · refine ⟨true, fun h => ?_⟩
    have hr : a ≠ policy a := ((r15NetTest_spec true a (policy a) (gtBool a)).1 h).1
    exact hr hb.symm
  · refine ⟨false, fun h => ?_⟩
    have hr : a = policy a := ((r15NetTest_spec false a (policy a) (gtBool a)).1 h).1
    exact hb hr.symm

theorem gfp_repair_message_sufficient (sel a : Bool) :
    Tree.Eval (r15NetTest sel) (r15NetTestInput a (if sel then !a else a) (gtBool a)) Tree.tt := by
  apply (r15NetTest_spec sel a _ (gtBool a)).2
  refine ⟨?_, rfl⟩
  cases sel <;> cases a <;> simp [r15NetRelation]

end Gat
end TreeCalculus
