/-
# Finite schedules with first-failure stopping

Each program is specialized to one positive number of requests. The
initial input is a pair of the first flow input and a list of subsequent
(request, payload) pairs. Only the first flow gets an initial state from
outside. A successful step passes its own returned state to the next one.
Results are retained in order, ending in leaf. Only the producer and
installer flags gate continuation. The task answer is data.
-/
import TreeCalculus.GatDescentPushSwapCost

set_option autoImplicit false
namespace TreeCalculus.Gat

/-- Build the next flow input together with the unconsumed requests. -/
def n3pScheduleNext : Tree :=
  let take := n3pIPair Tree.fstT (gfbComp Tree.fstT Tree.sndT)
  n3pIPair (gfbComp n3pZBuild2 take) (gfbComp Tree.sndT Tree.sndT)

theorem n3pScheduleNext_run (s a pr pay tail : Tree) :
    Tree.EvalC n3pScheduleNext
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s a))) (.fork (.fork pr pay) tail))
      (.fork (.fork (.fork s pr) pay) tail) 99 := by
  let o := Tree.fork (gtBool true) (.fork (gtBool true) (.fork s a))
  have rest := Tree.gcSnd o (.fork (.fork pr pay) tail)
  have take := n3pIPair_exec (Tree.gcFst o (.fork (.fork pr pay) tail))
    (r15NetCompose_cost rest (Tree.gcFst _ _))
  exact (n3pIPair_exec
    (r15NetCompose_cost take (n3pZBuild2_exec (gtBool true) (gtBool true) s a pr pay))
    (r15NetCompose_cost rest (Tree.gcSnd _ _))).cast (by omega)

def n3pScheduleContinue (next : Tree) : Tree :=
  n3pIPair Tree.fstT (gfbComp next n3pScheduleNext)

def n3pScheduleGate (next : Tree) : Tree :=
  n3pZGate n3pZFetchI (n3pScheduleContinue next) n3pZKeep

/-- Index zero executes just the current request. A successor reserves
one more slot. A failed gate returns immediately without traversing the tail. -/
def n3pSchedule : Nat → Tree
  | 0 => gfbComp (n3pIPair n3pTIFlow (.fork .leaf .leaf)) Tree.fstT
  | n + 1 => gfbComp (n3pVGate (n3pScheduleGate (n3pSchedule n)) n3pZKeep) n3pSCPre

theorem n3pSchedule_last {i o : Tree} {k : Nat} (rest : Tree) (h : Tree.EvalC n3pTIFlow i o k) :
    Tree.EvalC (n3pSchedule 0) (.fork i rest) (.fork o .leaf) (k + 11) :=
  (r15NetCompose_cost (Tree.gcFst i rest) (n3pIPair_exec h (Tree.EvalC.k .leaf i))).cast (by omega)

theorem n3pSchedule_no_production {i X : Tree} {k : Nat} (n : Nat) (rest : Tree)
    (h : Tree.EvalC n3pTIFlow i (.fork (gtBool false) X) k) :
    Tree.EvalC (n3pSchedule (n + 1)) (.fork i rest) (.fork (.fork (gtBool false) X) .leaf)
      (k + 43) :=
  (r15NetCompose_cost (n3pSCPre_exec h)
    (n3pVGate_ff (onTT := n3pScheduleGate (n3pSchedule n)) (n3pZKeep_exec _ rest))).cast (by omega)

theorem n3pSchedule_no_install {i X : Tree} {k : Nat} (n : Nat) (rest : Tree)
    (h : Tree.EvalC n3pTIFlow i (.fork (gtBool true) (.fork (gtBool false) X)) k) :
    Tree.EvalC (n3pSchedule (n + 1)) (.fork i rest)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) (k + 68) := by
  have hg : Tree.EvalC (n3pScheduleGate (n3pSchedule n))
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) rest)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) 33 :=
    (n3pZGate_ff (n3pZFetchI_exec (gtBool true) (gtBool false) X rest)
      (n3pZKeep_exec _ _)).cast (by omega)
  exact (r15NetCompose_cost (n3pSCPre_exec h) (n3pVGate_tt hg)).cast (by omega)

theorem n3pSchedule_step {i s a pr pay tail out : Tree} {n k j : Nat}
    (h : Tree.EvalC n3pTIFlow i (.fork (gtBool true) (.fork (gtBool true) (.fork s a))) k)
    (ht : Tree.EvalC (n3pSchedule n) (.fork (.fork (.fork s pr) pay) tail) out j) :
    Tree.EvalC (n3pSchedule (n + 1)) (.fork i (.fork (.fork pr pay) tail))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s a))) out) (k + j + 169) := by
  let o := Tree.fork (gtBool true) (.fork (gtBool true) (.fork s a))
  let rest := Tree.fork (.fork pr pay) tail
  have hc : Tree.EvalC (n3pScheduleContinue (n3pSchedule n))
      (.fork o rest) (.fork o out) (j + 109) :=
    (n3pIPair_exec (Tree.gcFst o rest)
      (r15NetCompose_cost (n3pScheduleNext_run s a pr pay tail) ht)).cast (by omega)
  have hg : Tree.EvalC (n3pScheduleGate (n3pSchedule n)) (.fork o rest) (.fork o out) (j + 134) :=
    (n3pZGate_tt (n3pZFetchI_exec (gtBool true) (gtBool true) (.fork s a) rest) hc).cast (by omega)
  exact (r15NetCompose_cost (n3pSCPre_exec h) (n3pVGate_tt hg)).cast (by omega)

/-- Evidence consists solely of executions of the visited individual flows.
There is no premise for any request beyond the first failed gate. -/
inductive n3pScheduleTrace : Nat → Tree → Tree → Nat → Prop where
  | last {i o rest k} (h : Tree.EvalC n3pTIFlow i o k) :
      n3pScheduleTrace 0 (.fork i rest) (.fork o .leaf) (k + 11)
  | producer {i X rest k n} (h : Tree.EvalC n3pTIFlow i (.fork (gtBool false) X) k) :
      n3pScheduleTrace (n + 1) (.fork i rest) (.fork (.fork (gtBool false) X) .leaf) (k + 43)
  | installer {i X rest k n}
      (h : Tree.EvalC n3pTIFlow i (.fork (gtBool true) (.fork (gtBool false) X)) k) :
      n3pScheduleTrace (n + 1) (.fork i rest)
        (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) (k + 68)
  | step {i s a pr pay tail out n k j}
      (h : Tree.EvalC n3pTIFlow i (.fork (gtBool true) (.fork (gtBool true) (.fork s a))) k)
      (ht : n3pScheduleTrace n (.fork (.fork (.fork s pr) pay) tail) out j) :
      n3pScheduleTrace (n + 1) (.fork i (.fork (.fork pr pay) tail))
        (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s a))) out) (k + j + 169)

theorem n3pSchedule_exec {n k : Nat} {i o : Tree} (h : n3pScheduleTrace n i o k) :
    Tree.EvalC (n3pSchedule n) i o k ∧
      ∀ r j, Tree.EvalC (n3pSchedule n) i r j → r = o ∧ j = k := by
  have run : Tree.EvalC (n3pSchedule n) i o k := by
    induction h with
    | last h => exact n3pSchedule_last _ h
    | producer h => exact n3pSchedule_no_production _ _ h
    | installer h => exact n3pSchedule_no_install _ _ h
    | step h _ ih => exact n3pSchedule_step h ih
  exact ⟨run, fun _ _ h' => h'.det run⟩

/-- The false first task answer does not stop installation two. The third
request exhausts allowance and blocks every subsequent request. The result,
including the twice-translated state, and count are independent of the tail. -/
theorem n3pSchedule_swap_stop (pay : Tree) :
    let second := Tree.fork (n3pPReq n3pSwapQ n3pSwapF) (gtJ n3pSwapTask)
    let third := Tree.fork (n3pPReq n3pSwapQ n3pSwapLast) pay
    let refused := Tree.fork (gtBool true) (.fork (gtBool false) n3pSwapState)
    let out := Tree.fork n3pSwapOut₁ (.fork n3pSwapOut₂ (.fork refused .leaf))
    ∃ n₁ n₂ n₃, Tree.EvalC n3pTIFlow n3pSwapInput₁ n3pSwapOut₁ n₁ ∧
      Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS1 n3pSCds1) (n3pPReq n3pSwapQ n3pSwapF))
        (gtJ n3pSwapTask)) n3pSwapOut₂ n₂ ∧
      Tree.EvalC n3pTIFlow (.fork (.fork n3pSwapState (n3pPReq n3pSwapQ n3pSwapLast)) pay)
        refused n₃ ∧
      ∀ (n : Nat) (tail : Tree), Tree.EvalC (n3pSchedule (n + 3))
        (.fork n3pSwapInput₁ (.fork second (.fork third tail))) out (n₁ + n₂ + n₃ + 406) := by
  intro second third refused out
  obtain ⟨_, n₁, n₂, n₃, _, h₁, h₂, h₃, _⟩ := n3pSwapThree_refusal pay
  refine ⟨n₁, n₂, n₃, h₁, h₂, h₃, ?_⟩
  intro n tail
  have stop := n3pSchedule_no_install n tail h₃
  have two := n3pSchedule_step h₂ stop
  exact (n3pSchedule_step h₁ two).cast (by omega)

end TreeCalculus.Gat
