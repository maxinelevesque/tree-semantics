/-
# A second paid signal on the two returned balances

Input (session result, (new sender probe, receiver query)). The original
answer and message are dropped. The second probe spends B's next token.
The resulting packet drives reinstallation. Run the new and then the
saved checker on the same query, threading the single current balance.
-/
import TreeCalculus.GatFormationPushReinstallMany

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6Right := gfbComp Tree.sndT Tree.sndT
def gfp6Probe := gfbComp Tree.fstT Tree.sndT

def gfp6Emit : Tree :=
  let state := gnpPairPrograms (gfbComp gfp6Body Tree.fstT) gfpgKL
  let sender := gfbComp gfp6Right Tree.fstT
  let response := gfbComp gfpxUse (gnpPairPrograms sender gfp6Probe)
  gnpPairPrograms state (gnpPairPrograms response gfp6Right)

def gfp6Route : Tree :=
  let bit := gfbComp gfp6Head Tree.sndT
  let msg := gfbComp (r15NetTableCode gfp5Rows) bit
  let B := gfbComp gfp6Body Tree.sndT
  gnpPairPrograms (gfbComp gfp6Change (gnpPairPrograms Tree.fstT msg))
    (gnpPairPrograms B gfp6Right)

def gfp6New := gnpPairPrograms
  (gfbComp (gfp6Use 0) (gnpPairPrograms Tree.fstT gfp6Right)) Tree.sndT
def gfp6Old := gnpPairPrograms (gnpPairPrograms gfp6Head
  (gfbComp (gfp6Use 1) (gnpPairPrograms gfp6Body gfp6Right))) gfp6Probe

def gfp6Both := gfbComp (gfpcIf gfpqShape gfp6Old) gfp6New
def gfp6Deliver := gfbComp (gfpcIf gfpqShape gfp6Both) gfp6Route
def gfp6Again := gfbComp (gfpcIf (gfbComp gfpqShape Tree.sndT) gfp6Deliver) gfp6Emit

theorem gfp6_right (U V W : Tree) :
    Tree.EvalC gfp6Right (.fork U (.fork V W)) W 14 :=
  r15NetCompose_cost (Tree.gcSnd U (.fork V W)) (Tree.gcSnd V W)

theorem gfp6_probe (U V W : Tree) :
    Tree.EvalC gfp6Probe (.fork U (.fork V W)) V 11 :=
  r15NetCompose_cost (Tree.gcSnd U (.fork V W)) (Tree.gcFst V W)

theorem gfp6_emit {B P R : Tree} {s : Nat} (hs : Tree.EvalC gfpxUse (.fork B P) R s)
    (y D M Q : Tree) :
    Tree.EvalC gfp6Emit (.fork (.fork (.fork y D) (.fork M B)) (.fork P Q))
      (.fork (.fork D .leaf) (.fork R Q)) (s + 83) := by
  let Z := Tree.fork (.fork y D) (.fork M B)
  have h := Tree.gcFst Z (.fork P Q)
  have A := gnpPairPrograms_exec (r15NetCompose_cost h (gfp6_tail y D (.fork M B)))
    (gfpg_kl (.fork Z (.fork P Q)))
  have bs := r15NetCompose_cost h (gfp6_right (.fork y D) M B)
  have probe := r15NetCompose_cost (gnpPairPrograms_exec bs (gfp6_probe Z P Q)) hs
  exact (gnpPairPrograms_exec A (gnpPairPrograms_exec probe (gfp6_right Z P Q))).cast (by omega)

theorem gfp6_route {S T : Tree} {b : Bool} {i : Nat}
    (hi : Tree.EvalC gfp6Change (.fork S (gfp5Wire b)) T i) (B Q : Tree) :
    Tree.EvalC gfp6Route (.fork S (.fork (.fork (gtBool b) B) Q)) (.fork T (.fork B Q))
      (gfp5TableCost b + i + 71) := by
  let R := Tree.fork (gtBool b) B
  have h := Tree.gcSnd S (.fork R Q)
  have msg := r15NetCompose_cost (r15NetCompose_cost h (gfp6_first (gtBool b) B Q)) (gfp5_encode b)
  have change := r15NetCompose_cost (gnpPairPrograms_exec (Tree.gcFst S (.fork R Q)) msg) hi
  have keep := gnpPairPrograms_exec (r15NetCompose_cost h (gfp6_tail (gtBool b) B Q)) (gfp6_right S R Q)
  exact (gnpPairPrograms_exec change keep).cast (by omega)

theorem gfp6_both {S T Q y U : Tree} {v w : Nat}
    (hv : Tree.EvalC (gfp6Use 0) (.fork S Q) (.fork y T) v)
    (hw : Tree.EvalC (gfp6Use 1) (.fork T Q) U w) (B : Tree) :
    Tree.EvalC gfp6Both (.fork S (.fork B Q)) (.fork (.fork y U) B) (v + w + 121) := by
  have cur := gnpPairPrograms_exec (r15NetCompose_cost
    (gnpPairPrograms_exec (Tree.gcFst S (.fork B Q)) (gfp6_right S B Q)) hv)
    (Tree.gcSnd S (.fork B Q))
  have old := r15NetCompose_cost (gnpPairPrograms_exec (gfp6_tail y T (.fork B Q))
    (gfp6_right (.fork y T) B Q)) hw
  have ret := gnpPairPrograms_exec (gnpPairPrograms_exec (gfp6_first y T (.fork B Q)) old)
    (gfp6_probe (.fork y T) B Q)
  exact (r15NetCompose_cost cur (gfpc_if_pass (gfpq_shape_fork y T (.fork B Q)) ret)).cast (by omega)

theorem gfp6_again_cost {D B P B' A H T Q y U : Tree} {b : Bool} {s i v w : Nat}
    (hs : Tree.EvalC gfpxUse (.fork B P) (.fork (gtBool b) B') s)
    (hi : Tree.EvalC gfp6Change (.fork (.fork D .leaf) (gfp5Wire b)) (.fork A H) i)
    (hv : Tree.EvalC (gfp6Use 0) (.fork (.fork A H) Q) (.fork y T) v)
    (hw : Tree.EvalC (gfp6Use 1) (.fork T Q) U w) (first packet : Tree) :
    Tree.EvalC gfp6Again (.fork (.fork (.fork first D) (.fork packet B)) (.fork P Q))
      (.fork (.fork y U) B') (s + gfp5TableCost b + i + v + w + 333) := by
  have emit := gfp6_emit hs first D packet Q
  have guard := r15NetCompose_cost (Tree.gcSnd (.fork D .leaf) (.fork (.fork (gtBool b) B') Q))
    (gfpq_shape_fork (gtBool b) B' Q)
  have pay := r15NetCompose_cost (gfp6_route hi B' Q)
    (gfpc_if_pass (gfpq_shape_fork A H (.fork B' Q)) (gfp6_both hv hw B'))
  exact (r15NetCompose_cost emit (gfpc_if_pass guard pay)).cast (by omega)

end TreeCalculus.Gat
