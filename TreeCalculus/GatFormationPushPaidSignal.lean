/-
# A paid answer selects a paid installation

Input ((B, probe), (A, task)). B executes its stored checker. A receives
a canonical record selected by the returned Boolean. The packet carries
zero tokens. Its history and private tags are fixed. Only the checked
received pair varies. B's residual is carried separately, never used as
the selector. The router is a public two-row table, with no authentication.
-/
import TreeCalculus.GatFormationPushCompatibility

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp5Packet (b : Bool) : gfpxData := ⟨false, false, b, gnpRepeatReceivedD false b, []⟩
def gfp5Wire (b : Bool) := gfpxCode 0 (gfp5Packet b)
def gfp5Rows : List (Tree × Tree) := [(Tree.ff, gfp5Wire false), (Tree.tt, gfp5Wire true)]
def gfp5TableCost (b : Bool) := r15NetTableW gfp5Rows (gtBool b) + 18

theorem gfp5_packet_ok (b : Bool) : gfpxInvariant (gfp5Packet b) :=
  ⟨gfph_seed_accept false false b, by simp [gfp5Packet]⟩

theorem gfp5_encode (b : Bool) :
    Tree.EvalC (r15NetTableCode gfp5Rows) (gtBool b) (gfp5Wire b) (gfp5TableCost b) := by
  have h := r15NetTable_evalC gfp5Rows (gtBool b)
  have he : r15NetLookup gfp5Rows (gtBool b) = gfp5Wire b := by cases b <;> rfl
  rw [he] at h
  exact h

def gfp5Send := gnpPairPrograms (gfbComp gfpxUse Tree.fstT) Tree.sndT

def gfp5Route : Tree :=
  let bit := gfbComp Tree.fstT Tree.fstT
  let msg := gfbComp (r15NetTableCode gfp5Rows) bit
  let residual := gfbComp Tree.sndT Tree.fstT
  let A := gfbComp Tree.fstT Tree.sndT
  let task := gfbComp Tree.sndT Tree.sndT
  gnpPairPrograms (gnpPairPrograms (gnpPairPrograms A msg) residual) task

def gfp5Install := gnpPairPrograms (gfbComp gfpiInstall Tree.fstT) Tree.sndT
def gfp5After := gfbComp (gfpcIf gfpqShape gfphS3) gfp5Install
def gfp5Paid := gfbComp (gfpcIf gfpqShape (gfbComp gfp5After gfp5Route)) gfp5Send

theorem gfp5_route (A B Q : Tree) (b : Bool) :
    Tree.EvalC gfp5Route (.fork (.fork (gtBool b) B) (.fork A Q))
      (.fork (.fork (.fork A (gfp5Wire b)) B) Q) (gfp5TableCost b + 61) := by
  have l := Tree.gcFst (.fork (gtBool b) B) (.fork A Q)
  have r := Tree.gcSnd (.fork (gtBool b) B) (.fork A Q)
  have msg := r15NetCompose_cost (r15NetCompose_cost l (Tree.gcFst _ _)) (gfp5_encode b)
  have h := gnpPairPrograms_exec (gnpPairPrograms_exec
    (gnpPairPrograms_exec (r15NetCompose_cost r (Tree.gcFst _ _)) msg)
    (r15NetCompose_cost l (Tree.gcSnd _ _))) (r15NetCompose_cost r (Tree.gcSnd _ _))
  exact h.cast (by omega)

theorem gfp5_use_frame {D M B Q U : Tree} {k : Nat}
    (h : Tree.EvalC gfpiUse (.fork D Q) U k) :
    Tree.EvalC gfphS3 (.fork (.fork (.fork D M) B) Q) (.fork U (.fork M B)) (k + 63) := by
  have l := Tree.gcFst (.fork (.fork D M) B) Q
  have p := r15NetCompose_cost l (Tree.gcFst _ _)
  have u := r15NetCompose_cost (gnpPairPrograms_exec (r15NetCompose_cost p (Tree.gcFst _ _))
    (Tree.gcSnd _ _)) h
  have keep := gnpPairPrograms_exec (r15NetCompose_cost p (Tree.gcSnd _ _))
    (r15NetCompose_cost l (Tree.gcSnd _ _))
  exact (gnpPairPrograms_exec u keep).cast (by omega)

/-- A false answer is routed. A refused sender stops before the table. -/
theorem gfp5_stop_send {I X : Tree} {s : Nat} (h : Tree.EvalC gfpxUse I (.stem X) s) (A Q : Tree) :
    Tree.EvalC gfp5Paid (.fork I (.fork A Q)) (.stem (.fork (.stem X) (.fork A Q))) (s + 40) := by
  have send := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst I (.fork A Q)) h)
    (Tree.gcSnd I (.fork A Q))
  exact (r15NetCompose_cost send (gfpc_if_refuse (G := gfbComp gfp5After gfp5Route)
    (gfpq_shape_stem X (.fork A Q)))).cast (by omega)

/-- The first guard has passed and the same packet and residual reach A.
The suffix may report a refusal. -/
theorem gfp5_deliver {I A B Q O : Tree} {b : Bool} {s k : Nat}
    (hs : Tree.EvalC gfpxUse I (.fork (gtBool b) B) s)
    (hk : Tree.EvalC gfp5After (.fork (.fork (.fork A (gfp5Wire b)) B) Q) O k) :
    Tree.EvalC gfp5Paid (.fork I (.fork A Q)) O (s + gfp5TableCost b + k + 104) := by
  have send := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst I (.fork A Q)) hs)
    (Tree.gcSnd I (.fork A Q))
  exact (r15NetCompose_cost send (gfpc_if_pass (gfpq_shape_fork (gtBool b) B (.fork A Q))
    (r15NetCompose_cost (gfp5_route A B Q b) hk))).cast (by omega)

theorem gfp5_stop_install {I A B Q X : Tree} {b : Bool} {s i : Nat}
    (hs : Tree.EvalC gfpxUse I (.fork (gtBool b) B) s)
    (hi : Tree.EvalC gfpiInstall (.fork (.fork A (gfp5Wire b)) B) (.stem X) i) :
    Tree.EvalC gfp5Paid (.fork I (.fork A Q)) (.stem (.fork (.stem X) Q))
      (s + gfp5TableCost b + i + 144) := by
  let R := Tree.fork (.fork A (gfp5Wire b)) B
  have h := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst R Q) hi) (Tree.gcSnd R Q)
  exact (gfp5_deliver hs (r15NetCompose_cost h (gfpc_if_refuse (G := gfphS3)
    (gfpq_shape_stem X Q)))).cast (by omega)

theorem gfp5_cost {I A B Q D U : Tree} {b : Bool} {s i u : Nat}
    (hs : Tree.EvalC gfpxUse I (.fork (gtBool b) B) s)
    (hi : Tree.EvalC gfpiInstall (.fork (.fork A (gfp5Wire b)) B) (.fork (.fork D (gfp5Wire b)) B) i)
    (hu : Tree.EvalC gfpiUse (.fork D Q) U u) :
    Tree.EvalC gfp5Paid (.fork I (.fork A Q)) (.fork U (.fork (gfp5Wire b) B))
      (s + gfp5TableCost b + i + u + 208) := by
  let R := Tree.fork (.fork A (gfp5Wire b)) B
  have h := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst R Q) hi) (Tree.gcSnd R Q)
  exact (gfp5_deliver hs (r15NetCompose_cost h (gfpc_if_pass
    (gfpq_shape_fork (.fork D (gfp5Wire b)) B Q) (gfp5_use_frame hu)))).cast (by omega)

end TreeCalculus.Gat
