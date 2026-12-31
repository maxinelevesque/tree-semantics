/-
# Two projections from the returned second installation

The next installer needs a first-level record. Recover it from the archived
proof, current judgement and history, carrying the actual residual counter.
Separately save the entire old instance, including the stored checker, with
its balance set to zero. Only the first-level metadata uses a table.
-/
import TreeCalculus.GatFormationPushPaidSession

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6Base (e : gfpsData) : gfpxData :=
  ⟨e.choice, e.fresh, e.bit, e.archive, e.history⟩

theorem gfp6_base_valid {e : gfpsData} (h : gfpsInvariant e) :
    gfpxInvariant (gfp6Base e) := h.2

theorem gfp6_base_after (a : gfpxData) (b : Bool) : gfp6Base (gfpsOf a b) = a := rfl

def gfp6Rows : List (Tree × Tree) :=
  gfpiAll.map (fun t => (gfpiKey t.1 t.2.1 t.2.2, gfpxMeta t.1 t.2.1))

def gfp6TableCost (e : gfpsData) :=
  r15NetTableW gfp6Rows (gfpiKey e.choice e.fresh e.fresh2) + 18

theorem gfp6_lookup (x y z : Bool) :
    r15NetLookup gfp6Rows (gfpiKey x y z) = gfpxMeta x y := by
  cases x <;> cases y <;> cases z <;> rfl

def gfp6Head := gfbComp Tree.fstT Tree.fstT
def gfp6Body := gfbComp Tree.sndT Tree.fstT
def gfp6Tok := gfbComp Tree.sndT gfp6Head
def gfp6Meta := gfbComp (r15NetTableCode gfp6Rows) (gfbComp Tree.fstT gfpiGetMeta)

def gfp6Recover := gnpPairPrograms (gnpPairPrograms gfp6Meta gfp6Tok)
  (gnpPairPrograms gfpiArchPair (gfbComp Tree.sndT gfp6Body))

def gfp6Freeze := gnpPairPrograms
  (gnpPairPrograms (gnpPairPrograms gfpiGetMeta gfpgKL) gfp6Body) Tree.sndT

theorem gfp6_head (k : Nat) (e : gfpsData) :
    Tree.EvalC gfp6Head (gfpiCode k e) (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) 8 :=
  r15NetCompose_cost (Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)) (Tree.gcFst _ _)

theorem gfp6_body (k : Nat) (e : gfpsData) :
    Tree.EvalC gfp6Body (gfpiCode k e) (gfpiBody e) 11 :=
  r15NetCompose_cost (Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)) (Tree.gcSnd _ _)

theorem gfp6_meta (k : Nat) (e : gfpsData) :
    Tree.EvalC gfpiGetMeta (gfpiCode k e) (gfpiMeta e.choice e.fresh e.fresh2) 13 :=
  r15NetCompose_cost (gfp6_head k e) (Tree.gcFst _ _)

theorem gfp6_tok (k : Nat) (e : gfpsData) :
    Tree.EvalC gfp6Tok (gfpiCode k e) (Tree.num k) 16 :=
  r15NetCompose_cost (gfp6_head k e) (Tree.gcSnd _ _)

theorem gfp6_freeze (k : Nat) (e : gfpsData) :
    Tree.EvalC gfp6Freeze (gfpiCode k e) (gfpiCode 0 e) 46 :=
  gnpPairPrograms_exec (gnpPairPrograms_exec
    (gnpPairPrograms_exec (gfp6_meta k e) (gfpg_kl _)) (gfp6_body k e)) (Tree.gcSnd _ _)

theorem gfp6_recover (k : Nat) (e : gfpsData) :
    Tree.EvalC gfp6Recover (gfpiCode k e) (gfpxCode k (gfp6Base e)) (gfp6TableCost e + 102) := by
  have tab := r15NetTable_evalC gfp6Rows (gfpiKey e.choice e.fresh e.fresh2)
  rw [gfp6_lookup] at tab
  have hm := r15NetCompose_cost (r15NetCompose_cost (gfp6_meta k e) (Tree.gcFst _ _)) tab
  have pair := r15NetCompose_cost (gfp6_body k e) (Tree.gcFst _ _)
  have arch := gnpPairPrograms_exec (r15NetCompose_cost pair (Tree.gcFst _ _))
    (Tree.gcSnd (gfpiInner k e) (gtDeriv e.archive))
  have hist := r15NetCompose_cost (gfp6_body k e) (Tree.gcSnd _ _)
  exact (gnpPairPrograms_exec (gnpPairPrograms_exec hm (gfp6_tok k e))
    (gnpPairPrograms_exec arch hist)).cast (by unfold gfp6TableCost; omega)

end TreeCalculus.Gat
