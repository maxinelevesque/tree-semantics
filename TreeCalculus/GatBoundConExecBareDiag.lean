/-
# The original S₁ bare diagonal remains a separate contract

**`gbe14OldBare_zero`** proves actual self-defection at budget zero.
**`gbe14OldBare_diagonal_iff`** unfolds equal-budget cooperation into two
precise original-S₁ bounded proof questions.
**`gbe14OldBare_second_localCon`** transforms a bare second-query proof
into a checked local bounded-consistency proof against the impossible claim
`DB P ⇓ tt`, at the displayed explicit grade.
**`gbe14OldBare_guard_impossible`**
shows that the existing fixed-second/small-second theorem cannot apply
on the diagonal: its hypothesis already exceeds twice the common grade.

Not proved here. The eventual equal-budget proposition
`∃ k₀, ∀ k ≥ k₀, Eval (gbsBareP k k) (gbsBareP k k) ff` is unresolved, as is
its negation. Neither the fixed-second theorem nor the separately named
own-system table implies it. These are exact proof obligations, not an
inference from an asymptotic estimate or a novelty claim.
-/
import TreeCalculus.GatBoundConFullBare

namespace TreeCalculus
namespace Gat

/-- Exact equal-budget cooperation, keeping the old S₁ proof relation. -/
theorem gbe14OldBare_diagonal_iff (k : Nat) :
    Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.tt ↔
      gpwPrv gpbAx k (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt) ∧
      gpwPrv gpbAx k (gpwEv (gbsBareP k k) gfbDB Tree.ff) :=
  gbsBareP_coop_iff k k (gbsBareP k k)

/-- Local bounded consistency against the specific false constant-bot claim. -/
def gbe14OldBareLocalCon (k k' : Nat) : Tree :=
  gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k k') Tree.tt)) .leaf

/-- A checked reduction from the bare second query to precise local bounded
consistency. The reduction's grade exceeds the input grade; it is not an
assertion that this local consistency sentence fits back within `k'`. -/
theorem gbe14OldBare_second_localCon {k k' m : Nat}
    (hDB : 2*gfbDB.size+9 ≤ k')
    (hp : gpwPrv gpbAx m (gpwEv (gbsBareP k k') gfbDB Tree.ff)) :
    gpwPrv gpbAx
      (m+10000*((gbsBareP k k').size+gfbDB.size)+100*(gpwB k+gpwB k')+1000000)
      (gbe14OldBareLocalCon k k') := by
  have hd0 := gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.ff gfbDB)
  have hd : gpwPrv gpbAx (2*gfbDB.size+9) (gpwEv gfbDB gfbDB Tree.ff) :=
    gpwPrv_mono (by change 1+gfbDB.size+gfbDB.size+8 ≤ 2*gfbDB.size+9; omega) hd0
  have hb := gpwPrv_nec hd hDB
  have hc := gpbPerm (gbsBareP_defC k k' gfbDB) hb
  have hr := gpbPerm (gpbAx_R4 (gbsBareP k k') gfbDB .leaf) hp
  have hs := gpbSyl hc hr
  have hn := gpwN_size k
  have hn' := gpwN_size k'
  refine gpwPrv_mono ?_ hs
  simp only [gpwBx,gpwQ,gpwBox,gpwEv,Tree.size,Tree.tt,Tree.ff]
  clear hs hc hr hb hd hd0 hp hDB
  generalize (gbsBareP k k').size = cP
  generalize gfbDB.size = cD
  omega

/-- The old small-second arithmetic hypothesis is impossible at `k'=k`. -/
theorem gbe14OldBare_guard_impossible (k : Nat) :
    ¬ (2 * (k + 10000 * ((gbsBareP k k).size + gfbDB.size)
      + 100 * (gpwB k + gpwB k) + 1000000)
      + 1700 * (gfbDB.size + (gbsBareP k k).size + 7)
      + 1800 * gpwB k + 3192000 ≤ k) := by
  omega

/-- One actual equal-budget old-bare case, without any new-system substitution. -/
theorem gbe14OldBare_zero : Tree.Eval (gbsBareP 0 0) (gbsBareP 0 0) Tree.ff := by
  apply (gbsBareP_defect_iff 0 0 (gbsBareP 0 0)).2
  rintro ⟨⟨t,c,ht,hc⟩,_⟩
  have hs := gpwR_size ht rfl
  cases t <;> simp only [Tree.size] at hs <;> omega

end Gat
end TreeCalculus
