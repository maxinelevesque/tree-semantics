/-
# The exact arithmetic reach of the existing bounded Löb reduction

**`gtoWindow_budget_iff`** identifies the budgets reached by `gtiObst`:
its sufficient inequality holds exactly when the child budget covers the
fixed overhead and twice the parent budget. **`gtoWindow_notNear`** excludes
all parent budgets at least half the child's, in particular equal budgets
(`gtoWindow_not_equal`). These are arithmetic theorems about that criterion,
not unprovability theorems about licences outside its range.

**`gtoLobCriterion_no_equal`** isolates the limitation: a reduction whose
reflection proof costs at least the licence, followed by the present
factor-two Löb criterion with positive overhead, cannot satisfy that
criterion when the parent budget is at least the child's. A sharper Löb
bound, proof compression, or another argument is not excluded. This is the
restricted bounded analogue of the obstacle discussed by Yudkowsky and
Herreshoff 2013 §§2–4 [F, round12-lit §T]; no stronger literature claim is
made. Critch 2019 was read at the survey's [prior-cost: Abs] level.

Not proved here. No equal-budget or near-equal-budget licensing obstacle,
no universal lower bound on all reductions, and no optimal factor two for
this checker. Failing a sufficient inequality is not evidence that a
licence exists or that an alternative impossibility proof cannot exist.
-/
import TreeCalculus.GatTilingObst

namespace TreeCalculus
namespace Gat

/-- Everything in the existing obstacle inequality except twice the parent budget. -/
def gtoOverhead (P : GtiSch) (G d C y a : Tree) (Hs : List Tree)
    (k n1 n2 : Nat) : Nat :=
  2 * gtiObC P G d C y a Hs k n1 n2
    + 1700 * (gtiWrap Hs (gtiSafe G C y)).size + 1800 * gpwB k + 3192000

/-- The sufficient budget window of `gtiObst`, with its original constants. -/
def gtoWindow (P : GtiSch) (G d C y a : Tree) (Hs : List Tree)
    (k m n1 n2 : Nat) : Prop :=
  2 * (m + gtiObC P G d C y a Hs k n1 n2)
    + 1700 * (gtiWrap Hs (gtiSafe G C y)).size + 1800 * gpwB k + 3192000 ≤ k

/-- The overhead is strictly positive, including when the proof budget is zero. -/
theorem gtoOverhead_pos (P : GtiSch) (G d C y a : Tree) (Hs : List Tree)
    (k n1 n2 : Nat) : 0 < gtoOverhead P G d C y a Hs k n1 n2 := by
  unfold gtoOverhead
  omega

/-- **Exact arithmetic characterization of the old sufficient window.** -/
theorem gtoWindow_budget_iff (P : GtiSch) (G d C y a : Tree) (Hs : List Tree)
    (k m n1 n2 : Nat) :
    gtoWindow P G d C y a Hs k m n1 n2 ↔
      gtoOverhead P G d C y a Hs k n1 n2 ≤ k ∧
        m ≤ (k - gtoOverhead P G d C y a Hs k n1 n2) / 2 := by
  unfold gtoWindow gtoOverhead
  omega

/-- **The old sufficient inequality cannot cover any parent at least half
as large as its child.** This says nothing about actual licences there. -/
theorem gtoWindow_notNear {P : GtiSch} {G d C y a : Tree} {Hs : List Tree}
    {k m n1 n2 : Nat} (hnear : k ≤ 2 * m) :
    ¬ gtoWindow P G d C y a Hs k m n1 n2 := by
  unfold gtoWindow
  omega

/-- **In particular, equal budgets never satisfy this sufficient inequality.** -/
theorem gtoWindow_not_equal (P : GtiSch) (G d C y a : Tree) (Hs : List Tree)
    (k n1 n2 : Nat) : ¬ gtoWindow P G d C y a Hs k k n1 n2 :=
  gtoWindow_notNear (by omega)

/-- **A noncompressing reduction followed by the current factor-two Löb
criterion cannot prove an equal-budget obstacle.** `r` is the reduction's
reflection-proof cost, `m` the parent budget and `k` the child's. -/
theorem gtoLobCriterion_no_equal {m k r e : Nat}
    (hcost : m ≤ r) (hbudget : k ≤ m) (he : 0 < e) : ¬ (2 * r + e ≤ k) := by
  omega

/-- Every instance inside the arithmetic window retains the actual obstacle. -/
theorem gtoWindow_obstacle {P : GtiSch} {G d C y a : Tree} {Hs : List Tree}
    {k m n1 n2 : Nat} (hHs : gtiAll P Hs)
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hw : gtoWindow P G d C y a Hs k m n1 n2) :
    ¬ gtiPrv P Hs m (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) :=
  gtiObst hHs hC hG hw

end Gat
end TreeCalculus
