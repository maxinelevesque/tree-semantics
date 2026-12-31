/-
# Nonempty families of certified budget refusals of good proposals

**`gtoWindow_fixedParent`** supplies an explicit child-budget threshold for
every fixed parent budget, proposal and runs at level `[]`. The agent size
is at most its budget-zero size plus `B k`; the old obstacle's overhead
therefore grows by at most `7800 B k`. The elementary threshold uses
`gpwLogThr` with coefficient `8000`, leaving slack. This proves that the
window used for good-proposal refusals is nonempty without evaluating any
large search or numeral.

**`gtoConcrete_good`** is a closed family over original `S₁`: the goal is
the identity program, the default is `tt`, and the bottom successor is the
constant `ff` program. A large-budget child refuses that bad successor and
is itself safe. Every fixed smaller parent budget has a threshold beyond
which it refuses this good child; `gtoConcrete_noBox` certifies the bounded
unprovability inside `S₁`, and **`gtoConcrete_certificate`** certifies the
parent's default answer inside `S₁` at the total search-derived bound.

Not proved here. No efficient closed form for the certificate size, no
near-equal-budget instance, and no distinct output on adoption versus
refusal (both agents use the safe default `tt`). The no-box certificate,
rather than merely the output, witnesses that the parent refuses.
-/
import TreeCalculus.GatTilingTightRefusal
import TreeCalculus.GatTilingChain

namespace TreeCalculus
namespace Gat

/-- The constant part of the old obstacle window for a fixed parent at level `[]`. -/
def gtoFixedConst (P : GtiSch) (G d C y a : Tree) (j n1 n2 : Nat) : Nat :=
  2 * (j + n1 + n2 + 3000 * ((gtiAg P G d [] 0).size + 1
    + G.size + C.size + y.size + a.size) + 400000)
    + 1700 * (gtiSafe G C y).size + 3192000

/-- An explicit threshold, quadratic only in the fixed logarithm coefficient. -/
def gtoFixedThreshold (P : GtiSch) (G d C y a : Tree) (j n1 n2 : Nat) : Nat :=
  2 * gtoFixedConst P G d C y a j n1 n2 + 64 * 8000 * 8000

/-- Two half-budget estimates combine, without expanding their constituents. -/
theorem gtoHalfSum (c b k : Nat) (hc : 2 * c ≤ k) (hb : 2 * b ≤ k) : c + b ≤ k := by
  omega

/-- Arithmetic for the threshold, separated from the large compiled programs. -/
theorem gtoFixedWindow_arith (j n1 n2 A0 A G C Y R S b k : Nat)
    (ha : A ≤ A0 + b)
    (hc : 2 * (2 * (j + n1 + n2 + 3000 * (A0 + 1 + G + C + Y + R) + 400000)
      + 1700 * S + 3192000) ≤ k)
    (hl : 2 * 8000 * b ≤ k) :
    2 * (j + (n1 + n2 + 3000 * (A + 1 + G + C + Y + R) + 400000))
      + 1700 * S + 1800 * b + 3192000 ≤ k := by
  have hsum := gtoHalfSum _ (8000 * b) k hc (by
    simpa only [Nat.mul_assoc] using hl)
  apply Nat.le_trans _ hsum
  clear hc hl hsum
  omega

/-- **Every fixed parent budget has an explicit nonempty child-budget
window.** This is a sufficient threshold, not an optimal one. -/
theorem gtoWindow_fixedParent (P : GtiSch) (G d C y a : Tree) (j k n1 n2 : Nat)
    (hk : gtoFixedThreshold P G d C y a j n1 n2 ≤ k) :
    gtoWindow P G d C y a [] k j n1 n2 := by
  have hc : 2 * gtoFixedConst P G d C y a j n1 n2 ≤ k := by
    unfold gtoFixedThreshold at hk
    omega
  have hs : 64 * 8000 * 8000 ≤ k := by
    unfold gtoFixedThreshold at hk
    omega
  have hl := gpwLogThr (Q := 8000) (gpwB_sq k) hs
  have ha := gtiAg_size_le P G d [] (Nat.le_refl k)
  have har := gtoFixedWindow_arith j n1 n2 (gtiAg P G d [] 0).size
    (gtiAg P G d [] k).size G.size C.size y.size a.size (gtiSafe G C y).size (gpwB k) k
    ha hc hl
  simpa only [gtoWindow, gtiObC, gtiLc, gtiWrap, Tree.size, Nat.zero_add] using har

/-- The constant bad successor used by the concrete S₁ family. -/
def gtoBad : Tree := .fork .leaf Tree.ff

/-- A child that refuses the bad successor, with identity as its goal test. -/
def gtoChild (k : Nat) : Tree := gtiAg gtiS1 gtiI Tree.tt [] k

/-- The explicit child threshold for a parent with fixed budget `j`. -/
def gtoConcreteThreshold (j : Nat) : Nat :=
  gtoFixedThreshold gtiS1 gtiI Tree.tt gtoBad .leaf Tree.ff j 1 4

/-- The proposal's input is the bad successor and the leaf input. -/
def gtoChildInput : Tree := .fork gtoBad .leaf

/-- The concrete family always presents a true safety claim. -/
theorem gtoConcrete_good (k : Nat) : gpwTrue gpbAx (gtiSafe gtiI (gtoChild k) gtoChildInput) :=
  gtiObst_true (P := gtiS1) (Hs := []) (fun _ h => by cases h)
    (gtiI_run Tree.tt).eval (Tree.Eval.k Tree.ff .leaf) (gtiI_run Tree.ff).eval

/-- **A no-box certificate for a true proposal, for every fixed parent
budget and all child budgets above the explicit threshold.** -/
theorem gtoConcrete_noBox (j k : Nat) (hk : gtoConcreteThreshold j ≤ k) :
    gpwPrv gpbAx (gtoNoBoxCost gtiS1 j (gtiSafe gtiI (gtoChild k) gtoChildInput))
      (gpwImp (gpwBx j (gtiSafe gtiI (gtoChild k) gtoChildInput)) .leaf) := by
  have hw := gtoWindow_fixedParent gtiS1 gtiI Tree.tt gtoBad .leaf Tree.ff j k 1 4 hk
  exact (gtoGoodNoBox (P := gtiS1) (Hs := []) (fun _ h => by cases h)
    (Tree.EvalC.k Tree.ff .leaf) (gtiI_run Tree.ff) (gtiI_run Tree.tt).eval hw).2

/-- **The system certifies the parent's budget refusal of the good child.** -/
theorem gtoConcrete_certificate (j k : Nat) (hk : gtoConcreteThreshold j ≤ k) :
    gpwPrv gpbAx (gtoRefusalCost gtiS1 gtiI Tree.tt [] j (gtoChild k) gtoChildInput)
      (gpwEv (gtiAg gtiS1 gtiI Tree.tt [] j) (.fork (gtoChild k) gtoChildInput) Tree.tt) := by
  have hw := gtoWindow_fixedParent gtiS1 gtiI Tree.tt gtoBad .leaf Tree.ff j k 1 4 hk
  exact (gtoGoodRefusal (P := gtiS1) (Hs := []) (fun _ h => by cases h)
    (Tree.EvalC.k Tree.ff .leaf) (gtiI_run Tree.ff) (gtiI_run Tree.tt).eval hw).2

end Gat
end TreeCalculus
