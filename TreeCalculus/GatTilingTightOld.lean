/-
# Priced certificates for the original S₁ agent's refusals

**`gtoOldRefusal`** certifies an original `S₁` agent's refusal of a proposal
refuted by explicit runs, in the literal extension `gbsPrv`. It uses
`gtiCRRef`'s bounded-consistency-to-R3 derivation, and discharges the original
consistency sentence with `gbsCollapse_linear`. The grade is chosen
explicitly as refutation cost plus child budget plus five. The extension
proves the refusal with its unchanged old-box meaning; no extension search
or reinterpretation of boxes occurs. **`gtoOldRefusal_safe`** gives the
resulting safety licence when the default is safe.

**`gtoOldGood_not_refuted`** records a material limit of this shortcut:
under the frozen interpretation no true proposal can have a refutation in
the sound extension. A proof that its bounded box is false is a different
claim. `GatTilingTightRefusal` provides such certificates for good proposals
by bounded Löb plus a priced failed search, rather than by treating them as
bad actions. Reflection is primitive in this extension, in the stronger
system/old reflection pattern [Cook 1975, Rec, round12-lit §K], not a
Pudlák partial-truth construction [F, survey §K].

Not proved here. No bot searches this extension, and these are not
same-system self-reflection certificates. No linear-price no-box proof
for a good proposal is derived from consistency. No equal-budget
obstacle or optimal cost of refusal certification is asserted.
-/
import TreeCalculus.GatTilingTower
import TreeCalculus.GatBoundConFullRefl

namespace TreeCalculus
namespace Gat

/-- A sufficient consistency grade for the original S₁ child's refused query. -/
def gtoOldConsistencyGrade (G B x : Tree) (j nB nG : Nat) : Nat :=
  gtiRM [] (gfbComp G B) x (gtiM0 G B x nB nG) + j + 5

/-- Cost of the old-child refusal after the literal second-level collapse. -/
def gtoOldRefusalCost (G d B x : Tree) (j nB nG : Nat) : Nat :=
  gtiCRc gtiS1 G d B x [] j (gtoOldConsistencyGrade G B x j nB nG) nB nG
    + 8514 * gtoOldConsistencyGrade G B x j nB nG + 39051

/-- **Priced bounded consistency and R3 certify a refusal of the original
S₁-searching child in the sound literal extension.** -/
theorem gtoOldRefusal {G d B x a : Tree} {j nB nG : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) :
    gbsPrv (gtoOldRefusalCost G d B x j nB nG)
      (gpwEv (gtiAg gtiS1 G d [] j) (.fork B x) d) := by
  have h : gpbPrv2 (gtoOldConsistencyGrade G B x j nB nG)
      (gtiCRc gtiS1 G d B x [] j (gtoOldConsistencyGrade G B x j nB nG) nB nG)
      (gpwEv (gtiAg gtiS1 G d [] j) (.fork B x) d) :=
    gtiCRRef (P := gtiS1) (Hs := []) hB hG (by
      unfold gtoOldConsistencyGrade
      omega)
  exact gbsCollapse_linear h

/-- Cost of the old-child safety licence after consistency is discharged. -/
def gtoOldSafeCost (G d B x : Tree) (j nB nG nd : Nat) : Nat :=
  gtiLRc gtiS1 G d B x [] j (gtoOldConsistencyGrade G B x j nB nG) nB nG nd
    + 8514 * gtoOldConsistencyGrade G B x j nB nG + 39051

/-- **The same literal extension certifies safety of the original child.** -/
theorem gtoOldRefusal_safe {G d B x a : Tree} {j nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG)
    (hd : Tree.EvalC G d Tree.tt nd) :
    gbsPrv (gtoOldSafeCost G d B x j nB nG nd)
      (gtiSafe G (gtiAg gtiS1 G d [] j) (.fork B x)) := by
  have h : gpbPrv2 (gtoOldConsistencyGrade G B x j nB nG)
      (gtiLRc gtiS1 G d B x [] j (gtoOldConsistencyGrade G B x j nB nG) nB nG nd)
      (gtiSafe G (gtiAg gtiS1 G d [] j) (.fork B x)) :=
    gtiLicRef (P := gtiS1) (Hs := []) hB hG hd (by
      unfold gtoOldConsistencyGrade
      omega)
  exact gbsCollapse_linear h

/-- **A true proposal cannot be refuted in this sound extension.** In
particular, the bad-action reflection shortcut cannot certify a budget-only
refusal by supplying a refutation of the good proposal itself. -/
theorem gtoOldGood_not_refuted {φ : Tree} {m : Nat} (ht : gpwTrue gpbAx φ) :
    ¬ gbsPrv m (gpwImp φ .leaf) := by
  intro hp
  exact gbsSound hp ht

end Gat
end TreeCalculus
