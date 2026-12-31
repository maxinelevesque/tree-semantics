/-
# Exact total costs and the remaining labelled-volume obligation

**`labelled_run_cost`** identifies the length of every finishing rule trace
with the explicit strict accounting formula. **`Charges.nodes`** proves the
strict constructor balance with dispatch burn `2 * forks + triages`.
**`strict_volume_discrepancy`** compares that balance with the actual net ledger.

Not proved here. **`FinishingVolumeAgreement`** is the precise unproved
proposition identifying the three individual labelled-run quantities with
strict derivation quantities. Exact total interaction counts and the two
balance laws do not by themselves prove those three individual equalities.
-/
import TreeCalculus.IxTreeCostCompare
import TreeCalculus.IxTreeLedgerRules

namespace TreeCalculus.Ix.TC.Cost

/-- Every finishing labelled trace has the explicit strict interaction cost. -/
theorem labelled_run_cost {f x v : Tree} {r d t c e : Nat}
    (h : Charges f x v r d t c e) {G : Net treeSig} {rs : List (Rule treeSig)} {l : Nat}
    (hr : Ix.Ledger.Run eagerTable (compile f x) rs l G) (hn : Normal eagerTable G) :
    rs.length = r + d + t + c + e := h.net.every_finishing_run hr.steps hn

/-- Strict evaluation's constructor balance, with two burns per fork and an
additional burn for every triage clause. -/
theorem Charges.nodes {f x v : Tree} {r d t c e : Nat} (h : Charges f x v r d t c e) :
    (f.size : Int) + (x.size : Int) + (c : Int) =
      (v.size : Int) + (e : Int) + 2 * (d : Int) + (t : Int) := by
  induction h <;>
    simp only [treeSize_eq_size, Tree.size, Int.natCast_add, Int.natCast_one,
      Int.natCast_zero] at * <;> omega

/-- The strict and actual net balances force this signed discrepancy relation. -/
theorem strict_volume_discrepancy {f x v : Tree} {r d t c e : Nat}
    (h : Charges f x v r d t c e) {G : Net treeSig} {rs : List (Rule treeSig)} {l : Nat}
    (hr : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v) :
    (TC.Ledger.copies rs : Int) - (c : Int) =
      ((TC.Ledger.erases rs : Int) - (e : Int)) +
      ((TC.Ledger.burns rs : Int) - (2 * (d : Int) + (t : Int))) := by
  have hs := h.nodes
  have hn := TC.Ledger.finishing_nodes hr ho
  omega

/-- Open: the individual copy, erase and dispatch-burn multiplicities agree
with strict derivation accounting on every finishing labelled schedule. -/
def FinishingVolumeAgreement : Prop :=
  ∀ {f x v : Tree} {r d t c e : Nat} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat},
    Charges f x v r d t c e →
    Ix.Ledger.Run eagerTable (compile f x) rs l G → Output G v →
    TC.Ledger.copies rs = c ∧ TC.Ledger.erases rs = e ∧ TC.Ledger.burns rs = 2 * d + t

end TreeCalculus.Ix.TC.Cost
