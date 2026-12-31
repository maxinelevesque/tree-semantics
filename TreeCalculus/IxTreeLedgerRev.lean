/-
# A precise comparison with the reversible evaluator's ledger

**`evalT_discrepancy`** compares a finishing compiled net trace and an
`EvalT` derivation for the same inputs/result. The discrepancy in copied
volume equals the sum of discrepancies in erased volume and consumed nodes.
**`burn_eq_of_volumes`** shows that identifying the copied and erased
volumes would also identify consumed constructor nodes.

The two ledgers count different strategies, so their volumes need not agree.
`Tree.Rev.EvalT.sk` returns `w` as soon as `x z` evaluates to `fork leaf w`,
without evaluating `y z`; the eager table always evaluates `y z`. Example, with
`L = leaf` and `K a = fork leaf a`: for `f = fork (stem (K (K L))) (K L)`,
argument `L` and result `L`, a finishing eager run fires
`AF, TS, DL, AF, TL, EL, AF, TL, EL, AF, TL, EL`, so
`(copies, erases, burns) = (1, 3, 8)`, while the derivation `.sk (K L) L (.k L)`
has `(cvol, evol, burn) = (1, 5, 6)`. Both ledgers hold and
`evalT_discrepancy` gives `0 = -2 + 2`. (The example was worked by hand in
review; it is not a Lean theorem here.)

Not proved here. These are arithmetic consequences of the two established
ledgers, not a labelled simulation. Net D/E counts do not equal an `EvalT`
trace's `cvol`/`evol` in general (above). A volume comparison needs a trace
for strict `Tree.Eval` (no skipped branch), a restricted fragment, or explicit
correction terms for skipped branches; none is proved here. No claim that
`EvalT.ledger` is literally an instance of the net theorem is made.
-/
import TreeCalculus.IxTreeLedgerRules
import TreeCalculus.Reversible

namespace TreeCalculus.Ix.TC.Ledger

/-- Compare the two exact ledgers without assuming the volume identification. -/
theorem evalT_discrepancy {f x v : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat} {τ : Tree.Rev.Trace}
    (hn : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v)
    (ht : Tree.Rev.EvalT f x v τ) :
    (copies rs : Int) - (τ.cvol : Int) =
      ((erases rs : Int) - (τ.evol : Int)) + ((burns rs : Int) - (τ.burn : Int)) := by
  have hnet := finishing_nodes hn ho
  have htree := ht.ledger
  omega

/-- If copied and erased volumes coincide, consumed nodes coincide too. The
hypotheses fail in general (see the module comment); this is a conditional
arithmetic consequence, not a bridge. -/
theorem burn_eq_of_volumes {f x v : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat} {τ : Tree.Rev.Trace}
    (hn : Ix.Ledger.Run eagerTable (compile f x) rs l G) (ho : Output G v)
    (ht : Tree.Rev.EvalT f x v τ)
    (hc : copies rs = τ.cvol) (he : erases rs = τ.evol) : burns rs = τ.burn := by
  have h := evalT_discrepancy hn ho ht
  rw [hc, he] at h
  omega

end TreeCalculus.Ix.TC.Ledger
