/-
# The size bounds on the examples

`#eval` of the bounds of `GatCostSize` and `GatCostSizePoly` on examples like
those of `GatCostDemo` (redefined here, so as not to depend on the slow demo
modules): for each input, the verdict, the number of nodes of the derivation,
the size `N` of the input tree, the exact cost of the tree as predicted by the
weighted first-order interpreter (`gcCheckT_predict`), the lower bound
`2500 · nodes + 18` of `gzCheckT_size` (for an accepted derivation), the
measured cost per node, the upper bound `437 (gcChkB + 100) + 18` of
`gcCheckT_upper`, and the cubic bound of `gzCheckT_poly` (for linear
presentations). For the contexts of `n` copies of `M`, the node count is
compared with `4 · 2ⁿ − 3`, the bound of `gzMonCtx_nodes`. Nothing is proved
here.
-/
import TreeCalculus.GatCostSize
import TreeCalculus.GatCostSizePoly

namespace TreeCalculus
namespace Gat
open Examples

def gzVerdict (r : Tree) : String :=
  if r = Tree.tt then "tt" else if r = Tree.ff then "ff" else "other"

/-- Derivations of `M, …, M (j copies) ⊢ M, …, M (n copies)` in monoids, with
fuel (as `gcTeleD` of `GatCostDemo`). -/
def gzTeleD : Nat → Nat → Nat → Deriv
  | 0, _, _ => .teleNil
  | _, _, 0 => .teleNil
  | f + 1, j, n + 1 => .teleCons (.sortSym (.argsNil (gzTeleD f 0 j))) (gzTeleD f (j + 1) n)

/-- A derivation of the context of `n` copies of `M`. -/
def gzCtxD (n : Nat) : Deriv := gzTeleD (4 * n + 4) 0 n

/-- Left-nested products with `n + 1` factors (as `gxProd` of `GatRunDemo`). -/
def gzProd : Nat → Tm
  | 0 => v 0
  | n + 1 => Mon.mul (gzProd n) (v 0)

/-- One line: verdict, nodes, input size, exact cost, and the bounds. -/
def gzReport (name : String) (P : Pres) (J : Judgement) (d : Deriv) : String :=
  let N := Tree.gcSz (gtEnc P J d)
  match Tree.gcFOW gtProg 100000000 [gtEnc P J d] gtChkF with
  | none => s!"{name}: out of fuel"
  | some (r, _, w) =>
    s!"{name}: {gzVerdict r}, nodes {gxDerivSize d}, input size {N}, tree steps {w + 18}, " ++
    s!"lower bound {if r = Tree.tt then toString (2500 * gxDerivSize d + 18) else "-"}, " ++
    s!"steps per node {(w + 18) / gxDerivSize d}, " ++
    s!"upper bound {437 * (gcChkB P J d + 100) + 18}, " ++
    s!"cubic bound {if gzLinP P && gzLinC (gzDl J) then
      toString (437 * (N * (980 + 280 * N + 160 * (N * N)) + 100) + 18) else "n/a"}"

#eval [gzLinP Mon.pres, gzLinP Cat.pres, gzLinP CwF.pres]
#eval gzReport "teleNil" Mon.pres (.tele [] []) .teleNil
#eval gzReport "wrong" Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
  (axD Mon.pres [Mon.M] 3 [v 0])
#eval [1, 2, 4, 8].forM fun n => IO.println <| gzReport s!"product of {n + 1} factors" Mon.pres
  (.tm [Mon.M] (gzProd n) Mon.M) (tmD Mon.pres [Mon.M] (gzProd n))
#eval gzReport "unitBoth" Mon.pres
  (.tmEq [Mon.M] (Mon.mul Mon.e (Mon.mul (v 0) Mon.e)) (v 0) Mon.M) Mon.unitBoth
#eval gzReport "unitMid" Mon.pres
  (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M)
  Mon.unitMid
#eval gzReport "idId" Cat.pres (.tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))) Cat.idId
#eval [1, 2, 4, 6, 8].forM fun n => IO.println <|
  gzReport s!"context of {n} copies of M" Mon.pres (.ctx (List.replicate n Mon.M)) (gzCtxD n) ++
    s!", 4·2^n − 3 = {4 * 2 ^ n - 3}"

end Gat
end TreeCalculus
