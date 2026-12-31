/-
# The cost bounds on the examples

`#eval` of the bounds of `GatCost`, `GatCostSim` and `GatCostFO` on the
examples of `GatRunDemo`: for each input, the first-order steps and the
exact cost of the tree predicted by the weighted interpreter `Tree.gcFOW`
(`gcCheckT_predict`, `gcPresT_predict`: the tree costs exactly 18 plus the
weight), the lower bound `⌈(gcHeight d + 2) / 2⌉` of `gcCheck_height` (for an
accepted derivation) and the upper bound `437 (gcChkB P J d + 100) + 18` of
`gcCheckT_upper`. The predicted costs are those measured by running the tree
in `GatRunDemo` (recorded in `GatRun`'s table), including the presentations of
categories and of the CwF fragment, whose tree runs take 8 and 20 minutes in
the interpreter and whose weighted first-order runs take seconds. Nothing is
proved here.
-/
import TreeCalculus.GatCostFO
import TreeCalculus.GatRunDemo

namespace TreeCalculus
namespace Gat
open Examples

def gcVerdict (r : Tree) : String :=
  if r = Tree.tt then "tt" else if r = Tree.ff then "ff" else "other"

/-- Derivations of `M, …, M (j copies) ⊢ M, …, M (n copies)` in monoids, with
fuel. -/
def gcTeleD : Nat → Nat → Nat → Deriv
  | 0, _, _ => .teleNil
  | _, _, 0 => .teleNil
  | f + 1, j, n + 1 => .teleCons (.sortSym (.argsNil (gcTeleD f 0 j))) (gcTeleD f (j + 1) n)

/-- A derivation of the context of `n` copies of `M`. -/
def gcCtxD (n : Nat) : Deriv := gcTeleD (4 * n + 4) 0 n

/-- One line: verdict, height, first-order steps, the tree's exact cost, and
the two bounds. -/
def gcReport (name : String) (P : Pres) (J : Judgement) (d : Deriv) : String :=
  match Tree.gcFOW gtProg 100000000 [gtEnc P J d] gtChkF with
  | none => s!"{name}: out of fuel"
  | some (r, k, w) =>
    s!"{name}: {gcVerdict r}, height {gcHeight d}, nodes {gxDerivSize d}, FO steps {k}, " ++
    s!"tree steps {w + 18}, lower bound {if r = Tree.tt then toString ((gcHeight d + 3) / 2) else "-"}, " ++
    s!"upper bound {437 * (gcChkB P J d + 100) + 18}"

def gcReportPres (name : String) (P : Pres) (dss : List (List Deriv)) : String :=
  match Tree.gcFOW gtProg 1000000000 [gtEncPres P dss] gtPresF with
  | none => s!"{name}: out of fuel"
  | some (r, k, w) => s!"{name}: {gcVerdict r}, FO steps {k}, tree steps {w + 18}"

#eval gcReport "teleNil" Mon.pres (.tele [] []) .teleNil
#eval gcReport "wrong" Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
  (axD Mon.pres [Mon.M] 3 [v 0])
#eval [1, 2].forM fun n => IO.println <| gcReport s!"product of {n + 1} factors" Mon.pres
  (.tm [Mon.M] (gxProd n) Mon.M) (tmD Mon.pres [Mon.M] (gxProd n))
#eval gcReport "unitBoth" Mon.pres
  (.tmEq [Mon.M] (Mon.mul Mon.e (Mon.mul (v 0) Mon.e)) (v 0) Mon.M) Mon.unitBoth
#eval gcReport "unitMid" Mon.pres
  (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M)
  Mon.unitMid
#eval gcReport "assocSymm" Mon.pres
  (.tmEq [Mon.M, Mon.M, Mon.M] (Mon.mul (v 0) (Mon.mul (v 1) (v 2)))
    (Mon.mul (Mon.mul (v 0) (v 1)) (v 2)) Mon.M)
  (.symm (axD Mon.pres [Mon.M, Mon.M, Mon.M] 5 [v 0, v 1, v 2]))
#eval [4, 8, 16, 32].forM fun n => IO.println <| gcReport s!"product of {n + 1} factors" Mon.pres
  (.tm [Mon.M] (gxProd n) Mon.M) (tmD Mon.pres [Mon.M] (gxProd n))
#eval gcReport "lhs typed" Cat.pres (.tm Cat.Γf Cat.lhs (Cat.Hom (v 0) (v 1)))
  (tmD Cat.pres Cat.Γf Cat.lhs)
#eval gcReport "idId" Cat.pres (.tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))) Cat.idId
#eval [2, 4, 8].forM fun n => IO.println <| gcReport s!"context of {n} copies of M"
  Mon.pres (.ctx (List.replicate n Mon.M)) (gcCtxD n)
#eval gcReportPres "monoids, autoPres" Mon.pres (autoPres Mon.pres)
#eval gcReportPres "categories, autoPres" Cat.pres (autoPres Cat.pres)
#eval gcReportPres "CwF fragment, CwF.dss" CwF.pres CwF.dss

end Gat
end TreeCalculus
