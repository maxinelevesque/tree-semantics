/-
# Running the GAT checker tree

`#eval` runs of the trees `gxCheckT` and `gxPresT` of `GatRun` on the examples
of `GatExamples`, through the machine `Tree.fxRun` (proved sound and complete
for `EvalC` in `GatRun`), with the cost of the first-order program (`fxFO`)
alongside. The numbers are recorded in `GatRun`'s module doc. Nothing is
proved here.
-/
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat
open Examples

def gxInIdId : Tree :=
  gtEnc Cat.pres (.tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))) Cat.idId

def gxInUnitMid : Tree :=
  gtEnc Mon.pres
    (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M)
    Mon.unitMid

def gxInWrong : Tree :=
  gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0])

def gxShow : Option (Tree × Nat) → String
  | none => "out of fuel"
  | some (r, k) =>
    s!"{if r = Tree.tt then "tt" else if r = Tree.ff then "ff" else "other"} in {k} steps"

def gxTime (name : String) (fuel : Nat) (t a : Tree) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s := gxShow (Tree.fxRun (fuel + t0 % 1) t a)
  IO.println s!"{name}: {s}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1 - t0} ms"

/-- Left-nested products `((x x) x) …` with `n + 1` factors. -/
def gxProd : Nat → Tm
  | 0 => v 0
  | n + 1 => Mon.mul (gxProd n) (v 0)

def gxInProd (n : Nat) : Tree := gtEnc Mon.pres (.tm [Mon.M] (gxProd n) Mon.M) (tmD Mon.pres [Mon.M] (gxProd n))

def gxInUnitBoth : Tree :=
  gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (Mon.mul (v 0) Mon.e)) (v 0) Mon.M) Mon.unitBoth

def gxInAssocSymm : Tree :=
  gtEnc Mon.pres
    (.tmEq [Mon.M, Mon.M, Mon.M] (Mon.mul (v 0) (Mon.mul (v 1) (v 2)))
      (Mon.mul (Mon.mul (v 0) (v 1)) (v 2)) Mon.M)
    (.symm (axD Mon.pres [Mon.M, Mon.M, Mon.M] 5 [v 0, v 1, v 2]))

def gxInLhsTyped : Tree :=
  gtEnc Cat.pres (.tm Cat.Γf Cat.lhs (Cat.Hom (v 0) (v 1))) (tmD Cat.pres Cat.Γf Cat.lhs)

def gxInTeleNil : Tree := gtEnc Mon.pres (.tele [] []) .teleNil

def gxDssSize (dss : List (List Deriv)) : Nat := (dss.map fun ds => (ds.map gxDerivSize).sum).sum

def gxReport (name : String) (a : Tree) (dsize : Nat) (body : Tree.FO) (t : Tree) (fuel : Nat) : IO Unit := do
  IO.println s!"{name}: input size {Tree.size a}, derivation nodes {dsize}"
  let t0 ← IO.monoMsNow
  IO.println s!"  FO: {gxShow (Tree.fxFO gtProg (100000 + t0 % 1) [a] body)}"
  if fuel > 0 then
    gxTime "  tree" fuel t a

/-! ### Runs

Each line prints the verdict and the cost of the first-order program (`fxFO`)
and of the tree (`fxRun`), and the time taken by the interpreter. The whole
file runs in about ten seconds. -/

#eval gxReport "teleNil" gxInTeleNil 1 gtChkF gxCheckT 1000000
#eval gxReport "wrong" gxInWrong (gxDerivSize (axD Mon.pres [Mon.M] 3 [v 0])) gtChkF gxCheckT 1000000
#eval gxReport "unitMid" gxInUnitMid (gxDerivSize Mon.unitMid) gtChkF gxCheckT 10000000
#eval gxReport "unitBoth" gxInUnitBoth (gxDerivSize Mon.unitBoth) gtChkF gxCheckT 10000000
#eval gxReport "assocSymm" gxInAssocSymm
  (gxDerivSize (.symm (axD Mon.pres [Mon.M, Mon.M, Mon.M] 5 [v 0, v 1, v 2]))) gtChkF gxCheckT 10000000
#eval gxReport "idId" gxInIdId (gxDerivSize Cat.idId) gtChkF gxCheckT 30000000
#eval [1, 2, 4, 8, 16].forM fun n =>
  gxReport s!"product of {n + 1} factors" (gxInProd n) (gxDerivSize (tmD Mon.pres [Mon.M] (gxProd n)))
    gtChkF gxCheckT 30000000
#eval gxReport "Mon.pres" (gtEncPres Mon.pres (autoPres Mon.pres)) (gxDssSize (autoPres Mon.pres))
  gtPresF gxPresT 30000000

/-! ### Larger runs, not run on every build

The presentations of categories and of the CwF fragment take 8 and 20
minutes in the interpreter (783 million and 2,044 million tree steps). They
were run once (on Modal, during `lake build`); the output is recorded in
`GatRun`'s table.

```
#eval gxReport "Cat.pres" (gtEncPres Cat.pres (autoPres Cat.pres)) (gxDssSize (autoPres Cat.pres))
  gtPresF gxPresT 10000000000
#eval gxReport "CwF.pres" (gtEncPres CwF.pres CwF.dss) (gxDssSize CwF.dss) gtPresF gxPresT 10000000000
```
-/

end Gat
end TreeCalculus
