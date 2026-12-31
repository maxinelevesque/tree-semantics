/-
# Running theory updates as trees

`#eval` runs of the trees of `GatUpd` through the machine `Tree.fxRun` (sound
and complete for `EvalC`, `GatRun`): the morphism checker `guCheckT`, the
regularity test `guRegT`, the translations `guJT` and `guTransT`, and then
`GatRun`'s checker `gxCheckT` on the translated judgement and derivation, both
taken from the outputs of the trees. Each run prints the verdict or output
size and the number of tree steps; the translated derivation is also compared
with the Lean function `gmD`, as a cross-check (by the exactness theorems they
agree). Nothing is proved here. The numbers are recorded in `GatUpd`'s
module doc.

-/
import TreeCalculus.GatUpd

namespace TreeCalculus
namespace Gat
open Examples GmExamples

def guShowB : Option (Tree × Nat) → String
  | none => "out of fuel"
  | some (r, k) =>
    s!"{if r = Tree.tt then "tt" else if r = Tree.ff then "ff" else "other"} in {k} steps"

/-- Run the whole update: check the morphism and its regularity, translate the
judgement and the derivation, and check the result in the target, every step
by a tree. `fuelM` is the fuel for the morphism check (`0`: skip it). -/
def guDemo (name : String) (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (fuelM fuel : Nat) : IO Unit := do
  IO.println s!"{name}"
  let t0 ← IO.monoMsNow
  let z := t0 % 1
  if fuelM > 0 then
    let a := guEncM P Q F ds
    IO.println s!"  guCheckT (input {Tree.size a} nodes): {guShowB (Tree.fxRun (fuelM + z) guCheckT a)}"
    let t1 ← IO.monoMsNow
    IO.println s!"    {t1 - t0} ms"
  let t1 ← IO.monoMsNow
  IO.println s!"  guRegT: {guShowB (Tree.fxRun (fuel + z) guRegT (guEncR P ds))}"
  IO.println s!"  gxCheckT on the source derivation ({gxDerivSize d} nodes): {guShowB (Tree.fxRun (fuel + z) gxCheckT (gtEnc P J d))}"
  let t2 ← IO.monoMsNow
  IO.println s!"    {t2 - t1} ms"
  match Tree.fxRun (fuel + z) guJT (guEncJ F J), Tree.fxRun (fuel + z) guTransT (guEncD P Q F ds J d) with
  | some (j, kj), some (r, kr) =>
    let t3 ← IO.monoMsNow
    IO.println s!"  guJT: {kj} steps, output {Tree.size j} nodes, = gtJ (gmJ F J): {decide (j = gtJ (gmJ F J))}"
    IO.println s!"  guTransT (input {Tree.size (guEncD P Q F ds J d)} nodes): {kr} steps, output {Tree.size r} nodes, = gtDeriv (gmD …): {decide (r = gtDeriv (gmD P Q F ds J d))}, derivation nodes {gxDerivSize (gmD P Q F ds J d)}"
    IO.println s!"    {t3 - t2} ms"
    IO.println s!"  gxCheckT on the outputs, in the target: {guShowB (Tree.fxRun (fuel + z) gxCheckT (.fork (gtPres Q) (.fork j r)))}"
    let t4 ← IO.monoMsNow
    IO.println s!"    {t4 - t3} ms"
  | _, _ => IO.println "  out of fuel"

/-! ### Runs

The whole file runs in about 20 seconds. -/

#eval IO.println s!"tree sizes: guCheckT {Tree.size guCheckT}, guRegT {Tree.size guRegT}, guJT {Tree.size guJT}, guTransT {Tree.size guTransT}"

-- Monoids into groups, transporting `(x e) y = x y`.
#eval guDemo "Mon → Grp, Mon.unitMid" Mon.pres Grp.pres Grp.incl Grp.inclD Grp.unitMidJ Mon.unitMid
  100000000 100000000

-- Categories into categories with families, transporting `id ∘ (id ∘ f) = f`
-- (the morphism check is below, not run on every build).
#eval guDemo "Cat → CwF, Cat.idId" Cat.pres CwF.pres CatCwF.F CatCwF.ds CatCwF.idIdJ Cat.idId
  0 1000000000

-- A rejected morphism: the inclusion of monoids into groups with the
-- obligation derivations shifted by one.
#eval IO.println s!"Mon → Grp, shifted obligations: {guShowB (Tree.fxRun 100000000 guCheckT (guEncM Mon.pres Grp.pres Grp.incl Grp.inclD.tail))}"

/-! ### Larger runs, not run on every build

The morphism check of Cat → CwF takes two and a half minutes in the
interpreter (260 million tree steps), and the opposite category repeats the
Cat → CwF translation; both were run once (on Modal, during `lake build`), and
the output is recorded in the table.

```
#eval guDemo "Cat → CwF, Cat.idId" Cat.pres CwF.pres CatCwF.F CatCwF.ds CatCwF.idIdJ Cat.idId
  10000000000 1000000000
#eval guDemo "Cat → Cat (opposite), Cat.idId" Cat.pres Cat.pres CatOp.F CatOp.ds CatCwF.idIdJ Cat.idId
  0 1000000000
```
-/

end Gat
end TreeCalculus
