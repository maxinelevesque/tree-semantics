/-
# Running the search tree

`#eval` runs of the search tree `gsSearchT` of `GatSearchRun` through the
stack machine `Tree.fxRun` (sound and complete for `EvalC`, `GatRun`), with
the cost of the first-order program (`fxFO`) alongside, and one run by the
kernel. Each line prints whether a derivation was found, the size of the
derivation (rule nodes), the number of first-order steps and of tree steps,
and the time taken by the interpreter.

* **`gsRun_teleNil`**             the kernel runs the search tree: it finds `⊢ [] tele` in
                                  monoids in exactly 10,644 steps, and `gsSearchT_teleNil` reads
                                  the answer off the run
* `gsDemo`                         the `#eval` runs

Measurements (not bounds), as printed by the `#eval`s below (Modal, during
`lake build`). FO steps are those of the whole checked search, the final
check included; for comparison, checking the derivations alone costs 4,661
FO steps for `unitMid` and 59,999 for `idId` (`GatRun`).

| goal (presentation)              | fuel, eq. budget, pool | found | nodes | FO steps | tree steps |
|----------------------------------|------------------------|-------|-------|----------|------------|
| `⊢ [] tele` (Mon)                | 1, 0, none             | yes   | 1     | 80       | 10,644     |
| `(x e) y = x y` (Mon)            | 13, 0, none            | yes   | 62    | 12,013   | 1,376,034  |
| the same                         | 12, 0, none            | no    |       | 4,536    | 572,275    |
| the same                         | 13, 1, `[x, e]`        | yes   | 62    | 19,133   | 2,208,785  |
| `e (x e) = x` (Mon)              | 16, 1, none            | yes   | 45    | 13,883   | 1,603,239  |
| `x = e (x e)` (Mon)              | 16, 2, none            | yes   | 48    | 19,795   | 2,397,457  |
| `x (y z) = (x y) z` (Mon)        | 19, 1, none            | yes   | 125   | 34,189   | 4,072,985  |
| `M, M, M` context (Mon)          | 3, 0, none             | no    |       | 180      | 22,535     |
| `id ∘ (id ∘ f) = f` (Cat)        | 26, 1, none            | yes   | 861   | 166,070  | 18,498,803 |
| the same                         | 26, 0, none            | no    |       | 3,239    | 405,585    |

The whole `#eval` (Lean search, both interpreters and printing) took 8.5 s
for `idId`, about 0.5 µs per tree step overall; there are 111 to 133 tree
steps per FO step, as for the checker. On these measurements searching costs
2.6 to 4.1 times as much as checking the derivation found (`unitMid` without
a pool: 12,013 FO steps against 4,661, with the pool 19,133; `idId`: 166,070
against 59,999); no general ratio is claimed.

The FO counts were also obtained, independently, from a Python port of the
program used to test it; the tree-step counts are printed by the `#eval`s.

Not proved here, beyond `gsRun_teleNil`: the other runs are `#eval` output
(the Lean interpreter, not the kernel). Nothing bounds the work of a search:
a failing search tries every candidate down to the full budget.
-/
import TreeCalculus.GatSearchRun
import TreeCalculus.GatSearchLob

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The kernel runs the search tree -/

/-- **The kernel runs the search tree and it finds a derivation**: `⊢ [] tele`
in monoids, fuel 1, in exactly 10,644 steps. -/
theorem gsRun_teleNil :
    Tree.fxRun 40000 gsSearchT (gsIn Mon.pres [] 1 0 (.tele [] [])) =
      some (.stem (gtDeriv .teleNil), 10644) := by
  decide +kernel

/-- What the run says, through exactness: the checked search returns
`teleNil`. -/
theorem gsSearchT_teleNil : gsSearchWith Mon.pres [] (.tele [] []) 1 0 = some .teleNil := by
  have := gsRun_search gsRun_teleNil
  cases hs : gsSearchWith Mon.pres [] (.tele [] []) 1 0 with
    | none => rw [hs] at this; simp [gtOpt] at this
    | some d =>
      rw [hs] at this
      simp only [gtOpt, Tree.stem.injEq, gtDeriv_eq] at this
      rw [this]

/-! ## Runs -/

/-- `x : M ⊢ e (x e) = x : M`. -/
def gsUnitBothJ : Judgement :=
  .tmEq [Mon.M] (Mon.mul Mon.e (Mon.mul (v 0) Mon.e)) (v 0) Mon.M

/-- `x : M ⊢ x = e (x e) : M`. -/
def gsRevJ : Judgement :=
  .tmEq [Mon.M] (v 0) (Mon.mul Mon.e (Mon.mul (v 0) Mon.e)) Mon.M

def gsShow : Option (Tree × Nat) → String
  | none => "out of fuel"
  | some (r, k) => s!"{if r = .leaf then "not found" else "found"} in {k} tree steps"

def gsDemo (name : String) (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) : IO Unit := do
  let a := gsIn P pool n k J
  let t0 ← IO.monoMsNow
  let size := match gsSearchWith P pool J n k with
    | some d => s!"{gxDerivSize d} nodes"
    | none => "-"
  IO.println s!"{name} (fuel {n}, budget {k}, pool {pool.length}): {size}"
  IO.println s!"  FO: {(Tree.fxFO gsProg (100000 + t0 % 1) [a] gsSearchF).map Prod.snd} steps"
  IO.println s!"  tree: {gsShow (Tree.fxRun (1000000000 + t0 % 1) gsSearchT a)}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1 - t0} ms"

#eval gsDemo "teleNil" Mon.pres [] 1 0 (.tele [] [])
#eval gsDemo "unitMid" Mon.pres [] 13 0 gsUnitMidJ
#eval gsDemo "unitMid, short fuel" Mon.pres [] 12 0 gsUnitMidJ
#eval gsDemo "unitMid, pool [x, e]" Mon.pres [v 0, Mon.e] 13 1 gsUnitMidJ
#eval gsDemo "unitBoth" Mon.pres [] 16 1 gsUnitBothJ
#eval gsDemo "x = e (x e)" Mon.pres [] 16 2 gsRevJ
#eval gsDemo "assoc backwards" Mon.pres [] 19 1 gsAssocJ
#eval gsDemo "context M, M, M" Mon.pres [] 3 0 (.ctx [Mon.M, Mon.M, Mon.M])
#eval gsDemo "idId" Cat.pres [] 26 1 gsIdIdJ
#eval gsDemo "idId, no equational budget" Cat.pres [] 26 0 gsIdIdJ

/-! ## Axioms of the main theorems -/

#print axioms gsSearchWith_sound
#print axioms gsSearch_complete
#print axioms gsBudget_incomplete
#print axioms gsSearchT_spec
#print axioms gsSearchT_complete
#print axioms gsSearchT_incomplete
#print axioms gsR_sound
#print axioms gsR_total_fails
#print axioms gsRun_teleNil

end Gat
end TreeCalculus
