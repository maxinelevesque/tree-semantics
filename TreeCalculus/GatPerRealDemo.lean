/-
# Running the programs extracted from derivations of the type theory

`GatPerRealTT` proves what the realizer `gkRealize J d` of a checked
derivation of `TT.pres` computes. This module runs those realizers with the
stack evaluator `fxRun` of `GatRun` (exact counts of tree-calculus rule
applications), so the extraction is seen to happen in tree calculus: the
derivation becomes a tree by the Lean function `gkRealize`, and from then on
everything is evaluation. Measured by the `#eval`s below, at `△` (the empty
environment):

| derivation | realizer (nodes) | realizer run (steps) | extracted program run |
|---|---|---|---|
| `◇ ⊢ λ A. λ x. x : Π (A : U). Π (x : El A). (El A)[p]` | 44,883 | 27,805 | (the identity, returned as is) |
| `◇ ⊢ (bool, true) : Σ (A : U). El A` | 35,984 | 22,247 | `fork △ tt` in 19 steps |
| `◇ ⊢ snd (bool, true) = true : Bool` | 66,869 | 41,343 | `tt` in 33 steps |
| `◇ ⊢ id bool true = true : Bool` | 7,440,546 | 4,602,087 | `tt` in 206 steps |
| the β-instance | 157,062 | 97,218 | `curryAt sndT (fork △ △)` in 134 steps |

The node counts are of the realizer as a tree. `realize` uses the realizer of
some premises twice (the rules for sort symbols, congruence and sort axioms
put it in both transports), so repeated subtrees are counted again; Lean
shares them in memory, so the count overstates what is built. The first two runs are
also theorems checked by the kernel (`gkPolyId_kernel`, `gkPair_kernel`).

* `gkRunAt`, `gkRunClosed`, `gkRunFst`   run a tree at `△` with a large fuel; run the realizer of
                                  a closed derivation; then run the first program it returns
* **`gkPolyId_kernel`**, `gkPair_kernel`   `fxRun` of the realizers, evaluated by the kernel

Not proved here. The `#eval` lines are measurements, printed by the build; the
statements about the same realizers are the theorems of `GatPerRealTT`
(proved through soundness, not by running). `gkRealize` itself runs as a Lean
function, not as a tree, and no bound on the size of realizers is proved.
-/
import TreeCalculus.GatPerRealTT
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

open Tree

/-- Run a tree at `△` with the stack evaluator: the result and the number of
rule applications (`none` if the fuel runs out). -/
def gkRunAt (t : Tree) : Option (Tree × Nat) := fxRun 100000000 t .leaf

/-- Run the realizer of a closed derivation at `△` (any tree realizes the
empty environment). -/
def gkRunClosed (J : Judgement) (d : Deriv) : Option (Tree × Nat) := gkRunAt (gkRealize J d)

/-- Run the realizer, then run the first program it returns at `△`. -/
def gkRunFst (J : Judgement) (d : Deriv) : Option (Tree × Nat) :=
  match gkRunClosed J d with
  | some (.fork p _, _) => gkRunAt p
  | _ => none

/-! ## The polymorphic identity -/

-- Size of the realizer of the typing of `λ A. λ x. x`.
#eval (gkRealize Examples.TT.polyIdJ Examples.TT.polyIdD).size

-- It returns the pair of two copies of the identity program
-- `curryT (curryT sndT)`; the step count follows.
#eval (gkRunClosed Examples.TT.polyIdJ Examples.TT.polyIdD).map fun p =>
  (p.1 == Tree.fork (curryT (curryT sndT)) (curryT (curryT sndT)), p.2)

/-! ## `id bool true = true` and `snd (bool, true) = true` -/

#eval (gkRealize Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD).size

-- Steps of the realizer itself, at `△`, then the program it extracts for
-- `id bool true`, run at `△`: it gives `tt`. (One run of the realizer.)
#eval match gkRunClosed Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD with
  | some (.fork p _, k) => (k, (gkRunAt p).map fun (q : Tree × Nat) => (q.1 == tt, q.2))
  | _ => (0, (none : Option (Bool × Nat)))

#eval (gkRealize Examples.TT.sndJ Examples.TT.sndD).size

#eval (gkRunClosed Examples.TT.sndJ Examples.TT.sndD).map (·.2)

#eval (gkRunFst Examples.TT.sndJ Examples.TT.sndD).map fun p => (p.1 == tt, p.2)

/-! ## The dependent pair and the β-instance -/

#eval (gkRealize Examples.TT.pairJ gkPairD).size

#eval (gkRunClosed Examples.TT.pairJ gkPairD).map (·.2)

-- The pair `(bool, true)`: its program, run at `△`, gives `fork △ tt`.
#eval (gkRunFst Examples.TT.pairJ gkPairD).map fun p => (p.1 == Tree.fork .leaf tt, p.2)

#eval (gkRealize Examples.TT.betaJ Examples.TT.betaD).size

#eval (gkRunClosed Examples.TT.betaJ Examples.TT.betaD).map (·.2)

-- β: both sides run at `△` to the closure `curryAt sndT (fork △ △)`.
#eval (gkRunFst Examples.TT.betaJ Examples.TT.betaD).map fun p =>
  (p.1 == curryAt sndT (.fork .leaf .leaf), p.2)

/-! ## A kernel run -/

/-- **The kernel runs the extraction for the polymorphic identity**: the
realizer of its derivation, applied to `△`, returns the pair of two copies of
`curryT (curryT sndT)` after exactly 27,805 rule applications. -/
theorem gkPolyId_kernel : fxRun 1000000 (gkRealize Examples.TT.polyIdJ Examples.TT.polyIdD) .leaf =
    some (.fork (curryT (curryT sndT)) (curryT (curryT sndT)), 27805) := by
  decide +kernel

/-- The kernel runs the extraction for the dependent pair `(bool, true)`: two
copies of `pairT (K △) (K tt)`, after exactly 22,247 rule applications. -/
theorem gkPair_kernel : fxRun 1000000 (gkRealize Examples.TT.pairJ gkPairD) .leaf =
    some (.fork (pairT (.fork .leaf .leaf) (.fork .leaf tt))
      (pairT (.fork .leaf .leaf) (.fork .leaf tt)), 22247) := by
  decide +kernel

end Gat
end TreeCalculus
