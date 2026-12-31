/-
# Running the evidence extracted from derivations of the type theory

`GatEvidTT` proves what the realizer `ghRealize J d` of a checked derivation
of `TT.pres` computes in the modest realized model `ghTT`: evidence, an
element of the class of both sides. This module runs those realizers with the
stack evaluator `fxRun` of `GatRun` (exact counts of tree-calculus rule
applications), and then runs the evidence they return. For a closed
judgement the realizer is run at `△` and returns evidence `w` in the sort
`Tm ◇ A`, a program on evidence of the empty environment; `w` run at `△` gives
evidence in `A` (a boolean, a pair, a code, or a program on evidence), and for
a function type that program is then run at the evidence `tt` or `ff` of an
argument. Measured by the `#eval`s below:

| derivation | realizer (nodes) | realizer run (steps) | evidence |
|---|---|---|---|
| `◇ ⊢ λ A. λ x. x : Π (A : U). Π (x : El A). (El A)[p]` | 23,845 | 15,001 | `curryT (curryT sndT)` itself |
| `◇ ⊢ (bool, true) : Σ (A : U). El A` | 20,113 | 12,603 | `fork △ tt` in 19 steps |
| `◇ ⊢ snd (bool, true) = true : Bool` | 37,746 | 23,644 | `tt` in 33 steps |
| `◇ ⊢ fst (bool, true) = bool : U` | 20,375 | 12,764 | the code `△` of `Bool` in 30 steps |
| `◇ ⊢ id bool = λ x. x : Π Bool Bool` | 4,067,038 | 2,552,610 | at `tt`: `tt`, at `ff`: `ff`, 18 steps each |
| the β-instance `(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]` | 83,830 | 52,695 | at `tt`: `tt`, at `ff`: `ff`, 18 steps each |
| `◇ ⊢ id bool true = true : Bool` | 4,091,371 | 2,567,869 | `tt` in 206 steps |

The realizers are about half the size of those of `gkTT` (`GatPerRealDemo`),
which carry both sides: here symmetry is `idT` and transitivity `fstT`, so a
chain of equations keeps one piece of evidence. As in `gkTT`, the realizer of
a sort symbol, a congruence or a sort axiom puts the realizer of a premise in
both transports, so repeated subtrees are counted again in the node counts.
The evidence of the polymorphic identity is its own value: for a typing
judgement the evidence of `t = t` is, up to the PER, `t` itself.

* `ghRunAt`, `ghRunClosed`, `ghRunEv`, `ghRunEvAt`   run a realizer at `△`, then its
                                  evidence at `△`, then the program it gives at an argument
* `ghKRun`, `ghKRunEv`, `ghKRunEvAt`   the same with a fuel the kernel can afford
* **`ghPolyId_kernel`**, **`ghSnd_kernel`**, **`ghFst_kernel`**, **`ghBeta_kernel`**
                                  runs evaluated by the kernel, with exact step counts

Not proved here. The `#eval` lines are measurements, printed by the build;
the statements about the same realizers for all accepted derivations are the
theorems of `GatEvidTT` (proved through soundness, not by running).
`ghRealize` itself runs as a Lean function, not as a tree, and no bound on the
size of realizers is proved.
-/
import TreeCalculus.GatEvidTT
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

open Tree

/-- Run a tree at an input with the stack evaluator: the result and the number
of rule applications (`none` if the fuel runs out). -/
def ghRunAt (t x : Tree) : Option (Tree × Nat) := fxRun 100000000 t x

/-- Run the realizer of a closed derivation at `△`. -/
def ghRunClosed (J : Judgement) (d : Deriv) : Option (Tree × Nat) := ghRunAt (ghRealize J d) .leaf

/-- Run the realizer at `△`, then the evidence `w` it returns at `△`. -/
def ghRunEv (J : Judgement) (d : Deriv) : Option (Tree × Nat) :=
  match ghRunClosed J d with
  | some (w, _) => ghRunAt w .leaf
  | none => none

/-- Run the realizer at `△`, the evidence at `△`, and the program it gives at `x`. -/
def ghRunEvAt (J : Judgement) (d : Deriv) (x : Tree) : Option (Tree × Nat) :=
  match ghRunEv J d with
  | some (e, _) => ghRunAt e x
  | none => none

/-! ## Measurements -/

-- The polymorphic identity: size of the realizer; it returns the identity
-- program `curryT (curryT sndT)`, the value of the term (steps follow).
#eval (ghRealize Examples.TT.polyIdJ Examples.TT.polyIdD).size
#eval (ghRunClosed Examples.TT.polyIdJ Examples.TT.polyIdD).map fun p =>
  (p.1 == curryT (curryT sndT), p.2)

-- The dependent pair: its evidence, run at `△`, is the pair `fork △ tt`.
#eval (ghRealize Examples.TT.pairJ gkPairD).size
#eval (ghRunClosed Examples.TT.pairJ gkPairD).map fun p =>
  (p.1 == pairT (.fork .leaf .leaf) (.fork .leaf tt), p.2)
#eval (ghRunEv Examples.TT.pairJ gkPairD).map fun p => (p.1 == Tree.fork .leaf tt, p.2)

-- `snd (bool, true) = true`: the evidence is the boolean `tt`.
#eval (ghRealize Examples.TT.sndJ Examples.TT.sndD).size
#eval (ghRunClosed Examples.TT.sndJ Examples.TT.sndD).map (·.2)
#eval (ghRunEv Examples.TT.sndJ Examples.TT.sndD).map fun p => (p.1 == tt, p.2)

-- `fst (bool, true) = bool : U`: the evidence is the code `△` of `Bool`.
#eval (ghRealize Examples.TT.fstJ ghFstD).size
#eval (ghRunClosed Examples.TT.fstJ ghFstD).map (·.2)
#eval (ghRunEv Examples.TT.fstJ ghFstD).map fun p => (p.1 == Tree.leaf, p.2)

-- `id bool = λ x. x`: the evidence is a program on evidence, the identity on
-- the booleans.
#eval (ghRealize Examples.TT.idBoolJ Examples.TT.idBoolD).size
#eval (ghRunClosed Examples.TT.idBoolJ Examples.TT.idBoolD).map (·.2)
#eval (ghRunEvAt Examples.TT.idBoolJ Examples.TT.idBoolD tt).map fun p => (p.1 == tt, p.2)
#eval (ghRunEvAt Examples.TT.idBoolJ Examples.TT.idBoolD ff).map fun p => (p.1 == ff, p.2)

-- The β-instance: likewise.
#eval (ghRealize Examples.TT.betaJ Examples.TT.betaD).size
#eval (ghRunClosed Examples.TT.betaJ Examples.TT.betaD).map (·.2)
#eval (ghRunEvAt Examples.TT.betaJ Examples.TT.betaD tt).map fun p => (p.1 == tt, p.2)
#eval (ghRunEvAt Examples.TT.betaJ Examples.TT.betaD ff).map fun p => (p.1 == ff, p.2)

-- `id bool true = true`: steps of the realizer, then of its evidence, which
-- gives `tt`.
#eval (ghRealize Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD).size
#eval match ghRunClosed Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD with
  | some (w, k) => (k, (ghRunAt w .leaf).map fun (q : Tree × Nat) => (q.1 == tt, q.2))
  | none => (0, (none : Option (Bool × Nat)))

/-! ## Kernel runs -/

/-- Run the realizer of a closed derivation at `△`, with a fuel the kernel
can afford. -/
def ghKRun (J : Judgement) (d : Deriv) : Option (Tree × Nat) := fxRun 1000000 (ghRealize J d) .leaf

/-- Then run its evidence at `x`. -/
def ghKRunEv (J : Judgement) (d : Deriv) (x : Tree) : Option (Tree × Nat) :=
  match ghKRun J d with
  | some (w, _) => fxRun 1000000 w x
  | none => none

/-- Then run, at `x`, the program that the evidence gives at `△`. -/
def ghKRunEvAt (J : Judgement) (d : Deriv) (x : Tree) : Option (Tree × Nat) :=
  match ghKRunEv J d .leaf with
  | some (e, _) => fxRun 1000000 e x
  | none => none

/-- **The kernel runs the realizer of the polymorphic identity**: at `△` it
returns the identity program `curryT (curryT sndT)` after exactly 15,001 rule
applications. -/
theorem ghPolyId_kernel :
    ghKRun Examples.TT.polyIdJ Examples.TT.polyIdD = some (curryT (curryT sndT), 15001) := by
  decide +kernel

/-- **The kernel extracts the boolean of `snd (bool, true) = true`**: the
evidence returned by the realizer computes `tt` in 33 rule applications. -/
theorem ghSnd_kernel : ghKRunEv Examples.TT.sndJ Examples.TT.sndD .leaf = some (tt, 33) := by
  decide +kernel

/-- **The kernel extracts the code of `fst (bool, true) = bool : U`**: the
evidence computes `△`, the code of `Bool`, in 30 rule applications. -/
theorem ghFst_kernel : ghKRunEv Examples.TT.fstJ ghFstD .leaf = some (.leaf, 30) := by
  decide +kernel

/-- **The kernel runs the evidence of the β-instance on an argument**: the
program extracted from the realizer of
`(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]`, applied to the evidence `tt`,
returns `tt` in 18 rule applications. -/
theorem ghBeta_kernel : ghKRunEvAt Examples.TT.betaJ Examples.TT.betaD tt = some (tt, 18) := by
  decide +kernel

end Gat
end TreeCalculus
