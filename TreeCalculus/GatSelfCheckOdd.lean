/-
# The self-describing loop, stage 2: the terms of an internal proof by induction

The terms of the internal theorem of `GatSelfCheckProof`,
`Π (k : ℕ). Id Bool true (isOp (2k + 1))`, over an arbitrary context `Γ`:
parity `isOp n = natrec Bool false (λ m b. ¬ b) n` (stage 1's `isOp`, here
over any context), doubling `dbl n = natrec ℕ 0 (λ m r. succ (succ r)) n`, the
motive `M = Id Bool true (isOp (2q + 1))` over `Γ.ℕ`, the step context
`Γ.ℕ.M` with its hypothesis and predecessor, the motive
`C = Id Bool true (¬ ¬ y)` of the transport by `J`, and the proof term
`λ k. natrec M (refl true) (J C (refl true) (isOp (2m + 1)) h) k`.

* `ginBN`, **`ginOddI`**, **`ginDblI`**, `ginOddCode`, `ginOdId`   parity, doubling, `2n + 1`,
                                  `Id Bool true (isOp (2n + 1))`
* `ginOdM`, `ginOdE`, `ginOdH`, `ginOdPred`, `ginOdX`   the motive and the step context
* `ginJF`, `ginJY`, `ginJC`, `ginNotNot`   the motive of `J` and the transport
* `ginOdRec`, **`ginOdPf`**, `ginOdTy`   the induction and the proof term with its type

Not proved here. Anything: these are definitions; the derivation is in
`GatSelfCheckProof`.
-/
import TreeCalculus.GatSelfCheckSyn

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `Bool` over `g.ℕ` and over `g.ℕ.Bool`. -/
def ginBN (g : Tm) : Tm := Examples.TT.boolTy (giNE g)

/-- **Parity** `natrec Bool false (λ m b. ¬ b) n` over `g` (stage 1's `isOp`). -/
def ginOddI (g n : Tm) : Tm :=
  giRec g (ginBN g) (Examples.TT.falseTm g)
    (giNotI (ext (giNE g) (ginBN g)) (qS (giNE g) (ginBN g))) n

/-- **Doubling** `natrec ℕ 0 (λ m r. succ (succ r)) n` over `g`. -/
def ginDblI (g n : Tm) : Tm :=
  giRec g (giMotN g) (giZero g)
    (giSucc (giStepE g (giMotN g)) (giSucc (giStepE g (giMotN g)) (giRV g (giMotN g)))) n

/-- `2n + 1` over `g`: the code of an operation is of this form. -/
def ginOddCode (g n : Tm) : Tm := giSucc g (ginDblI g n)

/-- `Id Bool true (isOp (2n + 1))` over `g`. -/
def ginOdId (g n : Tm) : Tm :=
  giIdTy g (Examples.TT.boolTy g) (Examples.TT.trueTm g) (ginOddI g (ginOddCode g n))

/-- The motive over `Γ.ℕ`: `Id Bool true (isOp (2q + 1))`. -/
def ginOdM (G : Tm) : Tm := ginOdId (giNE G) (qS G (giNatTy G))

/-- The step context `Γ.ℕ.M`, the hypothesis `h : M[p]`, the predecessor `m`. -/
def ginOdE (G : Tm) : Tm := ext (giNE G) (ginOdM G)
def ginOdH (G : Tm) : Tm := qS (giNE G) (ginOdM G)
def ginOdPred (G : Tm) : Tm := giPredV G (ginOdM G)
/-- `isOp (2m + 1)` in the step context. -/
def ginOdX (G : Tm) : Tm := ginOddI (ginOdE G) (ginOddCode (ginOdE G) (ginOdPred G))

/-- The motive of `J` over `E.Bool.Id(Bool[p], true[p], q)`:
`Id Bool true (¬ ¬ y)` for the Bool variable `y`. -/
def ginJF (E : Tm) : Tm := giJE E (Examples.TT.boolTy E) (Examples.TT.trueTm E)
def ginJY (E : Tm) : Tm :=
  tmSub (ginJF E) (ext E (Examples.TT.boolTy E)) (Examples.TT.boolTy (ext E (Examples.TT.boolTy E)))
    (qS E (Examples.TT.boolTy E))
    (pS (ext E (Examples.TT.boolTy E)) (giIdM E (Examples.TT.boolTy E) (Examples.TT.trueTm E)))
def ginJC (E : Tm) : Tm :=
  giIdTy (ginJF E) (Examples.TT.boolTy (ginJF E)) (Examples.TT.trueTm (ginJF E))
    (giNotI (ginJF E) (giNotI (ginJF E) (ginJY E)))

/-- `J C (refl true) b e : Id Bool true (¬ ¬ b)` for `e : Id Bool true b`
(transport along `e`). -/
def ginNotNot (E b e : Tm) : Tm :=
  giJ E (Examples.TT.boolTy E) (Examples.TT.trueTm E) (ginJC E)
    (giRefl E (Examples.TT.boolTy E) (Examples.TT.trueTm E)) b e

/-- The induction: `natrec M (refl true) (J …) n` over `Γ`. -/
def ginOdRec (G n : Tm) : Tm :=
  giRec G (ginOdM G) (giRefl G (Examples.TT.boolTy G) (Examples.TT.trueTm G))
    (ginNotNot (ginOdE G) (ginOdX G) (ginOdH G)) n

/-- **The proof term** `λ k. natrec … k : Π (k : ℕ). Id Bool true (isOp (2k + 1))` over `Γ`. -/
def ginOdPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (ginOdId (giNE G) (qS G (giNatTy G)))
    (ginOdRec (giNE G) (qS G (giNatTy G)))
def ginOdTy (G : Tm) : Tm :=
  Examples.TT.piTy G (giNatTy G) (ginOdId (giNE G) (qS G (giNatTy G)))

end Gat
end TreeCalculus
