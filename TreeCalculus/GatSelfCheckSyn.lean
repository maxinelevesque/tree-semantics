/-
# The self-describing loop, stage 2: syntax operations as terms of the theory

The terms of `giPres` that take coded syntax apart (Cantor coding of
`GatSelfCheckCode`), over an arbitrary context `g`: unpairing by a `natrec`
iterating the diagonal step, tail, head, `drop` and lookup in coded lists,
equality of naturals by a double recursion into `Π ℕ Bool`, and the variable
rule of `check` on codes; and their closures as closed functions. What they
denote is proved in `GatSelfCheck`, their typing in `GatSelfCheckTyped`.

* `ginST`, `ginPr`, `ginFst`, `ginSnd`, `ginStepI`, **`ginUnpairI`**, `ginTlI`, `ginHdI`,
  **`ginDropI`**, **`ginNthI`**   unpairing and lookup over any context `g`
* `ginNB`, `ginEqBase`, `ginEqStep`, `ginEqFI`, **`ginEqI`**   equality by double recursion
* **`ginVarOKI`**                  `if isZero (drop c i) then false else eq (nth c i) a`
* `ginUnpairF`, `ginNthF`, `ginEqF2`, **`ginVarF`**   the closed functions

Not proved here. Anything: these are definitions.
-/
import TreeCalculus.GatSelfCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## Pairs of naturals -/

/-- `Σ ℕ ℕ` over `g`. -/
def ginST (g : Tm) : Tm := Examples.TT.sgTy g (giNatTy g) (giNatTy (giNE g))
/-- `(x, y) : Σ ℕ ℕ` over `g`. -/
def ginPr (g x y : Tm) : Tm := Examples.TT.prTm g (giNatTy g) (giNatTy (giNE g)) x y
/-- The projections of `s : Σ ℕ ℕ`. -/
def ginFst (g s : Tm) : Tm := Examples.TT.fstTm g (giNatTy g) (giNatTy (giNE g)) s
def ginSnd (g s : Tm) : Tm := Examples.TT.sndTm g (giNatTy g) (giNatTy (giNE g)) s

/-- `g.ℕ.(Σ ℕ ℕ)`, the context of the step of the unpairing recursion, and its
last variable, the previous pair. -/
def ginUH (g : Tm) : Tm := ext (giNE g) (ginST (giNE g))
def ginUR (g : Tm) : Tm := qS (giNE g) (ginST (giNE g))

/-- The diagonal step on `s : Σ ℕ ℕ` over `h`:
`if isZero (fst s) then (succ (snd s), 0) else (pred (fst s), succ (snd s))`. -/
def ginStepI (h s : Tm) : Tm :=
  Examples.TT.ifTm h (ginST (Examples.TT.boolE h))
    (ginPr h (giSucc h (ginSnd h s)) (giZero h))
    (ginPr h (giPredI h (ginFst h s)) (giSucc h (ginSnd h s)))
    (giIsZeroI h (ginFst h s))

/-- **Unpairing**, `natrec (Σ ℕ ℕ) (0, 0) step n` over `g`. -/
def ginUnpairI (g n : Tm) : Tm :=
  giRec g (ginST (giNE g)) (ginPr g (giZero g) (giZero g)) (ginStepI (ginUH g) (ginUR g)) n

/-- Tail and head of a coded list: `snd (unpair (pred n))`, `fst (unpair (pred n))`. -/
def ginTlI (g n : Tm) : Tm := ginSnd g (ginUnpairI g (giPredI g n))
def ginHdI (g n : Tm) : Tm := ginFst g (ginUnpairI g (giPredI g n))

/-- **`drop i l`**, `natrec ℕ l (λ m r. tail r) i` over `g`. -/
def ginDropI (g l i : Tm) : Tm :=
  giRec g (giMotN g) l (ginTlI (giStepE g (giMotN g)) (giRV g (giMotN g))) i

/-- **Lookup** `nth l i = head (drop i l)`. -/
def ginNthI (g l i : Tm) : Tm := ginHdI g (ginDropI g l i)

/-! ## Equality by double recursion -/

/-- `Π ℕ Bool` over `g`. -/
def ginNB (g : Tm) : Tm := Examples.TT.piTy g (giNatTy g) (Examples.TT.boolTy (giNE g))

/-- `λ b. isZero b : Π ℕ Bool` over `g`. -/
def ginEqBase (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (Examples.TT.boolTy (giNE g))
    (giIsZeroI (giNE g) (qS g (giNatTy g)))

/-- `g.ℕ.(Π ℕ Bool)`, the context of the step, its last variable `r` (the
previous function), and `h.ℕ` with its variable `b`. -/
def ginEH (g : Tm) : Tm := ext (giNE g) (ginNB (giNE g))
def ginER (g : Tm) : Tm := qS (giNE g) (ginNB (giNE g))
def ginEK (g : Tm) : Tm := giNE (ginEH g)
def ginEB (g : Tm) : Tm := qS (ginEH g) (giNatTy (ginEH g))

/-- `r[p] · pred b` over `h.ℕ`. -/
def ginEqRec (g : Tm) : Tm :=
  Examples.TT.aplTm (ginEK g) (giNatTy (ginEK g)) (Examples.TT.boolTy (giNE (ginEK g)))
    (tmSub (ginEK g) (ginEH g) (ginNB (ginEH g)) (ginER g) (pS (ginEH g) (giNatTy (ginEH g))))
    (giPredI (ginEK g) (ginEB g))

/-- The step `λ b. if isZero b then false else r · (pred b)`. -/
def ginEqStep (g : Tm) : Tm :=
  Examples.TT.lamTm (ginEH g) (giNatTy (ginEH g)) (Examples.TT.boolTy (ginEK g))
    (Examples.TT.ifTm (ginEK g) (Examples.TT.boolTy (Examples.TT.boolE (ginEK g)))
      (Examples.TT.falseTm (ginEK g)) (ginEqRec g) (giIsZeroI (ginEK g) (ginEB g)))

/-- `eq a : Π ℕ Bool`, a `natrec` on `a` into `Π ℕ Bool`. -/
def ginEqFI (g a : Tm) : Tm := giRec g (ginNB (giNE g)) (ginEqBase g) (ginEqStep g) a

/-- **`eq a b : Bool`** over `g`. -/
def ginEqI (g a b : Tm) : Tm :=
  Examples.TT.aplTm g (giNatTy g) (Examples.TT.boolTy (giNE g)) (ginEqFI g a) b

/-! ## The variable rule -/

/-- **`if isZero (drop c i) then false else eq (nth c i) a`**: the variable rule
of `check` on the codes `c` of a context, `i` of an index, `a` of a sort. -/
def ginVarOKI (g c i a : Tm) : Tm :=
  Examples.TT.ifTm g (Examples.TT.boolTy (Examples.TT.boolE g)) (Examples.TT.falseTm g)
    (ginEqI g (ginNthI g c i) a) (giIsZeroI g (ginDropI g c i))

/-! ## The closed functions -/

/-- `◇.ℕ.ℕ.ℕ`, `ℕ` over `◇.ℕ.ℕ`, and its three variables. -/
def ginG3 : Tm := giNE giG2
def ginN2 : Tm := giNatTy giG2
def ginV3a : Tm := tmSub ginG3 giG2 ginN2 giVa (pS giG2 ginN2)
def ginV3b : Tm := tmSub ginG3 giG2 ginN2 giVb (pS giG2 ginN2)
def ginV3c : Tm := qS giG2 ginN2

/-- `λ n. unpair n : Π ℕ (Σ ℕ ℕ)`. -/
def ginUnpairF : Tm := Examples.TT.lamTm Examples.TT.emp giN0 (ginST giG1) (ginUnpairI giG1 giV1)
def ginUnpairTy : Tm := Examples.TT.piTy Examples.TT.emp giN0 (ginST giG1)

/-- `λ l i. nth l i : Π ℕ (Π ℕ ℕ)`. -/
def ginNthF : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 ginN2)
    (Examples.TT.lamTm giG1 giN1 ginN2 (ginNthI giG2 giVa giVb))
def ginNthTy : Tm := Examples.TT.piTy Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 ginN2)

/-- `λ a b. eq a b : Π ℕ (Π ℕ Bool)`. -/
def ginEqF2 : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 giB2)
    (Examples.TT.lamTm giG1 giN1 giB2 (ginEqI giG2 giVa giVb))

/-- `Π ℕ (Π ℕ (Π ℕ Bool))` over `◇`, and its codomains. -/
def ginNNB3 : Tm := Examples.TT.piTy giG2 ginN2 (Examples.TT.boolTy ginG3)
def ginNNB2 : Tm := Examples.TT.piTy giG1 giN1 ginNNB3
def ginVarTy : Tm := Examples.TT.piTy Examples.TT.emp giN0 ginNNB2

/-- **`λ c i a. varOK c i a : Π ℕ (Π ℕ (Π ℕ Bool))`**. -/
def ginVarF : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 ginNNB2
    (Examples.TT.lamTm giG1 giN1 ginNNB3
      (Examples.TT.lamTm giG2 ginN2 (Examples.TT.boolTy ginG3)
        (ginVarOKI ginG3 ginV3a ginV3b ginV3c)))

end Gat
end TreeCalculus
