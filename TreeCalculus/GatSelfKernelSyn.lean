/-
# The checker as a term, stage 2: the terms

The checker of `GatSelfKernelCode` written as terms of the type theory `giPres`
(ℕ, identity types; `GatSelf`), over an arbitrary context `g`. Every operation
of the algebra `GskAlg` becomes a term built from `natrec`, pairs and `if`
(`gskAlgT g`), so the step of the checker is literally `gskStepA (gskAlgT h)`,
the same expression as the step on numbers. Typing is in `GatSelfKernelTyped`,
meaning in the model in `GatSelfKernelModel`.

* **pairing** `gskPairI g a b = T (a + b) + b` (the term of `GatSelfEqPair`'s
  `gsePair`, written again here so that the checker does not import the internal
  proofs) and **halving** `gskHalfI g n = natrec ℕ 0 (λ m r. if odd m then succ r else r) n`;
* **substitution on codes** `gskSubLcI g s l`: a `natrec` on the fuel `succ l` into
  `Π ℕ ℕ` (`gskNN`), applied to `l`; its step `λ l. if isZero l then 0 else
  succ ⟨head', r · (tail l)⟩` with `head'` the substituted head term (an `if` on
  parity: an operation keeps its symbol and recurses through `r` into its arguments,
  a variable is looked up in `s`); `gskSubTI`, `gskSubSI` on terms and sorts;
* **appending** `gskAppI g l a`, a `natrec` of the same shape;
* `gskAlgT g`, the algebra of terms over `g`;
* **the checker** `gskChkI g n p = natrec (Π ℕ Bool) (λ x. false) (λ x. step) n`, whose
  step is `gskStepA (gskAlgT K) p' (λ u. r · u) x` in the step context `K`
  (`p'` the presentation weakened three times, `r` the previous function);
* **`gskChkF = λ n p x. gskChkI n p · x : Π ℕ (Π ℕ (Π ℕ Bool))`**, the closed checker:
  fuel, the code of a presentation, the code `⟨⌜J⌝, ⌜d⌝⟩` of a problem.

Not proved here. Anything: these are definitions.
-/
import TreeCalculus.GatSelfCheckOdd
import TreeCalculus.GatSelfKernelCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## Small pieces -/

/-- `Π ℕ ℕ` over `g`. -/
def gskNN (g : Tm) : Tm := Examples.TT.piTy g (giNatTy g) (giNatTy (giNE g))

/-- Weakening of `t : Tm g ℕ` along a type `a`. -/
def gskWk (g a t : Tm) : Tm := tmSub (ext g a) g (giNatTy g) t (pS g a)

/-- `if` at `ℕ` and at `Bool` over `h`. -/
def gskIfN (h b x y : Tm) : Tm := Examples.TT.ifTm h (giNatTy (Examples.TT.boolE h)) x y b
def gskIfB (h b x y : Tm) : Tm :=
  Examples.TT.ifTm h (Examples.TT.boolTy (Examples.TT.boolE h)) x y b

/-- Application of `f : Π ℕ ℕ` and of `f : Π ℕ Bool` over `h`. -/
def gskApN (h f u : Tm) : Tm := Examples.TT.aplTm h (giNatTy h) (giNatTy (giNE h)) f u
def gskApB (h f u : Tm) : Tm := Examples.TT.aplTm h (giNatTy h) (Examples.TT.boolTy (giNE h)) f u

/-- The two halves of unpairing. -/
def gskLI (h a : Tm) : Tm := ginFst h (ginUnpairI h a)
def gskRI (h a : Tm) : Tm := ginSnd h (ginUnpairI h a)

/-- **The triangular numbers** and **Cantor's pairing** `T (a + b) + b`. -/
def gskTriI (g n : Tm) : Tm :=
  giRec g (giMotN g) (giZero g)
    (giSucc (giStepE g (giMotN g))
      (giAddI (giStepE g (giMotN g)) (giRV g (giMotN g)) (giPredV g (giMotN g)))) n
def gskPairI (g a b : Tm) : Tm := giAddI g (gskTriI g (giAddI g a b)) b

/-- **Halving**, `natrec ℕ 0 (λ m r. if odd m then succ r else r) n`. -/
def gskHalfI (g n : Tm) : Tm :=
  giRec g (giMotN g) (giZero g)
    (gskIfN (giStepE g (giMotN g)) (ginOddI (giStepE g (giMotN g)) (giPredV g (giMotN g)))
      (giSucc (giStepE g (giMotN g)) (giRV g (giMotN g))) (giRV g (giMotN g))) n

/-! ## Recursions into `Π ℕ ℕ` -/

/-- The step context `g.ℕ.(Π ℕ ℕ)` of a recursion into `Π ℕ ℕ`, and the context of
the body of its `λ`. -/
def gskH (g : Tm) : Tm := ext (giNE g) (gskNN (giNE g))
def gskK (g : Tm) : Tm := giNE (gskH g)
/-- The argument `l` of the body, and the previous function `r`, in `gskK g`. -/
def gskLv (g : Tm) : Tm := qS (gskH g) (giNatTy (gskH g))
def gskRv (g : Tm) : Tm :=
  tmSub (gskK g) (gskH g) (gskNN (gskH g)) (qS (giNE g) (gskNN (giNE g)))
    (pS (gskH g) (giNatTy (gskH g)))
/-- A term of `g` carried into `gskK g`. -/
def gskUp (g t : Tm) : Tm :=
  gskWk (gskH g) (giNatTy (gskH g)) (gskWk (giNE g) (gskNN (giNE g)) (gskWk g (giNatTy g) t))

/-- `λ l. 0`, the base of both recursions. -/
def gskBaseN (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) (giZero (giNE g))

/-- The substituted head term, over `k`, for the code `t`, the substitution `s` and
the recursion `rr`. -/
def gskSubHdI (k s rr t : Tm) : Tm :=
  gskIfN k (ginOddI k t)
    (giSucc k (ginDblI k (gskPairI k (gskLI k (gskHalfI k t))
      (gskApN k rr (gskRI k (gskHalfI k t))))))
    (gskIfN k (giIsZeroI k (ginDropI k s (gskHalfI k t))) (ginDblI k (gskHalfI k t))
      (ginNthI k s (gskHalfI k t)))

/-- The body of the step of substitution. -/
def gskSubBody (k s rr l : Tm) : Tm :=
  gskIfN k (giIsZeroI k l) (giZero k)
    (giSucc k (gskPairI k (gskSubHdI k s rr (ginHdI k l)) (gskApN k rr (ginTlI k l))))

def gskSubStep (g s : Tm) : Tm :=
  Examples.TT.lamTm (gskH g) (giNatTy (gskH g)) (giNatTy (gskK g))
    (gskSubBody (gskK g) (gskUp g s) (gskRv g) (gskLv g))

/-- **Substitution in a coded list** with fuel `succ l`, applied to `l`. -/
def gskSubLcI (g s l : Tm) : Tm :=
  gskApN g (giRec g (gskNN (giNE g)) (gskBaseN g) (gskSubStep g s) (giSucc g l)) l
def gskSubTI (g s t : Tm) : Tm := ginHdI g (gskSubLcI g s (giSucc g (gskPairI g t (giZero g))))
def gskSubSI (g s a : Tm) : Tm := gskPairI g (gskLI g a) (gskSubLcI g s (gskRI g a))

/-- The body of the step of appending `a`. -/
def gskAppBody (k a rr l : Tm) : Tm :=
  gskIfN k (giIsZeroI k l) (giSucc k (gskPairI k a (giZero k)))
    (giSucc k (gskPairI k (ginHdI k l) (gskApN k rr (ginTlI k l))))

def gskAppStep (g a : Tm) : Tm :=
  Examples.TT.lamTm (gskH g) (giNatTy (gskH g)) (giNatTy (gskK g))
    (gskAppBody (gskK g) (gskUp g a) (gskRv g) (gskLv g))

/-- **Appending** `a` to a coded list `l`, with fuel `succ l`. -/
def gskAppI (g l a : Tm) : Tm :=
  gskApN g (giRec g (gskNN (giNE g)) (gskBaseN g) (gskAppStep g a) (giSucc g l)) l

/-! ## The algebra of terms -/

/-- **The terms of `giPres` over `h` as an algebra**: the step of the checker over it
is a term. -/
def gskAlgT (h : Tm) : GskAlg where
  N := Tm
  B := Tm
  eq := ginEqI h
  isZ := giIsZeroI h
  l := gskLI h
  r := gskRI h
  pair := gskPairI h
  hd := ginHdI h
  tl := ginTlI h
  drop := ginDropI h
  nth := ginNthI h
  odd := ginOddI h
  half := gskHalfI h
  num := giNum h
  subS := gskSubSI h
  subT := gskSubTI h
  app := gskAppI h
  ite := gskIfB h
  ff := Examples.TT.falseTm h

/-! ## The checker -/

/-- `λ x. false`, the checker with no fuel. -/
def gskChkBase (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (Examples.TT.boolTy (giNE g)) (Examples.TT.falseTm (giNE g))

/-- The previous checker `r`, weakened to the body of the step (as `ginEqRec`). -/
def gskChkR (g : Tm) : Tm :=
  tmSub (ginEK g) (ginEH g) (ginNB (ginEH g)) (ginER g) (pS (ginEH g) (giNatTy (ginEH g)))
/-- The presentation carried into the body of the step. -/
def gskChkP (g p : Tm) : Tm :=
  gskWk (ginEH g) (giNatTy (ginEH g)) (gskWk (giNE g) (ginNB (giNE g)) (gskWk g (giNatTy g) p))

/-- The body of the step: the step of the checker on the variable `x`. -/
def gskChkBody (g p : Tm) : Tm :=
  gskStepA (gskAlgT (ginEK g)) (gskChkP g p) (gskApB (ginEK g) (gskChkR g)) (ginEB g)

def gskChkStep (g p : Tm) : Tm :=
  Examples.TT.lamTm (ginEH g) (giNatTy (ginEH g)) (Examples.TT.boolTy (ginEK g)) (gskChkBody g p)

/-- **The checker with fuel `n`** on the presentation `p`: a function `Π ℕ Bool` of the
problem. -/
def gskChkI (g n p : Tm) : Tm := giRec g (ginNB (giNE g)) (gskChkBase g) (gskChkStep g p) n

/-- **The closed checker** `λ n p x. chk n p · x : Π ℕ (Π ℕ (Π ℕ Bool))`. -/
def gskChkF : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 ginNNB2
    (Examples.TT.lamTm giG1 giN1 ginNNB3
      (Examples.TT.lamTm giG2 ginN2 (Examples.TT.boolTy ginG3)
        (gskApB ginG3 (gskChkI ginG3 ginV3a ginV3b) ginV3c)))

end Gat
end TreeCalculus
