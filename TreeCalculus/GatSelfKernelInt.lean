/-
# The checker as a term, stage 5: an internal fact about its decoding

The checker of `GatSelfKernelSyn` decides whether a coded term is a variable or
an operation by parity (`ginOddI`, the algebra's `odd`): variable codes are
`2i`, operation codes `2⟨f, ⌜ts⌝⟩ + 1`. Round 7 proved inside the theory that
operation codes are odd (`ginOdPf_typed`: `Π k. Id Bool true (isOp (2k + 1))`).
Here is the other half, also **inside `giPres`, by induction**:

  **`◇ ⊢ λ k. natrec M (refl true) (J C (refl true) (¬ odd (2m)) h) k
        : Π (k : ℕ). Id Bool true (¬ odd (2k))`**   (`gskVarPar_typed`)

with `M = Id Bool true (¬ odd (2q))`. The base computes (`¬ odd 0 = ¬ false =
true`). In the step, `¬ odd (2m + 2)` computes to `¬ ¬ (¬ odd (2m))`, which is
not the type of the hypothesis `h : Id Bool true (¬ odd (2m))` (`¬ ¬ b` does not
reduce for an open `b`), and is reached by transport along `h` with `J` in the
family `y ↦ Id Bool true (¬ ¬ y)`, the motive of round 7 (`ginJC`, `ginQ5`,
`ginQ6`), reused at `y = ¬ odd (2m)`.

So the checker's first case distinction on a coded term is correct inside the
theory on all codes of both kinds: every `2k` is read as a variable, every
`2k + 1` as an operation, each a closed derivable judgement of `giPres`.

* `gskVId`, `gskVM`, `gskVE`, `gskVH`, `gskVX`, `gskVRec`, `gskVPf`, `gskVTy`   the motive,
                                  the step context, the induction, the proof term and its type
* `gskVIdCong`, **`gskVSub`**, `gskVQ1` … `gskVQ4`   the conversions
* **`gskVarRec_typed`**           `Γ ⊢ natrec … n : Id Bool true (¬ odd (2n))` for every `Γ`, `n`
* **`gskVarPar_typed`**           the closed theorem; `gskVarPar_gx`: a derivation of it is
                                  accepted by the checker tree

**What is internal and what is not.** The theorem above is a derivable judgement
of `giPres`; the Lean lemmas that assemble its derivation are metatheory. All the
correctness of the checker as a whole (`GatSelfKernelModel`) is in the set model.

Not proved here. Round 13 `GatSelfKernelInt2*` proves internal zero/successor
recursion equations and the zero-coded empty-telescope branch equation, but
not positive acceptance by the full closed checker. Still open: monotonicity
in fuel, acceptance of the coded derivation of a rule instance, and bounded
internal soundness (`chk n ⌜P⌝ ⌜J⌝ ⌜d⌝ = true → J` for a decidable class). Each needs
the substitution laws of the step (21 cases, with substitution and appending on
codes, `natrec`s into `Π ℕ ℕ` under liftings) and `unpair ⟨a, b⟩ = (a, b)` used
along `J` at every field access; the laws needed for the parity test exist, those
for halving, the `Π ℕ ℕ` recursions and the step do not. For `giPres`'s own
equations a uniform internal soundness theorem would contradict Gödel's second
incompleteness theorem; a bounded or weaker-fragment form is what could be aimed
at, and is not done.
-/
import TreeCalculus.GatSelfCheckProof
import TreeCalculus.GatSelfKernelModel

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `Id Bool true (¬ odd (2n))` over `g`. -/
def gskVId (g n : Tm) : Tm :=
  giIdTy g (Examples.TT.boolTy g) (Examples.TT.trueTm g) (giNotI g (ginOddI g (ginDblI g n)))
/-- The motive over `Γ.ℕ`. -/
def gskVM (G : Tm) : Tm := gskVId (giNE G) (qS G (giNatTy G))
/-- The step context, the hypothesis, `¬ odd (2m)` for the predecessor `m`. -/
def gskVE (G : Tm) : Tm := ext (giNE G) (gskVM G)
def gskVH (G : Tm) : Tm := qS (giNE G) (gskVM G)
def gskVX (G : Tm) : Tm :=
  giNotI (gskVE G) (ginOddI (gskVE G) (ginDblI (gskVE G) (giPredV G (gskVM G))))
/-- The induction `natrec M (refl true) (J C (refl true) (¬ odd (2m)) h) n`. -/
def gskVRec (G n : Tm) : Tm :=
  giRec G (gskVM G) (giRefl G (Examples.TT.boolTy G) (Examples.TT.trueTm G))
    (ginNotNot (gskVE G) (gskVX G) (gskVH G)) n
/-- **The proof term** and its type `Π (k : ℕ). Id Bool true (¬ odd (2k))`. -/
def gskVPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gskVM G) (gskVRec (giNE G) (qS G (giNatTy G)))
def gskVTy (G : Tm) : Tm := Examples.TT.piTy G (giNatTy G) (gskVM G)

section
variable {G E g d s n x : Tm}

theorem gskT_VId (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) : GinT (gskVId g n) (Ty g) :=
  ginT_id hg (ginT_bool hg) (ginT_true hg) (ginT_not hg (ginT_odd hg (ginT_dbl hg hn)))

theorem gskVIdCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (h : GinE n x (TmS g (giNatTy g))) : GinE (gskVId g n) (gskVId g x) (Ty g) :=
  ginCongId hg (ginT_bool hg) (.refl (ginT_true hg))
    (ginCongNot hg (ginT_odd hg (ginT_dbl hg hn))
      (ginCongOdd hg (ginT_dbl hg hn) (ginCongDbl hg hn h)))

/-- **`(Id Bool true (¬ odd (2n)))[σ] = Id Bool true (¬ odd (2 n[σ]))`.** -/
theorem gskVSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tySub g d (gskVId d n) s) (gskVId g (tmSub g d (giNatTy d) n s)) (Ty g) := by
  have hdb := ginT_dbl hd hn
  have hod := ginT_odd hd hdb
  have hsubN : ∀ {t : Tm}, GinT t (TmS d (giNatTy d)) →
      GinT (tmSub g d (giNatTy d) t s) (TmS g (giNatTy g)) := fun ht =>
    ginConv hg (ginT_tmSub hg hd (ginT_nat hd) ht hs) (ginNatSub hg hd hs)
  have hsubB : ∀ {t : Tm}, GinT t (TmS d (Examples.TT.boolTy d)) →
      GinT (tmSub g d (Examples.TT.boolTy d) t s) (TmS g (Examples.TT.boolTy g)) := fun ht =>
    ginConv hg (ginT_tmSub hg hd (ginT_bool hd) ht hs) (ginBoolSub hg hd hs)
  have e1 := ginS_dblSub hg hd hs hn
  have e2 := Derivable.trans (ginS_oddSub hg hd hs hdb) (ginCongOdd hg (hsubN hdb) e1)
  have e3 := Derivable.trans (ginS_notSub hg hd hs hod) (ginCongNot hg (hsubB hod) e2)
  exact .trans (ginS_idSubB hg hd hs (ginT_not hd hod))
    (ginCongId hg (ginT_bool hg) (.refl (ginT_true hg)) e3)

/-- `M[⟨n⟩] = Id Bool true (¬ odd (2n))`. -/
theorem gskVQ2 (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinE (giRecTyN G (gskVM G) n) (gskVId G n) (Ty G) := by
  have hGN := ginT_NE hG
  have hsg := ginT_sgN hG hn
  exact .trans (gskVSub hG hGN hsg (ginT_qN hG))
    (gskVIdCong hG (ginConv hG (ginT_tmSub hG hGN (ginT_nat hGN) (ginT_qN hG) hsg)
      (ginNatSub hG hGN hsg)) (ginS_qN hG hn))

/-- `M[⟨0⟩] = Id Bool true true`: `¬ odd (2·0)` computes to `true`. -/
theorem gskVQ1 (hG : GinT G Con) :
    GinE (giRecTyZ G (gskVM G))
      (giIdTy G (Examples.TT.boolTy G) (Examples.TT.trueTm G) (Examples.TT.trueTm G)) (Ty G) := by
  have h0 := ginT_zero hG
  have a1 := ginCongNot hG (ginT_odd hG (ginT_dbl hG h0))
    (ginCongOdd hG (ginT_dbl hG h0) (ginS_dblZero hG))
  have a2 := ginCongNot hG (ginT_odd hG h0) (ginS_oddZero hG)
  exact .trans (gskVQ2 hG h0) (ginCongId hG (ginT_bool hG) (.refl (ginT_true hG))
    (.trans a1 (.trans a2 (ginS_notF hG))))

theorem gskT_VM (hG : GinT G Con) : GinT (gskVM G) (Ty (giNE G)) :=
  gskT_VId (ginT_NE hG) (ginT_qN hG)

/-- `M[p] = Id Bool true (¬ odd (2m))`: the type of the hypothesis. -/
theorem gskVQ4 (hG : GinT G Con) :
    GinE (tySub (gskVE G) (giNE G) (gskVM G) (pS (giNE G) (gskVM G)))
      (giIdTy (gskVE G) (Examples.TT.boolTy (gskVE G)) (Examples.TT.trueTm (gskVE G)) (gskVX G))
      (Ty (gskVE G)) := by
  have hGN := ginT_NE hG
  have hM := gskT_VM hG
  exact gskVSub (ginT_ext hGN hM) hGN (ginT_p hGN hM) (ginT_qN hG)

/-- `M[⇑] = Id Bool true (¬ ¬ (¬ odd (2m)))`: `odd (2m + 2)` computes two steps. -/
theorem gskVQ3 (hG : GinT G Con) :
    GinE (giRecTyS G (gskVM G))
      (giIdTy (gskVE G) (Examples.TT.boolTy (gskVE G)) (Examples.TT.trueTm (gskVE G))
        (giNotI (gskVE G) (giNotI (gskVE G) (gskVX G)))) (Ty (gskVE G)) := by
  have hGN := ginT_NE hG
  have hM := gskT_VM hG
  have hE : GinT (gskVE G) Con := ginT_ext hGN hM
  have hst := ginT_stepS hG hM
  have hm := ginT_predV hG hM
  have hdm := ginT_dbl hE hm
  have hxs : GinT (tmSub (gskVE G) (giNE G) (giNatTy (giNE G)) (qS G (giNatTy G)) (giStepS G (gskVM G)))
      (TmS (gskVE G) (giNatTy (gskVE G))) :=
    ginConv hE (ginT_tmSub hE hGN (ginT_nat hGN) (ginT_qN hG) hst) (ginNatSub hE hGN hst)
  have b1 := ginCongNot hE (ginT_odd hE (ginT_dbl hE (ginT_succ hE hm)))
    (ginCongOdd hE (ginT_dbl hE (ginT_succ hE hm)) (ginS_dblSucc hE hm))
  have b2 := ginCongNot hE (ginT_odd hE (ginT_succ hE (ginT_succ hE hdm)))
    (ginS_oddSucc hE (ginT_succ hE hdm))
  have b3 := ginCongNot hE (ginT_not hE (ginT_odd hE (ginT_succ hE hdm)))
    (ginCongNot hE (ginT_odd hE (ginT_succ hE hdm)) (ginS_oddSucc hE hdm))
  exact .trans (gskVSub hE hGN hst (ginT_qN hG))
    (.trans (gskVIdCong hE hxs (ginS_qStep hG hM))
      (ginCongId hE (ginT_bool hE) (.refl (ginT_true hE)) (.trans b1 (.trans b2 b3))))

/-- **The induction, over any context**:
`Γ ⊢ natrec M (refl true) (J …) n : Id Bool true (¬ odd (2n))`. -/
theorem gskVarRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gskVRec G n) (TmS G (gskVId G n)) := by
  have hGN := ginT_NE hG
  have hM := gskT_VM hG
  have hE : GinT (gskVE G) Con := ginT_ext hGN hM
  have hB := ginT_bool hE
  have hT := ginT_true hE
  have hX : GinT (gskVX G) (TmS (gskVE G) (Examples.TT.boolTy (gskVE G))) :=
    ginT_not hE (ginT_odd hE (ginT_dbl hE (ginT_predV hG hM)))
  have hH : GinT (gskVH G) (TmS (gskVE G) (giIdTy (gskVE G) (Examples.TT.boolTy (gskVE G))
      (Examples.TT.trueTm (gskVE G)) (gskVX G))) :=
    ginConv hE (ginT_q hGN hM) (gskVQ4 hG)
  have hd := ginConv hE (ginT_refl hE hB hT) (.symm (ginQ5 hE))
  have hJ := ginT_J hE hB hT (ginT_JC hE) hd hX hH
  have hstep : GinT (ginNotNot (gskVE G) (gskVX G) (gskVH G))
      (TmS (gskVE G) (giRecTyS G (gskVM G))) :=
    ginConv hE (ginConv hE hJ (ginQ6 hE hX hH)) (.symm (gskVQ3 hG))
  have hz : GinT (giRefl G (Examples.TT.boolTy G) (Examples.TT.trueTm G))
      (TmS G (giRecTyZ G (gskVM G))) :=
    ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_true hG)) (.symm (gskVQ1 hG))
  exact ginConv hG (ginT_rec hG hM hz hstep hn) (gskVQ2 hG hn)

end

/-- **An internal theorem about the checker's decoding**:
`◇ ⊢ λ k. natrec … : Π (k : ℕ). Id Bool true (¬ odd (2k))`. -/
theorem gskVarPar_typed :
    GinT (gskVPf Examples.TT.emp) (TmS Examples.TT.emp (gskVTy Examples.TT.emp)) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (gskT_VM ginT_emp)
    (gskVarRec_typed (ginT_NE ginT_emp) (ginT_qN ginT_emp))

/-- A derivation of it is accepted by the checker tree. -/
theorem gskVarPar_gx : ∃ d, Tree.Eval gxCheckT
    (gtEnc giPres (.tm [] (gskVPf Examples.TT.emp) (TmS Examples.TT.emp (gskVTy Examples.TT.emp))) d)
    Tree.tt :=
  gxCheckT_complete gskVarPar_typed

end Gat
end TreeCalculus
