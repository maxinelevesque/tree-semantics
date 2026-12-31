/-
# The variable rule, sound inside the theory

`GatSelfCheck` wrote the variable rule of `check` as a term of `giPres`,
`varOK c i a = if isZero (drop c i) then false else eq (nth c i) a` (the
body of the closed function `ginVarF`), and showed in the set model that on
quoted codes it is the test `check` makes at a variable node. Here its
soundness is a theorem **inside** `giPres`, as two closed derivable typing
judgements over the same three variables `c i a` of `◇.ℕ.ℕ.ℕ` as `ginVarF`:

  **`◇ ⊢ … : Π (c i a : ℕ). Id Bool (varOK c i a) true → Id ℕ (nth c i) a`**
  (`gseVarSound_typed`)

  **`◇ ⊢ … : Π (c i a : ℕ). Id Bool (varOK c i a) true → Id Bool (isZero (drop c i)) false`**
  (`gseVarRange_typed`)

that is: if the internal variable test answers `true` on a coded context `c`,
an index `i` and a coded sort `a`, then the `i`-th tail of `c` is not empty
and the `i`-th entry of `c` *is* `a`, as an identity in the theory. On codes
of contexts these are the two halves of `Γ[i] = A` (`ginDrop_code_eq_zero`,
`ginNth_code`).

The proof is a dependent `if` on the boolean `isZero (drop c i)`, with the
motive `C y = Id Bool (if y then false else eq (nth c i) a) true → …` over
`X.Bool`; `C[⟨isZero (drop c i)⟩]` is the statement, since `varOK` *is* that
`if`. In the branch `true` the hypothesis computes to `Id Bool false true`
and ex falso (`gseExN`) or `gseFlip` concludes; in the branch `false` it
computes to `Id Bool (eq (nth c i) a) true` and the decision property of
`GatSelfEqDec` concludes (`gseDecRec` applied to `nth c i` and `a`), or the
conclusion `Id Bool false false` is `refl`.

* `gseVIf`, `gseVarC`, `gseVarR`, `gseVarF`, `gseVarRF`   the motives and statements
* `gseVIfAt`, `gseVarCAt`, `gseVarRAt`   the motives at a boolean
* **`gseT_varSound`**, **`gseT_varRange`**   over any context and all terms `c i a : ℕ`
* **`gseVarSound_typed`**, **`gseVarRange_typed`**, `gseVarSound_check`   the closed theorems

**Roadmap.** With reflexivity, symmetry, transitivity and the decision
property of `eq` (`GatSelfSubRefl`, `GatSelfEqSym`, `GatSelfEqDec`), the
variable rule sound (here) and pairing a left inverse of unpairing
(`GatSelfEqPair`), what remains for the whole `check` as a term of `giPres`
with derivable correctness is, in order: (1) the other half of decoding,
`unpair ⟨a, b⟩ = (a, b)`, and with it `nth` and `drop` correct on coded lists
(since done in `GatSelfDecPair`, `GatSelfDecList`, by an induction along
diagonals with the position carried as a hypothesis, without internal order
or subtraction; numeral codes are not yet related to `cons`); (2) decoding of terms and sorts (parity and halving
inside the theory, with their laws); (3) substitution on codes as an internal
function, whose recursion is on the structure of a code and so has to be
written as a `natrec` with fuel (codes are not structurally smaller under
`pred`), with its laws; (4) the checker itself as `chk : ℕ → ℕ → ℕ → Bool`
on codes of a presentation, a judgement and a derivation, again with fuel,
and its agreement with `check`: on each closed instance it computes (in
principle; the unary numerals of codes grow doubly exponentially), but the
uniform statement is not proved; it could come from canonicity or
normalization for `giPres`, or from a simulation (representability) induction
on numeral codes with suitable fuel. Löb's theorem about the theory's own provability would then need
`Prov x = Σ (d : ℕ). Id Bool (chk ⌜giPres⌝ x d) true` and the three
derivability conditions as internal theorems: the first follows from
computation of `chk` on numerals, the second (modus ponens on codes) from the
application case of `chk`, and the third, `Prov x → Prov ⌜Prov x⌝`, is
formalized first-condition reasoning inside the theory, the large step; and
a diagonal lemma, which needs the quotation of numerals and substitution on
codes from (3). The graded form would bound the fuel of `chk` by the grade of
the box of `GatBox`.

Not proved here. Completeness (that `varOK` answers `true` when the entry
is there) inside the theory (`GatSelfDecVar` proves it), and the link from these internal statements back
to `check` on syntax: on quoted codes that link goes through the coding
lemmas in Lean (`ginVarN_code`), not through the theory, which has no
internal notion of a derivable judgement. The statement is about the body
`varOK c i a` of `ginVarF`, not about `ginVarF` applied (three β-steps and
substitution through `drop` and `nth`, whose `natrec` into `Σ ℕ ℕ` has no
substitution lemma here).
-/
import TreeCalculus.GatSelfEqDec

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `if q then false else E[p] : Bool` over `X.Bool`. -/
def gseVIf (X E : Tm) : Tm :=
  Examples.TT.ifTm (Examples.TT.boolE X) (ginBo (Examples.TT.boolE (Examples.TT.boolE X)))
    (ginFf (Examples.TT.boolE X)) (gseWkB X (ginBo X) E) (qS X (ginBo X))

/-- The motive `Id Bool (if y then false else E) true → Id ℕ N a` over `X.Bool`. -/
def gseVarC (X E N a : Tm) : Tm :=
  gseArr (Examples.TT.boolE X)
    (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (gseVIf X E) (ginTt (Examples.TT.boolE X)))
    (gseIdN (Examples.TT.boolE X) (gseWkN X (ginBo X) N) (gseWkN X (ginBo X) a))
/-- The motive `Id Bool (if y then false else E) true → Id Bool y false` over `X.Bool`. -/
def gseVarR (X E : Tm) : Tm :=
  gseArr (Examples.TT.boolE X)
    (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (gseVIf X E) (ginTt (Examples.TT.boolE X)))
    (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (qS X (ginBo X)) (ginFf (Examples.TT.boolE X)))

/-- **The statements**: `Id Bool (varOK c i a) true → Id ℕ (nth c i) a` and
`… → Id Bool (isZero (drop c i)) false`. -/
def gseVarF (X c i a : Tm) : Tm :=
  gseArr X (giIdTy X (ginBo X) (ginVarOKI X c i a) (ginTt X)) (gseIdN X (ginNthI X c i) a)
def gseVarRF (X c i a : Tm) : Tm :=
  gseArr X (giIdTy X (ginBo X) (ginVarOKI X c i a) (ginTt X))
    (giIdTy X (ginBo X) (giIsZeroI X (ginDropI X c i)) (ginFf X))

/-- `Id Bool false true`, the domain after the branch `true`. -/
def gseFT (X : Tm) : Tm := giIdTy X (ginBo X) (ginFf X) (ginTt X)

/-- The two proofs: a dependent `if` on `isZero (drop c i)`. -/
def gseVarSound (X c i a : Tm) : Tm :=
  Examples.TT.ifTm X (gseVarC X (ginEqI X (ginNthI X c i) a) (ginNthI X c i) a)
    (gseLamA X (gseFT X) (gseIdN X (ginNthI X c i) a)
      (gseExN (ext X (gseFT X)) (gseWkN X (gseFT X) (ginNthI X c i)) (gseWkN X (gseFT X) a) (qS X (gseFT X))))
    (gseApl gseDecF X (ginNthI X c i) (gseDecRec X (ginNthI X c i)) a)
    (giIsZeroI X (ginDropI X c i))
def gseVarRange (X c i a : Tm) : Tm :=
  Examples.TT.ifTm X (gseVarR X (ginEqI X (ginNthI X c i) a))
    (gseLamA X (gseFT X) (giIdTy X (ginBo X) (ginTt X) (ginFf X)) (gseFlip (ext X (gseFT X)) (qS X (gseFT X))))
    (gseLamA X (giIdTy X (ginBo X)
        (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginNthI X c i) a) (ginFf X))
        (ginTt X))
      (giIdTy X (ginBo X) (ginFf X) (ginFf X))
      (giRefl (ext X (giIdTy X (ginBo X)
          (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginNthI X c i) a) (ginFf X))
          (ginTt X)))
        (ginBo (ext X (giIdTy X (ginBo X)
          (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginNthI X c i) a) (ginFf X))
          (ginTt X))))
        (ginFf (ext X (giIdTy X (ginBo X)
          (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginNthI X c i) a) (ginFf X))
          (ginTt X))))))
    (giIsZeroI X (ginDropI X c i))

section
variable {X E N a c i u : Tm}

/-- `true[σ] = true` (axiom 52). -/
theorem gseTrueSub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (ginBo d) (ginTt d) s) (ginTt g) (TmS g (ginBo g)) :=
  Derivable.ax (k := 52) (Δ := [Con, Con, Sub (v 0) (v 1)])
    (l := tmSub (v 0) (v 1) (Examples.TT.boolTy (v 1)) (Examples.TT.trueTm (v 1)) (v 2))
    (r := Examples.TT.trueTm (v 0)) (A := TmS (v 0) (Examples.TT.boolTy (v 0))) (σ := [g, d, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseT_vif (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) :
    GinT (gseVIf X E) (TmS (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X))) :=
  ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub (ginT_ext hX (ginT_bool hX))
    (ginT_false (ginT_ext hX (ginT_bool hX))) (gseT_wkB hX (ginT_bool hX) hE) (ginT_qB hX)

/-- `(if q then false else E[p])[⟨u⟩] = if u then false else E`. -/
theorem gseVIfAt (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hu : GinT u (TmS X (ginBo X))) :
    GinE (tmSub X (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (gseVIf X E) (Examples.TT.sgB X u))
      (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E u) (TmS X (ginBo X)) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  exact (gslS_ifSub hX hXB hs (ginT_false hXB) (gseT_wkB hX hB hE) (ginT_qB hX)).trans
    (gslCongIf hX (gslS_falseSub hX hXB hs) (gseS_wkSgB hX hB hE hu) (gseS_qB hX hu)
      (gslT_subB hX hXB hs (ginT_qB hX)))

/-- The domain of both motives at `⟨u⟩`. -/
theorem gseVDomAt (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hu : GinT u (TmS X (ginBo X))) :
    GinE (tySub X (Examples.TT.boolE X)
        (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (gseVIf X E) (ginTt (Examples.TT.boolE X)))
        (Examples.TT.sgB X u))
      (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E u) (ginTt X)) (Ty X) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  exact (gslS_idSubBT hX hXB hs (gseT_vif hX hE)).trans
    (ginCongId hX hB (gseVIfAt hX hE hu) (.refl (ginT_true hX)))

theorem gseT_varC (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hN : GinT N (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) : GinT (gseVarC X E N a) (Ty (Examples.TT.boolE X)) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  exact gseT_arr hXB (ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB))
    (gseIdN_fam.ty hXB (gseT_wkN hX hB hN) (gseT_wkN hX hB ha))

/-- `C[⟨u⟩] = (Id Bool (if u then false else E) true → Id ℕ N a)`. -/
theorem gseVarCAt (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hN : GinT N (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) (hu : GinT u (TmS X (ginBo X))) :
    GinE (tySub X (Examples.TT.boolE X) (gseVarC X E N a) (Examples.TT.sgB X u))
      (gseArr X (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E u) (ginTt X))
        (gseIdN X N a)) (Ty X) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  have hN' := gseT_wkN hX hB hN
  have ha' := gseT_wkN hX hB ha
  exact (gseS_arrSub hX hXB hs (ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB))
      (gseIdN_fam.ty hXB hN' ha')).trans
    (gseCongArr hX (gseVDomAt hX hE hu)
      ((gseIdN_fam.sub hX hXB hs hN' ha').trans
        (gseIdN_fam.cong hX (gslT_subN hX hXB hs hN') (gslT_subN hX hXB hs ha')
          (gseS_wkSgN hX hB hN hu) (gseS_wkSgN hX hB ha hu))))

theorem gseT_varR (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) :
    GinT (gseVarR X E) (Ty (Examples.TT.boolE X)) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  exact gseT_arr hXB (ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB))
    (ginT_id hXB (ginT_bool hXB) (ginT_qB hX) (ginT_false hXB))

/-- `R[⟨u⟩] = (Id Bool (if u then false else E) true → Id Bool u false)`. -/
theorem gseVarRAt (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hu : GinT u (TmS X (ginBo X))) :
    GinE (tySub X (Examples.TT.boolE X) (gseVarR X E) (Examples.TT.sgB X u))
      (gseArr X (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E u) (ginTt X))
        (giIdTy X (ginBo X) u (ginFf X))) (Ty X) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  exact (gseS_arrSub hX hXB hs (ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB))
      (ginT_id hXB (ginT_bool hXB) (ginT_qB hX) (ginT_false hXB))).trans
    (gseCongArr hX (gseVDomAt hX hE hu)
      ((gslS_idSubBF hX hXB hs (ginT_qB hX)).trans
        (ginCongId hX hB (gseS_qB hX hu) (.refl (ginT_false hX)))))

/-- `Id Bool (if true then false else E) true = Id Bool false true`. -/
theorem gseDomTrue (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) :
    GinE (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E (ginTt X)) (ginTt X))
      (gseFT X) (Ty X) :=
  ginCongId hX (ginT_bool hX) (gseS_ifTrueB hX (ginT_false hX) hE) (.refl (ginT_true hX))

/-- The variable of `X.(Id Bool false true)`, at its own type. -/
theorem gseT_qFT (hX : GinT X Con) :
    GinT (qS X (gseFT X)) (TmS (ext X (gseFT X)) (gseFT (ext X (gseFT X)))) := by
  have hFT : GinT (gseFT X) (Ty X) := ginT_id hX (ginT_bool hX) (ginT_false hX) (ginT_true hX)
  have hW := ginT_ext hX hFT
  have hp := ginT_p hX hFT
  exact ginConv hW (ginT_q hX hFT)
    ((gslS_idSubBT hW hX hp (ginT_false hX)).trans
      (ginCongId hW (ginT_bool hW) (gslS_falseSub hW hX hp) (.refl (ginT_true hW))))

/-- **Soundness of the variable rule, over any context**:
`X ⊢ if … : Id Bool (varOK c i a) true → Id ℕ (nth c i) a`. -/
theorem gseT_varSound (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hi : GinT i (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) : GinT (gseVarSound X c i a) (TmS X (gseVarF X c i a)) := by
  have hB := ginT_bool hX
  have hN : GinT (ginNthI X c i) (TmS X (giNatTy X)) := ginT_nth hX hc hi
  have hE : GinT (ginEqI X (ginNthI X c i) a) (TmS X (ginBo X)) := ginT_eq hX hN ha
  have hz : GinT (giIsZeroI X (ginDropI X c i)) (TmS X (ginBo X)) := ginT_isZero hX (ginT_drop hX hc hi)
  have hFT : GinT (gseFT X) (Ty X) := ginT_id hX hB (ginT_false hX) (ginT_true hX)
  have hW := ginT_ext hX hFT
  have hp := ginT_p hX hFT
  -- the branch `true`: ex falso
  have hex := gseT_exN hW (gseT_wkN hX hFT hN) (gseT_wkN hX hFT ha) (gseT_qFT hX)
  have hct0 := gseT_lamA hX hFT (gseIdN_fam.ty hX hN ha)
    (ginConv hW hex (.symm (gseIdN_fam.sub hW hX hp hN ha)))
  have hct := ginConv hX hct0
    (.symm ((gseVarCAt hX hE hN ha (ginT_true hX)).trans
      (gseCongArr hX (gseDomTrue hX hE) (.refl (gseIdN_fam.ty hX hN ha)))))
  -- the branch `false`: the decision property
  have hcf0 := gseApPi gseDecF_fam hX hN (gseDecRec_typed hX hN) ha
  have hcf := ginConv hX hcf0
    (.symm ((gseVarCAt hX hE hN ha (ginT_false hX)).trans
      (gseCongArr hX (ginCongId hX hB (gslS_ifFalse hX (ginT_false hX) hE) (.refl (ginT_true hX)))
        (.refl (gseIdN_fam.ty hX hN ha)))))
  exact ginConv hX (ginT_if hX (gseT_varC hX hE hN ha) hct hcf hz) (gseVarCAt hX hE hN ha hz)

/-- **The index is in range, over any context**:
`X ⊢ if … : Id Bool (varOK c i a) true → Id Bool (isZero (drop c i)) false`. -/
theorem gseT_varRange (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hi : GinT i (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) : GinT (gseVarRange X c i a) (TmS X (gseVarRF X c i a)) := by
  have hB := ginT_bool hX
  have hN : GinT (ginNthI X c i) (TmS X (giNatTy X)) := ginT_nth hX hc hi
  have hE : GinT (ginEqI X (ginNthI X c i) a) (TmS X (ginBo X)) := ginT_eq hX hN ha
  have hz : GinT (giIsZeroI X (ginDropI X c i)) (TmS X (ginBo X)) := ginT_isZero hX (ginT_drop hX hc hi)
  have hFT : GinT (gseFT X) (Ty X) := ginT_id hX hB (ginT_false hX) (ginT_true hX)
  have hW := ginT_ext hX hFT
  have hp := ginT_p hX hFT
  have hTF : GinT (giIdTy X (ginBo X) (ginTt X) (ginFf X)) (Ty X) := ginT_id hX hB (ginT_true hX) (ginT_false hX)
  -- the branch `true`: `Id Bool false true → Id Bool true false`
  have hct0 := gseT_lamA hX hFT hTF
    (ginConv hW (gseT_flip hW (gseT_qFT hX))
      (.symm ((gslS_idSubBF hW hX hp (ginT_true hX)).trans
        (ginCongId hW (ginT_bool hW) (gseTrueSub hW hX hp) (.refl (ginT_false hW))))))
  have hct := ginConv hX hct0
    (.symm ((gseVarRAt hX hE (ginT_true hX)).trans (gseCongArr hX (gseDomTrue hX hE) (.refl hTF))))
  -- the branch `false`: `λ e. refl false`
  have hif := ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hX (ginT_false hX) hE (ginT_false hX)
  have hD : GinT (giIdTy X (ginBo X)
      (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginNthI X c i) a) (ginFf X))
      (ginTt X)) (Ty X) := ginT_id hX hB hif (ginT_true hX)
  have hW' := ginT_ext hX hD
  have hp' := ginT_p hX hD
  have hFF : GinT (giIdTy X (ginBo X) (ginFf X) (ginFf X)) (Ty X) := ginT_id hX hB (ginT_false hX) (ginT_false hX)
  have hcf0 := gseT_lamA hX hD hFF
    (ginConv hW' (ginT_refl hW' (ginT_bool hW') (ginT_false hW'))
      (.symm ((gslS_idSubBF hW' hX hp' (ginT_false hX)).trans
        (ginCongId hW' (ginT_bool hW') (gslS_falseSub hW' hX hp') (.refl (ginT_false hW'))))))
  have hcf := ginConv hX hcf0 (.symm (gseVarRAt hX hE (ginT_false hX)))
  exact ginConv hX (ginT_if hX (gseT_varR hX hE) hct hcf hz) (gseVarRAt hX hE hz)

end

/-! ## The closed theorems -/

/-- `Π (c i a : ℕ). T c i a` over `G`, with the variables of `G.ℕ.ℕ.ℕ`, and its proof by `λ c i a`. -/
def gseAll3 (T : Tm → Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.piTy G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (T (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))
def gseLam3 (T : Tm → Tm → Tm → Tm → Tm) (b : Tm → Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (T (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))
    (Examples.TT.lamTm (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (T (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G)))
      (Examples.TT.lamTm (giNE (giNE G)) (giNatTy (giNE (giNE G))) (T (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))
        (b (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))

theorem gseLam3_typed {G : Tm} {T b : Tm → Tm → Tm → Tm → Tm} (hG : GinT G Con)
    (hT : ∀ {X x y z : Tm}, GinT X Con → GinT x (TmS X (giNatTy X)) → GinT y (TmS X (giNatTy X)) →
      GinT z (TmS X (giNatTy X)) → GinT (T X x y z) (Ty X))
    (hb : ∀ {X x y z : Tm}, GinT X Con → GinT x (TmS X (giNatTy X)) → GinT y (TmS X (giNatTy X)) →
      GinT z (TmS X (giNatTy X)) → GinT (b X x y z) (TmS X (T X x y z))) :
    GinT (gseLam3 T b G) (TmS G (gseAll3 T G)) := by
  have hG1 := ginT_NE hG
  have hG2 := ginT_NE hG1
  have hG3 : GinT (gseG3 G) Con := ginT_NE hG2
  have ha : GinT (gseV3a G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (gseT_WN hG1 (ginT_qN hG))
  have hb' : GinT (gseV3b G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (ginT_qN hG1)
  have hc : GinT (gseV3c G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := ginT_qN hG2
  have hT3 := hT hG3 ha hb' hc
  have hT2 := ginT_pi hG2 (ginT_nat hG2) hT3
  exact ginT_lam hG (ginT_nat hG) (ginT_pi hG1 (ginT_nat hG1) hT2)
    (ginT_lam hG1 (ginT_nat hG1) hT2 (ginT_lam hG2 (ginT_nat hG2) hT3 (hb hG3 ha hb' hc)))

/-- **The variable rule is sound, inside the theory**: `◇ ⊢ λ c i a. if … :
Π (c i a : ℕ). Id Bool (varOK c i a) true → Id ℕ (nth c i) a`. -/
theorem gseVarSound_typed :
    GinT (gseLam3 gseVarF gseVarSound Examples.TT.emp) (TmS Examples.TT.emp (gseAll3 gseVarF Examples.TT.emp)) :=
  gseLam3_typed ginT_emp
    (fun hX hc hi ha => gseT_arr hX (ginT_id hX (ginT_bool hX) (ginT_varOK hX hc hi ha) (ginT_true hX))
      (gseIdN_fam.ty hX (ginT_nth hX hc hi) ha))
    (fun hX hc hi ha => gseT_varSound hX hc hi ha)

/-- **The index of an accepted variable is in range, inside the theory**: `◇ ⊢ λ c i a. if … :
Π (c i a : ℕ). Id Bool (varOK c i a) true → Id Bool (isZero (drop c i)) false`. -/
theorem gseVarRange_typed :
    GinT (gseLam3 gseVarRF gseVarRange Examples.TT.emp) (TmS Examples.TT.emp (gseAll3 gseVarRF Examples.TT.emp)) :=
  gseLam3_typed ginT_emp
    (fun hX hc hi ha => gseT_arr hX (ginT_id hX (ginT_bool hX) (ginT_varOK hX hc hi ha) (ginT_true hX))
      (ginT_id hX (ginT_bool hX) (ginT_isZero hX (ginT_drop hX hc hi)) (ginT_false hX)))
    (fun hX hc hi ha => gseT_varRange hX hc hi ha)

/-- The statement is about the body of `ginVarF`: the same term `varOK c i a`
over the same variables. -/
theorem gseVarF_body : ginVarF = Examples.TT.lamTm Examples.TT.emp giN0 ginNNB2
    (Examples.TT.lamTm giG1 giN1 ginNNB3 (Examples.TT.lamTm giG2 ginN2 (Examples.TT.boolTy ginG3)
      (ginVarOKI (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp) (gseV3b Examples.TT.emp)
        (gseV3c Examples.TT.emp)))) := rfl

theorem gseVarSound_check :
    ∃ d, check giPres (.tm [] (gseLam3 gseVarF gseVarSound Examples.TT.emp)
      (TmS Examples.TT.emp (gseAll3 gseVarF Examples.TT.emp))) d = true :=
  check_complete gseVarSound_typed

end Gat
end TreeCalculus
