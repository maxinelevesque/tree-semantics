/-
# Decoding inside the theory: the variable rule, complete

`GatSelfEqVar` proved inside `giPres` that the variable rule
`varOK c i a = if isZero (drop c i) then false else eq (nth c i) a` (the body of
`ginVarF`) is sound: if it answers `true`, the `i`-th tail of `c` is non-empty
and its head is `a`. Here is the converse, and the recursive description of
`varOK` on coded contexts built with `cons`, each one closed derivable
judgement of `giPres`:

* **completeness** (`gsiVC_typed`):
  `◇ ⊢ … : Π (c i a : ℕ). Id ℕ (nth c i) a → Id Bool (isZero (drop c i)) false →
  Id Bool (varOK c i a) true`;
* **on the empty context** (`gsiVNil_typed`): `Π (i a : ℕ). Id Bool (varOK 0 i a) false`;
* **at the head** (`gsiVHd_typed`): `Π (x l : ℕ). Id Bool (varOK (cons x l) 0 x) true`;
* **under a `cons`** (`gsiVTl_typed`):
  `Π (x l i a : ℕ). Id Bool (varOK (cons x l) (succ i) a) (varOK l i a)`.

The last three are the defining equations of `ginVarB Γ i A` (`Γ[i]` exists
and is `A`) read on codes, so with the soundness of `GatSelfEqVar` the theory
proves of `varOK`, on every context built by `cons`, what `ginVarN_code` says of
the Lean test. Completeness is a dependent `if` on `isZero (drop c i)` with the
motive `C y = Id ℕ (nth c i) a → Id Bool y false → Id Bool (if y then false else eq (nth c i) a) true`:
in the branch `true` the second hypothesis is `Id Bool true false`, and `J`
along it in `y ↦ Id Bool y true` turns `refl true` into `Id Bool false true`,
the goal (`gsiT_flipT`); in the branch `false` the goal computes to
`Id Bool (eq (nth c i) a) true`, the converse of the decision property
(`gseT_cmpBody`) applied to the first hypothesis. The equations on `cons` and
`0` come from `GatSelfDecList`: `varOK c i a` is `V (drop c i)` for
`V z = if isZero z then false else eq (head z) a` (`gsiVQ`, `gsiAtVQ`), so
`J` along `drop (cons x l) (succ i) = drop l i` and `drop 0 i = 0`
transports it (`gsiT_trB2`, `gseT_trB`); at the head, `drop (cons x l) 0`
computes to `cons x l`, which is not zero, and `nth (cons x l) 0 = x`.

* `gsiVCM`, `gsiVCMAt`, `gsiFlipT`, `gsiT_flipT`, `gsiVCT`, `gsiVCFl`, **`gsiT_VCIf`**
                                  the dependent `if`
* `gsiVCF`, `gsiVCBody`, **`gsiT_VCBody`**, **`gsiVC_typed`**   completeness
* `gsiVQ`, `gsiT_VQ`, **`gsiAtVQ`**   `varOK` as a function of `drop c i`
* `gsiVNilF`, `gsiVNilBody`, `gsiVHdF`, `gsiVHdBody`, `gsiVTlF`, `gsiVTlBody`, and
  **`gsiVNil_typed`**, **`gsiVHd_typed`**, **`gsiVTl_typed`**   the equations on codes
* `gsiVC_check`                   `check` accepts a derivation of the completeness theorem

**Roadmap** (updating `GatSelfEqVar`'s). Done, inside the theory: the code
equality is reflexive, symmetric, transitive and decides `Id ℕ`
(`GatSelfSubRefl`, `GatSelfEqSym`, `GatSelfEqDec`); pairing and unpairing are
inverse both ways (`GatSelfEqPair`, `GatSelfDecPair`); `drop` and `nth` satisfy
the defining equations of dropping and lookup on lists built with `cons`
(`GatSelfDecList`); the variable rule is sound (`GatSelfEqVar`) and complete,
with its recursive description on `cons` (here). What remains for `check` as
an internal term `chk` with derivable correctness, in order:
(1) **numerals and `cons`**: the numeral of a code (`succⁿ 0`) is
judgementally the `cons`-term of its entries (a computation, true on each
closed instance but not derived, and the numerals are doubly exponential in
the depth); without it the internal statements apply to `cons`-terms, not to
the quoted codes `ginQuoteCtx Γ` that `ginVar_check_iff` uses;
(2) **the closed functions**: the statements are about the bodies `varOK`,
`nth`, `drop` applied to terms, not about `ginVarF · c · i · a` under binders
(for closed arguments this is done in `GatSelfDecBridge`, one judgement per
triple; under binders it needs the weakening of the closed function);
(3) **decoding of terms and sorts**: parity and halving inside the theory
(`var i ↦ 2i`, `op f ts ↦ 2⟨f, ⌜ts⌝⟩ + 1`), with the laws `half (2n) = n`,
`half (2n + 1) = n`, `odd (2n + 1) = true`, by inductions like the ones here;
(4) **substitution on codes** as an internal function, a `natrec` with fuel on
the code (codes are not structurally smaller under `pred`), with its laws;
(5) **the checker** `chk : ℕ → ℕ → ℕ → Bool` on codes of a presentation, a
judgement and a derivation, with fuel, and its agreement with `check`: each
closed instance computes, but the uniform statement needs canonicity or
normalization for `giPres`, or a simulation induction on codes; the variable
case of that induction is what this module and its two predecessors provide.
Löb's theorem about the theory's own provability then needs
`Prov x = Σ (d : ℕ). Id Bool (chk ⌜giPres⌝ x d) true`, the three derivability
conditions as internal theorems (the third, `Prov x → Prov ⌜Prov x⌝`, is the
large step), and a diagonal lemma (quotation of numerals and (4)).

Not proved here. Completeness on quoted numerals of codes (see (1)); the
statements with the closed function `ginVarF` applied under binders (see (2)); anything
about operation nodes or conversions of `check`.
-/
import TreeCalculus.GatSelfDecList

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The dependent `if` -/

/-- The motive `Id ℕ N[p] a[p] → Id Bool q false → Id Bool (if q then false else E[p]) true`
over `X.Bool`. -/
def gsiVCM (X E N a : Tm) : Tm :=
  gseArr (Examples.TT.boolE X) (gseIdN (Examples.TT.boolE X) (gseWkN X (ginBo X) N) (gseWkN X (ginBo X) a))
    (gseArr (Examples.TT.boolE X)
      (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (qS X (ginBo X)) (ginFf (Examples.TT.boolE X)))
      (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (gseVIf X E) (ginTt (Examples.TT.boolE X))))

/-- `J` along `e : Id Bool true false` in `y ↦ Id Bool y true`: `Id Bool false true`. -/
def gsiFlipT (X e : Tm) : Tm :=
  gseTrB X (ginBo X) (ginTt X) (qS X (ginBo X)) true (giRefl X (ginBo X) (ginTt X)) (ginFf X) e

/-- `Id Bool true false` and `Id Bool false false` over `X`. -/
def gsiTF (X : Tm) : Tm := giIdTy X (ginBo X) (ginTt X) (ginFf X)
def gsiFF (X : Tm) : Tm := giIdTy X (ginBo X) (ginFf X) (ginFf X)

/-- The branch `true`: `λ e₁ e₂. flip e₂`. -/
def gsiVCT (X N a : Tm) : Tm :=
  let D := gseIdN X N a
  let X1 := ext X D
  gseLamA X D (gseArr X (gsiTF X) (gseFT X))
    (gseLamA X1 (gsiTF X1) (gseFT X1) (gsiFlipT (ext X1 (gsiTF X1)) (qS X1 (gsiTF X1))))

/-- The branch `false`: `λ e₁ e₂. cmp e₁`. -/
def gsiVCFl (X N a : Tm) : Tm :=
  let D := gseIdN X N a
  let X1 := ext X D
  let N1 := gseWkN X D N
  let a1 := gseWkN X D a
  gseLamA X D (gseArr X (gsiFF X) (gseEqT X N a))
    (gseLamA X1 (gsiFF X1) (gseEqT X1 N1 a1)
      (gseWk X1 (gsiFF X1) (gseEqT X1 N1 a1) (gseCmpBody X1 N1 a1 (qS X D))))

/-- The `if`. -/
def gsiVCIf (X N a b : Tm) : Tm :=
  Examples.TT.ifTm X (gsiVCM X (ginEqI X N a) N a) (gsiVCT X N a) (gsiVCFl X N a) b

section
variable {X E N a u b e : Tm}

theorem gsiT_flipT (hX : GinT X Con) (he : GinT e (TmS X (gsiTF X))) :
    GinT (gsiFlipT X e) (TmS X (gseFT X)) := by
  have hB := ginT_bool hX
  have hq := ginT_qB hX
  have hd : GinT (giRefl X (ginBo X) (ginTt X))
      (TmS X (giIdTy X (ginBo X) (gseAtB X (ginBo X) (qS X (ginBo X)) (ginTt X)) (ginBLit X true))) :=
    ginConv hX (ginT_refl hX hB (ginT_true hX))
      (ginCongId hX hB (.symm (gseS_qB hX (ginT_true hX))) (.refl (ginT_true hX)))
  exact ginConv hX (gseT_trB hX hB (ginT_true hX) hq true hd (ginT_false hX) he)
    (ginCongId hX hB (gseS_qB hX (ginT_false hX)) (.refl (ginT_true hX)))

theorem gsiT_TF (hX : GinT X Con) : GinT (gsiTF X) (Ty X) :=
  ginT_id hX (ginT_bool hX) (ginT_true hX) (ginT_false hX)

theorem gsiT_FF (hX : GinT X Con) : GinT (gsiFF X) (Ty X) :=
  ginT_id hX (ginT_bool hX) (ginT_false hX) (ginT_false hX)

theorem gsiT_FT (hX : GinT X Con) : GinT (gseFT X) (Ty X) :=
  ginT_id hX (ginT_bool hX) (ginT_false hX) (ginT_true hX)

/-- Weakening the literal identity types. -/
theorem gsiTFSub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (gsiTF d) s) (gsiTF g) (Ty g) :=
  (gslS_idSubBF hg hd hs (ginT_true hd)).trans (ginCongId hg (ginT_bool hg) (gseTrueSub hg hd hs) (.refl (ginT_false hg)))

theorem gsiFFSub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (gsiFF d) s) (gsiFF g) (Ty g) :=
  (gslS_idSubBF hg hd hs (ginT_false hd)).trans
    (ginCongId hg (ginT_bool hg) (gslS_falseSub hg hd hs) (.refl (ginT_false hg)))

theorem gsiFTSub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (gseFT d) s) (gseFT g) (Ty g) :=
  (gslS_idSubBT hg hd hs (ginT_false hd)).trans
    (ginCongId hg (ginT_bool hg) (gslS_falseSub hg hd hs) (.refl (ginT_true hg)))

/-- `C[⟨u⟩] = (Id ℕ N a → Id Bool u false → Id Bool (if u then false else E) true)`. -/
theorem gsiVCMAt (hX : GinT X Con) (hE : GinT E (TmS X (ginBo X))) (hN : GinT N (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) (hu : GinT u (TmS X (ginBo X))) :
    GinE (tySub X (Examples.TT.boolE X) (gsiVCM X E N a) (Examples.TT.sgB X u))
      (gseArr X (gseIdN X N a) (gseArr X (giIdTy X (ginBo X) u (ginFf X))
        (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) E u) (ginTt X)))) (Ty X) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  have hN' := gseT_wkN hX hB hN
  have ha' := gseT_wkN hX hB ha
  have hD1 := gseIdN_fam.ty hXB hN' ha'
  have hD2 : GinT (giIdTy (Examples.TT.boolE X) (ginBo (Examples.TT.boolE X)) (qS X (ginBo X))
      (ginFf (Examples.TT.boolE X))) (Ty (Examples.TT.boolE X)) :=
    ginT_id hXB (ginT_bool hXB) (ginT_qB hX) (ginT_false hXB)
  have hD3 := ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB)
  have eD1 := (gseIdN_fam.sub hX hXB hs hN' ha').trans
    (gseIdN_fam.cong hX (gslT_subN hX hXB hs hN') (gslT_subN hX hXB hs ha')
      (gseS_wkSgN hX hB hN hu) (gseS_wkSgN hX hB ha hu))
  have eD2 := (gslS_idSubBF hX hXB hs (ginT_qB hX)).trans
    (ginCongId hX hB (gseS_qB hX hu) (.refl (ginT_false hX)))
  exact (gseS_arrSub hX hXB hs hD1 (gseT_arr hXB hD2 hD3)).trans
    (gseCongArr hX eD1 ((gseS_arrSub hX hXB hs hD2 hD3).trans (gseCongArr hX eD2 (gseVDomAt hX hE hu))))

theorem gsiT_VCT (hX : GinT X Con) (hN : GinT N (TmS X (giNatTy X))) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gsiVCT X N a) (TmS X (gseArr X (gseIdN X N a) (gseArr X (gsiTF X) (gseFT X)))) := by
  have hD := gseIdN_fam.ty hX hN ha
  have hX1 := ginT_ext hX hD
  have hp := ginT_p hX hD
  have hX2 := ginT_ext hX1 (gsiT_TF hX1)
  have hp1 := ginT_p hX1 (gsiT_TF hX1)
  have he := ginConv hX2 (ginT_q hX1 (gsiT_TF hX1)) (gsiTFSub hX2 hX1 hp1)
  have hin := gseT_lamA hX1 (gsiT_TF hX1) (gsiT_FT hX1)
    (ginConv hX2 (gsiT_flipT hX2 he) (.symm (gsiFTSub hX2 hX1 hp1)))
  exact gseT_lamA hX hD (gseT_arr hX (gsiT_TF hX) (gsiT_FT hX))
    (ginConv hX1 hin (.symm ((gseS_arrSub hX1 hX hp (gsiT_TF hX) (gsiT_FT hX)).trans
      (gseCongArr hX1 (gsiTFSub hX1 hX hp) (gsiFTSub hX1 hX hp)))))

theorem gsiT_VCFl (hX : GinT X Con) (hN : GinT N (TmS X (giNatTy X))) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gsiVCFl X N a) (TmS X (gseArr X (gseIdN X N a) (gseArr X (gsiFF X) (gseEqT X N a)))) := by
  have hD := gseIdN_fam.ty hX hN ha
  have hX1 := ginT_ext hX hD
  have hp := ginT_p hX hD
  have hN1 := gseT_wkN hX hD hN
  have ha1 := gseT_wkN hX hD ha
  have he1 := ginConv hX1 (ginT_q hX hD) (gseIdN_fam.sub hX1 hX hp hN ha)
  have hcmp := gseT_cmpBody hX1 hN1 ha1 he1
  have hEq1 := gseEqT_fam.ty hX1 hN1 ha1
  have hin := gseT_lamA hX1 (gsiT_FF hX1) hEq1 (gseT_wk hX1 (gsiT_FF hX1) hEq1 hcmp)
  exact gseT_lamA hX hD (gseT_arr hX (gsiT_FF hX) (gseEqT_fam.ty hX hN ha))
    (ginConv hX1 hin (.symm ((gseS_arrSub hX1 hX hp (gsiT_FF hX) (gseEqT_fam.ty hX hN ha)).trans
      (gseCongArr hX1 (gsiFFSub hX1 hX hp) (gseEqT_fam.sub hX1 hX hp hN ha)))))

/-- **The dependent `if`, over any context**: for `b : Bool`,
`if b … : Id ℕ N a → Id Bool b false → Id Bool (if b then false else eq N a) true`. -/
theorem gsiT_VCIf (hX : GinT X Con) (hN : GinT N (TmS X (giNatTy X))) (ha : GinT a (TmS X (giNatTy X)))
    (hb : GinT b (TmS X (ginBo X))) :
    GinT (gsiVCIf X N a b)
      (TmS X (gseArr X (gseIdN X N a) (gseArr X (giIdTy X (ginBo X) b (ginFf X))
        (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X N a) b)
          (ginTt X))))) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hE := ginT_eq hX hN ha
  have hD := gseIdN_fam.ty hX hN ha
  have hC : GinT (gsiVCM X (ginEqI X N a) N a) (Ty (Examples.TT.boolE X)) :=
    gseT_arr hXB (gseIdN_fam.ty hXB (gseT_wkN hX hB hN) (gseT_wkN hX hB ha))
      (gseT_arr hXB (ginT_id hXB (ginT_bool hXB) (ginT_qB hX) (ginT_false hXB))
        (ginT_id hXB (ginT_bool hXB) (gseT_vif hX hE) (ginT_true hXB)))
  -- the branch `true`
  have eT : GinE (gseArr X (gseIdN X N a) (gseArr X (giIdTy X (ginBo X) (ginTt X) (ginFf X))
        (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X N a) (ginTt X))
          (ginTt X))))
      (gseArr X (gseIdN X N a) (gseArr X (gsiTF X) (gseFT X))) (Ty X) :=
    gseCongArr hX (.refl hD) (gseCongArr hX (.refl (gsiT_TF hX)) (gseDomTrue hX hE))
  have hct := ginConv hX (gsiT_VCT hX hN ha) (.symm ((gsiVCMAt hX hE hN ha (ginT_true hX)).trans eT))
  -- the branch `false`
  have eF : GinE (gseArr X (gseIdN X N a) (gseArr X (giIdTy X (ginBo X) (ginFf X) (ginFf X))
        (giIdTy X (ginBo X) (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X N a) (ginFf X))
          (ginTt X))))
      (gseArr X (gseIdN X N a) (gseArr X (gsiFF X) (gseEqT X N a))) (Ty X) :=
    gseCongArr hX (.refl hD) (gseCongArr hX (.refl (gsiT_FF hX))
      (ginCongId hX hB (gslS_ifFalse hX (ginT_false hX) hE) (.refl (ginT_true hX))))
  have hcf := ginConv hX (gsiT_VCFl hX hN ha) (.symm ((gsiVCMAt hX hE hN ha (ginT_false hX)).trans eF))
  exact ginConv hX (ginT_if hX hC hct hcf hb) (gsiVCMAt hX hE hN ha hb)

end

/-! ## Completeness -/

/-- **The statement**: `Id ℕ (nth c i) a → Id Bool (isZero (drop c i)) false → Id Bool (varOK c i a) true`. -/
def gsiVCF (X c i a : Tm) : Tm :=
  gseArr X (gseIdN X (ginNthI X c i) a)
    (gseArr X (giIdTy X (ginBo X) (giIsZeroI X (ginDropI X c i)) (ginFf X))
      (giIdTy X (ginBo X) (ginVarOKI X c i a) (ginTt X)))
def gsiVCBody (X c i a : Tm) : Tm := gsiVCIf X (ginNthI X c i) a (giIsZeroI X (ginDropI X c i))

section
variable {X c i a : Tm}

theorem gsiT_VCF (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hi : GinT i (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) : GinT (gsiVCF X c i a) (Ty X) :=
  gseT_arr hX (gseIdN_fam.ty hX (ginT_nth hX hc hi) ha)
    (gseT_arr hX (ginT_id hX (ginT_bool hX) (ginT_isZero hX (ginT_drop hX hc hi)) (ginT_false hX))
      (ginT_id hX (ginT_bool hX) (ginT_varOK hX hc hi ha) (ginT_true hX)))

/-- **Completeness of the variable rule, over any context.** -/
theorem gsiT_VCBody (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hi : GinT i (TmS X (giNatTy X)))
    (ha : GinT a (TmS X (giNatTy X))) : GinT (gsiVCBody X c i a) (TmS X (gsiVCF X c i a)) :=
  gsiT_VCIf hX (ginT_nth hX hc hi) ha (ginT_isZero hX (ginT_drop hX hc hi))

end

/-- **The variable rule is complete, inside the theory**: `◇ ⊢ λ c i a. if … :
Π (c i a : ℕ). Id ℕ (nth c i) a → Id Bool (isZero (drop c i)) false → Id Bool (varOK c i a) true`. -/
theorem gsiVC_typed :
    GinT (gseLam3 gsiVCF gsiVCBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll3 gsiVCF Examples.TT.emp)) :=
  gseLam3_typed ginT_emp (fun hX hc hi ha => gsiT_VCF hX hc hi ha) (fun hX hc hi ha => gsiT_VCBody hX hc hi ha)

/-- The statement is about the body of `ginVarF`: the same term `varOK c i a`
over the same variables of `◇.ℕ.ℕ.ℕ`. -/
theorem gsiVCF_body : gsiVCF (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp) (gseV3b Examples.TT.emp)
      (gseV3c Examples.TT.emp) =
    gseArr ginG3 (gseIdN ginG3 (ginNthI ginG3 ginV3a ginV3b) ginV3c)
      (gseArr ginG3 (giIdTy ginG3 (ginBo ginG3) (giIsZeroI ginG3 (ginDropI ginG3 ginV3a ginV3b)) (ginFf ginG3))
        (giIdTy ginG3 (ginBo ginG3) (ginVarOKI ginG3 ginV3a ginV3b ginV3c) (ginTt ginG3))) := rfl

theorem gsiVC_check :
    ∃ d, check giPres (.tm [] (gseLam3 gsiVCF gsiVCBody Examples.TT.emp)
      (TmS Examples.TT.emp (gseAll3 gsiVCF Examples.TT.emp))) d = true :=
  check_complete gsiVC_typed

/-! ## `varOK` as a function of `drop c i` -/

/-- `V q = if isZero q then false else eq (head q) a[p]` over `X.ℕ`. -/
def gsiVQ (X a : Tm) : Tm :=
  Examples.TT.ifTm (giNE X) (ginBo (Examples.TT.boolE (giNE X))) (ginFf (giNE X))
    (ginEqI (giNE X) (ginHdI (giNE X) (qS X (giNatTy X))) (gseWN X a)) (giIsZeroI (giNE X) (qS X (giNatTy X)))

section
variable {X a u : Tm}

theorem gsiT_VQ (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gsiVQ X a) (TmS (giNE X) (ginBo (giNE X))) := by
  have hXN := ginT_NE hX
  exact ginT_ifC Examples.TT.boolTy ginT_bool ginBoolSub hXN (ginT_false hXN)
    (ginT_eq hXN (ginT_hd hXN (ginT_qN hX)) (gseT_WN hX ha)) (ginT_isZero hXN (ginT_qN hX))

/-- **`V[⟨u⟩] = if isZero u then false else eq (head u) a`**; at `u = drop c i` this is `varOK c i a`. -/
theorem gsiAtVQ (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtB X (giNatTy X) (gsiVQ X a) u)
      (Examples.TT.ifTm X (ginBo (Examples.TT.boolE X)) (ginFf X) (ginEqI X (ginHdI X u) a) (giIsZeroI X u))
      (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  have hq := ginT_qN hX
  have hhq := ginT_hd hXN hq
  have hwa := gseT_WN hX ha
  have hEq := ginT_eq hXN hhq hwa
  have hZ := ginT_isZero hXN hq
  have eEq := (gslEqSub hX hXN hσ hhq hwa).trans
    (gslCongEq hX (gslT_subN hX hXN hσ hhq) (gslT_subN hX hXN hσ hwa)
      ((gsiHdSub hX hXN hσ hq).trans (gsiCongHd hX (gslT_subN hX hXN hσ hq) (ginS_qN hX hu)))
      (gseS_wkSgN hX (ginT_nat hX) ha hu))
  have eZ := (gslS_isZeroSub hX hXN hσ hq).trans (gslCongIsZero hX (gslT_subN hX hXN hσ hq) (ginS_qN hX hu))
  exact (gslS_ifSub hX hXN hσ (ginT_false hXN) hEq hZ).trans
    (gslCongIf hX (gslS_falseSub hX hXN hσ) eEq eZ (gslT_subB hX hXN hσ hZ))

end

/-! ## The equations on codes -/

/-- `Id Bool (varOK 0 i a) false`, `Id Bool (varOK (cons x l) 0 x) true` and
`Id Bool (varOK (cons x l) (succ i) a) (varOK l i a)`. -/
def gsiVNilF (X i a : Tm) : Tm := giIdTy X (ginBo X) (ginVarOKI X (giZero X) i a) (ginFf X)
def gsiVHdF (X x l : Tm) : Tm := giIdTy X (ginBo X) (ginVarOKI X (gsiCons X x l) (giZero X) x) (ginTt X)
def gsiVTlF (X x l i a : Tm) : Tm :=
  giIdTy X (ginBo X) (ginVarOKI X (gsiCons X x l) (giSucc X i) a) (ginVarOKI X l i a)

/-- `J` along `0 = drop 0 i` of `refl false` in `z ↦ Id Bool (V z) false`. -/
def gsiVNilBody (X i a : Tm) : Tm :=
  gseTrB X (giNatTy X) (giZero X) (gsiVQ X a) false (giRefl X (ginBo X) (ginFf X)) (ginDropI X (giZero X) i)
    (gsiSymN X (ginDropI X (giZero X) i) (giZero X) (gsiD0Rec X i))
/-- `cmp (nth (cons x l) 0 = x)`. -/
def gsiVHdBody (X x l : Tm) : Tm := gseCmpBody X (ginNthI X (gsiCons X x l) (giZero X)) x (gsiUPFstBody X x l)
/-- `J` along `drop (cons x l) (succ i) = drop l i` of `refl` in `z ↦ Id Bool (varOK (cons x l) (succ i) a) (V z)`. -/
def gsiVTlBody (X x l i a : Tm) : Tm :=
  gsiTrB2 X (giNatTy X) (ginDropI X (gsiCons X x l) (giSucc X i)) (ginVarOKI X (gsiCons X x l) (giSucc X i) a)
    (gsiVQ X a) (giRefl X (ginBo X) (ginVarOKI X (gsiCons X x l) (giSucc X i) a)) (ginDropI X l i)
    (gsiDConsBody X x l i)

section
variable {X x l i a : Tm}

theorem gsiT_VNilBody (hX : GinT X Con) (hi : GinT i (TmS X (giNatTy X))) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gsiVNilBody X i a) (TmS X (gsiVNilF X i a)) := by
  have hB := ginT_bool hX
  have h0 := ginT_zero hX
  have hu := ginT_drop hX h0 hi
  have hE0 := ginT_eq hX (ginT_hd hX h0) ha
  have eV0 := (gsiAtVQ hX ha h0).trans
    ((gslCongIf hX (.refl (ginT_false hX)) (.refl hE0) (gslS_isZeroZero hX) (ginT_isZero hX h0)).trans
      (gseS_ifTrueB hX (ginT_false hX) hE0))
  have hd : GinT (giRefl X (ginBo X) (ginFf X))
      (TmS X (giIdTy X (ginBo X) (gseAtB X (giNatTy X) (gsiVQ X a) (giZero X)) (ginBLit X false))) :=
    ginConv hX (ginT_refl hX hB (ginT_false hX)) (ginCongId hX hB eV0.symm (.refl (ginT_false hX)))
  have he := gsiT_symN hX hu h0 (gsiT_D0Rec hX hi)
  exact ginConv hX (gseT_trB hX (ginT_nat hX) h0 (gsiT_VQ hX ha) false hd hu he)
    (ginCongId hX hB (gsiAtVQ hX ha hu) (.refl (ginT_false hX)))

theorem gsiT_VHdBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X))) :
    GinT (gsiVHdBody X x l) (TmS X (gsiVHdF X x l)) := by
  have hB := ginT_bool hX
  have h0 := ginT_zero hX
  have hc := gsiT_cons hX hx hl
  have hN := ginT_nth hX hc h0
  have hE := ginT_eq hX hN hx
  have hd := ginT_drop hX hc h0
  have eZ := (gslCongIsZero hX hd (gsiDropZ hX hc)).trans (gslS_isZeroSucc hX (gseT_pair hX hx hl))
  have e := (gslCongIf hX (.refl (ginT_false hX)) (.refl hE) eZ (ginT_isZero hX hd)).trans
    (gslS_ifFalse hX (ginT_false hX) hE)
  exact ginConv hX (gseT_cmpBody hX hN hx (gsiT_NthC0Body hX hx hl))
    (ginCongId hX hB e.symm (.refl (ginT_true hX)))

theorem gsiT_VTlBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X)))
    (hi : GinT i (TmS X (giNatTy X))) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gsiVTlBody X x l i a) (TmS X (gsiVTlF X x l i a)) := by
  have hB := ginT_bool hX
  have hc := gsiT_cons hX hx hl
  have hsi := ginT_succ hX hi
  have hu := ginT_drop hX hc hsi
  have hv := ginT_drop hX hl hi
  have hV := ginT_varOK hX hc hsi ha
  have hd : GinT (giRefl X (ginBo X) (ginVarOKI X (gsiCons X x l) (giSucc X i) a))
      (TmS X (giIdTy X (ginBo X) (ginVarOKI X (gsiCons X x l) (giSucc X i) a)
        (gseAtB X (giNatTy X) (gsiVQ X a) (ginDropI X (gsiCons X x l) (giSucc X i))))) :=
    ginConv hX (ginT_refl hX hB hV) (ginCongId hX hB (.refl hV) (gsiAtVQ hX ha hu).symm)
  exact ginConv hX (gsiT_trB2 hX (ginT_nat hX) hu hV (gsiT_VQ hX ha) hd hv (gsiT_DConsBody hX hx hl hi))
    (ginCongId hX hB (.refl hV) (gsiAtVQ hX ha hv))

end

/-- **`varOK` on the empty context**: `◇ ⊢ … : Π (i a : ℕ). Id Bool (varOK 0 i a) false`. -/
theorem gsiVNil_typed :
    GinT (gsiLam2 gsiVNilF gsiVNilBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiVNilF Examples.TT.emp)) :=
  gsiLam2_typed (fun hX hi ha => ginT_id hX (ginT_bool hX) (ginT_varOK hX (ginT_zero hX) hi ha) (ginT_false hX))
    ginT_emp (fun hX hi ha => gsiT_VNilBody hX hi ha)

/-- **`varOK` at the head**: `◇ ⊢ … : Π (x l : ℕ). Id Bool (varOK (cons x l) 0 x) true`. -/
theorem gsiVHd_typed :
    GinT (gsiLam2 gsiVHdF gsiVHdBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiVHdF Examples.TT.emp)) :=
  gsiLam2_typed
    (fun hX hx hl => ginT_id hX (ginT_bool hX) (ginT_varOK hX (gsiT_cons hX hx hl) (ginT_zero hX) hx) (ginT_true hX))
    ginT_emp (fun hX hx hl => gsiT_VHdBody hX hx hl)

/-- **`varOK` under a `cons`**:
`◇ ⊢ … : Π (x l i a : ℕ). Id Bool (varOK (cons x l) (succ i) a) (varOK l i a)`. -/
theorem gsiVTl_typed :
    GinT (gsiLam4 gsiVTlF gsiVTlBody Examples.TT.emp) (TmS Examples.TT.emp (gsiAll4 gsiVTlF Examples.TT.emp)) :=
  gsiLam4_typed ginT_emp
    (fun hX hx hl hi ha => ginT_id hX (ginT_bool hX) (ginT_varOK hX (gsiT_cons hX hx hl) (ginT_succ hX hi) ha)
      (ginT_varOK hX hl hi ha))
    (fun hX hx hl hi ha => gsiT_VTlBody hX hx hl hi ha)

end Gat
end TreeCalculus
