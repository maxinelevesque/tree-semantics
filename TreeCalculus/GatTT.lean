/-
# A dependent type theory as a GAT, checked by one tree

The CwF fragment of `GatExamples` (`CwF.pres`, 20 declarations) extended to a
dependent type theory with Π-types, Σ-types, booleans with dependent
elimination, and a Tarski universe closed under Π and Σ and containing the
booleans: 73 declarations in all (`TT.pres = CwF.pres ++ TT.extra`). The
style is that of Dybjer's internal type theory and of the presentations of
type theory as quotient inductive-inductive types, with every implicit
argument (contexts, types) written out, since terms of a GAT have no binders
and nothing is inferred.

**The presentation** (`TT.extra`, positions 20 to 72):

* the CwF axioms the fragment left out: `t[τ ∘ σ] = t[τ][σ]` (20), the
  terminal object `◇` with `ε : Sub Γ ◇` and `σ = ε` (21–23), and the
  η-law of comprehension in its usual two halves `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`
  and `⟨p, q⟩ = id` (24, 25);
* Π (26–38): `Π A B : Ty Γ` for `B : Ty (Γ.A)`; `λ : Tm (Γ.A) B → Tm Γ (Π A B)`
  and `app : Tm Γ (Π A B) → Tm (Γ.A) B` with `app (λ t) = t` (β) and
  `λ (app t) = t` (η), as in natural models; the lifting
  `σ↑ : Sub (Γ.A[σ]) (Δ.A)` with `σ↑ = ⟨σ ∘ p, q⟩`; `(Π A B)[σ] = Π A[σ] B[σ↑]`
  and `(λ t)[σ] = λ (t[σ↑])`; the single substitution `⟨u⟩ = ⟨id, u⟩`, and
  application `t · u : Tm Γ (B[⟨u⟩])` with `t · u = (app t)[⟨u⟩]`. The
  substitution law of `app` is not an axiom; it is derived (`TT.appSub_check`);
* Σ (39–47): `Σ A B`, pairs `(a, b)` with `b : Tm Γ (B[⟨a⟩])`, projections,
  `fst (a, b) = a`, `snd (a, b) = b`, `(fst t, snd t) = t`, `(Σ A B)[σ]`
  and `(a, b)[σ] = (a[σ], b[σ])`;
* booleans (48–57): `Bool`, `true`, `false` and their substitution laws, the
  dependent eliminator `if C ct cf b : Tm Γ (C[⟨b⟩])` for a motive
  `C : Ty (Γ.Bool)`, `ct : Tm Γ (C[⟨true⟩])`, `cf : Tm Γ (C[⟨false⟩])`, its
  two β-laws and its substitution law;
* the universe (58–70): `U : Ty Γ`, `El : Tm Γ U → Ty Γ`, codes `π a b` and
  `σ a b` (for `a : Tm Γ U`, `b : Tm (Γ.El a) U`) and `bool`, with
  `El (π a b) = Π (El a) (El b)`, `El (σ a b) = Σ (El a) (El b)`,
  `El bool = Bool`, and the substitution laws of `U`, `El` and the codes;
* a sort defined by a sort axiom (71, 72): families `Fam Γ A` with
  `Fam Γ A = Ty (Γ.A)`.

The type equations are term axioms in the sort `Ty Γ`, not sort axioms:
types are terms of a GAT sort here, and a sort axiom `Tm Γ A = Tm Γ B` would
be weaker than `A = B : Ty Γ`, which also identifies the extensions `Γ.A` and
`Γ.B`. Sort axioms appear as definitions of sorts (`Fam`), and are used in a
conversion in `TT.fam_check`.

**Checking it.** Most substitution laws need conversions to be well formed:
`(λ t)[σ]` has sort `Tm Γ ((Π A B)[σ])` and `λ (t[σ↑])` has sort
`Tm Γ (Π A[σ] B[σ↑])`; the pair `(a[σ], b[σ])` needs
`B[⟨a⟩][σ] = B[σ↑][⟨a[σ]⟩]`. The conversions are found by the rewriting
elaborator of `GatTTElab`, with the identity, associativity, β-, η- and
substitution laws read as rewriting rules (`TT.rules`). Its output is checked
by `checkPres` and `check`, evaluated in the kernel; none of it is trusted.

* `TT.extraCwF`, `TT.extraTT`, `TT.extra`, `TT.pres`, `TT.rules`, `TT.nann`
                                  the presentation and the rewriting rules
* `TT.dss`, `TT.chunk0` … `TT.chunk3`, `TT.pres_check`, **`TT.pres_wf`**
                                  **the 73 declarations are well formed**, checked by `checkPres`
                                  on derivations found by `ttAutoPres`
* `TT.auto_fails`                 the elaborator of `GatCore`, which never converts, does not
                                  suffice
* **`TT.gtPresT_pres`**           the presentation tree `gtPresT` accepts the presentation
* **`TT.polyId_check`**, `TT.polyId_derivable`, **`TT.gtCheckT_polyId`**
                                  **`◇ ⊢ λ A. λ x. x : Π (A : U). Π (x : El A). (El A)[p]`**,
                                  checked by `check` and accepted by the one tree `gtCheckT`
* `TT.beta_check`, `TT.gtCheckT_beta`   a β-instance: the polymorphic identity applied to the
                                  code `bool` is its body with `bool` substituted
* `TT.idBool_check`, **`TT.idBoolTrue_check`**, `TT.gtCheckT_idBoolTrue`
                                  `id bool = λ x. x : Π Bool Bool`, and **`id bool true = true :
                                  Bool`**
* `TT.pair_check`, `TT.fst_check`, `TT.snd_check`, `TT.gtCheckT_snd`
                                  the dependent pair `(bool, true) : Σ (A : U). El A`, with
                                  `fst = bool : U` and `snd = true : Bool`
* `TT.snd_wrong`, `TT.gtCheckT_snd_wrong`   the same derivation offered for `snd = false` is
                                  rejected, by `check` and by the tree
* `TT.fam_check`, `TT.gtCheckT_fam`   `◇ ⊢ El A : Fam ◇ U`, through the sort axiom
* `TT.appSub_check`, `TT.appSub_derivable`   `app (t[σ]) = (app t)[σ↑]` is derivable
* **`TT.incl_wf`**, `TT.idId_tt`, `TT.idId_tt_direct`
                                  the inclusion of the CwF fragment is a well-formed theory
                                  morphism (`gmIncl_WF`), so `id ∘ (id ∘ σ) = σ`, derived for
                                  categories and moved to CwFs in `GatMorphExamples`, moves on
                                  to the type theory

Not proved here. A model of `TT.pres`; one is in `GatTTSem` (in Lean's
types, which gives consistency, `tsConsistent`). `GatTTModel` extends the
dependent CwF of programs `grDCwF` to the CwF axioms (positions 0 to 25) only:
its types are programs computing codes of simple types, compared by their
codes, and interpreting Π, Σ and `U` there needs a universe of dependent type
codes (codes containing the programs of their families, types compared by
decoded PERs).
The metatheory of the type theory (normalization, decidability of
equality, canonicity; `GatNbE*` decides closed boolean equations of the
simply typed fragment and proves canonicity for them), and any property of the rewriting system (confluence,
termination; the substitution law of `app` is a derivable equation that it
does not find unaided). Identity types, natural numbers, universe levels.
-/
import TreeCalculus.GatTTElab
import TreeCalculus.GatTree
import TreeCalculus.GatMorphExamples

namespace TreeCalculus
namespace Gat
namespace Examples
namespace TT

open CwF

/-! ## Symbols -/

/-- The empty context `◇`. -/
def emp : Tm := .op 21 []
/-- The substitution `ε : Sub Γ ◇`. -/
def epsS (g : Tm) : Tm := .op 22 [g]
/-- `Π A B : Ty Γ` for `A : Ty Γ`, `B : Ty (Γ.A)`. -/
def piTy (g a b : Tm) : Tm := .op 26 [g, a, b]
/-- `λ t : Tm Γ (Π A B)` for `t : Tm (Γ.A) B`. -/
def lamTm (g a b t : Tm) : Tm := .op 27 [g, a, b, t]
/-- `app t : Tm (Γ.A) B` for `t : Tm Γ (Π A B)`. -/
def appTm (g a b t : Tm) : Tm := .op 28 [g, a, b, t]
/-- The lifting `σ↑ : Sub (Γ.A[σ]) (Δ.A)` of `σ : Sub Γ Δ`. -/
def liftS (g d a s : Tm) : Tm := .op 31 [g, d, a, s]
/-- The single substitution `⟨u⟩ : Sub Γ (Γ.A)` for `u : Tm Γ A`. -/
def sgS (g a u : Tm) : Tm := .op 35 [g, a, u]
/-- Application `t · u : Tm Γ (B[⟨u⟩])`. -/
def aplTm (g a b t u : Tm) : Tm := .op 37 [g, a, b, t, u]
/-- `Σ A B : Ty Γ`. -/
def sgTy (g a b : Tm) : Tm := .op 39 [g, a, b]
/-- The pair `(x, y) : Tm Γ (Σ A B)` for `x : Tm Γ A`, `y : Tm Γ (B[⟨x⟩])`. -/
def prTm (g a b x y : Tm) : Tm := .op 40 [g, a, b, x, y]
/-- First projection. -/
def fstTm (g a b t : Tm) : Tm := .op 41 [g, a, b, t]
/-- Second projection, `snd t : Tm Γ (B[⟨fst t⟩])`. -/
def sndTm (g a b t : Tm) : Tm := .op 42 [g, a, b, t]
/-- The booleans. -/
def boolTy (g : Tm) : Tm := .op 48 [g]
/-- `true`. -/
def trueTm (g : Tm) : Tm := .op 50 [g]
/-- `false`. -/
def falseTm (g : Tm) : Tm := .op 51 [g]
/-- Dependent elimination `if C ct cf b : Tm Γ (C[⟨b⟩])`. -/
def ifTm (g c ct cf b : Tm) : Tm := .op 54 [g, c, ct, cf, b]
/-- The universe. -/
def uTy (g : Tm) : Tm := .op 58 [g]
/-- `El a : Ty Γ` for `a : Tm Γ U`. -/
def elTy (g a : Tm) : Tm := .op 60 [g, a]
/-- The code `π a b : Tm Γ U` for `a : Tm Γ U`, `b : Tm (Γ.El a) U`. -/
def piCode (g a b : Tm) : Tm := .op 62 [g, a, b]
/-- The code `σ a b : Tm Γ U`. -/
def sgCode (g a b : Tm) : Tm := .op 65 [g, a, b]
/-- The code `bool : Tm Γ U`. -/
def boolCode (g : Tm) : Tm := .op 68 [g]
/-- The sort `Fam Γ A` of families over `A`, defined by a sort axiom. -/
def famS (g a : Tm) : Srt := ⟨71, [g, a]⟩

/-! ## Contexts of the declarations -/

/-- `Γ.A` for `Γ = v 0`, `A = v 1`. -/
def e01 : Tm := ext (v 0) (v 1)
/-- `Γ : Con, A : Ty Γ, B : Ty (Γ.A)`. -/
def piCtx : Ctx := [Con, Ty (v 0), Ty e01]
/-- `Γ Δ : Con, A : Ty Δ, σ : Sub Γ Δ`. -/
def liftCtx : Ctx := [Con, Con, Ty (v 1), Sub (v 0) (v 1)]
/-- `A[σ]` in `liftCtx`. -/
def aSig3 : Tm := tySub (v 0) (v 1) (v 2) (v 3)
/-- `Γ Δ : Con, A : Ty Δ, B : Ty (Δ.A), σ : Sub Γ Δ`. -/
def subCtx : Ctx := [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), Sub (v 0) (v 1)]
/-- `A[σ]` in `subCtx`. -/
def aSig4 : Tm := tySub (v 0) (v 1) (v 2) (v 4)
/-- `B[σ↑]` in `subCtx`. -/
def bLift4 : Tm := tySub (ext (v 0) aSig4) (ext (v 1) (v 2)) (v 3) (liftS (v 0) (v 1) (v 2) (v 4))
/-- `Γ.Bool`. -/
def boolE (g : Tm) : Tm := ext g (boolTy g)
/-- `⟨u⟩ : Sub Γ (Γ.Bool)`. -/
def sgB (g u : Tm) : Tm := sgS g (boolTy g) u
/-- `Γ.El a`. -/
def elE (g a : Tm) : Tm := ext g (elTy g a)
/-- `Γ : Con, a : Tm Γ U, b : Tm (Γ.El a) U`. -/
def codeCtx : Ctx := [Con, TmS (v 0) (uTy (v 0)), TmS (elE (v 0) (v 1)) (uTy (elE (v 0) (v 1)))]
/-- `Γ Δ : Con, a : Tm Δ U, b : Tm (Δ.El a) U, σ : Sub Γ Δ`. -/
def codeSubCtx : Ctx :=
  [Con, Con, TmS (v 1) (uTy (v 1)), TmS (elE (v 1) (v 2)) (uTy (elE (v 1) (v 2))), Sub (v 0) (v 1)]
/-- `a[σ]` in `codeSubCtx`. -/
def aSigU : Tm := tmSub (v 0) (v 1) (uTy (v 1)) (v 2) (v 4)
/-- `b[σ↑]` in `codeSubCtx`. -/
def bLiftU : Tm :=
  tmSub (ext (v 0) (elTy (v 0) aSigU)) (elE (v 1) (v 2)) (uTy (elE (v 1) (v 2))) (v 3)
    (liftS (v 0) (v 1) (elTy (v 1) (v 2)) (v 4))
/-- The motive and the two branches of `if`: `Γ : Con, C : Ty (Γ.Bool),
ct : Tm Γ (C[⟨true⟩]), cf : Tm Γ (C[⟨false⟩])`. -/
def ifCtx4 : Ctx :=
  [Con, Ty (boolE (v 0)),
   TmS (v 0) (tySub (v 0) (boolE (v 0)) (v 1) (sgB (v 0) (trueTm (v 0)))),
   TmS (v 0) (tySub (v 0) (boolE (v 0)) (v 1) (sgB (v 0) (falseTm (v 0))))]
/-- `ifCtx4` and the scrutinee `b : Tm Γ Bool`. -/
def ifCtx : Ctx := ifCtx4 ++ [TmS (v 0) (boolTy (v 0))]
/-- The context of the substitution law of `if`. -/
def ifSubCtx : Ctx :=
  [Con, Con, Ty (boolE (v 1)),
   TmS (v 1) (tySub (v 1) (boolE (v 1)) (v 2) (sgB (v 1) (trueTm (v 1)))),
   TmS (v 1) (tySub (v 1) (boolE (v 1)) (v 2) (sgB (v 1) (falseTm (v 1)))),
   TmS (v 1) (boolTy (v 1)), Sub (v 0) (v 1)]
/-- `C[σ↑]` in `ifSubCtx`. -/
def cLift : Tm := tySub (boolE (v 0)) (boolE (v 1)) (v 2) (liftS (v 0) (v 1) (boolTy (v 1)) (v 6))
/-- `C[⟨b⟩]` over `Δ` in `ifSubCtx`. -/
def cAt (b : Tm) : Tm := tySub (v 1) (boolE (v 1)) (v 2) (sgB (v 1) b)

/-! ## The presentation -/

/-- The CwF axioms that the fragment left out: positions 20 to 25 of `TT.pres`. -/
def extraCwF : Pres :=
  [ -- 20  t[τ ∘ σ] = t[τ][σ]       (Γ Δ Θ : Con, A : Ty Θ, σ : Sub Γ Δ, τ : Sub Δ Θ, t : Tm Θ A)
    .ax [Con, Con, Con, Ty (v 2), Sub (v 0) (v 1), Sub (v 1) (v 2), TmS (v 2) (v 3)]
      (tmSub (v 0) (v 2) (v 3) (v 6) (compS (v 0) (v 1) (v 2) (v 4) (v 5)))
      (tmSub (v 0) (v 1) (tySub (v 1) (v 2) (v 3) (v 5)) (tmSub (v 1) (v 2) (v 3) (v 6) (v 5)) (v 4))
      (TmS (v 0) (tySub (v 0) (v 2) (v 3) (compS (v 0) (v 1) (v 2) (v 4) (v 5)))),
    .op [] Con,                                                       -- 21  ◇
    .op [Con] (Sub (v 0) emp),                                        -- 22  ε
    .ax [Con, Sub (v 0) emp] (v 1) (epsS (v 0)) (Sub (v 0) emp),      -- 23  σ = ε
    -- 24  ⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩   (Γ Δ Θ : Con, A : Ty Θ, σ : Sub Δ Θ, t : Tm Δ (A[σ]), τ : Sub Γ Δ)
    .ax [Con, Con, Con, Ty (v 2), Sub (v 1) (v 2), TmS (v 1) (tySub (v 1) (v 2) (v 3) (v 4)),
        Sub (v 0) (v 1)]
      (compS (v 0) (v 1) (ext (v 2) (v 3)) (v 6) (pair (v 1) (v 2) (v 3) (v 4) (v 5)))
      (pair (v 0) (v 2) (v 3) (compS (v 0) (v 1) (v 2) (v 6) (v 4))
        (tmSub (v 0) (v 1) (tySub (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)))
      (Sub (v 0) (ext (v 2) (v 3))),
    -- 25  ⟨p, q⟩ = id
    .ax [Con, Ty (v 0)] (pair e01 (v 0) (v 1) (pS (v 0) (v 1)) (qS (v 0) (v 1))) (idS e01)
      (Sub e01 e01) ]

/-- Π, Σ, booleans, the universe and families: positions 26 to 72 of `TT.pres`. -/
def extraTT : Pres :=
  [ .op piCtx (Ty (v 0)),                                             -- 26  Π A B
    .op (piCtx ++ [TmS e01 (v 2)]) (TmS (v 0) (piTy (v 0) (v 1) (v 2))),   -- 27  λ
    .op (piCtx ++ [TmS (v 0) (piTy (v 0) (v 1) (v 2))]) (TmS e01 (v 2)),   -- 28  app
    .ax (piCtx ++ [TmS e01 (v 2)])
      (appTm (v 0) (v 1) (v 2) (lamTm (v 0) (v 1) (v 2) (v 3))) (v 3) (TmS e01 (v 2)),  -- 29 β
    .ax (piCtx ++ [TmS (v 0) (piTy (v 0) (v 1) (v 2))])
      (lamTm (v 0) (v 1) (v 2) (appTm (v 0) (v 1) (v 2) (v 3))) (v 3)
      (TmS (v 0) (piTy (v 0) (v 1) (v 2))),                           -- 30  η
    .op liftCtx (Sub (ext (v 0) aSig3) (ext (v 1) (v 2))),            -- 31  σ↑
    .ax liftCtx (liftS (v 0) (v 1) (v 2) (v 3))
      (pair (ext (v 0) aSig3) (v 1) (v 2) (compS (ext (v 0) aSig3) (v 0) (v 1) (pS (v 0) aSig3) (v 3))
        (qS (v 0) aSig3))
      (Sub (ext (v 0) aSig3) (ext (v 1) (v 2))),                      -- 32  σ↑ = ⟨σ ∘ p, q⟩
    .ax subCtx (tySub (v 0) (v 1) (piTy (v 1) (v 2) (v 3)) (v 4)) (piTy (v 0) aSig4 bLift4)
      (Ty (v 0)),                                                     -- 33  (Π A B)[σ]
    -- 34  (λ t)[σ] = λ (t[σ↑])   (Γ Δ : Con, A : Ty Δ, B : Ty (Δ.A), t : Tm (Δ.A) B, σ : Sub Γ Δ)
    .ax [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), TmS (ext (v 1) (v 2)) (v 3), Sub (v 0) (v 1)]
      (tmSub (v 0) (v 1) (piTy (v 1) (v 2) (v 3)) (lamTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (lamTm (v 0) (tySub (v 0) (v 1) (v 2) (v 5))
        (tySub (ext (v 0) (tySub (v 0) (v 1) (v 2) (v 5))) (ext (v 1) (v 2)) (v 3)
          (liftS (v 0) (v 1) (v 2) (v 5)))
        (tmSub (ext (v 0) (tySub (v 0) (v 1) (v 2) (v 5))) (ext (v 1) (v 2)) (v 3) (v 4)
          (liftS (v 0) (v 1) (v 2) (v 5))))
      (TmS (v 0) (tySub (v 0) (v 1) (piTy (v 1) (v 2) (v 3)) (v 5))),
    .op [Con, Ty (v 0), TmS (v 0) (v 1)] (Sub (v 0) e01),             -- 35  ⟨u⟩
    .ax [Con, Ty (v 0), TmS (v 0) (v 1)] (sgS (v 0) (v 1) (v 2))
      (pair (v 0) (v 0) (v 1) (idS (v 0)) (v 2)) (Sub (v 0) e01),     -- 36  ⟨u⟩ = ⟨id, u⟩
    .op (piCtx ++ [TmS (v 0) (piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
      (TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 4)))),    -- 37  t · u
    .ax (piCtx ++ [TmS (v 0) (piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
      (aplTm (v 0) (v 1) (v 2) (v 3) (v 4))
      (tmSub (v 0) e01 (v 2) (appTm (v 0) (v 1) (v 2) (v 3)) (sgS (v 0) (v 1) (v 4)))
      (TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 4)))),    -- 38  t · u = (app t)[⟨u⟩]
    .op piCtx (Ty (v 0)),                                             -- 39  Σ A B
    .op (piCtx ++ [TmS (v 0) (v 1), TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 3)))])
      (TmS (v 0) (sgTy (v 0) (v 1) (v 2))),                           -- 40  (a, b)
    .op (piCtx ++ [TmS (v 0) (sgTy (v 0) (v 1) (v 2))]) (TmS (v 0) (v 1)),  -- 41  fst
    .op (piCtx ++ [TmS (v 0) (sgTy (v 0) (v 1) (v 2))])
      (TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (fstTm (v 0) (v 1) (v 2) (v 3))))),  -- 42 snd
    .ax (piCtx ++ [TmS (v 0) (v 1), TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 3)))])
      (fstTm (v 0) (v 1) (v 2) (prTm (v 0) (v 1) (v 2) (v 3) (v 4))) (v 3) (TmS (v 0) (v 1)),  -- 43
    .ax (piCtx ++ [TmS (v 0) (v 1), TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 3)))])
      (sndTm (v 0) (v 1) (v 2) (prTm (v 0) (v 1) (v 2) (v 3) (v 4))) (v 4)
      (TmS (v 0) (tySub (v 0) e01 (v 2) (sgS (v 0) (v 1) (v 3)))),    -- 44
    .ax (piCtx ++ [TmS (v 0) (sgTy (v 0) (v 1) (v 2))])
      (prTm (v 0) (v 1) (v 2) (fstTm (v 0) (v 1) (v 2) (v 3)) (sndTm (v 0) (v 1) (v 2) (v 3))) (v 3)
      (TmS (v 0) (sgTy (v 0) (v 1) (v 2))),                           -- 45  η
    .ax subCtx (tySub (v 0) (v 1) (sgTy (v 1) (v 2) (v 3)) (v 4)) (sgTy (v 0) aSig4 bLift4)
      (Ty (v 0)),                                                     -- 46  (Σ A B)[σ]
    -- 47  (a, b)[σ] = (a[σ], b[σ])
    .ax [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), TmS (v 1) (v 2),
        TmS (v 1) (tySub (v 1) (ext (v 1) (v 2)) (v 3) (sgS (v 1) (v 2) (v 4))), Sub (v 0) (v 1)]
      (tmSub (v 0) (v 1) (sgTy (v 1) (v 2) (v 3)) (prTm (v 1) (v 2) (v 3) (v 4) (v 5)) (v 6))
      (prTm (v 0) (tySub (v 0) (v 1) (v 2) (v 6))
        (tySub (ext (v 0) (tySub (v 0) (v 1) (v 2) (v 6))) (ext (v 1) (v 2)) (v 3)
          (liftS (v 0) (v 1) (v 2) (v 6)))
        (tmSub (v 0) (v 1) (v 2) (v 4) (v 6))
        (tmSub (v 0) (v 1) (tySub (v 1) (ext (v 1) (v 2)) (v 3) (sgS (v 1) (v 2) (v 4))) (v 5) (v 6)))
      (TmS (v 0) (tySub (v 0) (v 1) (sgTy (v 1) (v 2) (v 3)) (v 6))),
    .op [Con] (Ty (v 0)),                                             -- 48  Bool
    .ax [Con, Con, Sub (v 0) (v 1)] (tySub (v 0) (v 1) (boolTy (v 1)) (v 2)) (boolTy (v 0))
      (Ty (v 0)),                                                     -- 49  Bool[σ] = Bool
    .op [Con] (TmS (v 0) (boolTy (v 0))),                             -- 50  true
    .op [Con] (TmS (v 0) (boolTy (v 0))),                             -- 51  false
    .ax [Con, Con, Sub (v 0) (v 1)] (tmSub (v 0) (v 1) (boolTy (v 1)) (trueTm (v 1)) (v 2))
      (trueTm (v 0)) (TmS (v 0) (boolTy (v 0))),                      -- 52  true[σ] = true
    .ax [Con, Con, Sub (v 0) (v 1)] (tmSub (v 0) (v 1) (boolTy (v 1)) (falseTm (v 1)) (v 2))
      (falseTm (v 0)) (TmS (v 0) (boolTy (v 0))),                     -- 53  false[σ] = false
    .op ifCtx (TmS (v 0) (tySub (v 0) (boolE (v 0)) (v 1) (sgB (v 0) (v 4)))),  -- 54  if
    .ax ifCtx4 (ifTm (v 0) (v 1) (v 2) (v 3) (trueTm (v 0))) (v 2)
      (TmS (v 0) (tySub (v 0) (boolE (v 0)) (v 1) (sgB (v 0) (trueTm (v 0))))),   -- 55
    .ax ifCtx4 (ifTm (v 0) (v 1) (v 2) (v 3) (falseTm (v 0))) (v 3)
      (TmS (v 0) (tySub (v 0) (boolE (v 0)) (v 1) (sgB (v 0) (falseTm (v 0))))),  -- 56
    -- 57  (if C ct cf b)[σ] = if C[σ↑] ct[σ] cf[σ] b[σ]
    .ax ifSubCtx
      (tmSub (v 0) (v 1) (cAt (v 5)) (ifTm (v 1) (v 2) (v 3) (v 4) (v 5)) (v 6))
      (ifTm (v 0) cLift
        (tmSub (v 0) (v 1) (cAt (trueTm (v 1))) (v 3) (v 6))
        (tmSub (v 0) (v 1) (cAt (falseTm (v 1))) (v 4) (v 6))
        (tmSub (v 0) (v 1) (boolTy (v 1)) (v 5) (v 6)))
      (TmS (v 0) (tySub (v 0) (v 1) (cAt (v 5)) (v 6))),
    .op [Con] (Ty (v 0)),                                             -- 58  U
    .ax [Con, Con, Sub (v 0) (v 1)] (tySub (v 0) (v 1) (uTy (v 1)) (v 2)) (uTy (v 0))
      (Ty (v 0)),                                                     -- 59  U[σ] = U
    .op [Con, TmS (v 0) (uTy (v 0))] (Ty (v 0)),                      -- 60  El
    .ax [Con, Con, TmS (v 1) (uTy (v 1)), Sub (v 0) (v 1)] (tySub (v 0) (v 1) (elTy (v 1) (v 2)) (v 3))
      (elTy (v 0) (tmSub (v 0) (v 1) (uTy (v 1)) (v 2) (v 3))) (Ty (v 0)),  -- 61  (El a)[σ]
    .op codeCtx (TmS (v 0) (uTy (v 0))),                              -- 62  π
    .ax codeCtx (elTy (v 0) (piCode (v 0) (v 1) (v 2)))
      (piTy (v 0) (elTy (v 0) (v 1)) (elTy (elE (v 0) (v 1)) (v 2))) (Ty (v 0)),  -- 63
    .ax codeSubCtx (tmSub (v 0) (v 1) (uTy (v 1)) (piCode (v 1) (v 2) (v 3)) (v 4))
      (piCode (v 0) aSigU bLiftU) (TmS (v 0) (uTy (v 0))),            -- 64  (π a b)[σ]
    .op codeCtx (TmS (v 0) (uTy (v 0))),                              -- 65  σ
    .ax codeCtx (elTy (v 0) (sgCode (v 0) (v 1) (v 2)))
      (sgTy (v 0) (elTy (v 0) (v 1)) (elTy (elE (v 0) (v 1)) (v 2))) (Ty (v 0)),  -- 66
    .ax codeSubCtx (tmSub (v 0) (v 1) (uTy (v 1)) (sgCode (v 1) (v 2) (v 3)) (v 4))
      (sgCode (v 0) aSigU bLiftU) (TmS (v 0) (uTy (v 0))),            -- 67  (σ a b)[σ]
    .op [Con] (TmS (v 0) (uTy (v 0))),                                -- 68  bool
    .ax [Con] (elTy (v 0) (boolCode (v 0))) (boolTy (v 0)) (Ty (v 0)),  -- 69  El bool = Bool
    .ax [Con, Con, Sub (v 0) (v 1)] (tmSub (v 0) (v 1) (uTy (v 1)) (boolCode (v 1)) (v 2))
      (boolCode (v 0)) (TmS (v 0) (uTy (v 0))),                       -- 70  bool[σ] = bool
    .sort [Con, Ty (v 0)],                                            -- 71  Fam Γ A
    .sortAx [Con, Ty (v 0)] (famS (v 0) (v 1)) (Ty e01) ]             -- 72  Fam Γ A = Ty (Γ.A)

/-- **The extension of the CwF fragment to a dependent type theory**:
positions 20 to 72 of `TT.pres`. -/
def extra : Pres := extraCwF ++ extraTT

/-- **A dependent type theory with Π, Σ, booleans and a universe**, as a GAT. -/
def pres : Pres := CwF.pres ++ extra

theorem pres_length : pres.length = 73 := by decide +kernel

/-- The rewriting rules: the identity, associativity and β-laws of
substitutions (associativity and functoriality read right to left), the
β-, η- and substitution laws of the type formers, and the definitions of
`σ↑`, `⟨u⟩` and `t · u`, unfolded. -/
def rules : List (Nat × Bool) :=
  [(6, true), (7, true), (8, false), (10, true), (11, false), (13, true), (18, true), (19, true),
   (20, false), (24, true), (25, true), (29, true), (30, true), (32, true), (33, true), (34, true),
   (36, true), (38, true), (43, true), (44, true), (45, true), (46, true), (47, true),
   (49, true), (52, true), (53, true), (55, true), (56, true), (57, true),
   (59, true), (61, true), (63, true), (64, true), (66, true), (67, true), (69, true), (70, true)]

/-- The number of annotation (implicit) arguments of each symbol: contexts
and types that the remaining arguments determine. -/
def nann : List Nat :=
  [0, 0, 0, 0, 1, 3, 0, 0, 0, 2, 0, 0, 3, 0, 2, 2, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 3, 0, 0, 3,
   0, 0, 0, 2, 0, 3, 0, 1, 3, 3, 3, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0,
   0, 1, 0, 0, 1, 0, 0]

/-- The elaborator's configuration for the whole presentation. -/
def cfg : TtCfg := ⟨pres, rules, nann⟩

/-! ## Well-formedness -/

/-- Derivations of the conditions of all 71 declarations, found by the
rewriting elaborator. -/
def dss : List (List Deriv) := ttAutoPres pres rules nann

theorem chunk0 : ttChunk pres dss 0 20 = true := by decide +kernel
theorem chunk1 : ttChunk pres dss (0 + 20) 20 = true := by decide +kernel
theorem chunk2 : ttChunk pres dss (0 + (20 + 20)) 20 = true := by decide +kernel
theorem chunk3 : ttChunk pres dss (0 + (20 + 20 + 20)) 13 = true := by decide +kernel

/-- **`checkPres` accepts the presentation** with the elaborator's derivations. -/
theorem pres_check : checkPres pres dss = true := by
  rw [checkPres_eq_ttChunk, pres_length, show (73 : Nat) = 20 + 20 + 20 + 13 from rfl,
    ttChunk_split, ttChunk_split, ttChunk_split, chunk0, chunk1, chunk2, chunk3]
  all_goals rfl

/-- **The type theory is a well-formed GAT.** -/
theorem pres_wf : pres.WF := checkPres_sound pres_check

theorem pres_scoped : pres.scoped = true := Pres.scoped_of_WF pres_wf

/-- The elaborator of `GatCore`, which infers sorts without converting, does
not suffice. -/
theorem auto_fails : checkPres pres (autoPres pres) = false := by decide +kernel

/-- **The presentation tree accepts the type theory.** -/
theorem gtPresT_pres : Tree.Eval gtPresT (gtEncPres pres dss) Tree.tt := gtPresT_tt.2 pres_check

/-! ## Derived judgements -/

/-- `U` over `◇`. -/
def u0 : Tm := uTy emp
/-- The context `A : U`. -/
def g1 : Tm := ext emp u0
/-- The variable `A`, at sort `Tm (◇.U) (U[p])`. -/
def q1 : Tm := qS emp u0
/-- `El A` over `A : U`. -/
def e1 : Tm := elTy g1 q1
/-- The context `A : U, x : El A`. -/
def g2 : Tm := ext g1 e1
/-- `(El A)[p]`, the type of `x` over `A : U, x : El A`. -/
def e1p : Tm := tySub g2 g1 e1 (pS g1 e1)
/-- `λ x. x` over `A : U`. -/
def idInner : Tm := lamTm g1 e1 e1p (qS g1 e1)
/-- `Π (A : U). Π (x : El A). (El A)[p]`. -/
def polyIdTy : Tm := piTy emp u0 (piTy g1 e1 e1p)
/-- **The polymorphic identity `λ A. λ x. x`.** -/
def polyId : Tm := lamTm emp u0 (piTy g1 e1 e1p) idInner

/-- `◇ ⊢ λ A. λ x. x : Π (A : U). Π (x : El A). (El A)[p]`. -/
def polyIdJ : Judgement := .tm [] polyId (TmS emp polyIdTy)
/-- Its derivation, found by the elaborator: the variable `A` has sort
`Tm (◇.U) (U[p])` and is converted to `Tm (◇.U) U` along `U[σ] = U`. -/
def polyIdD : Deriv := ttTm cfg [] polyId (TmS emp polyIdTy)

theorem polyId_check : check pres polyIdJ polyIdD = true := by decide +kernel

theorem polyId_derivable : Derivable pres polyIdJ := check_sound _ polyId_check

/-- **The one tree accepts the typing of the polymorphic identity.** -/
theorem gtCheckT_polyId : Tree.Eval gtCheckT (gtEnc pres polyIdJ polyIdD) Tree.tt :=
  gtCheckT_tt.2 polyId_check

/-- `⟨bool⟩ : Sub ◇ (◇.U)`. -/
def sgBool : Tm := sgS emp u0 (boolCode emp)
/-- The polymorphic identity applied to the code of the booleans. -/
def idAtBool : Tm := aplTm emp u0 (piTy g1 e1 e1p) polyId (boolCode emp)
/-- Its sort, `Tm ◇ ((Π (x : El A). (El A)[p])[⟨bool⟩])`. -/
def idAtBoolTy : Srt := TmS emp (tySub emp g1 (piTy g1 e1 e1p) sgBool)

/-- A β-instance: `(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]`. -/
def betaJ : Judgement := .tmEq [] idAtBool (tmSub emp g1 (piTy g1 e1 e1p) idInner sgBool) idAtBoolTy
def betaD : Deriv := ttEq cfg [] idAtBool (tmSub emp g1 (piTy g1 e1 e1p) idInner sgBool) idAtBoolTy

theorem beta_check : check pres betaJ betaD = true := by decide +kernel

theorem gtCheckT_beta : Tree.Eval gtCheckT (gtEnc pres betaJ betaD) Tree.tt := gtCheckT_tt.2 beta_check

/-- `Bool` over `◇`, and over `◇.Bool`. -/
def bool0 : Tm := boolTy emp
def bool1 : Tm := boolTy (ext emp bool0)

/-- The identity on the booleans, `λ x. x : Π Bool Bool`. -/
def idBool : Tm := lamTm emp bool0 bool1 (qS emp bool0)

/-- `id Bool` is `λ x. x` at `Π Bool Bool`: after `β`, the substitution
`⟨bool⟩` is pushed through `λ`, `Π`, `El`, `q` and `p`, and `El bool = Bool`. -/
def idBoolJ : Judgement := .tmEq [] idAtBool idBool (TmS emp (piTy emp bool0 bool1))
def idBoolD : Deriv := ttEq cfg [] idAtBool idBool (TmS emp (piTy emp bool0 bool1))

theorem idBool_check : check pres idBoolJ idBoolD = true := by decide +kernel

/-- `id Bool true = true : Bool`, from `idBool_check`, congruence of
application, and β. -/
def idBoolTrueJ : Judgement :=
  .tmEq [] (aplTm emp bool0 bool1 idAtBool (trueTm emp)) (trueTm emp) (TmS emp bool0)
def idBoolTrueD : Deriv :=
  .trans (aplTm emp bool0 bool1 idBool (trueTm emp))
    (ttEq cfg [] (aplTm emp bool0 bool1 idAtBool (trueTm emp)) (aplTm emp bool0 bool1 idBool (trueTm emp))
      (TmS emp bool0))
    (ttEq cfg [] (aplTm emp bool0 bool1 idBool (trueTm emp)) (trueTm emp) (TmS emp bool0))

theorem idBoolTrue_check : check pres idBoolTrueJ idBoolTrueD = true := by decide +kernel

theorem gtCheckT_idBoolTrue : Tree.Eval gtCheckT (gtEnc pres idBoolTrueJ idBoolTrueD) Tree.tt :=
  gtCheckT_tt.2 idBoolTrue_check

/-- `Σ (A : U). El A`. -/
def sgUEl : Tm := sgTy emp u0 e1
/-- The dependent pair `(bool, true)`: `true` has sort `Tm ◇ ((El A)[⟨bool⟩])`,
converted to `Tm ◇ Bool`. -/
def boolPair : Tm := prTm emp u0 e1 (boolCode emp) (trueTm emp)

def pairJ : Judgement := .tm [] boolPair (TmS emp sgUEl)
theorem pair_check : check pres pairJ (ttTm cfg [] boolPair (TmS emp sgUEl)) = true := by decide +kernel

def fstJ : Judgement := .tmEq [] (fstTm emp u0 e1 boolPair) (boolCode emp) (TmS emp u0)
theorem fst_check : check pres fstJ (ttEq cfg [] (fstTm emp u0 e1 boolPair) (boolCode emp) (TmS emp u0)) = true := by
  decide +kernel

/-- `snd (bool, true) = true : Bool`; `snd` has sort `Tm ◇ ((El A)[⟨fst (bool, true)⟩])`. -/
def sndJ : Judgement := .tmEq [] (sndTm emp u0 e1 boolPair) (trueTm emp) (TmS emp bool0)
def sndD : Deriv := ttEq cfg [] (sndTm emp u0 e1 boolPair) (trueTm emp) (TmS emp bool0)

theorem snd_check : check pres sndJ sndD = true := by decide +kernel

theorem gtCheckT_snd : Tree.Eval gtCheckT (gtEnc pres sndJ sndD) Tree.tt := gtCheckT_tt.2 snd_check

/-- The derivation of `snd (bool, true) = true` offered for `snd (bool, true) = false` is
rejected. -/
theorem snd_wrong :
    check pres (.tmEq [] (sndTm emp u0 e1 boolPair) (falseTm emp) (TmS emp bool0)) sndD = false := by
  decide +kernel

theorem gtCheckT_snd_wrong :
    Tree.Eval gtCheckT (gtEnc pres (.tmEq [] (sndTm emp u0 e1 boolPair) (falseTm emp) (TmS emp bool0)) sndD)
      Tree.ff :=
  gtCheckT_ff.2 snd_wrong

/-- A sort axiom at work: `◇ ⊢ El A : Fam ◇ U`, by a conversion along
`Fam Γ A = Ty (Γ.A)` (axiom 72) read backwards. -/
def famJ : Judgement := .tm [] e1 (famS emp u0)
def famD : Deriv := .conv (Ty g1) (ttTm cfg [] e1 (Ty g1)) (.sortSymm (axD pres [] 72 [emp, u0]))

theorem fam_check : check pres famJ famD = true := by decide +kernel

theorem gtCheckT_fam : Tree.Eval gtCheckT (gtEnc pres famJ famD) Tree.tt := gtCheckT_tt.2 fam_check

/-! ### The substitution law of application is derivable -/

/-- `Γ Δ : Con, A : Ty Δ, B : Ty (Δ.A), t : Tm Δ (Π A B), σ : Sub Γ Δ`. -/
def appSubCtx : Ctx :=
  [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), TmS (v 1) (piTy (v 1) (v 2) (v 3)), Sub (v 0) (v 1)]
/-- `A[σ]`, `σ↑` and `B[σ↑]` in `appSubCtx`. -/
def aS5 : Tm := tySub (v 0) (v 1) (v 2) (v 5)
def lift5 : Tm := liftS (v 0) (v 1) (v 2) (v 5)
def bL5 : Tm := tySub (ext (v 0) aS5) (ext (v 1) (v 2)) (v 3) lift5
/-- `(app t)[σ↑]`. -/
def appSubL : Tm := tmSub (ext (v 0) aS5) (ext (v 1) (v 2)) (v 3) (appTm (v 1) (v 2) (v 3) (v 4)) lift5
/-- `app (t[σ])`, where `t[σ]` is converted from `Tm Γ ((Π A B)[σ])` to `Tm Γ (Π A[σ] B[σ↑])`. -/
def appSubR : Tm := appTm (v 0) aS5 bL5 (tmSub (v 0) (v 1) (piTy (v 1) (v 2) (v 3)) (v 4) (v 5))

/-- **`app (t[σ]) = (app t)[σ↑]`**, the substitution law that `TT.pres` does not
assume. -/
def appSubJ : Judgement := .tmEq appSubCtx appSubR appSubL (TmS (ext (v 0) aS5) bL5)

/-- `app (t[σ]) = app ((λ (app t))[σ])` by η read backwards,
`= app (λ ((app t)[σ↑]))` by substitution under `λ`, `= (app t)[σ↑]` by β; the
rewriting system alone does not find it (η backwards is not a rule), so the
three steps are given and the elaborator proves each. -/
def appSubD : Deriv :=
  let T := TmS (ext (v 0) aS5) bL5
  let X := appTm (v 0) aS5 bL5
    (tmSub (v 0) (v 1) (piTy (v 1) (v 2) (v 3)) (lamTm (v 1) (v 2) (v 3) (appTm (v 1) (v 2) (v 3) (v 4)))
      (v 5))
  let Y := appTm (v 0) aS5 bL5 (lamTm (v 0) aS5 bL5 appSubL)
  .trans X (ttEq cfg appSubCtx appSubR X T)
    (.trans Y (ttEq cfg appSubCtx X Y T) (ttEq cfg appSubCtx Y appSubL T))

theorem appSub_check : check pres appSubJ appSubD = true := by decide +kernel

theorem appSub_derivable : Derivable pres appSubJ := check_sound _ appSub_check

/-! ## Transport from the CwF fragment -/

/-- **The CwF fragment includes into the type theory**: a well-formed theory
morphism, by the general theorem on extensions. -/
theorem incl_wf : gmWF CwF.pres pres (gmIdM CwF.pres) := gmIncl_WF CwF.pres_wf extra

/-- `id ∘ (id ∘ σ) = σ`, derived for categories, moved to the CwF fragment
along `Ob ↦ Con`, `Hom ↦ Sub` (`GmExamples.CatCwF`), and on to the type theory. -/
theorem idId_tt :
    Derivable pres (gmJ (gmIdM CwF.pres) (gmJ GmExamples.CatCwF.F GmExamples.CatCwF.idIdJ)) :=
  gm_derivable_WF CwF.pres_wf pres_wf incl_wf GmExamples.CatCwF.idId_cwf_derivable trivial

/-- The same judgement written out. -/
theorem idId_tt_direct :
    Derivable pres (.tmEq [Con, Con, Sub (v 0) (v 1)]
      (compS (v 0) (v 1) (v 1) (compS (v 0) (v 1) (v 1) (v 2) (idS (v 1))) (idS (v 1)))
      (v 2) (Sub (v 0) (v 1))) :=
  idId_tt

end TT
end Examples
end Gat
end TreeCalculus
