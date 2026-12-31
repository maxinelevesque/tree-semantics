/-
# The self-describing loop, stage 1: natural numbers and identity types

The first stage of a type theory that can talk about its own syntax. The
type theory `TT.pres` (`GatTT`, 73 declarations: CwF, Π, Σ, booleans, a
universe) is extended by seventeen declarations (positions 73 to 89) giving
**natural numbers with a dependent eliminator** and **intensional identity
types with Martin-Löf's eliminator J** (in its based form), each with its
β-laws and its substitution laws: `giPres = TT.pres ++ giExtra`. The old
theory is a prefix and includes into the new one. A model, and so
consistency, is in `GatSelfModel`; GAT syntax coded by natural numbers and
the first internal piece of the checker are in `GatSelfCode`; derived
judgements (`2 + 2 = 4`, a transport by `J`) in `GatSelfDemo`.

**ℕ** (73–82). `ℕ : Ty Γ` with `ℕ[σ] = ℕ`, `0 : Tm Γ ℕ`, `succ : Tm Γ ℕ →
Tm Γ ℕ` and their substitution laws. The eliminator takes a motive
`C : Ty (Γ.ℕ)`, a base case `cz : Tm Γ (C[⟨0⟩])`, a step
`cs : Tm (Γ.ℕ.C) (C[⇑])`, where `⇑ = ⟨p ∘ p, succ (q[p])⟩ : Sub (Γ.ℕ.C) (Γ.ℕ)`
sends `(γ, m, c)` to `(γ, succ m)` (`giStepS`), and `n : Tm Γ ℕ`, and gives
`natrec C cz cs n : Tm Γ (C[⟨n⟩])`, with
* `natrec C cz cs 0 = cz` (80),
* `natrec C cz cs (succ n) = cs[⟨⟨n⟩, natrec C cz cs n⟩]` (81),
* `(natrec C cz cs n)[σ] = natrec (C[σ↑]) (cz[σ]) (cs[σ↑↑]) (n[σ])` (82).

**Identity types** (83–89). `Id A a b : Ty Γ` for `a b : Tm Γ A`, with its
substitution law, `refl a : Tm Γ (Id A a a)` with its substitution law, and
based path induction: for a motive `C : Ty (Γ.A.Id(A[p], a[p], q))` and
`d : Tm Γ (C[⟨⟨a⟩, refl a⟩])`, `J C d b e : Tm Γ (C[⟨⟨b⟩, e⟩])` for every
`b : Tm Γ A`, `e : Tm Γ (Id A a b)`, with `J C d a (refl a) = d` (88) and the
substitution law (89).

Well-formedness of the seventeen declarations needs many conversions (the
step case's sort, the β-law of `succ`, the substitution laws under two
liftings); they are found by the rewriting elaborator of `GatTTElab`, with
`TT.rules` and the new β- and substitution laws as rewriting rules
(`giRules`), and checked by `checkDecl` in the kernel. For the substitution
law of `J` the elaborator does not find the conversion on its own; its
derivation is assembled from smaller equations that it does find
(`giJSubDs`), and checked the same way.

* `giNatTy`, `giZero`, `giSucc`, `giRec`, `giIdTy`, `giRefl`, `giJ`, `giNum`   the new symbols,
                                  and numerals `succⁿ 0`
* `giNE`, `giSgN`, `giStepS`, `giRecTyZ`, `giRecTyS`, `giRecTyN`, `giIdM`, `giJE`, `giJS`,
  `giJTy`                         the sorts of the eliminators
* `giExtra`, **`giPres`**, `giRules`, `giNann`, `giCfg`   the extension (73–89) and the
                                  elaborator's configuration
* `giJSubTyEq`, `giJSubPairEq`, `giJSubDs`   the derivations for the substitution law of `J`,
                                  assembled from elaborator steps
* `giCheckRange`, `giCheckRange_sound`, `giWF_append`   checking only the new declarations
* **`giPres_wf`**                 **the extended type theory is a well-formed GAT**
* **`giIncl_wf`**, `giPolyId`     `TT.pres` includes into `giPres` (`gmIncl_WF`), so its
                                  derivations move over

Not proved here. Everything semantic is in `GatSelfModel`. There are no
universe codes for `ℕ` or `Id`: the universe `U` of `TT.pres` is interpreted
in `GatTTSem` by a type of codes of finite types, which has no room for `ℕ`,
so `ℕ` and `Id` are types outside `U`. No η-law or uniqueness rule for `ℕ`,
and no function extensionality, univalence or K for `Id` (the theory is
intensional; the set model of `GatSelfModel` validates K and UIP, so they are
consistent with it but not derivable from anything shown here). The rewriting
system is not shown confluent or terminating; it is used only to find
derivations, which are checked.
-/
import TreeCalculus.GatTT
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The new symbols -/

/-- `ℕ : Ty Γ` (73). -/
def giNatTy (g : Tm) : Tm := .op 73 [g]
/-- `0 : Tm Γ ℕ` (75). -/
def giZero (g : Tm) : Tm := .op 75 [g]
/-- `succ n : Tm Γ ℕ` (76). -/
def giSucc (g n : Tm) : Tm := .op 76 [g, n]
/-- `natrec C cz cs n : Tm Γ (C[⟨n⟩])` (79). -/
def giRec (g c cz cs n : Tm) : Tm := .op 79 [g, c, cz, cs, n]
/-- `Id A x y : Ty Γ` (83). -/
def giIdTy (g a x y : Tm) : Tm := .op 83 [g, a, x, y]
/-- `refl x : Tm Γ (Id A x x)` (85). -/
def giRefl (g a x : Tm) : Tm := .op 85 [g, a, x]
/-- `J C d y e : Tm Γ (C[⟨⟨y⟩, e⟩])` (87), for the base point `x`. -/
def giJ (g a x c d y e : Tm) : Tm := .op 87 [g, a, x, c, d, y, e]

/-- The numeral `succⁿ 0 : Tm Γ ℕ`. -/
def giNum (g : Tm) : Nat → Tm
  | 0 => giZero g
  | n + 1 => giSucc g (giNum g n)

/-! ## The sorts of the eliminators -/

/-- `Γ.ℕ`. -/
def giNE (g : Tm) : Tm := ext g (giNatTy g)
/-- `⟨n⟩ : Sub Γ (Γ.ℕ)`. -/
def giSgN (g n : Tm) : Tm := Examples.TT.sgS g (giNatTy g) n
/-- The predecessor variable `q[p] : Tm (Γ.ℕ.C) ℕ` (at sort `ℕ[p]`, converted). -/
def giPredV (g c : Tm) : Tm := tmSub (ext (giNE g) c) (giNE g) (giNatTy (giNE g)) (qS g (giNatTy g)) (pS (giNE g) c)
/-- **The successor substitution** `⇑ = ⟨p ∘ p, succ (q[p])⟩ : Sub (Γ.ℕ.C) (Γ.ℕ)`, which sends
`(γ, m, c)` to `(γ, succ m)`. -/
def giStepS (g c : Tm) : Tm :=
  pair (ext (giNE g) c) g (giNatTy g)
    (compS (ext (giNE g) c) (giNE g) g (pS (giNE g) c) (pS g (giNatTy g)))
    (giSucc (ext (giNE g) c) (giPredV g c))
/-- `C[⟨0⟩]`. -/
def giRecTyZ (g c : Tm) : Tm := tySub g (giNE g) c (giSgN g (giZero g))
/-- `C[⇑]` over `Γ.ℕ.C`. -/
def giRecTyS (g c : Tm) : Tm := tySub (ext (giNE g) c) (giNE g) c (giStepS g c)
/-- `C[⟨n⟩]`. -/
def giRecTyN (g c n : Tm) : Tm := tySub g (giNE g) c (giSgN g n)

/-- `Γ : Con, C : Ty (Γ.ℕ), cz : Tm Γ (C[⟨0⟩]), cs : Tm (Γ.ℕ.C) (C[⇑])`. -/
def giRecCtx4 : Ctx :=
  [Con, Ty (giNE (v 0)), TmS (v 0) (giRecTyZ (v 0) (v 1)),
   TmS (ext (giNE (v 0)) (v 1)) (giRecTyS (v 0) (v 1))]
/-- `giRecCtx4` and `n : Tm Γ ℕ`. -/
def giRecCtx : Ctx := giRecCtx4 ++ [TmS (v 0) (giNatTy (v 0))]
/-- The context of the substitution law of `natrec`: `Γ Δ : Con`, the data of
`natrec` over `Δ`, and `σ : Sub Γ Δ`. -/
def giRecSubCtx : Ctx :=
  [Con, Con, Ty (giNE (v 1)), TmS (v 1) (giRecTyZ (v 1) (v 2)),
   TmS (ext (giNE (v 1)) (v 2)) (giRecTyS (v 1) (v 2)), TmS (v 1) (giNatTy (v 1)), Sub (v 0) (v 1)]
/-- `σ↑ : Sub (Γ.ℕ[σ]) (Δ.ℕ)` in `giRecSubCtx`. -/
def giLiftN : Tm := Examples.TT.liftS (v 0) (v 1) (giNatTy (v 1)) (v 6)
/-- `C[σ↑] : Ty (Γ.ℕ)`. -/
def giCLift : Tm := tySub (giNE (v 0)) (giNE (v 1)) (v 2) giLiftN
/-- `σ↑↑ : Sub (Γ.ℕ.C[σ↑]) (Δ.ℕ.C)`. -/
def giLiftNC : Tm := Examples.TT.liftS (giNE (v 0)) (giNE (v 1)) (v 2) giLiftN

/-- `A[p] : Ty (Γ.A)`. -/
def giAp (g a : Tm) : Tm := tySub (ext g a) g a (pS g a)
/-- `x[p] : Tm (Γ.A) (A[p])`. -/
def giXp (g a x : Tm) : Tm := tmSub (ext g a) g a x (pS g a)
/-- `Id (A[p]) (x[p]) q : Ty (Γ.A)`, the family of paths from `x`. -/
def giIdM (g a x : Tm) : Tm := giIdTy (ext g a) (giAp g a) (giXp g a x) (qS g a)
/-- `Γ.A.Id(A[p], x[p], q)`, the context of the motive of `J`. -/
def giJE (g a x : Tm) : Tm := ext (ext g a) (giIdM g a x)
/-- `⟨⟨y⟩, e⟩ : Sub Γ (Γ.A.Id(A[p], x[p], q))` for `e : Tm Γ (Id A x y)`. -/
def giJS (g a x y e : Tm) : Tm := pair g (ext g a) (giIdM g a x) (Examples.TT.sgS g a y) e
/-- `C[⟨⟨y⟩, e⟩]`. -/
def giJTy (g a x c y e : Tm) : Tm := tySub g (giJE g a x) c (giJS g a x y e)

/-- `Γ : Con, A : Ty Γ, a : Tm Γ A, C : Ty (Γ.A.Id(A[p], a[p], q)), d : Tm Γ (C[⟨⟨a⟩, refl a⟩])`. -/
def giJCtx5 : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), Ty (giJE (v 0) (v 1) (v 2)),
   TmS (v 0) (giJTy (v 0) (v 1) (v 2) (v 3) (v 2) (giRefl (v 0) (v 1) (v 2)))]
/-- `giJCtx5`, `b : Tm Γ A` and `e : Tm Γ (Id A a b)`. -/
def giJCtx : Ctx := giJCtx5 ++ [TmS (v 0) (v 1), TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 5))]
/-- The context of the substitution law of `J`. -/
def giJSubCtx : Ctx :=
  [Con, Con, Ty (v 1), TmS (v 1) (v 2), Ty (giJE (v 1) (v 2) (v 3)),
   TmS (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 3) (giRefl (v 1) (v 2) (v 3))),
   TmS (v 1) (v 2), TmS (v 1) (giIdTy (v 1) (v 2) (v 3) (v 6)), Sub (v 0) (v 1)]
/-- `A[σ]`, `a[σ]` in `giJSubCtx`. -/
def giAs : Tm := tySub (v 0) (v 1) (v 2) (v 8)
def giAsS : Tm := tmSub (v 0) (v 1) (v 2) (v 3) (v 8)
/-- `σ↑ : Sub (Γ.A[σ]) (Δ.A)`. -/
def giLiftA : Tm := Examples.TT.liftS (v 0) (v 1) (v 2) (v 8)
/-- `σ↑↑ : Sub (Γ.A[σ].Id(…)[σ↑]) (Δ.A.Id(A[p], a[p], q))`. -/
def giLiftAI : Tm := Examples.TT.liftS (ext (v 0) giAs) (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) giLiftA
/-- The motive `C[σ↑↑]` over `Γ.A[σ].Id(A[σ][p], a[σ][p], q)`. -/
def giCJ : Tm := tySub (giJE (v 0) giAs giAsS) (giJE (v 1) (v 2) (v 3)) (v 4) giLiftAI

/-! ## The presentation -/

/-- **Natural numbers and identity types**: positions 73 to 89 of `giPres`. -/
def giExtra : Pres :=
  [ .op [Con] (Ty (v 0)),                                             -- 73  ℕ
    .ax [Con, Con, Sub (v 0) (v 1)] (tySub (v 0) (v 1) (giNatTy (v 1)) (v 2)) (giNatTy (v 0))
      (Ty (v 0)),                                                     -- 74  ℕ[σ] = ℕ
    .op [Con] (TmS (v 0) (giNatTy (v 0))),                            -- 75  0
    .op [Con, TmS (v 0) (giNatTy (v 0))] (TmS (v 0) (giNatTy (v 0))), -- 76  succ
    .ax [Con, Con, Sub (v 0) (v 1)] (tmSub (v 0) (v 1) (giNatTy (v 1)) (giZero (v 1)) (v 2))
      (giZero (v 0)) (TmS (v 0) (giNatTy (v 0))),                     -- 77  0[σ] = 0
    .ax [Con, Con, TmS (v 1) (giNatTy (v 1)), Sub (v 0) (v 1)]
      (tmSub (v 0) (v 1) (giNatTy (v 1)) (giSucc (v 1) (v 2)) (v 3))
      (giSucc (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 2) (v 3)))
      (TmS (v 0) (giNatTy (v 0))),                                    -- 78  (succ n)[σ] = succ (n[σ])
    .op giRecCtx (TmS (v 0) (giRecTyN (v 0) (v 1) (v 4))),            -- 79  natrec
    .ax giRecCtx4 (giRec (v 0) (v 1) (v 2) (v 3) (giZero (v 0))) (v 2)
      (TmS (v 0) (giRecTyZ (v 0) (v 1))),                             -- 80  natrec on 0
    .ax giRecCtx (giRec (v 0) (v 1) (v 2) (v 3) (giSucc (v 0) (v 4)))
      (tmSub (v 0) (ext (giNE (v 0)) (v 1)) (giRecTyS (v 0) (v 1)) (v 3)
        (pair (v 0) (giNE (v 0)) (v 1) (giSgN (v 0) (v 4)) (giRec (v 0) (v 1) (v 2) (v 3) (v 4))))
      (TmS (v 0) (giRecTyN (v 0) (v 1) (giSucc (v 0) (v 4)))),        -- 81  natrec on succ
    .ax giRecSubCtx
      (tmSub (v 0) (v 1) (giRecTyN (v 1) (v 2) (v 5)) (giRec (v 1) (v 2) (v 3) (v 4) (v 5)) (v 6))
      (giRec (v 0) giCLift
        (tmSub (v 0) (v 1) (giRecTyZ (v 1) (v 2)) (v 3) (v 6))
        (tmSub (ext (giNE (v 0)) giCLift) (ext (giNE (v 1)) (v 2)) (giRecTyS (v 1) (v 2)) (v 4)
          giLiftNC)
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 6)))
      (TmS (v 0) (tySub (v 0) (v 1) (giRecTyN (v 1) (v 2) (v 5)) (v 6))),  -- 82  natrec[σ]
    .op [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (v 1)] (Ty (v 0)), -- 83  Id A x y
    .ax [Con, Con, Ty (v 1), TmS (v 1) (v 2), TmS (v 1) (v 2), Sub (v 0) (v 1)]
      (tySub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 4)) (v 5))
      (giIdTy (v 0) (tySub (v 0) (v 1) (v 2) (v 5)) (tmSub (v 0) (v 1) (v 2) (v 3) (v 5))
        (tmSub (v 0) (v 1) (v 2) (v 4) (v 5)))
      (Ty (v 0)),                                                     -- 84  (Id A x y)[σ]
    .op [Con, Ty (v 0), TmS (v 0) (v 1)] (TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 2))),  -- 85 refl
    .ax [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)]
      (tmSub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 3)) (giRefl (v 1) (v 2) (v 3)) (v 4))
      (giRefl (v 0) (tySub (v 0) (v 1) (v 2) (v 4)) (tmSub (v 0) (v 1) (v 2) (v 3) (v 4)))
      (TmS (v 0) (tySub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 3)) (v 4))),  -- 86  (refl x)[σ]
    .op giJCtx (TmS (v 0) (giJTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6))),  -- 87  J
    .ax giJCtx5 (giJ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (giRefl (v 0) (v 1) (v 2))) (v 4)
      (TmS (v 0) (giJTy (v 0) (v 1) (v 2) (v 3) (v 2) (giRefl (v 0) (v 1) (v 2)))),  -- 88  J on refl
    .ax giJSubCtx
      (tmSub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 6) (v 7))
        (giJ (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) (v 8))
      (giJ (v 0) giAs giAsS giCJ
        (tmSub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 3) (giRefl (v 1) (v 2) (v 3))) (v 5) (v 8))
        (tmSub (v 0) (v 1) (v 2) (v 6) (v 8))
        (tmSub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 6)) (v 7) (v 8)))
      (TmS (v 0) (tySub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (v 8))) ]  -- 89 J[σ]

/-- **The type theory with natural numbers and identity types**: `TT.pres`
followed by `giExtra`. -/
def giPres : Pres := Examples.TT.pres ++ giExtra

theorem giExtra_length : giExtra.length = 17 := by decide +kernel

theorem giPres_length : giPres.length = 90 := by decide +kernel

/-- The rewriting rules: those of `TT.pres`, and the new β- and substitution
laws read left to right. -/
def giRules : List (Nat × Bool) :=
  Examples.TT.rules ++
    [(74, true), (77, true), (78, true), (80, true), (81, true), (82, true), (84, true),
     (86, true), (88, true), (89, true)]

/-- The annotation arguments of the symbols: those of `TT.pres`, padded to 73,
and for the new symbols the context (and the type of `Id`, `refl`, `J`). -/
def giNann : List Nat :=
  Examples.TT.nann ++ List.replicate (73 - Examples.TT.nann.length) 0 ++
    [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0]

/-- The elaborator's configuration for `giPres`. -/
def giCfg : TtCfg := ⟨giPres, giRules, giNann⟩

/-! ## Well-formedness, checking the new declarations only -/

/-! ### The substitution law of `J`, derived in steps

The elaborator does not find the conversions of declaration 89 on its own:
the equation `σ↑↑ ∘ ⟨⟨b[σ]⟩, e[σ]⟩ = ⟨⟨b⟩, e⟩ ∘ σ` between substitutions into
`Δ.A.Id(…)` needs `σ↑↑` unfolded with the annotations of the motive's context.
So its derivation is assembled here from steps that the elaborator proves
one at a time: `σ↑↑` is first replaced by an explicit pair (`giLiftP`), the
composite is pushed into the pair and its two components are rewritten one
after the other (`giJSubPairEq`), and the two sides meet at `⟨⟨σ, b[σ]⟩, e[σ]⟩`
(`giJSubTyEq`). Nothing here is trusted: the result is checked by
`checkDecl`. -/

/-- The configuration for checking declaration 89, against the ones before it. -/
def giJSubCfg : TtCfg := ⟨giPres.take 89, giRules, giNann⟩
/-- A derivation of the context of declaration 89. -/
def giJSubG : Deriv := ttCtx giJSubCfg giJSubCtx
/-- The elaborator, in the context of declaration 89. -/
def giJSubEq (s t : Tm) (A : Srt) : Deriv := ttEq giJSubCfg giJSubCtx s t A
def giJSubTm (t : Tm) (A : Srt) : Deriv := ttTm giJSubCfg giJSubCtx t A

/-- `Γ.A[σ].Id(A[σ][p], a[σ][p], q)` and `Δ.A.Id(A[p], a[p], q)` in `giJSubCtx`. -/
def giGAI : Tm := giJE (v 0) giAs giAsS
def giDAI : Tm := giJE (v 1) (v 2) (v 3)
/-- `σ↑↑` written as the pair `⟨σ↑ ∘ p, q⟩`, with the annotations of `giGAI`. -/
def giLiftP : Tm :=
  pair giGAI (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3))
    (compS giGAI (ext (v 0) giAs) (ext (v 1) (v 2)) (pS (ext (v 0) giAs) (giIdM (v 0) giAs giAsS)) giLiftA)
    (qS (ext (v 0) giAs) (giIdM (v 0) giAs giAsS))

/-- The congruence `C[u] = C[w]` from `u = w : Sub Γ (Δ.A.Id(…))`. -/
def giCongTySub (d : Deriv) : Deriv :=
  .opCong (.argsEqCons (.refl (giJSubTm (v 0) Con))
    (.argsEqCons (.refl (giJSubTm giDAI Con))
      (.argsEqCons (.refl (giJSubTm (v 4) (Ty giDAI)))
        (.argsEqCons d (.argsEqNil giJSubG)))))

/-- `⟨σ↑ ∘ p, q⟩ ∘ ⟨⟨b'⟩, e'⟩ = ⟨⟨σ, b'⟩, e'⟩ : Sub Γ (Δ.A.Id(…))`: one step of
`⟨s, t⟩ ∘ τ = ⟨s ∘ τ, t[τ]⟩`, then the two components. -/
def giJSubPairEq (bs es : Tm) : Deriv :=
  let τ' := giJS (v 0) giAs giAsS bs es
  let s0 := compS giGAI (ext (v 0) giAs) (ext (v 1) (v 2)) (pS (ext (v 0) giAs) (giIdM (v 0) giAs giAsS)) giLiftA
  let t0 := qS (ext (v 0) giAs) (giIdM (v 0) giAs giAsS)
  let s1 := compS (v 0) giGAI (ext (v 1) (v 2)) τ' s0
  let t1 := tmSub (v 0) giGAI (tySub giGAI (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) s0) t0 τ'
  let s2 := pair (v 0) (v 1) (v 2) (v 8) bs
  let N := pair (v 0) (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) s1 t1
  let N2 := pair (v 0) (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) s2 t1
  let idD (s : Tm) : Tm := tySub (v 0) (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) s
  let pre : Deriv → Deriv := fun d =>
    .argsEqCons (.refl (giJSubTm (v 0) Con))
      (.argsEqCons (.refl (giJSubTm (ext (v 1) (v 2)) Con))
        (.argsEqCons (.refl (giJSubTm (giIdM (v 1) (v 2) (v 3)) (Ty (ext (v 1) (v 2))))) d))
  .trans N (giJSubEq (compS (v 0) giGAI giDAI τ' giLiftP) N (Sub (v 0) giDAI))
    (.trans N2
      (.opCong (pre (.argsEqCons (giJSubEq s1 s2 (Sub (v 0) (ext (v 1) (v 2))))
        (.argsEqCons (.refl (giJSubTm t1 (TmS (v 0) (idD s1)))) (.argsEqNil giJSubG)))))
      (.opCong (pre (.argsEqCons (.refl (giJSubTm s2 (Sub (v 0) (ext (v 1) (v 2)))))
        (.argsEqCons (giJSubEq t1 es (TmS (v 0) (idD s2))) (.argsEqNil giJSubG))))))

/-- **`C[σ↑↑][⟨⟨b'⟩, e'⟩] = C[⟨⟨b⟩, e⟩][σ] : Ty Γ`**, for `b, e` over `Δ` and
`b' = b[σ]`, `e' = e[σ]` over `Γ`, in steps. -/
def giJSubTyEq (b e bs es : Tm) : Deriv :=
  let τ := giJS (v 1) (v 2) (v 3) b e
  let τ' := giJS (v 0) giAs giAsS bs es
  let M := pair (v 0) (ext (v 1) (v 2)) (giIdM (v 1) (v 2) (v 3)) (pair (v 0) (v 1) (v 2) (v 8) bs) es
  let S := Sub (v 0) giDAI
  let c1 := compS (v 0) giGAI giDAI τ' giLiftAI
  let c1' := compS (v 0) giGAI giDAI τ' giLiftP
  let c2 := compS (v 0) (v 1) giDAI (v 8) τ
  let X := giJTy (v 0) giAs giAsS giCJ bs es
  let Y := tySub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) b e) (v 8)
  let T2 := tySub (v 0) giDAI (v 4) c1
  let TM := tySub (v 0) giDAI (v 4) M
  let T1 := tySub (v 0) giDAI (v 4) c2
  .trans T2 (giJSubEq X T2 (Ty (v 0)))
    (.trans TM (giCongTySub (.trans c1' (giJSubEq c1 c1' S) (giJSubPairEq bs es)))
      (.trans T1 (giCongTySub (.symm (giJSubEq c2 M S)))
        (.symm (giJSubEq Y T1 (Ty (v 0))))))

/-- The same at the sort `Tm Γ (·)`. -/
def giJSubSortEq (b e bs es : Tm) : Deriv :=
  .sortCong (.argsEqCons (.refl (giJSubTm (v 0) Con))
    (.argsEqCons (giJSubTyEq b e bs es) (.argsEqNil giJSubG)))

/-- The arguments of `J` on the right side of declaration 89. -/
def giJSubB : Tm := tmSub (v 0) (v 1) (v 2) (v 6) (v 8)
def giJSubE : Tm := tmSub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 6)) (v 7) (v 8)
def giJSubD : Tm :=
  tmSub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 3) (giRefl (v 1) (v 2) (v 3))) (v 5) (v 8)
def giJSubArgs : List Tm := [v 0, giAs, giAsS, giCJ, giJSubD, giJSubB, giJSubE]

/-- The `i`-th entry of `J`'s context at the arguments `giJSubArgs`. -/
def giJSubSrt (i : Nat) : Srt := (giJCtx.getD i default).subst giJSubArgs

/-- **The derivations of the four conditions of declaration 89.** -/
def giJSubDs : List Deriv :=
  let dD : Srt := TmS (v 0) (tySub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 3) (giRefl (v 1) (v 2) (v 3))) (v 8))
  let A : Srt := TmS (v 0) (tySub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (v 8))
  let l := tmSub (v 0) (v 1) (giJTy (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (giJ (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) (v 8)
  let args : Deriv :=
    .argsCons (giJSubTm (v 0) (giJSubSrt 0))
      (.argsCons (giJSubTm giAs (giJSubSrt 1))
        (.argsCons (giJSubTm giAsS (giJSubSrt 2))
          (.argsCons (giJSubTm giCJ (giJSubSrt 3))
            (.argsCons (.conv dD (giJSubTm giJSubD dD)
                (.sortSymm (giJSubSortEq (v 3) (giRefl (v 1) (v 2) (v 3)) giAsS (giRefl (v 0) giAs giAsS))))
              (.argsCons (giJSubTm giJSubB (giJSubSrt 5))
                (.argsCons (giJSubTm giJSubE (giJSubSrt 6)) (.argsNil giJSubG)))))))
  [giJSubG, ttSort giJSubCfg giJSubCtx A, giJSubTm l A,
   .conv (TmS (v 0) (giJTy (v 0) giAs giAsS giCJ giJSubB giJSubE)) (.op args)
     (giJSubSortEq (v 6) (v 7) giJSubB giJSubE)]

/-- The derivations of the conditions of the declaration at position `k`: the
elaborator's, except for declaration 89. -/
def giDecDs (c : TtCfg) (k : Nat) (D : Decl) : List Deriv :=
  if k = 89 then giJSubDs else ttAutoDecl c D

/-- Check the declarations at positions `a, …, a + n - 1` of `P`, each against
the ones before it, on derivations found by the elaborator with `giRules`. -/
def giCheckRange (P : Pres) (a n : Nat) : Bool :=
  (List.range' a n).all fun k => match P[k]? with
    | some D => checkDecl (P.take k) D (giDecDs ⟨P.take k, giRules, giNann⟩ k D)
    | none => false

theorem giCheckRange_split (P : Pres) (a m n : Nat) :
    giCheckRange P a (m + n) = (giCheckRange P a m && giCheckRange P (a + m) n) := by
  unfold giCheckRange
  rw [← List.range'_append_1, List.all_append]

theorem giCheckRange_sound {P : Pres} {a n : Nat} (h : giCheckRange P a n = true) {k : Nat}
    (hk1 : a ≤ k) (hk2 : k < a + n) {D : Decl} (hD : P[k]? = some D) : D.WF (P.take k) := by
  have hmem : k ∈ List.range' a n := List.mem_range'_1.2 ⟨hk1, hk2⟩
  have := List.all_eq_true.1 h k hmem
  simp only [hD] at this
  exact checkDecl_sound this

/-- An extension is well formed when the base is and the new declarations
check. -/
theorem giWF_append {P E : Pres} (hP : P.WF) (h : giCheckRange (P ++ E) P.length E.length = true) :
    (P ++ E).WF := by
  intro k D hk
  by_cases hlt : k < P.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hP k D hk
  · have hlen : k < (P ++ E).length := by
      rcases Nat.lt_or_ge k (P ++ E).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hk; cases hk
    rw [List.length_append] at hlen
    exact giCheckRange_sound h (Nat.le_of_not_lt hlt) hlen hk

theorem giChunkNat : giCheckRange giPres 73 6 = true := by decide +kernel
theorem giChunkRec : giCheckRange giPres (73 + 6) 1 = true := by decide +kernel
theorem giChunkRecZ : giCheckRange giPres (73 + (6 + 1)) 1 = true := by decide +kernel
theorem giChunkRecS : giCheckRange giPres (73 + (6 + 1 + 1)) 1 = true := by decide +kernel
theorem giChunkRecSub : giCheckRange giPres (73 + (6 + 1 + 1 + 1)) 1 = true := by decide +kernel
theorem giChunkId : giCheckRange giPres (73 + (6 + 1 + 1 + 1 + 1)) 4 = true := by decide +kernel
theorem giChunkJ : giCheckRange giPres (73 + (6 + 1 + 1 + 1 + 1 + 4)) 1 = true := by decide +kernel
theorem giChunkJBeta : giCheckRange giPres (73 + (6 + 1 + 1 + 1 + 1 + 4 + 1)) 1 = true := by
  decide +kernel
theorem giChunkJSub : giCheckRange giPres (73 + (6 + 1 + 1 + 1 + 1 + 4 + 1 + 1)) 1 = true := by
  decide +kernel

theorem giExtra_check : giCheckRange giPres 73 17 = true := by
  rw [show (17 : Nat) = 6 + 1 + 1 + 1 + 1 + 4 + 1 + 1 + 1 from rfl, giCheckRange_split,
    giCheckRange_split, giCheckRange_split, giCheckRange_split, giCheckRange_split,
    giCheckRange_split, giCheckRange_split, giCheckRange_split, giChunkNat, giChunkRec,
    giChunkRecZ, giChunkRecS, giChunkRecSub, giChunkId, giChunkJ, giChunkJBeta, giChunkJSub]
  all_goals rfl

/-- **The type theory with natural numbers and identity types is a
well-formed GAT.** -/
theorem giPres_wf : giPres.WF := by
  have h : giCheckRange (Examples.TT.pres ++ giExtra) Examples.TT.pres.length giExtra.length =
      true := by
    rw [Examples.TT.pres_length, giExtra_length]
    exact giExtra_check
  exact giWF_append Examples.TT.pres_wf h

theorem giPres_scoped : giPres.scoped = true := Pres.scoped_of_WF giPres_wf

/-! ## The old theory includes into the new one -/

/-- **`TT.pres` includes into `giPres`**, a well-formed theory morphism. -/
theorem giIncl_wf : gmWF Examples.TT.pres giPres (gmIdM Examples.TT.pres) :=
  gmIncl_WF Examples.TT.pres_wf giExtra

/-- The polymorphic identity of `GatTT` is still typed in the extension. -/
theorem giPolyId : Derivable giPres Examples.TT.polyIdJ :=
  gm_derivable_append giExtra Examples.TT.polyId_derivable

end Gat
end TreeCalculus
