/-
# Derivations of the type theory as programs: a realized program model of `TT.pres`

`gpModel` (`GatPerModel`) interprets all 73 declarations of the dependent type
theory `TT.pres` by trees: contexts, types, terms and substitutions are
programs, and `Π`, `Σ`, the booleans and the universe are interpreted by
currying, pairing, triage and codes. Its relations are Lean propositions. This
module upgrades it to a realized model (`GrModel`, `GatRealSound`) with the
construction of `GatPerReal`, so that the Lean function `realize` turns every
derivation the checker accepts into one tree, and soundness with realizers
(`GrModel.realize_sound`) holds for the whole type theory.

**The model** (`gkTT = gkR TT.pres gpModel gkOpE`). Every operation of
`gpModel` is a constructor expression in its arguments (`gkOpE`,
`gkOpE_den`): `compT`, `pairT`, `curryT`, `uncurryT`, the programs `gpPiP`,
`gpSgP`, `gpLiftP`, `gpIfP` of Π, Σ, lifting and `if`, and constants. So a
tree builds each operation's result from its arguments, and `gkR` applies:
a tree `a` realizes `x = y` in a sort when `x`, `y` are related in `gpModel`
and `a = fork x y`. Forgetting the realizers gives `gpModel` exactly
(`gkTT_toModel`), so consistency carries over (`gkConsistent`).

**What a derivation becomes.** For every derivation `d` that `check TT.pres`
accepts:
* of `Γ ⊢ t : A`: the tree `gkRealize (Γ ⊢ t : A) d` maps the pairing of two
  related environments `ρ`, `ρ'` to `fork ⟦t⟧ρ ⟦t⟧ρ'`, the programs that
  interpret `t` there (`gkRealize_tm`);
* of `Γ ⊢ t = u : A`: it maps the pairing of `ρ` with itself to
  `fork ⟦t⟧ρ ⟦u⟧ρ` (`gkRealize_tmEq`).
Closed terms are interpreted by programs that run at the empty environment
`△`; so the realizer of a closed derivation yields a program, and running that
program gives the value:
* the polymorphic identity `λ A. λ x. x` yields `curryT (curryT sndT)`, which
  returns its second argument (`gkPolyId_extract`, `gkPolyId_runs`);
* a closed boolean term yields a program evaluating to `tt` or `ff`, and an
  equation between two closed booleans yields two programs evaluating to the
  same boolean (`gkBool_tm`, `gkBool_tmEq`); `id bool true = true` yields
  programs both evaluating to `tt` (`gkIdBoolTrue_extract`), and so does
  `snd (bool, true) = true` (`gkSnd_extract`);
* the dependent pair `(bool, true) : Σ (A : U). El A` yields a program
  evaluating to the pair `fork △ tt` of the code of `Bool` and `true`
  (`gkPair_extract`);
* the β-instance `(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]` yields two programs
  evaluating to the same closure, which returns its argument
  (`gkBeta_extract`).

* `gkPiE`, `gkSgE`, `gkLiftE`, `gkIfE` (with `_den`), `gkOpE`, **`gkOpE_den`**
                                  the operations of `gpModel` as constructor expressions
* `gkTT`, **`gkTT_isRModel`**     **a realized model of all 73 declarations of `TT.pres`**
* **`gkTT_toModel`**              `gkTT.toModel = gpModel`; `gkTrivial_isRModel`: the
                                  uninformative alternative `gpModel.grToR`
* `gkRealize`, **`gkRealize_sound`**   `check TT.pres J d = true → gkTT.RHolds J (gkRealize J d)`
* **`gkRealize_tm`**, **`gkRealize_tmEq`**   the term and equation cases, spelled out
* `gkPolyId_extract`, `gkPolyId_runs`, `gkBool_tm`, `gkBool_tmEq`, `gkIdBoolTrue_extract`,
  `gkPair_extract`, `gkSnd_extract`, `gkBeta_extract`   extraction
* `gkConsistent`                   `◇ ⊢ true = false : Bool` is not derivable, through the
                                  realizers

Not proved here. **The realizers carry the values, not evidence.** (`GatEvid*`
later realizes equality by an element of the common class, which is the
evidence of a modest set; still not proof-relevant.) A realizer
of `x = y` is `fork x y`; that `x` and `y` are related is still the Lean
proposition of `gpModel` (equality of the PERs that codes denote, extensional
equality of programs), which no tree here checks. So the realizer of an
equation computes both sides but does not certify that they agree, and the
realizers of sort judgements and sort equations are the transports
`fork sndT sndT` and their compositions, which carry nothing. A realizability
model in which equality of `Σ`, `Π` and `U` is itself realized (transports of
witnesses, booleans as their own realizers) would need PERs with realized
equality in place of the PERs of `GatPerCore`; it is not built. Dependent
sorts force no restriction here only because `GrModel` reads them the PER way
(`E S as` depends on Lean values `as`, see `GatRealSound`). `realize` is a
Lean function, not compiled to a tree (`GatPerRealDemo` runs its output with
the evaluator, it does not run `realize` itself in tree calculus). The model
keeps the junk of `gpModel` (every tree is a context, an unknown operation
gives `△`).
-/
import TreeCalculus.GatPerReal
import TreeCalculus.GatPerFacts

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The operations of `gpModel` as constructor expressions -/

/-- `gpPiP a b`. -/
def gkPiE (a b : GkCE) : GkCE := gkPairE (.cst (.fork .leaf .leaf)) (gkPairE a (gkCurryE b))

theorem gkPiE_den (as : List Tree) (a b : GkCE) :
    (gkPiE a b).den as = gpPiP (a.den as) (b.den as) := by
  rw [gkPiE, gkPairE_den, gkPairE_den, gkCurryE_den] <;> rfl

/-- `gpSgP a b`. -/
def gkSgE (a b : GkCE) : GkCE := gkPairE (.cst (.fork .leaf (.stem .leaf))) (gkPairE a (gkCurryE b))

theorem gkSgE_den (as : List Tree) (a b : GkCE) :
    (gkSgE a b).den as = gpSgP (a.den as) (b.den as) := by
  rw [gkSgE, gkPairE_den, gkPairE_den, gkCurryE_den] <;> rfl

/-- `gpLiftP s`. -/
def gkLiftE (s : GkCE) : GkCE := gkPairE (gkCompE s (.cst fstT)) (.cst sndT)

theorem gkLiftE_den (as : List Tree) (s : GkCE) : (gkLiftE s).den as = gpLiftP (s.den as) := by
  rw [gkLiftE, gkPairE_den, gkCompE_den] <;> rfl

/-- `gpIfP ct cf b`. -/
def gkIfE (ct cf b : GkCE) : GkCE :=
  .fk (.st (gkCompE (.fk (.fk cf (.fk (.cst .leaf) ct)) (.cst .leaf)) b)) (.cst idT)

theorem gkIfE_den (as : List Tree) (ct cf b : GkCE) :
    (gkIfE ct cf b).den as = gpIfP (ct.den as) (cf.den as) (b.den as) := by
  show Tree.fork (.stem ((gkCompE _ b).den as)) idT = _
  rw [gkCompE_den] <;> rfl

/-- **The operations of `gpModel`**, position by position, as constructor
expressions in the arguments. -/
def gkOpE : Nat → GkCE
  | 4 => .cst idT
  | 5 => gkCompE (.arg 4) (.arg 3)
  | 9 => gkCompE (.arg 2) (.arg 3)
  | 12 => gkCompE (.arg 3) (.arg 4)
  | 14 => .fk (.arg 0) (.arg 1)
  | 15 => .cst fstT
  | 16 => .cst sndT
  | 17 => gkPairE (.arg 3) (.arg 4)
  | 21 => .cst .leaf
  | 22 => .cst (.fork .leaf .leaf)
  | 26 => gkPiE (.arg 1) (.arg 2)
  | 27 => gkCurryE (.arg 3)
  | 28 => gkUncurryE (.arg 3)
  | 31 => gkLiftE (.arg 3)
  | 35 => gkPairE (.cst idT) (.arg 2)
  | 37 => gkCompE (gkUncurryE (.arg 3)) (gkPairE (.cst idT) (.arg 4))
  | 39 => gkSgE (.arg 1) (.arg 2)
  | 40 => gkPairE (.arg 3) (.arg 4)
  | 41 => gkCompE (.cst fstT) (.arg 3)
  | 42 => gkCompE (.cst sndT) (.arg 3)
  | 48 => .cst (.fork .leaf .leaf)
  | 50 => .cst (.fork .leaf tt)
  | 51 => .cst (.fork .leaf ff)
  | 54 => gkIfE (.arg 2) (.arg 3) (.arg 4)
  | 58 => .cst (.fork .leaf (.stem .leaf))
  | 60 => .arg 1
  | 62 => gkPiE (.arg 1) (.arg 2)
  | 65 => gkSgE (.arg 1) (.arg 2)
  | 68 => .cst (.fork .leaf .leaf)
  | _ => .cst .leaf

set_option maxHeartbeats 1000000 in
/-- **Every operation of `gpModel` is built by a tree** from its arguments. -/
theorem gkOpE_den (f : Nat) (as : List Tree) : (gkOpE f).den as = gpOp f as := by
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | f
  all_goals first
    | rfl
    | (simp only [gkOpE, gkCompE_den, gkPairE_den, gkCurryE_den, gkUncurryE_den, gkPiE_den,
        gkSgE_den, gkLiftE_den, gkIfE_den, GkCE.den] <;> rfl)

theorem gkOp_spec (f : Nat) (as : List Tree) : gpModel.op f as = (gkOpE f).den as :=
  (gkOpE_den f as).symm

/-! ## The realized model and soundness with realizers -/

/-- **The realized program model of the type theory**: `gpModel`, with
`fork x y` realizing `x = y`. -/
def gkTT : GrModel Tree := gkR Examples.TT.pres gpModel gkOpE

/-- **A realized model of all 73 declarations of `TT.pres`.** -/
theorem gkTT_isRModel : gkTT.IsRModel Examples.TT.pres :=
  gkR_isRModel Examples.TT.pres_scoped gpModel_isModel gkOp_spec

/-- **Forgetting the realizers gives `gpModel`.** -/
theorem gkTT_toModel : gkTT.toModel = gpModel := gkR_toModel

/-- A realizer of `x = y` determines `x` and `y`. -/
theorem gkTT_E (S : Nat) (as : List Tree) (x y a : Tree) :
    gkTT.E S as x y a ↔ gpModel.rel S as x y ∧ a = .fork x y := Iff.rfl

/-- The alternative with realizers that carry nothing (`Model.grToR`: any tree
realizes a true equation, symmetry is `idT`, every declaration is realized by
one constant tree) is also a realized model. -/
theorem gkTrivial_isRModel : gpModel.grToR.IsRModel Examples.TT.pres :=
  Model.grToR_isRModel gpModel_isModel

/-- **The realizer of a derivation of the type theory.** -/
def gkRealize (J : Judgement) (d : Deriv) : Tree := gkTT.realize Examples.TT.pres J d

/-- **Soundness with realizers for the type theory**: every derivation the
checker accepts is sent to a tree realizing its judgement in `gkTT`. -/
theorem gkRealize_sound {J : Judgement} {d : Deriv} (h : check Examples.TT.pres J d = true) :
    gkTT.RHolds J (gkRealize J d) :=
  GrModel.realize_sound Examples.TT.pres_scoped gkTT_isRModel d h

/-- **A typing derivation of the type theory computes its term**: from the
pairing of two related environments, the pair of the programs interpreting
the term there. -/
theorem gkRealize_tm {Γ : Ctx} {t : Tm} {A : Srt} {d : Deriv}
    (h : check Examples.TT.pres (.tm Γ t A) d = true) {ρ ρ' : List Tree}
    (hρ : gpModel.envRel Γ ρ ρ') :
    Eval (gkRealize (.tm Γ t A) d) (gkEnvT ρ ρ') (.fork (gpModel.ev ρ t) (gpModel.ev ρ' t)) ∧
      gpModel.srel A ρ (gpModel.ev ρ t) (gpModel.ev ρ' t) :=
  gkR_realize_tm Examples.TT.pres_scoped gpModel_isModel gkOp_spec h hρ

/-- **An equational derivation of the type theory computes both sides.** -/
theorem gkRealize_tmEq {Γ : Ctx} {t u : Tm} {A : Srt} {d : Deriv}
    (h : check Examples.TT.pres (.tmEq Γ t u A) d = true) {ρ : List Tree}
    (hρ : gpModel.envRel Γ ρ ρ) :
    Eval (gkRealize (.tmEq Γ t u A) d) (gkEnvT ρ ρ) (.fork (gpModel.ev ρ t) (gpModel.ev ρ u)) ∧
      gpModel.srel A ρ (gpModel.ev ρ t) (gpModel.ev ρ u) :=
  gkR_realize_tmEq Examples.TT.pres_scoped gpModel_isModel gkOp_spec h hρ

/-! ## Extraction -/

/-- **The derivation of the polymorphic identity yields the identity
program**: its realizer, run at the empty environment, returns the pair of two
copies of `curryT (curryT sndT)`. -/
theorem gkPolyId_extract :
    Eval (gkRealize Examples.TT.polyIdJ Examples.TT.polyIdD) .leaf
      (.fork (curryT (curryT sndT)) (curryT (curryT sndT))) :=
  (gkRealize_tm (Γ := []) Examples.TT.polyId_check (ρ := []) (ρ' := []) trivial).1

/-- The extracted program is the identity: at `△`, then any `A`, then any
`x`, it returns `x`. -/
theorem gkPolyId_runs (A x : Tree) :
    ∃ I g h, Eval (gkRealize Examples.TT.polyIdJ Examples.TT.polyIdD) .leaf (.fork I I) ∧
      Eval I .leaf g ∧ Eval g A h ∧ Eval h x x :=
  ⟨_, _, _, gkPolyId_extract, curry_eval _ _, (curry_beta _ _ _ _).2 (curry_eval _ _),
    (curry_beta _ _ _ _).2 (sndT_eval _ _)⟩

/-- `◇ ⊢ t : Bool` in `gpModel`: a program that gives a boolean at `△`. -/
theorem gkBool_rel {b b' : Tree}
    (h : gpModel.srel (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0) [] b b') :
    ∃ v, Eval b .leaf v ∧ Eval b' .leaf v ∧ (v = tt ∨ v = ff) := by
  have h' : gpTmRel grUnit (.fork .leaf .leaf) b b' := h
  obtain ⟨v, e1, e2, -, hv⟩ := gpBoolTm h' (x := .leaf) (x' := .leaf) ⟨rfl, rfl⟩
  exact ⟨v, e1, e2, hv⟩

/-- **A closed boolean term yields a boolean**: the realizer of any accepted
derivation of `◇ ⊢ b : Bool` returns, at `△`, two copies of a program that
evaluates at `△` to `tt` or `ff`. -/
theorem gkBool_tm {b : Tm} {d : Deriv}
    (h : check Examples.TT.pres
      (.tm [] b (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d = true) :
    ∃ v, Eval (gkRealize (.tm [] b (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d) .leaf
        (.fork (gpModel.ev [] b) (gpModel.ev [] b)) ∧
      Eval (gpModel.ev [] b) .leaf v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨he, hs⟩ := gkRealize_tm h (ρ := []) (ρ' := []) trivial
  obtain ⟨v, e1, -, hv⟩ := gkBool_rel hs
  exact ⟨v, he, e1, hv⟩

/-- **A closed boolean equation yields one boolean twice**: the realizer of
any accepted derivation of `◇ ⊢ t = u : Bool` returns, at `△`, the programs
of `t` and `u`, which evaluate at `△` to the same boolean. -/
theorem gkBool_tmEq {t u : Tm} {d : Deriv}
    (h : check Examples.TT.pres
      (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d = true) :
    ∃ v, Eval (gkRealize (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d)
        .leaf (.fork (gpModel.ev [] t) (gpModel.ev [] u)) ∧
      Eval (gpModel.ev [] t) .leaf v ∧ Eval (gpModel.ev [] u) .leaf v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨he, hs⟩ := gkRealize_tmEq h (ρ := []) trivial
  obtain ⟨v, e1, e2, hv⟩ := gkBool_rel hs
  exact ⟨v, he, e1, e2, hv⟩

/-- **`id bool true = true` yields `tt` twice**: the realizer of the checked
derivation `TT.idBoolTrueD` returns, at `△`, a program for `id bool true` and
the program `K tt` of `true`, and both evaluate to `tt`. -/
theorem gkIdBoolTrue_extract :
    ∃ p, Eval (gkRealize Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD) .leaf
        (.fork p (.fork .leaf tt)) ∧ Eval p .leaf tt ∧ Eval (.fork .leaf tt) .leaf tt := by
  obtain ⟨v, he, e1, e2, -⟩ := gkBool_tmEq Examples.TT.idBoolTrue_check
  have hv : v = tt := e2.det (Eval.k _ _)
  subst hv
  exact ⟨_, he, e1, Eval.k _ _⟩

/-- The derivation of `(bool, true) : Σ (A : U). El A` found by the elaborator. -/
def gkPairD : Deriv :=
  ttTm Examples.TT.cfg [] Examples.TT.boolPair (Examples.CwF.TmS Examples.TT.emp Examples.TT.sgUEl)

/-- **The dependent pair yields a pair**: the realizer returns, at `△`, two
copies of the program `pairT (K △) (K tt)`, which evaluates at `△` to
`fork △ tt`, the code of `Bool` paired with `true`. -/
theorem gkPair_extract :
    Eval (gkRealize Examples.TT.pairJ gkPairD) .leaf
      (.fork (pairT (.fork .leaf .leaf) (.fork .leaf tt))
        (pairT (.fork .leaf .leaf) (.fork .leaf tt))) ∧
    Eval (pairT (.fork .leaf .leaf) (.fork .leaf tt)) .leaf (.fork .leaf tt) :=
  ⟨(gkRealize_tm (Γ := []) Examples.TT.pair_check (ρ := []) (ρ' := []) trivial).1,
    pairT_eval (Eval.k _ _) (Eval.k _ _)⟩

/-- **`snd (bool, true) = true` yields `tt` twice.** -/
theorem gkSnd_extract :
    ∃ p, Eval (gkRealize Examples.TT.sndJ Examples.TT.sndD) .leaf (.fork p (.fork .leaf tt)) ∧
      Eval p .leaf tt := by
  obtain ⟨v, he, e1, e2, -⟩ := gkBool_tmEq Examples.TT.snd_check
  have hv : v = tt := e2.det (Eval.k _ _)
  subst hv
  exact ⟨_, he, e1⟩

theorem gkEv_idAtBool : gpModel.ev [] Examples.TT.idAtBool =
    compT (uncurryT (curryT (curryT sndT))) (pairT idT (.fork .leaf .leaf)) := rfl

theorem gkEv_betaR : gpModel.ev [] (Examples.CwF.tmSub Examples.TT.emp Examples.TT.g1
      (Examples.TT.piTy Examples.TT.g1 Examples.TT.e1 Examples.TT.e1p) Examples.TT.idInner
      Examples.TT.sgBool) =
    compT (curryT sndT) (pairT idT (.fork .leaf .leaf)) := rfl

/-- **The β-instance yields one closure twice**: the realizer of the checked
derivation of `(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]` returns, at `△`, the
programs of the two sides; both evaluate at `△` to the same closure, and that
closure returns its argument. -/
theorem gkBeta_extract :
    ∃ p q g, Eval (gkRealize Examples.TT.betaJ Examples.TT.betaD) .leaf (.fork p q) ∧
      Eval p .leaf g ∧ Eval q .leaf g ∧ ∀ x, Eval g x x := by
  have he := (gkRealize_tmEq (Γ := []) Examples.TT.beta_check (ρ := []) trivial).1
  refine ⟨_, _, curryAt sndT (.fork .leaf .leaf), he, ?_, ?_, fun x => ?_⟩
  · show Eval (compT (uncurryT (curryT (curryT sndT))) (pairT idT (.fork .leaf .leaf))) .leaf _
    exact compT_eval (pairT_eval (idT_eval _) (Eval.k _ _))
      (gpUncurry_eval (curry_eval _ _) ((curry_beta _ _ _ _).2 (curry_eval _ _)))
  · show Eval (compT (curryT sndT) (pairT idT (.fork .leaf .leaf))) .leaf _
    exact compT_eval (pairT_eval (idT_eval _) (Eval.k _ _)) (curry_eval _ _)
  · exact (curry_beta _ _ _ _).2 (sndT_eval _ _)

/-- **Consistency, through the realizers**: a derivation of
`◇ ⊢ true = false : Bool` would yield programs `K tt` and `K ff` evaluating to
one boolean. -/
theorem gkConsistent : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  obtain ⟨d, hd⟩ := check_complete h
  obtain ⟨v, -, e1, e2, -⟩ := gkBool_tmEq hd
  have h1 : v = tt := e1.det (Eval.k _ _)
  have h2 : v = ff := e2.det (Eval.k _ _)
  exact gpTt_ne_ff (h1.symm.trans h2)

end Gat
end TreeCalculus
