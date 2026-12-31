/-
# The checker's nodes, their recursive calls taken from the memo

`GatCostFO` bounds the first-order checker `gtChkF` by following `check`:
at a node with goal `J` and derivation `d`, the handler of the rule does at
most `gcLoc P J d = 500 + 40 (|J| + gcMaxDecl P + gcNodeSz d)` steps besides
the calls on the subderivations. Here the same handlers are run with those
calls cut (`gmoRunLe` of `GatMemoCheckSim`): a call of the checker on a
premise is answered by an oracle. So one node costs at most
`gcLoc P J d + 100` first-order steps, whatever its subderivations are
(`gmoChk_local`), and the checker tree, at that node, at most
`437 (gcLoc P J d + 100) + 18` tree steps outside its hits on the checker's
own answers at the premises (`gmoNode`).

**The premises.** `gmoKids P J d` lists the premises that `check` gives the
subderivations of `d` at goal `J`, each with its subderivation, following
`check`'s recursion (as `gcChkB` does); each has a strictly smaller
derivation (`gmoKids_lt`). The oracle of a node answers exactly at the codes
of its premises, with `check`'s verdict (`gmoOrc`), and the cache of the
checker's answers there is correct (`gmoOrc_ok`).

**The memo on the checker tree** (`gmoCheckT_memo`). Let `F` be a list of
pairs `(J, d)`, closed under premises. Then for each `(J, d) ∈ F`, disp's
memoizing evaluator, started from the empty table, runs the checker tree on
the code of `(P, J, d)` within

  `Σ_{(J', d') ∈ F} (437 (gcLoc P J' d' + 100) + 18)`

dispatches. Repeated subderivations at repeated goals are repeated
applications of the checker tree to the same code, and the memo answers
them: the cost is a sum over the distinct (goal, subderivation) pairs that
`F` lists, not over the nodes of the derivation. This is `gmoMemo_bound` of
`GatMemoCheck`, with `gmoNode` as the run of each member.

The answer to "does the compiled checker thread state through its calls,
so that no application repeats?" is no: a call of function `f` on argument
`a` is compiled to the application of `f`'s closure to `a`, and the
argument the checker passes on is the code of the presentation, the premise
and the subderivation, nothing else. The program shape that makes the memo
help is exactly this one: the work of a call depends only on its argument,
and the argument is the input of a subproblem.

* `gmoOracleOK`, **`gmoKids`**, `gmoChildren`, `gmoKids_sub`, **`gmoKids_lt`**
* `gmoCallG`, `gmoCallM`, `gmoCutT`, `gmo_and`, `gmo_and_false`, `gmo_step`, `gmo_run`, `gmo_kid`
* `gmoTeleNil_cut`, …, `gmoArgsEqCons_cut`   one per rule, from `GatCostFO`'s with the
                                   recursive calls cut
* **`gmoChk_local`**               **`gmoOracleOK P J d O → gmoRunLe gtProg 5 O [gtEnc P J d] gtChkF
                                   (gtBool (check P J d)) (gcLoc P J d + 100)`**
* `gmoOrc`, `gmoOrc_ok`, **`gmoNode`**
* **`gmoCheckT_memo`**             **`(J, d) ∈ F → (∀ q ∈ F, ∀ k ∈ gmoKids P q.1 q.2, k ∈ F) →
                                   EvalMS .app [] gxCheckT (gtEnc P J d) r n M' →
                                   n ≤ gmoSum (gmoW P) (F.map (gmoKey P))`**

Not proved here. The sum is over `F`, and `F` must be closed under
premises: for a derivation without repeated subderivations at repeated
goals, the closure has as many members as the derivation has nodes, and the
bound is no better than `GatCostFO`'s. The sizes of the goals are those
`check` builds, and are not bounded here in the size of the input (as in
`GatCostFO`). How `F` is found is not the evaluator's concern (it never
sees `F`); the bound is about the evaluator's count only.
-/
import TreeCalculus.GatMemoCheckSim

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The premises of a node -/

/-- The premises `check` gives the subderivations of `d` at goal `J`, each with
its subderivation, as `gcChkB` follows them. -/
def gmoKids (P : Pres) (J : Judgement) : Deriv → List (Judgement × Deriv)
  | .teleNil => []
  | .teleCons dA dΔ => match J with
    | .tele Γ (A :: Δ) => [(.sort Γ A, dA), (.tele (Γ ++ [A]) Δ, dΔ)]
    | _ => []
  | .sortSym dσ => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => [(.args Γ σ σ Δ, dσ)]
      | _ => []
    | _ => []
  | .var dΓ => match J with
    | .tm Γ (.var _) _ => [(.ctx Γ, dΓ)]
    | _ => []
  | .op dσ => match J with
    | .tm Γ (.op f σ) _ => match P[f]? with
      | some (.op Δ _) => [(.args Γ σ σ Δ, dσ)]
      | _ => []
    | _ => []
  | .conv A dt dAB => match J with
    | .tm Γ t B => [(.tm Γ t A, dt), (.sortEq Γ A B, dAB)]
    | _ => []
  | .refl dt => match J with
    | .tmEq Γ t _ A => [(.tm Γ t A, dt)]
    | _ => []
  | .symm d => match J with
    | .tmEq Γ t u A => [(.tmEq Γ u t A, d)]
    | _ => []
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A => [(.tmEq Γ t u A, d1), (.tmEq Γ u v A, d2)]
    | _ => []
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B => [(.tmEq Γ t u A, d), (.sortEq Γ A B, dAB)]
    | _ => []
  | .opCong d => match J with
    | .tmEq Γ (.op f σ) (.op _ τ) _ => match P[f]? with
      | some (.op Δ _) => [(.argsEq Γ σ σ τ Δ, d)]
      | _ => []
    | _ => []
  | .ax k σ dσ => match J with
    | .tmEq Γ _ _ _ => match P[k]? with
      | some (.ax Δ _ _ _) => [(.args Γ σ σ Δ, dσ)]
      | _ => []
    | _ => []
  | .sortRefl d => match J with
    | .sortEq Γ A _ => [(.sort Γ A, d)]
    | _ => []
  | .sortSymm d => match J with
    | .sortEq Γ A B => [(.sortEq Γ B A, d)]
    | _ => []
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C => [(.sortEq Γ A B, d1), (.sortEq Γ B C, d2)]
    | _ => []
  | .sortCong d => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨_, τ⟩ => match P[S]? with
      | some (.sort Δ) => [(.argsEq Γ σ σ τ Δ, d)]
      | _ => []
    | _ => []
  | .sortAx k σ dσ => match J with
    | .sortEq Γ _ _ => match P[k]? with
      | some (.sortAx Δ _ _) => [(.args Γ σ σ Δ, dσ)]
      | _ => []
    | _ => []
  | .argsNil dΓ => match J with
    | .args Γ _ [] [] => [(.ctx Γ, dΓ)]
    | _ => []
  | .argsCons d ds => match J with
    | .args Γ σ (t :: ts) (A :: Δ) =>
      [(.tm Γ t (A.subst σ), d), (.args Γ σ ts Δ, ds)]
    | _ => []
  | .argsEqNil dΓ => match J with
    | .argsEq Γ _ [] [] [] => [(.ctx Γ, dΓ)]
    | _ => []
  | .argsEqCons d ds => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      [(.tmEq Γ s t (A.subst σ), d), (.argsEq Γ σ ss ts Δ, ds)]
    | _ => []

/-- The oracle answers `check`'s verdict at the codes of the premises. -/
def gmoOracleOK (P : Pres) (J : Judgement) (d : Deriv) (O : Tree → Tree → Prop) : Prop :=
  ∀ J' d', (J', d') ∈ gmoKids P J d → O (gtEnc P J' d') (gtBool (check P J' d'))

/-- The immediate subderivations. -/
def gmoChildren : Deriv → List Deriv
  | .teleNil => []
  | .teleCons a b => [a, b]
  | .sortSym d => [d]
  | .var d => [d]
  | .op d => [d]
  | .conv _ a b => [a, b]
  | .refl d => [d]
  | .symm d => [d]
  | .trans _ a b => [a, b]
  | .convEq _ a b => [a, b]
  | .opCong d => [d]
  | .ax _ _ d => [d]
  | .sortRefl d => [d]
  | .sortSymm d => [d]
  | .sortTrans _ a b => [a, b]
  | .sortCong d => [d]
  | .sortAx _ _ d => [d]
  | .argsNil d => [d]
  | .argsCons a b => [a, b]
  | .argsEqNil d => [d]
  | .argsEqCons a b => [a, b]

theorem gmoKids_sub (P : Pres) (J : Judgement) :
    ∀ d : Deriv, ∀ q ∈ gmoKids P J d, q.2 ∈ gmoChildren d := by
  intro d
  cases d <;> simp only [gmoKids] <;> (repeat' split) <;> simp [gmoChildren]

theorem gmoChildren_lt : ∀ d : Deriv, ∀ d' ∈ gmoChildren d, gxDerivSize d' < gxDerivSize d := by
  intro d
  cases d <;> simp [gmoChildren, gxDerivSize] <;> omega

/-- **Every premise has a strictly smaller derivation.** -/
theorem gmoKids_lt {P : Pres} {J J' : Judgement} {d d' : Deriv} (h : (J', d') ∈ gmoKids P J d) :
    gxDerivSize d' < gxDerivSize d :=
  gmoChildren_lt d d' (gmoKids_sub P J d _ h)

/-! ## Building cut runs -/

theorem gmoCallG {Q : List Tree.FO} {O : Tree → Tree → Prop} {env : List Tree} {f : Nat}
    {e body : Tree.FO} {a r : Tree} {k k' : Nat} (hP : Q[f]? = some body)
    (hb : Tree.gcRunLe Q [a] body r k') (he : Tree.gmoRunLe Q 5 O env e a k) :
    Tree.gmoRunLe Q 5 O env (.call f e) r (k + k' + 1) :=
  .call he hP (Tree.gmoRunLe.ofGc hb)

theorem gmoCallM {Q : List Tree.FO} {O : Tree → Tree → Prop} {env : List Tree} {f : Nat}
    {e body : Tree.FO} {a r : Tree} {k k' : Nat} (hP : Q[f]? = some body)
    (hb : Tree.gmoRunLe Q 5 O [a] body r k') (he : Tree.gmoRunLe Q 5 O env e a k) :
    Tree.gmoRunLe Q 5 O env (.call f e) r (k + k' + 1) :=
  .call he hP hb

theorem gmoCutT {Q : List Tree.FO} {O : Tree → Tree → Prop} {env : List Tree} {e : Tree.FO}
    {a r : Tree} {k : Nat} (ho : O a r) (he : Tree.gmoRunLe Q 5 O env e a k) :
    Tree.gmoRunLe Q 5 O env (.call 5 e) r (k + 1) :=
  .cut he ho

theorem gmo_and {Q : List Tree.FO} {O : Tree → Tree → Prop} {env : List Tree} {e1 e2 : Tree.FO}
    {b1 b2 : Bool} {k1 k2 : Nat}
    (h1 : Tree.gmoRunLe Q 5 O env e1 (gtBool b1) k1)
    (h2 : b1 = true → Tree.gmoRunLe Q 5 O (.leaf :: env) e2 (gtBool b2) k2) :
    Tree.gmoRunLe Q 5 O env (.case e1 .leaf e2 .leaf) (gtBool (b1 && b2)) (k1 + k2 + 2) := by
  cases b1
  · exact .weaken (.caseLeaf h1 .leaf) (by omega)
  · exact .weaken (.caseStem h1 (h2 rfl)) (by omega)

theorem gmo_and_false {Q : List Tree.FO} {O : Tree → Tree → Prop} {env : List Tree}
    {e1 e2 : Tree.FO} {k1 : Nat} (h1 : Tree.gmoRunLe Q 5 O env e1 (gtBool false) k1) :
    Tree.gmoRunLe Q 5 O env (.case e1 .leaf e2 .leaf) (gtBool false) (k1 + 1 + 1) :=
  .caseLeaf h1 .leaf

/-- One step of a cut run, as `gc_step`; a call of the checker is cut when an
oracle hypothesis answers it. -/
syntax "gmo_step" : tactic
macro_rules
  | `(tactic| gmo_step) => `(tactic| first
    | exact Tree.gmoRunLe.var rfl
    | exact Tree.gmoRunLe.leaf
    | (apply Tree.gmoRunLe.caseLeaf; exact Tree.gmoRunLe.var rfl)
    | (apply Tree.gmoRunLe.caseStem; exact Tree.gmoRunLe.var rfl)
    | (apply Tree.gmoRunLe.caseFork; exact Tree.gmoRunLe.var rfl)
    | apply Tree.gmoRunLe.stem
    | apply Tree.gmoRunLe.fork
    | (apply Tree.gmoRunLe.caseLeaf; apply gmoCallG; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseStem; apply gmoCallG; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseFork; apply gmoCallG; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseLeaf; apply gmoCallM; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseStem; apply gmoCallM; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseFork; apply gmoCallM; exact rfl; assumption)
    | (apply Tree.gmoRunLe.caseLeaf; apply gmoCutT; assumption)
    | (apply Tree.gmoRunLe.caseStem; apply gmoCutT; assumption)
    | (apply Tree.gmoRunLe.caseFork; apply gmoCutT; assumption)
    | apply gmo_and
    | apply gmo_and_false
    | (apply gmoCutT; assumption)
    | (apply gmoCallG; exact rfl; assumption)
    | (apply gmoCallM; exact rfl; assumption)
    | intro _)

/-- Build a cut run, then check its step count. -/
syntax "gmo_run" : tactic
macro_rules
  | `(tactic| gmo_run) => `(tactic| exact Tree.gmoRunLe.weaken (by repeat gmo_step) (by gc_arith))

/-- A premise is listed by `gmoKids`. -/
syntax "gmo_kid" : tactic
macro_rules
  | `(tactic| gmo_kid) => `(tactic| first | (simp [gmoKids]; done) | (simp [gmoKids, *]; done))

/-! ## The rules, their recursive calls cut -/

theorem gmoTeleNil_cut (P : Pres) (J : Judgement) {O : Tree → Tree → Prop} :
    Tree.gmoRunLe gtProg 5 O [gtArg P J .leaf] gtTeleNilF (gtBool (check P J .teleNil)) (gcLoc P J .teleNil) := by
  cases J with
  | tele Γ Δ => cases Δ <;> (simp only [check]; gmo_run)
  | _ => simp only [check]; gmo_run

theorem gmoTeleCons_cut (P : Pres) (dA dΔ : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.teleCons dA dΔ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtDeriv dA) (gtDeriv dΔ))] gtTeleConsF
      (gtBool (check P J (.teleCons dA dΔ))) (gcLoc P J (.teleCons dA dΔ)) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [check]; gmo_run
    | cons A Δ =>
      have h1 := hO (.sort Γ A) dA (by gmo_kid)
      have h2 := hO (.tele (Γ ++ [A]) Δ) dΔ (by gmo_kid)
      have h3 := gcApp_cost gtSrt Γ [A]
      simp only [check]
      gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortSym_cut (P : Pres) (dσ : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortSym dσ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dσ)] gtSortSymF (gtBool (check P J (.sortSym dσ))) (gcLoc P J (.sortSym dσ)) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, σ⟩ := A
    cases hS : P[S]? with
    | none =>
      have hn := gcNthP_cost P S _ hS
      simp only [check, hS]
      gmo_run
    | some D =>
      have hn := gcNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := hO (.args Γ σ σ Δ) dσ (by gmo_kid)
        simp only [check, hS]
        gmo_run
      | _ => simp only [check, hS]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoVar_cut (P : Pres) (dΓ : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.var dΓ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dΓ)] gtVarF (gtBool (check P J (.var dΓ))) (gcLoc P J (.var dΓ)) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      have h := hO (.ctx Γ) dΓ (by gmo_kid)
      cases hi : Γ[i]? with
      | none =>
        have hn := gcNthC_cost Γ i _ hi
        simp only [check, hi]
        gmo_run
      | some B =>
        have hn := gcNthC_cost Γ i _ hi
        have he := gcEqSrt_cost B A
        simp only [check, hi]
        gmo_run
    | op f σ => simp only [check]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoOp_cut (P : Pres) (dσ : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.op dσ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dσ)] gtOpF (gtBool (check P J (.op dσ))) (gcLoc P J (.op dσ)) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f σ =>
      cases hf : P[f]? with
      | none =>
        have hn := gcNthP_cost P f _ hf
        simp only [check, hf]
        gmo_run
      | some D =>
        have hn := gcNthP_cost P f _ hf
        cases D with
        | op Δ B =>
          have hD := gcDecl_le hf
          have h1 := gcEqSrt_cost (B.subst σ) A
          have h2 := gcSubstS_cost σ B
          have h3 := hO (.args Γ σ σ Δ) dσ (by gmo_kid)
          simp only [check, hf]
          gmo_run
        | _ => simp only [check, hf]; gmo_run
    | var i => simp only [check]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoConv_cut (P : Pres) (A : Srt) (dt dAB : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.conv A dt dAB) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] gtConvF
      (gtBool (check P J (.conv A dt dAB))) (gcLoc P J (.conv A dt dAB)) := by
  cases J with
  | tm Γ t B =>
    have h1 := hO (.tm Γ t A) dt (by gmo_kid)
    have h2 := hO (.sortEq Γ A B) dAB (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoRefl_cut (P : Pres) (dt : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.refl dt) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dt)] gtReflF (gtBool (check P J (.refl dt))) (gcLoc P J (.refl dt)) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := gcEqTm_cost t u
    have h2 := hO (.tm Γ t A) dt (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSymm_cut (P : Pres) (d : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.symm d) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv d)] gtSymmF (gtBool (check P J (.symm d))) (gcLoc P J (.symm d)) := by
  cases J with
  | tmEq Γ t u A =>
    have h := hO (.tmEq Γ u t A) d (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoTrans_cut (P : Pres) (u : Tm) (d1 d2 : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.trans u d1 d2) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtTm u) (.fork (gtDeriv d1) (gtDeriv d2)))] gtTransF
      (gtBool (check P J (.trans u d1 d2))) (gcLoc P J (.trans u d1 d2)) := by
  cases J with
  | tmEq Γ t v A =>
    have h1 := hO (.tmEq Γ t u A) d1 (by gmo_kid)
    have h2 := hO (.tmEq Γ u v A) d2 (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoConvEq_cut (P : Pres) (A : Srt) (d dAB : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.convEq A d dAB) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv d) (gtDeriv dAB)))] gtConvEqF
      (gtBool (check P J (.convEq A d dAB))) (gcLoc P J (.convEq A d dAB)) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := hO (.tmEq Γ t u A) d (by gmo_kid)
    have h2 := hO (.sortEq Γ A B) dAB (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoOpCong_cut (P : Pres) (d : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.opCong d) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv d)] gtOpCongF (gtBool (check P J (.opCong d))) (gcLoc P J (.opCong d)) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f σ =>
      cases u with
      | op g τ =>
        have he := gcEqNat_cost f g
        cases hf : P[f]? with
        | none =>
          have hn := gcNthP_cost P f _ hf
          simp only [check, hf]
          gmo_run
        | some D =>
          have hn := gcNthP_cost P f _ hf
          cases D with
          | op Δ B =>
            have hD := gcDecl_le hf
            have h1 := gcEqSrt_cost (B.subst σ) A
            have h2 := gcSubstS_cost σ B
            have h3 := hO (.argsEq Γ σ σ τ Δ) d (by gmo_kid)
            simp only [check, hf]
            gmo_run
          | _ => simp only [check, hf]; gmo_run
      | var j => simp only [check]; gmo_run
    | var i => cases u <;> (simp only [check]; gmo_run)
  | _ => simp only [check]; gmo_run

theorem gmoAx_cut (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.ax k σ dσ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtAxF
      (gtBool (check P J (.ax k σ dσ))) (gcLoc P J (.ax k σ dσ)) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none =>
      have hn := gcNthP_cost P k _ hk
      simp only [check, hk]
      gmo_run
    | some D =>
      have hn := gcNthP_cost P k _ hk
      cases D with
      | ax Δ l r B =>
        have hD := gcDecl_le hk
        have h1 := gcEqTm_cost (l.subst σ) t
        have h2 := gcEqTm_cost (r.subst σ) u
        have h3 := gcEqSrt_cost (B.subst σ) A
        have h4 := gcSubst_cost σ l
        have h5 := gcSubst_cost σ r
        have h6 := gcSubstS_cost σ B
        have h7 := hO (.args Γ σ σ Δ) dσ (by gmo_kid)
        simp only [check, hk]
        gmo_run
      | _ => simp only [check, hk]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortRefl_cut (P : Pres) (d : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortRefl d) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv d)] gtSortReflF (gtBool (check P J (.sortRefl d))) (gcLoc P J (.sortRefl d)) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := gcEqSrt_cost A B
    have h2 := hO (.sort Γ A) d (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortSymm_cut (P : Pres) (d : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortSymm d) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv d)] gtSortSymmF (gtBool (check P J (.sortSymm d))) (gcLoc P J (.sortSymm d)) := by
  cases J with
  | sortEq Γ A B =>
    have h := hO (.sortEq Γ B A) d (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortTrans_cut (P : Pres) (B : Srt) (d1 d2 : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortTrans B d1 d2) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtSrt B) (.fork (gtDeriv d1) (gtDeriv d2)))] gtSortTransF
      (gtBool (check P J (.sortTrans B d1 d2))) (gcLoc P J (.sortTrans B d1 d2)) := by
  cases J with
  | sortEq Γ A C =>
    have h1 := hO (.sortEq Γ A B) d1 (by gmo_kid)
    have h2 := hO (.sortEq Γ B C) d2 (by gmo_kid)
    simp only [check]
    gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortCong_cut (P : Pres) (d : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortCong d) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv d)] gtSortCongF (gtBool (check P J (.sortCong d))) (gcLoc P J (.sortCong d)) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    have he := gcEqNat_cost S S'
    cases hS : P[S]? with
    | none =>
      have hn := gcNthP_cost P S _ hS
      simp only [check, hS]
      gmo_run
    | some D =>
      have hn := gcNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := hO (.argsEq Γ σ σ τ Δ) d (by gmo_kid)
        simp only [check, hS]
        gmo_run
      | _ => simp only [check, hS]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoSortAx_cut (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.sortAx k σ dσ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtSortAxF
      (gtBool (check P J (.sortAx k σ dσ))) (gcLoc P J (.sortAx k σ dσ)) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none =>
      have hn := gcNthP_cost P k _ hk
      simp only [check, hk]
      gmo_run
    | some D =>
      have hn := gcNthP_cost P k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have hD := gcDecl_le hk
        have h1 := gcEqSrt_cost (A'.subst σ) A
        have h2 := gcEqSrt_cost (B'.subst σ) B
        have h3 := gcSubstS_cost σ A'
        have h4 := gcSubstS_cost σ B'
        have h5 := hO (.args Γ σ σ Δ) dσ (by gmo_kid)
        simp only [check, hk]
        gmo_run
      | _ => simp only [check, hk]; gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoArgsNil_cut (P : Pres) (dΓ : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.argsNil dΓ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dΓ)] gtArgsNilF (gtBool (check P J (.argsNil dΓ))) (gcLoc P J (.argsNil dΓ)) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts <;> cases Δ
    · have h := hO (.ctx Γ) dΓ (by gmo_kid)
      simp only [check]; gmo_run
    all_goals (simp only [check]; gmo_run)
  | _ => simp only [check]; gmo_run

theorem gmoArgsCons_cut (P : Pres) (d ds : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.argsCons d ds) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsConsF
      (gtBool (check P J (.argsCons d ds))) (gcLoc P J (.argsCons d ds)) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp only [check]; gmo_run
    | cons t ts =>
      cases Δ with
      | nil => simp only [check]; gmo_run
      | cons A Δ =>
        have h1 := hO (.tm Γ t (A.subst σ)) d (by gmo_kid)
        have h2 := hO (.args Γ σ ts Δ) ds (by gmo_kid)
        have h3 := gcSubstS_cost σ A
        simp only [check]
        gmo_run
  | _ => simp only [check]; gmo_run

theorem gmoArgsEqNil_cut (P : Pres) (dΓ : Deriv) (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.argsEqNil dΓ) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (gtDeriv dΓ)] gtArgsEqNilF
      (gtBool (check P J (.argsEqNil dΓ))) (gcLoc P J (.argsEqNil dΓ)) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss <;> cases ts <;> cases Δ
    · have h := hO (.ctx Γ) dΓ (by gmo_kid)
      simp only [check]; gmo_run
    all_goals (simp only [check]; gmo_run)
  | _ => simp only [check]; gmo_run

theorem gmoArgsEqCons_cut (P : Pres) (d ds : Deriv)
    (J : Judgement) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J (.argsEqCons d ds) O) :
    Tree.gmoRunLe gtProg 5 O [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsEqConsF
      (gtBool (check P J (.argsEqCons d ds))) (gcLoc P J (.argsEqCons d ds)) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => cases ts <;> cases Δ <;> (simp only [check]; gmo_run)
    | cons s ss =>
      cases ts with
      | nil => cases Δ <;> (simp only [check]; gmo_run)
      | cons t ts =>
        cases Δ with
        | nil => simp only [check]; gmo_run
        | cons A Δ =>
          have h1 := hO (.tmEq Γ s t (A.subst σ)) d (by gmo_kid)
          have h2 := hO (.argsEq Γ σ ss ts Δ) ds (by gmo_kid)
          have h3 := gcSubstS_cost σ A
          simp only [check]
          gmo_run
  | _ => simp only [check]; gmo_run

/-! ## One node -/

/-- **One node of the first-order checker, its premises cut**: at most
`gcLoc P J d + 100` steps. -/
theorem gmoChk_local (P : Pres) (J : Judgement) (d : Deriv) {O : Tree → Tree → Prop}
    (hO : gmoOracleOK P J d O) :
    Tree.gmoRunLe gtProg 5 O [gtEnc P J d] gtChkF (gtBool (check P J d)) (gcLoc P J d + 100) := by
  cases d with
  | teleNil => have h := gmoTeleNil_cut P J (O := O); gmo_run
  | teleCons dA dΔ => have h := gmoTeleCons_cut P dA dΔ J hO; gmo_run
  | sortSym d => have h := gmoSortSym_cut P d J hO; gmo_run
  | var d => have h := gmoVar_cut P d J hO; gmo_run
  | op d => have h := gmoOp_cut P d J hO; gmo_run
  | conv A d1 d2 => have h := gmoConv_cut P A d1 d2 J hO; gmo_run
  | refl d => have h := gmoRefl_cut P d J hO; gmo_run
  | symm d => have h := gmoSymm_cut P d J hO; gmo_run
  | trans u d1 d2 => have h := gmoTrans_cut P u d1 d2 J hO; gmo_run
  | convEq A d1 d2 => have h := gmoConvEq_cut P A d1 d2 J hO; gmo_run
  | opCong d => have h := gmoOpCong_cut P d J hO; gmo_run
  | ax k σ d => have h := gmoAx_cut P k σ d J hO; gmo_run
  | sortRefl d => have h := gmoSortRefl_cut P d J hO; gmo_run
  | sortSymm d => have h := gmoSortSymm_cut P d J hO; gmo_run
  | sortTrans B d1 d2 => have h := gmoSortTrans_cut P B d1 d2 J hO; gmo_run
  | sortCong d => have h := gmoSortCong_cut P d J hO; gmo_run
  | sortAx k σ d => have h := gmoSortAx_cut P k σ d J hO; gmo_run
  | argsNil d => have h := gmoArgsNil_cut P d J hO; gmo_run
  | argsCons d1 d2 => have h := gmoArgsCons_cut P d1 d2 J hO; gmo_run
  | argsEqNil d => have h := gmoArgsEqNil_cut P d J hO; gmo_run
  | argsEqCons d1 d2 => have h := gmoArgsEqCons_cut P d1 d2 J hO; gmo_run

/-- The oracle of a node: `check`'s verdict at the codes of its premises. -/
def gmoOrc (P : Pres) (J : Judgement) (d : Deriv) : Tree → Tree → Prop :=
  fun a r => ∃ J' d', (J', d') ∈ gmoKids P J d ∧ a = gtEnc P J' d' ∧ r = gtBool (check P J' d')

/-- The cache of the checker's answers at the premises is correct. -/
theorem gmoOrc_ok (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.CacheOK (gmoChkC (gmoOrc P J d)) := by
  rintro x a r ⟨rfl, J', d', _, rfl, rfl⟩
  exact (gxCheckT_total P J' d').evalD

/-- **One node of the checker tree**: it answers within
`437 (gcLoc P J d + 100) + 18` steps outside its hits on the checker's own
answers at the premises. -/
theorem gmoNode (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.gmoCR (gmoChkC (gmoOrc P J d)) gxCheckT (gtEnc P J d) (gtBool (check P J d))
      (437 * (gcLoc P J d + 100) + 18) :=
  gmoCheckT_cut (gmoChk_local P J d fun J' d' h => ⟨J', d', h, rfl, rfl⟩)

/-! ## The memo on the checker tree -/

/-- The application of the checker tree to the code of `(P, J, d)`. -/
def gmoKey (P : Pres) (q : Judgement × Deriv) : Tree × Tree := (gxCheckT, gtEnc P q.1 q.2)

/-- The weight of an application of the checker tree: the bound of `gmoNode`
when it is the code of some `(P, J, d)`. -/
noncomputable def gmoW (P : Pres) (x : Tree × Tree) : Nat := by
  classical
  exact if h : ∃ q : Judgement × Deriv, x = gmoKey P q then
    437 * (gcLoc P (Classical.choose h).1 (Classical.choose h).2 + 100) + 18 else 0

theorem gmoW_key (P : Pres) (q : Judgement × Deriv) :
    gmoW P (gmoKey P q) = 437 * (gcLoc P q.1 q.2 + 100) + 18 := by
  unfold gmoW
  split
  · rename_i h
    have e := Classical.choose_spec h
    have e' : gtEnc P q.1 q.2 = gtEnc P (Classical.choose h).1 (Classical.choose h).2 :=
      (Prod.mk.inj e).2
    obtain ⟨_, e1, e2⟩ := gtEnc_injective e'
    rw [← e1, ← e2]
  · rename_i h
    exact absurd ⟨q, rfl⟩ h

/-- **disp's memo on the checker tree.** For a list `F` of goals with
derivations, closed under premises, the memoizing evaluator, from the empty
table, runs the checker tree on the code of each member within the sum over
`F` of the bounds of `gmoNode`. -/
theorem gmoCheckT_memo {P : Pres} {F : List (Judgement × Deriv)}
    (hF : ∀ q ∈ F, ∀ k ∈ gmoKids P q.1 q.2, k ∈ F) {J : Judgement} {d : Deriv}
    (hJ : (J, d) ∈ F) {r : Tree} {n : Nat} {M' : Tree.Memo}
    (h : Tree.EvalMS .app [] gxCheckT (gtEnc P J d) r n M') :
    n ≤ Tree.gmoSum (gmoW P) (F.map (gmoKey P)) := by
  refine Tree.gmoMemo_bound (Q := F.map (gmoKey P)) (q := gmoKey P (J, d)) ?_
    (List.mem_map.2 ⟨(J, d), hJ, rfl⟩) h
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  refine ⟨gmoChkC (gmoOrc P q.1 q.2), _, _, gmoOrc_ok P q.1 q.2, ?_, gmoNode P q.1 q.2,
    Nat.le_of_eq (gmoW_key P q).symm⟩
  rintro y a s ⟨rfl, J', d', hk, rfl, rfl⟩
  refine ⟨List.mem_map.2 ⟨(J', d'), hF q hq (J', d') hk, rfl⟩, ?_⟩
  intro e
  have e' : gtEnc P J' d' = gtEnc P q.1 q.2 := (Prod.mk.inj e).2
  obtain ⟨_, _, e2⟩ := gtEnc_injective e'
  have := gmoKids_lt hk
  rw [e2] at this
  exact Nat.lt_irrefl _ this

end Gat
end TreeCalculus
