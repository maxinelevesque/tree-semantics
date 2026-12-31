/-
# The search runs as a tree

`GatSearch` defines a budgeted, always-checked derivation search as Lean
functions; `GatSearchProg` writes it as the first-order program `gsProg`.
Here every function of the program is proved to compute its Lean
counterpart on codes, and the compiler of `GatRun` turns the program into a
closed, runnable tree `gsSearchT = fxEntry gsProg 65`:

  `Eval gsSearchT (gsIn P pool n k J) (gtOpt gtDeriv (gsSearchWith P pool J n k))`

for every presentation, pool, fuel, equational budget and judgement
(`gsSearchT_spec`). The tree computes the *checked* search: it runs the
search (function 31) and then the checker (function 5, the program of
`gxCheckT`) on the answer, inside the same run.

**What follows for the tree.**
* Soundness: whatever derivation the tree returns, `check` accepts it and the
  judgement is derivable (`gsSearchT_sound`).
* Completeness in the limit: with the generated pool `gsTerms k`, a derivable
  judgement is found by the tree at every budget from some `k₀` on
  (`gsSearchT_complete`).
* No budget is complete: at fuel `n`, with any pool and equational budget,
  the tree answers `none` on the derivable context of `n` copies of `M`
  (`gsSearchT_incomplete`).
* A run of the stack machine `fxRun` on `gsSearchT` gives the search's answer
  (`gsRun_search`), and some run does (`gsRun_total`); `GatSearchDemo` runs it.

**How the proofs go.** Every function is proved by evaluating its body with
the tactic `gs_step`, which applies the rules of `Run` and a few derived
rules matching the program's idioms (first success, a node over found
premises, spending the equational budget, an equality test): each derived
rule reads the shape of the Lean function off the expected result, so the
program and the Lean function are matched construct by construct. Calls whose
result the expected result determines are discharged by the call lemmas
`gs…_c`; the others (lookups, matching) by explicit hypotheses. The search is
proved by induction on the fuel (`gsFind_run`), loops by induction on their
lists.

* `gs_case`, `gs_case_call`, `gs_or_run`, `gs_map_run`, `gs_both_run`, `gs_down_run`, `gs_ite_run`, `gs_step`
                                  derived rules and the tactic
* `gsSorts_run`, `gsSyn_run`, `gsNones_run`, `gsSet_run`, `gsAllSome_run`, `gsMatch_run`,
  `gsMatchL_run`, `gsMatchAll_run`, `gsConsAll_run`, `gsProd_run`, `gsTuples_run`, `gsCands_run`,
  `gsRw1_run`, `gsRw_run`         the helpers compute their Lean counterparts
* `GsIH`, `gsTmSyn_run`, `gsConvLoop_run`, …, `gsArgsEqH_run`   one level of the search,
                                  given the level below
* **`gsFind_run`**                **`Run gsProg [gsIn P pool n k J] gsFindF
                                  (gtOpt gtDeriv (gsFind P pool n k J))`**
* `gsSearchF_run`, `gsSearchF_run_iff`   the checked search, exactly
* `gsProgT`, **`gsSearchT`**, **`gsSearchT_spec`**, `gsSearchT_total`
* **`gsSearchT_sound`**, **`gsSearchT_complete`**, **`gsSearchT_incomplete`**
* `gsRun_search`, `gsRun_total`   the stack machine runs the tree

Not proved here. Nothing is said about trees that are not codes. The pool is
part of the input: the generated pool `gsTerms k` of `gsSearch` is computed
in Lean, not by the tree, so the tree computes `gsSearch P J k` when given
`gsTerms k` (`gsSearchT_gsSearch`), and completeness in the limit holds for
the tree only with that input. No bound on the cost of the tree is proved;
the step counts of `GatSearchDemo` are measurements.
-/
import TreeCalculus.GatSearchProg

namespace TreeCalculus
namespace Gat
open Examples

/-! The bodies of the program's functions are unfolded only on purpose (`unfold`), so
that a call is always matched against its lemma, never evaluated in place. -/
attribute [local irreducible] gtEqF gtNthF gtAppF gtSubstF gtSubstLF gtChkF
attribute [local irreducible] gsFindF gsTeleHF gsSortHF gsTmHF gsTmEqHF gsSortEqHF gsArgsHF gsArgsEqHF gsTmSynF gsSynF gsSortsF gsConvLoopF gsReflF gsOpCongF gsAxLoopF gsSigLoopF gsCandsF gsMatchAllF
attribute [local irreducible] gsMatchF gsMatchLF gsSetF gsNonesF gsAllSomeF gsTuplesF gsProdF gsConsAllF gsRwF gsRw1F gsTransLoopF gsConvEqLoopF gsSortReflF gsSortAxLoopF gsSortCongF gsSortTransLoopF gsSearchF

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## Derived rules for the program's idioms -/

/-- What a `case` does once its scrutinee is known. -/
def gsBr (env : List Tree) (e0 e1 e2 : Tree.FO) (r : Tree) : Tree → Prop
  | .leaf => Tree.Run gsProg env e0 r
  | .stem u => Tree.Run gsProg (u :: env) e1 r
  | .fork u v => Tree.Run gsProg (v :: u :: env) e2 r

theorem gs_case {env : List Tree} {e e0 e1 e2 : Tree.FO} {r t : Tree} (h : Tree.Run gsProg env e t)
    (k : gsBr env e0 e1 e2 r t) : Tree.Run gsProg env (.case e e0 e1 e2) r := by
  cases t with
  | leaf => exact .caseLeaf h k
  | stem u => exact .caseStem h k
  | fork u v => exact .caseFork h k

/-- A `case` on a call: the argument, the program's function, its run, the
branch. -/
theorem gs_case_call {env : List Tree} {f : Nat} {e e0 e1 e2 : Tree.FO} {r : Tree} {a t : Tree}
    {body : Tree.FO} (he : Tree.Run gsProg env e a) (hl : gsProg[f]? = some body)
    (hb : Tree.Run gsProg [a] body t) (k : gsBr env e0 e1 e2 r t) :
    Tree.Run gsProg env (.case (.call f e) e0 e1 e2) r :=
  gs_case (.call he hl hb) k

/-- First success (`gsOr`). -/
theorem gs_or_run {env : List Tree} {e1 e2 : Tree.FO} {o1 o2 : Option Deriv}
    (h1 : Tree.Run gsProg env e1 (gtOpt gtDeriv o1))
    (h2 : o1 = none → Tree.Run gsProg env e2 (gtOpt gtDeriv o2)) :
    Tree.Run gsProg env (.case e1 e2 (.stem (.var 0)) .leaf) (gtOpt gtDeriv (gsOr o1 o2)) := by
  cases o1 with
  | none => exact .caseLeaf h1 (h2 rfl)
  | some d => exact .caseStem h1 (.stem (.var rfl))

/-- A node over one found premise (`gsMap`). -/
theorem gs_map_run {env : List Tree} {e nodeE : Tree.FO} {f : Deriv → Deriv} {o : Option Deriv}
    (h : Tree.Run gsProg env e (gtOpt gtDeriv o))
    (hn : ∀ d, Tree.Run gsProg (gtDeriv d :: env) nodeE (gtDeriv (f d))) :
    Tree.Run gsProg env (.case e .leaf (.stem nodeE) .leaf) (gtOpt gtDeriv (gsMap f o)) := by
  cases o with
  | none => exact .caseLeaf h .leaf
  | some d => exact .caseStem h (.stem (hn d))

/-- A node over two found premises (`gsBoth`). -/
theorem gs_both_run {env : List Tree} {e1 e2 nodeE : Tree.FO} {f : Deriv → Deriv → Deriv}
    {o1 o2 : Option Deriv} (h1 : Tree.Run gsProg env e1 (gtOpt gtDeriv o1))
    (h2 : ∀ d1, Tree.Run gsProg (gtDeriv d1 :: env) e2 (gtOpt gtDeriv o2))
    (hn : ∀ d1 d2, Tree.Run gsProg (gtDeriv d2 :: gtDeriv d1 :: env) nodeE (gtDeriv (f d1 d2))) :
    Tree.Run gsProg env (.case e1 .leaf (.case e2 .leaf (.stem nodeE) .leaf) .leaf)
      (gtOpt gtDeriv (gsBoth f o1 o2)) := by
  cases o1 with
  | none => exact .caseLeaf h1 .leaf
  | some d1 =>
    cases o2 with
    | none => exact .caseStem h1 (.caseLeaf (h2 d1) .leaf)
    | some d2 => exact .caseStem h1 (.caseStem (h2 d1) (.stem (hn d1 d2)))

/-- Spending the equational budget (`gsDown`). -/
theorem gs_down_run {env : List Tree} {eK body : Tree.FO} {k : Nat} {f : Nat → Option Deriv}
    (hK : Tree.Run gsProg env eK (Tree.num k))
    (hb : ∀ k', Tree.Run gsProg (Tree.num k' :: env) body (gtOpt gtDeriv (f k'))) :
    Tree.Run gsProg env (.case eK .leaf body .leaf) (gtOpt gtDeriv (gsDown k f)) := by
  cases k with
  | zero => exact .caseLeaf hK .leaf
  | succ k' => exact .caseStem hK (hb k')

theorem gsEq_run (a b : Tree) : Tree.Run gsProg [.fork a b] gtEqF (gtBool (decide (a = b))) :=
  gs_lift (gtEq_run a b)

/-- An equality test of codes (function 0), read as an `if`. -/
theorem gs_ite_run {α β : Type} [DecidableEq α] {c : α → Tree} (hc : ∀ {x y : α}, c x = c y ↔ x = y)
    {env : List Tree} {eA eB eE eT : Tree.FO} {x y : α} {F : β → Tree} {a b : β}
    (hA : Tree.Run gsProg env eA (c x)) (hB : Tree.Run gsProg env eB (c y))
    (ht : x = y → Tree.Run gsProg (.leaf :: env) eT (F a))
    (he : x ≠ y → Tree.Run gsProg env eE (F b)) :
    Tree.Run gsProg env (.case (.call 0 (.fork eA eB)) eE eT .leaf) (F (if x = y then a else b)) := by
  have hq := gsEq_run (c x) (c y)
  by_cases h : x = y
  · rw [ite_eq_left h]
    have e : decide (c x = c y) = true := decide_eq_true (hc.2 h)
    rw [e] at hq
    exact .caseStem (.call (.fork hA hB) rfl hq) (ht h)
  · rw [ite_eq_right h]
    have e : decide (c x = c y) = false := decide_eq_false (fun h' => h (hc.1 h'))
    rw [e] at hq
    exact .caseLeaf (.call (.fork hA hB) rfl hq) (he h)

/-! ## The checker's helpers, in the search program -/

theorem gsNth_run {α : Type} (f : α → Tree) (l : List α) (k : Nat) (o : Option α) (h : l[k]? = o) :
    Tree.Run gsProg [.fork (Tree.num k) (Tree.encEnv (l.map f))] gtNthF (gtOpt f o) :=
  gs_lift (gtNth_run f l k o h)

theorem gsApp_c {α : Type} {f : α → Tree} {l1 l2 : List α} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (Tree.encEnv (l1.map f)) (Tree.encEnv (l2.map f)))) :
    Tree.Run gsProg env (.call 2 e) (Tree.encEnv ((l1 ++ l2).map f)) :=
  .call h rfl (gs_lift (gtApp_run f l1 l2))

theorem gsAppTms_c {l1 l2 : List Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms l1) (gtTms l2))) :
    Tree.Run gsProg env (.call 2 e) (gtTms (l1 ++ l2)) := by
  have h' := gs_lift (gtApp_run gtTm l1 l2)
  rw [← gtTms_encEnv, ← gtTms_encEnv, ← gtTms_encEnv] at h'
  exact .call h rfl h'

theorem gsSubst_c {σ : List Tm} {t : Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms σ) (gtTm t))) :
    Tree.Run gsProg env (.call 3 e) (gtTm (t.subst σ)) :=
  .call h rfl (gs_lift (gtSubst_run σ t))

theorem gsSubstS_c {σ : List Tm} {A : Srt} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms σ) (gtSrt A))) :
    Tree.Run gsProg env (.call 3 e) (gtSrt (A.subst σ)) :=
  .call h rfl (gs_lift (gtSubstS_run σ A))

theorem gsSubstL_c {σ ts : List Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms σ) (gtTms ts))) :
    Tree.Run gsProg env (.call 4 e) (gtTms (Tm.substL σ ts)) :=
  .call h rfl (gs_lift (gtSubstL_run σ ts))

theorem gsChk_run (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Run gsProg [gtEnc P J d] gtChkF (gtBool (check P J d)) :=
  gs_lift ((gtChk_run_iff P J d _).2 rfl)

/-! ## The tactic -/

/-- Lists of substitutions as trees. -/
def gsLL (L : List (List Tm)) : Tree := Tree.encEnv (L.map gtTms)

/-- What the search one level down does: the hypothesis of the handlers. -/
def GsIH (P : Pres) (pool : List Tm) (n : Nat) : Prop :=
  ∀ k J, Tree.Run gsProg [gsIn P pool n k J] gsFindF (gtOpt gtDeriv (gsFind P pool n k J))

theorem gsFind_c {P : Pres} {pool : List Tm} {n : Nat} (hS : GsIH P pool n) {k : Nat} {J : Judgement}
    {env : List Tree} {e : Tree.FO} (h : Tree.Run gsProg env e (gsIn P pool n k J)) :
    Tree.Run gsProg env (.call 31 e) (gtOpt gtDeriv (gsFind P pool n k J)) :=
  .call h rfl (hS k J)

/-- One step of a run of the search program: a hypothesis, a rule of `Run`, a
derived rule, or a call whose result the expected result determines. -/
syntax "gs_step" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gs_step) => `(tactic| first
    | exact Tree.Run.var rfl
    | exact Tree.Run.leaf
    | refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    | refine Tree.Run.stem ?_
    | refine Tree.Run.fork ?_ ?_
    | refine gs_or_run ?_ (fun _ => ?_)
    | refine gs_map_run ?_ (fun _ => ?_)
    | refine gs_both_run ?_ (fun _ => ?_) (fun _ _ => ?_)
    | refine gs_down_run ?_ (fun _ => ?_)
    | refine gs_ite_run gtTm_eq ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    | refine gs_ite_run gtSrt_eq ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    | refine gs_ite_run gtTms_eq ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    | refine gs_ite_run gt_num_eq ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    | refine gsFind_c ‹_› ?_
    | refine gsSubst_c ?_
    | refine gsSubstS_c ?_
    | refine gsSubstL_c ?_
    | refine gsAppTms_c ?_
    | refine gsApp_c ?_
    | refine gsSorts_c ?_
    | refine gsSyn_c ?_
    | refine gsNones_c ?_
    | refine gsSet_c ?_
    | refine gsAllSome_c ?_
    | refine gsConsAll_c ?_
    | refine gsProd_c ?_
    | refine gsTuples_c ?_
    | refine gsCands_c ?_
    | refine gsRw1_c ?_
    | refine gsRw_c ?_
    | refine gsTmSyn_c ‹_› ?_
    | refine gsConvLoop_c ‹_› ?_
    | refine gsRefl_c ‹_› ?_
    | refine gsOpCong_c ‹_› ?_
    | refine gsSigLoop_c ‹_› (fun _ _ => by rfl) ?_
    | refine gsAxLoop_c ‹_› ?_
    | refine gsTransLoop_c ‹_› ?_
    | refine gsConvEqLoop_c ‹_› ?_
    | refine gsSortRefl_c ‹_› ?_
    | refine gsSortAxLoop_c ‹_› ?_
    | refine gsSortCong_c ‹_› ?_
    | refine gsSortTransLoop_c ‹_› ?_
    | refine gs_case_call ?_ (by rfl) (by assumption) ?_
    | refine Tree.Run.call ?_ (by rfl) (by assumption)
    | assumption
    | (simp only [gsBr, gtOpt, gtBool]))

/-! ## The helpers compute their Lean counterparts -/

theorem gsSorts_run : ∀ pool : List Tm, Tree.Run gsProg [gtTms pool] gsSortsF (gtCtx (gsSorts pool))
  | [] => by unfold gsSortsF; repeat gs_step
  | .var i :: ps => by
    have ih := gsSorts_run ps
    unfold gsSortsF
    repeat gs_step
  | .op s a :: ps => by
    have ih := gsSorts_run ps
    unfold gsSortsF
    repeat gs_step

theorem gsSorts_c {pool : List Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (gtTms pool)) :
    Tree.Run gsProg env (.call 41 e) (gtCtx (gsSorts pool)) := .call h rfl (gsSorts_run pool)

theorem gsSyn_run (P : Pres) (Γ : Ctx) (t : Tm) :
    Tree.Run gsProg [.fork (gtPres P) (.fork (gtCtx Γ) (gtTm t))] gsSynF (gtCtx (gsSyn P Γ t)) := by
  cases t with
  | var i =>
    have hn := gsNth_run gtSrt Γ i _ rfl
    cases h : Γ[i]? with
    | none =>
      rw [h] at hn
      simp only [gsSyn, h]
      unfold gsSynF
      repeat gs_step
    | some B =>
      rw [h] at hn
      simp only [gsSyn, h]
      unfold gsSynF
      repeat gs_step
  | op f σ =>
    have hn := gsNth_run gtDecl P f _ rfl
    cases h : P[f]? with
    | none =>
      rw [h] at hn
      simp only [gsSyn, h]
      unfold gsSynF
      repeat gs_step
    | some D =>
      rw [h] at hn
      cases D with
      | op Δ B =>
        simp only [gsSyn, h]
        unfold gsSynF
        repeat gs_step
      | sort Δ => simp only [gsSyn, h]; unfold gsSynF; repeat gs_step
      | ax Δ l r B => simp only [gsSyn, h]; unfold gsSynF; repeat gs_step
      | sortAx Δ A B => simp only [gsSyn, h]; unfold gsSynF; repeat gs_step

theorem gsSyn_c {P : Pres} {Γ : Ctx} {t : Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtPres P) (.fork (gtCtx Γ) (gtTm t)))) :
    Tree.Run gsProg env (.call 40 e) (gtCtx (gsSyn P Γ t)) := .call h rfl (gsSyn_run P Γ t)

theorem gsNones_run : ∀ Δ : Ctx, Tree.Run gsProg [gtCtx Δ] gsNonesF (gsAsg (gsNones Δ))
  | [] => by unfold gsNonesF; repeat gs_step
  | A :: Δ => by
    have ih := gsNones_run Δ
    unfold gsNonesF
    repeat gs_step

theorem gsNones_c {Δ : Ctx} {env : List Tree} {e : Tree.FO} (h : Tree.Run gsProg env e (gtCtx Δ)) :
    Tree.Run gsProg env (.call 52 e) (gsAsg (gsNones Δ)) := .call h rfl (gsNones_run Δ)

theorem gsSet_run (t : Tm) : ∀ (a : List (Option Tm)) (i : Nat),
    Tree.Run gsProg [.fork (Tree.num i) (.fork (gtTm t) (gsAsg a))] gsSetF (gsAsg (a.set i (some t)))
  | [], i => by unfold gsSetF; repeat gs_step
  | o :: a, 0 => by unfold gsSetF; repeat gs_step
  | o :: a, i + 1 => by
    have ih := gsSet_run t a i
    unfold gsSetF
    repeat gs_step

theorem gsSet_c {t : Tm} {a : List (Option Tm)} {i : Nat} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (Tree.num i) (.fork (gtTm t) (gsAsg a)))) :
    Tree.Run gsProg env (.call 51 e) (gsAsg (a.set i (some t))) := .call h rfl (gsSet_run t a i)

theorem gsAllSome_run : ∀ a : List (Option Tm), Tree.Run gsProg [gsAsg a] gsAllSomeF (gtOpt gtTms (gsAllSome a))
  | [] => by unfold gsAllSomeF; repeat gs_step
  | none :: a => by unfold gsAllSomeF; repeat gs_step
  | some t :: a => by
    have ih := gsAllSome_run a
    cases e : gsAllSome a with
    | none =>
      rw [e] at ih
      simp only [gsAllSome, e]
      unfold gsAllSomeF
      repeat gs_step
    | some ts =>
      rw [e] at ih
      simp only [gsAllSome, e]
      unfold gsAllSomeF
      repeat gs_step

theorem gsAllSome_c {a : List (Option Tm)} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (gsAsg a)) :
    Tree.Run gsProg env (.call 53 e) (gtOpt gtTms (gsAllSome a)) := .call h rfl (gsAllSome_run a)

mutual
theorem gsMatch_run : ∀ (p t : Tm) (a : List (Option Tm)),
    Tree.Run gsProg [.fork (gtTm p) (.fork (gtTm t) (gsAsg a))] gsMatchF (gtOpt gsAsg (gsMatch p t a))
  | .var i, t, a => by
    have hn := gsNth_run (gtOpt gtTm) a i _ rfl
    cases h : a[i]? with
    | none =>
      rw [h] at hn
      simp only [gsMatch, h]
      unfold gsMatchF
      repeat gs_step
    | some o =>
      rw [h] at hn
      cases o with
      | none =>
        simp only [gsMatch, h]
        unfold gsMatchF
        repeat gs_step
      | some t' =>
        simp only [gsMatch, h]
        unfold gsMatchF
        repeat gs_step
  | .op f ps, .var j, a => by
    simp only [gsMatch]
    unfold gsMatchF
    repeat gs_step
  | .op f ps, .op g ts, a => by
    have ih := gsMatchL_run ps ts a
    simp only [gsMatch]
    unfold gsMatchF
    repeat gs_step
theorem gsMatchL_run : ∀ (ps ts : List Tm) (a : List (Option Tm)),
    Tree.Run gsProg [.fork (gtTms ps) (.fork (gtTms ts) (gsAsg a))] gsMatchLF
      (gtOpt gsAsg (gsMatchL ps ts a))
  | [], [], a => by simp only [gsMatchL]; unfold gsMatchLF; repeat gs_step
  | [], _ :: _, a => by simp only [gsMatchL]; unfold gsMatchLF; repeat gs_step
  | _ :: _, [], a => by simp only [gsMatchL]; unfold gsMatchLF; repeat gs_step
  | p :: ps, t :: ts, a => by
    have hm := gsMatch_run p t a
    cases e : gsMatch p t a with
    | none =>
      rw [e] at hm
      simp only [gsMatchL, e]
      unfold gsMatchLF
      repeat gs_step
    | some a' =>
      rw [e] at hm
      have ih := gsMatchL_run ps ts a'
      simp only [gsMatchL, e]
      unfold gsMatchLF
      repeat gs_step
end

theorem gsMatchAll_run (Δ : Ctx) (pats tgts : List Tm) :
    Tree.Run gsProg [.fork (gtCtx Δ) (.fork (gtTms pats) (gtTms tgts))] gsMatchAllF
      (gtOpt gtTms (gsMatchAll Δ pats tgts)) := by
  have hm := gsMatchL_run pats tgts (gsNones Δ)
  cases e : gsMatchL pats tgts (gsNones Δ) with
  | none =>
    rw [e] at hm
    simp only [gsMatchAll, e]
    unfold gsMatchAllF
    repeat gs_step
  | some a =>
    rw [e] at hm
    simp only [gsMatchAll, e]
    unfold gsMatchAllF
    repeat gs_step

theorem gsConsAll_run (p : Tm) : ∀ T : List (List Tm),
    Tree.Run gsProg [.fork (gtTm p) (gsLL T)] gsConsAllF (gsLL (gsConsAll p T))
  | [] => by unfold gsConsAllF; repeat gs_step
  | σ :: T => by
    have ih := gsConsAll_run p T
    unfold gsConsAllF
    repeat gs_step

theorem gsConsAll_c {p : Tm} {T : List (List Tm)} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTm p) (gsLL T))) :
    Tree.Run gsProg env (.call 56 e) (gsLL (gsConsAll p T)) := .call h rfl (gsConsAll_run p T)

theorem gsProd_run (T : List (List Tm)) : ∀ ps : List Tm,
    Tree.Run gsProg [.fork (gtTms ps) (gsLL T)] gsProdF (gsLL (gsProd ps T))
  | [] => by unfold gsProdF; repeat gs_step
  | p :: ps => by
    have ih := gsProd_run T ps
    unfold gsProdF
    repeat gs_step

theorem gsProd_c {ps : List Tm} {T : List (List Tm)} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms ps) (gsLL T))) :
    Tree.Run gsProg env (.call 55 e) (gsLL (gsProd ps T)) := .call h rfl (gsProd_run T ps)

theorem gsTuples_run (pool : List Tm) : ∀ Δ : Ctx,
    Tree.Run gsProg [.fork (gtTms pool) (gtCtx Δ)] gsTuplesF (gsLL (gsTuples pool Δ))
  | [] => by unfold gsTuplesF; repeat gs_step
  | A :: Δ => by
    have ih := gsTuples_run pool Δ
    unfold gsTuplesF
    repeat gs_step

theorem gsTuples_c {pool : List Tm} {Δ : Ctx} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms pool) (gtCtx Δ))) :
    Tree.Run gsProg env (.call 54 e) (gsLL (gsTuples pool Δ)) := .call h rfl (gsTuples_run pool Δ)

theorem gsCands_run (pool : List Tm) (Δ : Ctx) (pats tgts : List Tm) :
    Tree.Run gsProg [.fork (gtTms pool) (.fork (gtCtx Δ) (.fork (gtTms pats) (gtTms tgts)))] gsCandsF
      (gsLL (gsCands pool Δ pats tgts)) := by
  have hm := gsMatchAll_run Δ pats tgts
  cases e : gsMatchAll Δ pats tgts with
  | none =>
    rw [e] at hm
    simp only [gsCands, e, gsOptL]
    unfold gsCandsF
    repeat gs_step
  | some σ =>
    rw [e] at hm
    simp only [gsCands, e, gsOptL]
    unfold gsCandsF
    repeat gs_step

theorem gsCands_c {pool : List Tm} {Δ : Ctx} {pats tgts : List Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtTms pool) (.fork (gtCtx Δ) (.fork (gtTms pats) (gtTms tgts))))) :
    Tree.Run gsProg env (.call 47 e) (gsLL (gsCands pool Δ pats tgts)) :=
  .call h rfl (gsCands_run pool Δ pats tgts)

theorem gsRw1_run (Δ : Ctx) (l r t : Tm) :
    Tree.Run gsProg [.fork (gtCtx Δ) (.fork (gtTm l) (.fork (gtTm r) (gtTm t)))] gsRw1F
      (gtTms (gsRw1 Δ l r t)) := by
  have hm := gsMatchAll_run Δ [l] [t]
  cases e : gsMatchAll Δ [l] [t] with
  | none =>
    rw [e] at hm
    simp only [gsRw1, e]
    unfold gsRw1F
    repeat gs_step
  | some σ =>
    rw [e] at hm
    simp only [gsRw1, e]
    unfold gsRw1F
    repeat gs_step

theorem gsRw1_c {Δ : Ctx} {l r t : Tm} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtCtx Δ) (.fork (gtTm l) (.fork (gtTm r) (gtTm t))))) :
    Tree.Run gsProg env (.call 58 e) (gtTms (gsRw1 Δ l r t)) := .call h rfl (gsRw1_run Δ l r t)

theorem gsRw_run (t : Tm) : ∀ Ps : Pres,
    Tree.Run gsProg [.fork (gtPres Ps) (gtTm t)] gsRwF (gtTms (gsRw t Ps))
  | [] => by unfold gsRwF; repeat gs_step
  | D :: Ps => by
    have ih := gsRw_run t Ps
    cases D with
    | ax Δ l r B => simp only [gsRw]; unfold gsRwF; repeat gs_step
    | sort Δ => simp only [gsRw]; unfold gsRwF; repeat gs_step
    | op Δ B => simp only [gsRw]; unfold gsRwF; repeat gs_step
    | sortAx Δ A B => simp only [gsRw]; unfold gsRwF; repeat gs_step

theorem gsRw_c {t : Tm} {Ps : Pres} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gtPres Ps) (gtTm t))) :
    Tree.Run gsProg env (.call 57 e) (gtTms (gsRw t Ps)) := .call h rfl (gsRw_run t Ps)



/-! ## One level of the search, given the level below -/

/-- The payload of a term judgement `Γ ⊢ t : A`. -/
abbrev gsPTm (Γ : Ctx) (t : Tm) (A : Srt) : Tree := .fork (gtCtx Γ) (.fork (gtTm t) (gtSrt A))

/-- The payload of a term equation `Γ ⊢ t = u : A`. -/
abbrev gsPEq (Γ : Ctx) (t u : Tm) (A : Srt) : Tree :=
  .fork (gtCtx Γ) (.fork (gtTm t) (.fork (gtTm u) (gtSrt A)))

/-- The payload of a sort equation `Γ ⊢ A = B`. -/
abbrev gsPSEq (Γ : Ctx) (A B : Srt) : Tree := .fork (gtCtx Γ) (.fork (gtSrt A) (gtSrt B))

section Level
variable {P : Pres} {pool : List Tm} {n : Nat}

theorem gsTmSyn_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t : Tm) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPTm Γ t A)] gsTmSynF
      (gtOpt gtDeriv (gsTmSyn P (gsFind P pool n k) Γ A t)) := by
  cases t with
  | var i =>
    have hn := gsNth_run gtSrt Γ i _ rfl
    cases h : Γ[i]? with
    | none => rw [h] at hn; simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
    | some B => rw [h] at hn; simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
  | op f σ =>
    have hn := gsNth_run gtDecl P f _ rfl
    cases h : P[f]? with
    | none => rw [h] at hn; simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
    | some D =>
      rw [h] at hn
      cases D with
      | op Δ B => simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
      | sort Δ => simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
      | ax Δ l r B => simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step
      | sortAx Δ A B => simp only [gsTmSyn, h]; unfold gsTmSynF; repeat gs_step

theorem gsTmSyn_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t : Tm} {A : Srt} {env : List Tree}
    {e : Tree.FO} (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (gsPTm Γ t A))) :
    Tree.Run gsProg env (.call 39 e) (gtOpt gtDeriv (gsTmSyn P (gsFind P pool n k) Γ A t)) :=
  .call h rfl (gsTmSyn_run hS k Γ t A)

theorem gsConvLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t : Tm) (A : Srt) :
    ∀ As : List Srt, Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gsPTm Γ t A) (gtCtx As))]
      gsConvLoopF (gtOpt gtDeriv (gsConvLoop (gsFind P pool n k) Γ t A As))
  | [] => by unfold gsConvLoopF; repeat gs_step
  | A' :: As => by
    have ih := gsConvLoop_run hS k Γ t A As
    simp only [gsConvLoop]
    unfold gsConvLoopF
    repeat gs_step

theorem gsConvLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t : Tm} {A : Srt} {As : List Srt}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (.fork (gsPTm Γ t A) (gtCtx As)))) :
    Tree.Run gsProg env (.call 42 e) (gtOpt gtDeriv (gsConvLoop (gsFind P pool n k) Γ t A As)) :=
  .call h rfl (gsConvLoop_run hS k Γ t A As)

theorem gsRefl_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t u : Tm) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPEq Γ t u A)] gsReflF
      (gtOpt gtDeriv (gsRefl (gsFind P pool n k) Γ t u A)) := by
  simp only [gsRefl]
  unfold gsReflF
  repeat gs_step

theorem gsRefl_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t u : Tm} {A : Srt} {env : List Tree}
    {e : Tree.FO} (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (gsPEq Γ t u A))) :
    Tree.Run gsProg env (.call 43 e) (gtOpt gtDeriv (gsRefl (gsFind P pool n k) Γ t u A)) :=
  .call h rfl (gsRefl_run hS k Γ t u A)

theorem gsOpCong_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t u : Tm) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPEq Γ t u A)] gsOpCongF
      (gtOpt gtDeriv (gsOpCong P (gsFind P pool n k) Γ t u A)) := by
  cases t with
  | var i => cases u <;> (simp only [gsOpCong]; unfold gsOpCongF; repeat gs_step)
  | op f σ =>
    cases u with
    | var j => simp only [gsOpCong]; unfold gsOpCongF; repeat gs_step
    | op g τ =>
      have hn := gsNth_run gtDecl P f _ rfl
      cases h : P[f]? with
      | none => rw [h] at hn; simp only [gsOpCong, h]; unfold gsOpCongF; repeat gs_step
      | some D =>
        rw [h] at hn
        cases D with
        | op Δ B => simp only [gsOpCong, h]; unfold gsOpCongF; repeat gs_step
        | sort Δ => simp only [gsOpCong, h]; unfold gsOpCongF; repeat gs_step
        | ax Δ l r B => simp only [gsOpCong, h]; unfold gsOpCongF; repeat gs_step
        | sortAx Δ A B => simp only [gsOpCong, h]; unfold gsOpCongF; repeat gs_step

theorem gsOpCong_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t u : Tm} {A : Srt} {env : List Tree}
    {e : Tree.FO} (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (gsPEq Γ t u A))) :
    Tree.Run gsProg env (.call 44 e) (gtOpt gtDeriv (gsOpCong P (gsFind P pool n k) Γ t u A)) :=
  .call h rfl (gsOpCong_run hS k Γ t u A)

theorem gsSigLoop_run (hS : GsIH P pool n) (k : Nat) (Γ Δ : Ctx) (pats tgts : List Tm)
    (mk : List Tm → Deriv → Deriv) (tag jc : Tree)
    (hmk : ∀ σ d, gtDeriv (mk σ d) = .fork tag (.fork jc (.fork (gtTms σ) (gtDeriv d)))) :
    ∀ σs : List (List Tm), Tree.Run gsProg
      [.fork (gsCode P pool n k) (.fork (.fork (gtCtx Γ) (.fork (gtCtx Δ) (.fork (gtTms pats) (gtTms tgts))))
        (.fork (.fork tag jc) (gsLL σs)))] gsSigLoopF
      (gtOpt gtDeriv (gsSigLoop (gsFind P pool n k) Γ Δ pats tgts mk σs))
  | [] => by unfold gsSigLoopF; repeat gs_step
  | σ :: σs => by
    have ih := gsSigLoop_run hS k Γ Δ pats tgts mk tag jc hmk σs
    simp only [gsSigLoop]
    unfold gsSigLoopF
    repeat (first | gs_step | rw [hmk])

theorem gsSigLoop_c (hS : GsIH P pool n) {k : Nat} {Γ Δ : Ctx} {pats tgts : List Tm}
    {mk : List Tm → Deriv → Deriv} {tag jc : Tree}
    (hmk : ∀ σ d, gtDeriv (mk σ d) = .fork tag (.fork jc (.fork (gtTms σ) (gtDeriv d))))
    {σs : List (List Tm)} {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gsCode P pool n k)
      (.fork (.fork (gtCtx Γ) (.fork (gtCtx Δ) (.fork (gtTms pats) (gtTms tgts))))
        (.fork (.fork tag jc) (gsLL σs))))) :
    Tree.Run gsProg env (.call 46 e) (gtOpt gtDeriv (gsSigLoop (gsFind P pool n k) Γ Δ pats tgts mk σs)) :=
  .call h rfl (gsSigLoop_run hS k Γ Δ pats tgts mk tag jc hmk σs)

theorem gsAxLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t u : Tm) (A : Srt) :
    ∀ (j : Nat) (Ps : Pres), Tree.Run gsProg
      [.fork (gsCode P pool n k) (.fork (gsPEq Γ t u A) (.fork (Tree.num j) (gtPres Ps)))] gsAxLoopF
      (gtOpt gtDeriv (gsAxLoop pool (gsFind P pool n k) Γ t u A j Ps))
  | j, [] => by unfold gsAxLoopF; repeat gs_step
  | j, D :: Ps => by
    have ih := gsAxLoop_run hS k Γ t u A (j + 1) Ps
    cases D with
    | ax Δ l r B => simp only [gsAxLoop]; unfold gsAxLoopF; repeat gs_step
    | sort Δ => simp only [gsAxLoop]; unfold gsAxLoopF; repeat gs_step
    | op Δ B => simp only [gsAxLoop]; unfold gsAxLoopF; repeat gs_step
    | sortAx Δ A B => simp only [gsAxLoop]; unfold gsAxLoopF; repeat gs_step

theorem gsAxLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t u : Tm} {A : Srt} {j : Nat} {Ps : Pres}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e
      (.fork (gsCode P pool n k) (.fork (gsPEq Γ t u A) (.fork (Tree.num j) (gtPres Ps))))) :
    Tree.Run gsProg env (.call 45 e) (gtOpt gtDeriv (gsAxLoop pool (gsFind P pool n k) Γ t u A j Ps)) :=
  .call h rfl (gsAxLoop_run hS k Γ t u A j Ps)

theorem gsTransLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t v : Tm) (A : Srt) :
    ∀ ws : List Tm, Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gsPEq Γ t v A) (gtTms ws))]
      gsTransLoopF (gtOpt gtDeriv (gsTransLoop (gsFind P pool n k) Γ t v A ws))
  | [] => by unfold gsTransLoopF; repeat gs_step
  | w :: ws => by
    have ih := gsTransLoop_run hS k Γ t v A ws
    simp only [gsTransLoop]
    unfold gsTransLoopF
    repeat gs_step

theorem gsTransLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t v : Tm} {A : Srt} {ws : List Tm}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (.fork (gsPEq Γ t v A) (gtTms ws)))) :
    Tree.Run gsProg env (.call 59 e) (gtOpt gtDeriv (gsTransLoop (gsFind P pool n k) Γ t v A ws)) :=
  .call h rfl (gsTransLoop_run hS k Γ t v A ws)

theorem gsConvEqLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t u : Tm) (A : Srt) :
    ∀ As : List Srt, Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gsPEq Γ t u A) (gtCtx As))]
      gsConvEqLoopF (gtOpt gtDeriv (gsConvEqLoop (gsFind P pool n k) Γ t u A As))
  | [] => by unfold gsConvEqLoopF; repeat gs_step
  | A' :: As => by
    have ih := gsConvEqLoop_run hS k Γ t u A As
    simp only [gsConvEqLoop]
    unfold gsConvEqLoopF
    repeat gs_step

theorem gsConvEqLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {t u : Tm} {A : Srt} {As : List Srt}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (.fork (gsPEq Γ t u A) (gtCtx As)))) :
    Tree.Run gsProg env (.call 60 e) (gtOpt gtDeriv (gsConvEqLoop (gsFind P pool n k) Γ t u A As)) :=
  .call h rfl (gsConvEqLoop_run hS k Γ t u A As)

theorem gsSortRefl_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A B : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPSEq Γ A B)] gsSortReflF
      (gtOpt gtDeriv (gsSortRefl (gsFind P pool n k) Γ A B)) := by
  simp only [gsSortRefl]
  unfold gsSortReflF
  repeat gs_step

theorem gsSortRefl_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {A B : Srt} {env : List Tree}
    {e : Tree.FO} (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (gsPSEq Γ A B))) :
    Tree.Run gsProg env (.call 61 e) (gtOpt gtDeriv (gsSortRefl (gsFind P pool n k) Γ A B)) :=
  .call h rfl (gsSortRefl_run hS k Γ A B)

theorem gsSortAxLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A B : Srt) :
    ∀ (j : Nat) (Ps : Pres), Tree.Run gsProg
      [.fork (gsCode P pool n k) (.fork (gsPSEq Γ A B) (.fork (Tree.num j) (gtPres Ps)))] gsSortAxLoopF
      (gtOpt gtDeriv (gsSortAxLoop pool (gsFind P pool n k) Γ A B j Ps))
  | j, [] => by unfold gsSortAxLoopF; repeat gs_step
  | j, D :: Ps => by
    have ih := gsSortAxLoop_run hS k Γ A B (j + 1) Ps
    cases D with
    | sortAx Δ A0 B0 => simp only [gsSortAxLoop]; unfold gsSortAxLoopF; repeat gs_step
    | sort Δ => simp only [gsSortAxLoop]; unfold gsSortAxLoopF; repeat gs_step
    | op Δ B' => simp only [gsSortAxLoop]; unfold gsSortAxLoopF; repeat gs_step
    | ax Δ l r B' => simp only [gsSortAxLoop]; unfold gsSortAxLoopF; repeat gs_step

theorem gsSortAxLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {A B : Srt} {j : Nat} {Ps : Pres}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e
      (.fork (gsCode P pool n k) (.fork (gsPSEq Γ A B) (.fork (Tree.num j) (gtPres Ps))))) :
    Tree.Run gsProg env (.call 62 e) (gtOpt gtDeriv (gsSortAxLoop pool (gsFind P pool n k) Γ A B j Ps)) :=
  .call h rfl (gsSortAxLoop_run hS k Γ A B j Ps)

theorem gsSortCong_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A B : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPSEq Γ A B)] gsSortCongF
      (gtOpt gtDeriv (gsSortCong P (gsFind P pool n k) Γ A B)) := by
  obtain ⟨s, σ⟩ := A
  obtain ⟨s', τ⟩ := B
  have hn := gsNth_run gtDecl P s _ rfl
  cases h : P[s]? with
  | none => rw [h] at hn; simp only [gsSortCong, h]; unfold gsSortCongF; repeat gs_step
  | some D =>
    rw [h] at hn
    cases D with
    | sort Δ => simp only [gsSortCong, h]; unfold gsSortCongF; repeat gs_step
    | op Δ B => simp only [gsSortCong, h]; unfold gsSortCongF; repeat gs_step
    | ax Δ l r B => simp only [gsSortCong, h]; unfold gsSortCongF; repeat gs_step
    | sortAx Δ A B => simp only [gsSortCong, h]; unfold gsSortCongF; repeat gs_step

theorem gsSortCong_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {A B : Srt} {env : List Tree}
    {e : Tree.FO} (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (gsPSEq Γ A B))) :
    Tree.Run gsProg env (.call 63 e) (gtOpt gtDeriv (gsSortCong P (gsFind P pool n k) Γ A B)) :=
  .call h rfl (gsSortCong_run hS k Γ A B)

theorem gsSortTransLoop_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A B : Srt) :
    ∀ Cs : List Srt, Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gsPSEq Γ A B) (gtCtx Cs))]
      gsSortTransLoopF (gtOpt gtDeriv (gsSortTransLoop (gsFind P pool n k) Γ A B Cs))
  | [] => by unfold gsSortTransLoopF; repeat gs_step
  | C :: Cs => by
    have ih := gsSortTransLoop_run hS k Γ A B Cs
    simp only [gsSortTransLoop]
    unfold gsSortTransLoopF
    repeat gs_step

theorem gsSortTransLoop_c (hS : GsIH P pool n) {k : Nat} {Γ : Ctx} {A B : Srt} {Cs : List Srt}
    {env : List Tree} {e : Tree.FO}
    (h : Tree.Run gsProg env e (.fork (gsCode P pool n k) (.fork (gsPSEq Γ A B) (gtCtx Cs)))) :
    Tree.Run gsProg env (.call 64 e) (gtOpt gtDeriv (gsSortTransLoop (gsFind P pool n k) Γ A B Cs)) :=
  .call h rfl (gsSortTransLoop_run hS k Γ A B Cs)

/-! ### The handlers -/

theorem gsTeleH_run (hS : GsIH P pool n) (k : Nat) (Γ Δ : Ctx) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gtCtx Γ) (gtCtx Δ))] gsTeleHF
      (gtOpt gtDeriv (gsTeleStep (gsFind P pool n k) Γ Δ)) := by
  cases Δ with
  | nil => simp only [gsTeleStep]; unfold gsTeleHF; repeat gs_step
  | cons A Δ => simp only [gsTeleStep]; unfold gsTeleHF; repeat gs_step

theorem gsSortH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (.fork (gtCtx Γ) (gtSrt A))] gsSortHF
      (gtOpt gtDeriv (gsSortStep P (gsFind P pool n k) Γ A)) := by
  obtain ⟨s, σ⟩ := A
  have hn := gsNth_run gtDecl P s _ rfl
  cases h : P[s]? with
  | none => rw [h] at hn; simp only [gsSortStep, h]; unfold gsSortHF; repeat gs_step
  | some D =>
    rw [h] at hn
    cases D with
    | sort Δ => simp only [gsSortStep, h]; unfold gsSortHF; repeat gs_step
    | op Δ B => simp only [gsSortStep, h]; unfold gsSortHF; repeat gs_step
    | ax Δ l r B => simp only [gsSortStep, h]; unfold gsSortHF; repeat gs_step
    | sortAx Δ A B => simp only [gsSortStep, h]; unfold gsSortHF; repeat gs_step

theorem gsTmH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t : Tm) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPTm Γ t A)] gsTmHF
      (gtOpt gtDeriv (gsTmStep P pool (gsFind P pool n) k Γ t A)) := by
  simp only [gsTmStep]
  unfold gsTmHF
  repeat gs_step

theorem gsTmEqH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (t u : Tm) (A : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPEq Γ t u A)] gsTmEqHF
      (gtOpt gtDeriv (gsTmEqStep P pool (gsFind P pool n) k Γ t u A)) := by
  simp only [gsTmEqStep]
  unfold gsTmEqHF
  repeat gs_step

theorem gsSortEqH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (A B : Srt) :
    Tree.Run gsProg [.fork (gsCode P pool n k) (gsPSEq Γ A B)] gsSortEqHF
      (gtOpt gtDeriv (gsSortEqStep P pool (gsFind P pool n) k Γ A B)) := by
  simp only [gsSortEqStep]
  unfold gsSortEqHF
  repeat gs_step

theorem gsArgsH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (σ ts : List Tm) (Δ : Ctx) :
    Tree.Run gsProg
      [.fork (gsCode P pool n k) (.fork (gtCtx Γ) (.fork (gtTms σ) (.fork (gtTms ts) (gtCtx Δ))))]
      gsArgsHF (gtOpt gtDeriv (gsArgsStep (gsFind P pool n k) Γ σ ts Δ)) := by
  cases ts with
  | nil => cases Δ <;> (simp only [gsArgsStep]; unfold gsArgsHF; repeat gs_step)
  | cons t ts => cases Δ <;> (simp only [gsArgsStep]; unfold gsArgsHF; repeat gs_step)

theorem gsArgsEqH_run (hS : GsIH P pool n) (k : Nat) (Γ : Ctx) (σ ss ts : List Tm) (Δ : Ctx) :
    Tree.Run gsProg
      [.fork (gsCode P pool n k)
        (.fork (gtCtx Γ) (.fork (gtTms σ) (.fork (gtTms ss) (.fork (gtTms ts) (gtCtx Δ)))))]
      gsArgsEqHF (gtOpt gtDeriv (gsArgsEqStep (gsFind P pool n k) Γ σ ss ts Δ)) := by
  cases ss <;> cases ts <;> cases Δ <;> (simp only [gsArgsEqStep]; unfold gsArgsEqHF; repeat gs_step)

end Level

/-! ## The search, exactly -/

/-- **The first-order search computes `gsFind`**, at every fuel. -/
theorem gsFind_run (P : Pres) (pool : List Tm) : ∀ n, GsIH P pool n
  | 0 => fun k J => by unfold gsFindF; repeat gs_step
  | n + 1 => fun k J => by
    have hS := gsFind_run P pool n
    cases J with
    | tele Γ Δ => have h := gsTeleH_run hS k Γ Δ; unfold gsFindF; repeat gs_step
    | sort Γ A => have h := gsSortH_run hS k Γ A; unfold gsFindF; repeat gs_step
    | tm Γ t A => have h := gsTmH_run hS k Γ t A; unfold gsFindF; repeat gs_step
    | tmEq Γ t u A => have h := gsTmEqH_run hS k Γ t u A; unfold gsFindF; repeat gs_step
    | sortEq Γ A B => have h := gsSortEqH_run hS k Γ A B; unfold gsFindF; repeat gs_step
    | args Γ σ ts Δ => have h := gsArgsH_run hS k Γ σ ts Δ; unfold gsFindF; repeat gs_step
    | argsEq Γ σ ss ts Δ => have h := gsArgsEqH_run hS k Γ σ ss ts Δ; unfold gsFindF; repeat gs_step

/-- **The first-order program computes the checked search**: on the code of
`(P, pool, n, k, J)` it returns the code of `gsSearchWith P pool J n k`. -/
theorem gsSearchF_run (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) :
    Tree.Run gsProg [gsIn P pool n k J] gsSearchF (gtOpt gtDeriv (gsSearchWith P pool J n k)) := by
  have hf := gsFind_run P pool n k J
  cases e : gsFind P pool n k J with
  | none =>
    rw [e] at hf
    simp only [gsSearchWith, e]
    unfold gsSearchF
    repeat gs_step
  | some d =>
    rw [e] at hf
    have hc := gsChk_run P J d
    cases ec : check P J d with
    | false =>
      rw [ec] at hc
      simp only [gsSearchWith, e, ec]
      unfold gsSearchF
      repeat gs_step
    | true =>
      rw [ec] at hc
      simp only [gsSearchWith, e, ec]
      unfold gsSearchF
      repeat gs_step

theorem gsSearchF_run_iff (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) (r : Tree) :
    Tree.Run gsProg [gsIn P pool n k J] gsSearchF r ↔ r = gtOpt gtDeriv (gsSearchWith P pool J n k) :=
  ⟨fun h => Tree.Run.det h (gsSearchF_run P pool n k J), fun h => h ▸ gsSearchF_run P pool n k J⟩

/-! ## The tree -/

/-- The compiled search program. -/
def gsProgT : Tree := Tree.fxCompile gsProg

/-- **The checked search as a runnable tree** (function 65 of `gsProg`). -/
def gsSearchT : Tree := Tree.fxEntry gsProg 65

theorem gsProgT_search : Tree.Eval gsProgT (Tree.num 65) gsSearchT :=
  (Tree.fxCompile_exact gsProg gsProg_wf (f := 65) (body := gsSearchF) rfl).1

theorem gsSearchT_run (a r : Tree) : Tree.Run gsProg [a] gsSearchF r ↔ Tree.Eval gsSearchT a r :=
  (Tree.fxCompile_exact gsProg gsProg_wf (f := 65) (body := gsSearchF) rfl).2 a r

/-- **Exactness**: on the code of `(P, pool, n, k, J)` the tree returns
exactly the code of the checked search's answer. -/
theorem gsSearchT_spec (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) (r : Tree) :
    Tree.Eval gsSearchT (gsIn P pool n k J) r ↔ r = gtOpt gtDeriv (gsSearchWith P pool J n k) :=
  (gsSearchT_run _ _).symm.trans (gsSearchF_run_iff P pool n k J r)

theorem gsSearchT_total (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) :
    Tree.Eval gsSearchT (gsIn P pool n k J) (gtOpt gtDeriv (gsSearchWith P pool J n k)) :=
  (gsSearchT_spec P pool n k J _).2 rfl

/-- **The tree is sound**: if it answers with a stem, the stem holds the code
of a derivation that `check` accepts. -/
theorem gsSearchT_sound {P : Pres} {pool : List Tm} {n k : Nat} {J : Judgement} {c : Tree}
    (h : Tree.Eval gsSearchT (gsIn P pool n k J) (.stem c)) :
    ∃ d, c = gtDeriv d ∧ check P J d = true ∧ Derivable P J := by
  have e := (gsSearchT_spec P pool n k J _).1 h
  cases hs : gsSearchWith P pool J n k with
  | none => rw [hs] at e; simp [gtOpt] at e
  | some d =>
    rw [hs] at e
    simp only [gtOpt, Tree.stem.injEq] at e
    exact ⟨d, e, gsSearchWith_sound hs, gsSearchWith_derivable hs⟩

/-- The tree on the generated pool computes `gsSearch`. -/
theorem gsSearchT_gsSearch (P : Pres) (J : Judgement) (k : Nat) :
    Tree.Eval gsSearchT (gsIn P (gsTerms k) k k J) (gtOpt gtDeriv (gsSearch P J k)) :=
  gsSearchT_total P (gsTerms k) k k J

/-- **Completeness in the limit, for the tree**: given the generated pool, it
finds an accepted derivation of every derivable judgement at every budget from
some `k₀` on. -/
theorem gsSearchT_complete {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ d, check P J d = true ∧
      Tree.Eval gsSearchT (gsIn P (gsTerms k) k k J) (.stem (gtDeriv d)) := by
  obtain ⟨k₀, hk⟩ := gsSearch_complete h
  refine ⟨k₀, fun k hle => ?_⟩
  have := hk k hle
  cases e : gsSearch P J k with
  | none => rw [e] at this; simp at this
  | some d =>
    refine ⟨d, gsSearch_sound e, ?_⟩
    have ht := gsSearchT_gsSearch P J k
    rw [e] at ht
    exact ht

/-- **No budget of the tree is complete**: at fuel `n`, with any pool and
equational budget, the tree answers `none` on the context of `n` copies of
`M`, which is derivable. -/
theorem gsSearchT_incomplete (n : Nat) :
    ∃ J, Derivable Mon.pres J ∧ ∀ pool k, Tree.Eval gsSearchT (gsIn Mon.pres pool n k J) .leaf := by
  obtain ⟨J, hJ, hn⟩ := gsBudget_incomplete n
  refine ⟨J, hJ, fun pool k => ?_⟩
  have ht := gsSearchT_total Mon.pres pool n k J
  rw [hn pool k] at ht
  exact ht

/-! ## Running the tree -/

/-- **A run of the machine is the search's answer.** -/
theorem gsRun_search {m c : Nat} {P : Pres} {pool : List Tm} {n k : Nat} {J : Judgement} {r : Tree}
    (h : Tree.fxRun m gsSearchT (gsIn P pool n k J) = some (r, c)) :
    r = gtOpt gtDeriv (gsSearchWith P pool J n k) :=
  (gsSearchT_spec P pool n k J r).1 (Tree.fxRun_sound h).eval

/-- **The machine always reaches the answer.** -/
theorem gsRun_total (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) :
    ∃ c, ∀ m, 3 * c + 1 ≤ m →
      Tree.fxRun m gsSearchT (gsIn P pool n k J) = some (gtOpt gtDeriv (gsSearchWith P pool J n k), c) :=
  let ⟨c, hc⟩ := (gsSearchT_total P pool n k J).cost
  ⟨c, fun _ hm => Tree.fxRun_complete hc hm⟩

end Gat
end TreeCalculus
