/-
# Operational non-reentry of the literal original proof search

The original FO search body calls only indices below 20, whereas the
literal original search is entry 20. This module analyzes actual compiled
S-subexecution routes, including bracket abstraction, branch closures,
function-table calls and bounded variable lookup. Embedded tree programs
are interpreted as FO data; no external evaluator is substituted.

Not proved here. Exact R3 provenance would still not bound the cost of an
object proof of its negative-box antecedent. Original joint-query failure
and eventual equal-budget defection remain separate goals. Administrative
step bounds here concern ordinary EvalC, not physical memory or checking
time. This file is an implementation draft pending remote validation.
-/
import TreeCalculus.GatBarePushQuantitative

namespace TreeCalculus
namespace Gat

/-- No expensive literal-search call on actual S-subexecution routes.
Small administrative calls are allowed even if raw code coincides. -/
def gbpSearchSafe (f x v : Tree) : Prop :=
  ∀ q w, gbpSRoute f x v gpwSearchT q w → gbpCount gpwSearchT q w ≤ 3000

theorem gbpSearchSafe_small {f x v : Tree} {m : Nat}
    (h : Tree.EvalC f x v m) (hm : m ≤ 3000) : gbpSearchSafe f x v := by
  intro q w hr
  have hs := gbpSRoute_count_le hr
  rw [gbpCount_eq h] at hs
  omega

theorem gbpSearchSafe_s {a b z az bz r : Tree}
    (h1 : Tree.Eval a z az) (h2 : Tree.Eval b z bz) (h3 : Tree.Eval az bz r)
    (hne : (.fork (.stem a) b : Tree) ≠ gpwSearchT)
    (hs1 : gbpSearchSafe a z az) (hs2 : gbpSearchSafe b z bz)
    (hs3 : gbpSearchSafe az bz r) : gbpSearchSafe (.fork (.stem a) b) z r := by
  intro q w hr
  rcases gbpSRoute_s_branches h1 h2 h3 hne hr with h | h | h
  · exact hs1 q w h
  · exact hs2 q w h
  · exact hs3 q w h

/-- Only application-shaped closures can have a long S-route. -/
def gbpLamFresh {V : Type} (ρ : V → Tree) : Tree.Expr (Option V) → Prop
  | .app p q => Tree.Expr.lam ρ (.app p q) ≠ gpwSearchT ∧ gbpLamFresh ρ p ∧ gbpLamFresh ρ q
  | _ => True

/-- Expression execution with actual primitive calls satisfying the route
invariant. This is an analysis of the unchanged bracket-abstraction compiler. -/
inductive gbpEvSafe {V : Type} (ρ : V → Tree) : Tree.Expr V → Tree → Prop where
  | var (x : V) : gbpEvSafe ρ (.var x) (ρ x)
  | const (t : Tree) : gbpEvSafe ρ (.const t) t
  | app {p q : Tree.Expr V} {a b r : Tree} : gbpEvSafe ρ p a → gbpEvSafe ρ q b →
      Tree.Eval a b r → gbpSearchSafe a b r → gbpEvSafe ρ (.app p q) r

theorem gbpEvSafe_eval {V : Type} {ρ : V → Tree} {e : Tree.Expr V} {r : Tree}
    (h : gbpEvSafe ρ e r) : Tree.Expr.Ev ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ hv _ ih1 ih2 => exact .app ih1 ih2 hv

theorem gbpEvSafe_small {V : Type} {ρ : V → Tree} {e : Tree.Expr V} {r : Tree} {n : Nat}
    (h : Tree.Expr.EvC ρ e r n) : n ≤ 3000 → gbpEvSafe ρ e r := by
  induction h with
  | var x => intro _; exact .var x
  | const t => intro _; exact .const t
  | app h1 h2 h3 ih1 ih2 =>
    intro hn
    exact .app (ih1 (by omega)) (ih2 (by omega)) h3.eval (gbpSearchSafe_small h3 (by omega))

/-- Every lambda wrapper is accounted for, including subexpression closures. -/
theorem gbpSearchSafe_lam {V : Type} {ρ : V → Tree} {e : Tree.Expr (Option V)} {v r : Tree}
    (hf : gbpLamFresh ρ e) (h : gbpEvSafe (Tree.Expr.ext ρ v) e r) :
    gbpSearchSafe (Tree.Expr.lam ρ e) v r := by
  induction e generalizing r with
  | var x =>
    cases x with
    | none =>
      cases h
      apply gbpSearchSafe_small
        (Tree.EvalC.s (Tree.EvalC.stem _ _) (Tree.EvalC.leaf _) (Tree.EvalC.k _ _))
      omega
    | some x => cases h; exact gbpSearchSafe_small (Tree.EvalC.k _ _) (by omega)
  | const t => cases h; exact gbpSearchSafe_small (Tree.EvalC.k _ _) (by omega)
  | app p q ih1 ih2 =>
    obtain ⟨hne, hfp, hfq⟩ := hf
    cases h with
    | app h1 h2 hv hs =>
      exact gbpSearchSafe_s (Tree.Expr.lam_spec (gbpEvSafe_eval h1))
        (Tree.Expr.lam_spec (gbpEvSafe_eval h2)) hv hne (ih1 hfp h1) (ih2 hfq h2) hs

/-- Raw closure shapes distinguish these compiler wrappers from function
entry code. No statement about host evaluation or code normalization is used. -/
theorem gbpFresh_apply_var {V : Type} (ρ : V → Tree) (c : Tree) :
    gbpLamFresh ρ (.app (.const c) (.var none)) := by
  simp [gbpLamFresh, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_bodyArg (self : Tree) :
    gbpLamFresh (Tree.Expr.ext Tree.ρ0 self) Tree.bodyArg := by
  simp [gbpLamFresh, Tree.bodyArg, Tree.Expr.lam, gpwSearchT, Tree.fxEntry]

theorem gbpFresh_entry (self c : Tree)
    (hne : Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 self)
      (.app (.const c) Tree.bodyArg) ≠ gpwSearchT) :
    gbpLamFresh (Tree.Expr.ext Tree.ρ0 self) (.app (.const c) Tree.bodyArg) := by
  exact ⟨hne, trivial, gbpFresh_bodyArg self⟩

theorem gbpFresh_branch1 (c u : Tree) :
    gbpLamFresh (Tree.Expr.ext Tree.ρ0 u) (.app (.const c) Tree.branch1Arg) := by
  simp [gbpLamFresh, Tree.branch1Arg, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_branch2 (c u v : Tree) :
    gbpLamFresh (Tree.Expr.ext (Tree.Expr.ext Tree.ρ0 u) v)
      (.app (.const c) Tree.branch2Arg) := by
  simp [gbpLamFresh, Tree.branch2Arg, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_stem (c : Tree) :
    gbpLamFresh Tree.ρ0 (.app (.const .leaf) (.app (.const c) (.var none))) := by
  simp [gbpLamFresh, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_fork (c d : Tree) :
    gbpLamFresh Tree.ρ0
      (.app (.app (.const .leaf) (.app (.const c) (.var none)))
        (.app (.const d) (.var none))) := by
  simp [gbpLamFresh, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_case (c0 c1 c2 e : Tree) :
    gbpLamFresh Tree.ρ0
      (.app (.app (Tree.Expr.tri (.const c0) (.const c1) (.const c2))
        (.app (.const e) (.var none))) (.var none)) := by
  simp [gbpLamFresh, Tree.Expr.tri, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpFresh_call (f : Nat) (c : Tree) :
    gbpLamFresh Tree.ρ0
      (.app (.app (.app (.const Tree.fstT) (.var none)) (.const (Tree.num f)))
        (.app (.const c) (.var none))) := by
  simp [gbpLamFresh, Tree.Expr.lam, gpwSearchT, Tree.fxEntry, Tree.bodyArg]

theorem gbpSearchSafe_entry {self a r c : Tree}
    (h : Tree.Eval c (.fork self (.fork a .leaf)) r)
    (hs : gbpSearchSafe c (.fork self (.fork a .leaf)) r)
    (hne : Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 self)
      (.app (.const c) Tree.bodyArg) ≠ gpwSearchT) :
    gbpSearchSafe (Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 self)
      (.app (.const c) Tree.bodyArg)) a r := by
  apply gbpSearchSafe_lam (gbpFresh_entry self c hne)
  exact .app (.const c) (gbpEvSafe_small (Tree.gcBodyArg self a) (by omega)) h hs

theorem gbpSearchSafe_branch1 {self env u r c : Tree}
    (h : Tree.Eval c (.fork self (.fork u env)) r)
    (hs : gbpSearchSafe c (.fork self (.fork u env)) r) :
    gbpSearchSafe (Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 u)
      (.app (.const c) Tree.branch1Arg)) (.fork self env) r := by
  apply gbpSearchSafe_lam (gbpFresh_branch1 c u)
  exact .app (.const c) (gbpEvSafe_small (Tree.gcBranch1Arg self u env) (by omega)) h hs

theorem gbpSearchSafe_branch2 {self env u v r c : Tree}
    (h : Tree.Eval c (.fork self (.fork v (.fork u env))) r)
    (hs : gbpSearchSafe c (.fork self (.fork v (.fork u env))) r) :
    gbpSearchSafe (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext Tree.ρ0 u) v)
      (.app (.const c) Tree.branch2Arg)) (.fork self env) r := by
  apply gbpSearchSafe_lam (gbpFresh_branch2 c u v)
  exact .app (.const c) (gbpEvSafe_small (Tree.gcBranch2Arg self u v env) (by omega)) h hs

/-- First-order calls never name entry 20; variable lookup stays within a
fixed administrative bound. This predicate is checked on the actual gpwProg. -/
def gbpFOAllowed : Tree.FO → Bool
  | .var i => decide (i ≤ 100)
  | .leaf => true
  | .stem e => gbpFOAllowed e
  | .fork a b => gbpFOAllowed a && gbpFOAllowed b
  | .case e a b c => gbpFOAllowed e && gbpFOAllowed a && gbpFOAllowed b && gbpFOAllowed c
  | .call f e => decide (f < 20) && gbpFOAllowed e

theorem gbpProgram_allowed : gpwProg.all gbpFOAllowed = true := by decide +kernel

theorem gbpProgram_body_allowed {f : Nat} {body : Tree.FO}
    (h : gpwProg[f]? = some body) : gbpFOAllowed body = true :=
  List.all_eq_true.1 gbpProgram_allowed body (List.mem_of_getElem? h)

/-- A finite syntactic fact about the original program, not an experimental
execution. Only the compiled bodies are compared before any shared self data. -/
theorem gbpSmallEntry_ne_search {f : Nat} (hf : f < 20) :
    Tree.fxEntry gpwProg f ≠ gpwSearchT := by
  have hall : (List.range 20).all
      (fun i => decide (Tree.fxEntry gpwProg i ≠ gpwSearchT)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 hall f (List.mem_range.2 hf))

/-- Actual compiler induction. All unbounded source computation is handed
to the corresponding child induction hypothesis. Every remaining primitive
call has its original counted bound, and every long lambda wrapper has a
proved raw shape different from literal entry 20. -/
theorem gbpCompiled_search_safe {env : List Tree} {e : Tree.FO} {r : Tree} {k n : Nat}
    (h : Tree.gcRunC gpwProg env e r k n) : gbpFOAllowed e = true →
      gbpSearchSafe (Tree.comp e) (.fork (Tree.fxCompile gpwProg) (Tree.encEnv env)) r := by
  induction h with
  | @var env i t hv =>
    intro ha
    have hi : i ≤ 100 := by simpa only [gbpFOAllowed, decide_eq_true_eq] using ha
    exact gbpSearchSafe_small (Tree.gcSim (Tree.gcRunC.var hv)) (by omega)
  | leaf => intro _; exact gbpSearchSafe_small (Tree.EvalC.k _ _) (by omega)
  | stem h ih =>
    intro ha
    have hs := ih ha
    have he := (Tree.gcSim h).eval
    apply gbpSearchSafe_lam (gbpFresh_stem _)
    exact .app (.const .leaf) (.app (.const _) (.var none) he hs)
      (Tree.Eval.leaf _) (gbpSearchSafe_small (Tree.EvalC.leaf _) (by omega))
  | @fork env e1 e2 t1 t2 k1 k2 n1 n2 h1 h2 ih1 ih2 =>
    intro ha
    have hh : gbpFOAllowed e1 = true ∧ gbpFOAllowed e2 = true := by
      simpa only [gbpFOAllowed, Bool.and_eq_true] using ha
    have hs1 := ih1 hh.1
    have hs2 := ih2 hh.2
    have he1 := (Tree.gcSim h1).eval
    have he2 := (Tree.gcSim h2).eval
    apply gbpSearchSafe_lam (gbpFresh_fork _ _)
    exact .app
      (.app (.const .leaf) (.app (.const _) (.var none) he1 hs1)
        (Tree.Eval.leaf _) (gbpSearchSafe_small (Tree.EvalC.leaf _) (by omega)))
      (.app (.const _) (.var none) he2 hs2)
      (Tree.Eval.stem _ _) (gbpSearchSafe_small (Tree.EvalC.stem _ _) (by omega))
  | @caseLeaf env e e0 e1 e2 r k k' n n' he hb ihe ihb =>
    intro ha
    have hh : ((gbpFOAllowed e = true ∧ gbpFOAllowed e0 = true) ∧
      gbpFOAllowed e1 = true) ∧ gbpFOAllowed e2 = true := by
      simpa only [gbpFOAllowed, Bool.and_eq_true] using ha
    have hse := ihe hh.1.1.1
    have hsb := ihb hh.1.1.2
    have hee := (Tree.gcSim he).eval
    have heb := (Tree.gcSim hb).eval
    apply gbpSearchSafe_lam (gbpFresh_case _ _ _ _)
    exact .app
      (.app (gbpEvSafe_small (Tree.gcTri _ _ _ _) (by omega))
        (.app (.const _) (.var none) hee hse)
        (Tree.Eval.tleaf _ _ _) (gbpSearchSafe_small (Tree.EvalC.tleaf _ _ _) (by omega)))
      (.var none) heb hsb
  | @caseStem env e e0 e1 e2 u r k k' n n' he hb ihe ihb =>
    intro ha
    have hh : ((gbpFOAllowed e = true ∧ gbpFOAllowed e0 = true) ∧
      gbpFOAllowed e1 = true) ∧ gbpFOAllowed e2 = true := by
      simpa only [gbpFOAllowed, Bool.and_eq_true] using ha
    have hse := ihe hh.1.1.1
    have hsb := ihb hh.1.2
    have hee := (Tree.gcSim he).eval
    have heb := (Tree.gcSim hb).eval
    obtain ⟨hfirst, hlast⟩ := Tree.gcBranch1 (Tree.gcSim hb)
    have htri := Tree.EvalC.tstem
      (w := Tree.comp e0) (y := Tree.branch2 (Tree.comp e2)) hfirst
    have hsafe := gbpSearchSafe_branch1 heb hsb
    apply gbpSearchSafe_lam (gbpFresh_case _ _ _ _)
    exact .app
      (.app (gbpEvSafe_small (Tree.gcTri _ _ _ _) (by omega))
        (.app (.const _) (.var none) hee hse) htri.eval
        (gbpSearchSafe_small htri (by omega)))
      (.var none) hlast.eval hsafe
  | @caseFork env e e0 e1 e2 u v r k k' n n' he hb ihe ihb =>
    intro ha
    have hh : ((gbpFOAllowed e = true ∧ gbpFOAllowed e0 = true) ∧
      gbpFOAllowed e1 = true) ∧ gbpFOAllowed e2 = true := by
      simpa only [gbpFOAllowed, Bool.and_eq_true] using ha
    have hse := ihe hh.1.1.1
    have hsb := ihb hh.2
    have hee := (Tree.gcSim he).eval
    have heb := (Tree.gcSim hb).eval
    obtain ⟨m1, m2, k1, k2, hfirst, hsecond, hcount, hlast⟩ := Tree.gcBranch2 (Tree.gcSim hb)
    have ev1 : Tree.Eval (Tree.branch2 (Tree.comp e2)) u
        (Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 u)
          (Tree.Expr.abs (.app (.const (Tree.comp e2)) Tree.branch2Arg))) := by
      rw [Tree.branch2_eq]
      exact Tree.Expr.lam_spec (Tree.Expr.lam_ev _ _)
    have eq1 := Tree.Eval.det hfirst.eval ev1
    subst m1
    have ev2 : Tree.Eval
        (Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 u)
          (Tree.Expr.abs (.app (.const (Tree.comp e2)) Tree.branch2Arg))) v
        (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext Tree.ρ0 u) v)
          (.app (.const (Tree.comp e2)) Tree.branch2Arg)) :=
      Tree.Expr.lam_spec (Tree.Expr.lam_ev _ _)
    have eq2 := Tree.Eval.det hsecond.eval ev2
    subst m2
    have htri := Tree.EvalC.tfork
      (w := Tree.comp e0) (x := Tree.branch1 (Tree.comp e1)) hfirst hsecond
    have hsafe := gbpSearchSafe_branch2 heb hsb
    apply gbpSearchSafe_lam (gbpFresh_case _ _ _ _)
    exact .app
      (.app (gbpEvSafe_small (Tree.gcTri _ _ _ _) (by omega))
        (.app (.const _) (.var none) hee hse) htri.eval
        (gbpSearchSafe_small htri (by omega)))
      (.var none) hlast.eval hsafe
  | @call env f e a body r k k' n n' he hP hb ihe ihb =>
    intro ha
    have hh : f < 20 ∧ gbpFOAllowed e = true := by
      simpa only [gbpFOAllowed, Bool.and_eq_true, decide_eq_true_eq] using ha
    have hse := ihe hh.2
    have hsb := ihb (gbpProgram_body_allowed hP)
    have hee := (Tree.gcSim he).eval
    have heb := (Tree.gcSim hb).eval
    have hne := gbpSmallEntry_ne_search hh.1
    rw [Tree.fxEntry_eq hP] at hne
    have hsafe := gbpSearchSafe_entry heb hsb hne
    have htable := Tree.gcTable gpwProg hP
    apply gbpSearchSafe_lam (gbpFresh_call _ _)
    exact .app
      (.app (.app (.const _) (.var none) (Tree.gcFst _ _).eval
          (gbpSearchSafe_small (Tree.gcFst _ _) (by omega)))
        (.const _) htable.eval (gbpSearchSafe_small htable (by omega)))
      (.app (.const _) (.var none) hee hse)
      (Tree.gcEntry (Tree.gcSim hb)).eval hsafe

/-- The actual search body, on its exact supplied input, has no expensive
literal-search subexecution. This includes all actual generator/checker work. -/
theorem gbpLiteral_search_body_safe {q r : Tree} (h : Tree.Eval gpwSearchT q r) :
    gbpSearchSafe (Tree.comp gpwSearchF)
      (.fork (Tree.fxCompile gpwProg) (.fork q .leaf)) r := by
  have hr := (gpwSearchT_run q r).2 h
  obtain ⟨k, n, hc⟩ := Tree.gcRunC_of_run hr
  exact gbpCompiled_search_safe hc (gbpProgram_body_allowed (f := 20) rfl)

/-- Root-or-child inversion without assuming different root programs. -/
theorem gbpSRoute_s_cases {a b z az bz r q w : Tree}
    (h1 : Tree.Eval a z az) (h2 : Tree.Eval b z bz) (h3 : Tree.Eval az bz r)
    (h : gbpSRoute (.fork (.stem a) b) z r gpwSearchT q w) :
    (q = z ∧ w = r) ∨ gbpSRoute a z az gpwSearchT q w ∨
      gbpSRoute b z bz gpwSearchT q w ∨ gbpSRoute az bz r gpwSearchT q w := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | left ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inr (Or.inl hr)
  | middle ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inr (Or.inr (Or.inl hr))
  | right ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inr (Or.inr (Or.inr hr))

/-- Long literal-search S-subexecutions are the root call itself. This
operational statement is independent of certificates and covers every raw
input on which the actual original compiled search terminates. -/
theorem gbpLiteral_search_long_route_root {q r q' w : Tree}
    (h : Tree.Eval gpwSearchT q r)
    (hr : gbpSRoute gpwSearchT q r gpwSearchT q' w)
    (hl : 3000 < gbpCount gpwSearchT q' w) : q' = q ∧ w = r := by
  have hsafe := gbpLiteral_search_body_safe h
  have hrun := (gpwSearchT_run q r).2 h
  obtain ⟨k, n, hc⟩ := Tree.gcRunC_of_run hrun
  have hbody := (Tree.gcSim hc).eval
  have hK : Tree.EvalC (.fork .leaf (Tree.comp gpwSearchF)) q (Tree.comp gpwSearchF) 1 :=
    .k _ _
  have harg := Tree.Expr.lam_cost (Tree.gcBodyArg (Tree.fxCompile gpwProg) q)
  rcases gbpSRoute_s_cases hK.eval harg.eval hbody hr with he | he | he | he
  · exact he
  · have hs := gbpSearchSafe_small hK (by omega) q' w he
    omega
  · have hn : 4 + Tree.Expr.overhead Tree.bodyArg ≤ 3000 := by
      simp only [Tree.bodyArg, Tree.Expr.overhead]
      omega
    have hs := gbpSearchSafe_small harg hn q' w he
    omega
  · have hs := hsafe q' w he
    omega

/-- Full original-checker necessity of the exact negative first-search R3
instance, for every affordable DB-query certificate and every second budget.
The proof has not normalized the certificate or changed any old box/rule. -/
theorem gbpAffordable_DB_exact_R3 {k j : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    gbpAxAt t (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt))) := by
  obtain ⟨kN, φ, w, href, hroute, hcost⟩ := gbpAffordable_DB_reflection_focus hk hc hb
  have hlarge : 3000 < gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w := by
    have h9 : 3000 < 3 ^ 9 := by decide
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hk
    omega
  obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root (gbpFirstDBSearch_eval k j) hroute hlarge
  have hkn := congrArg (fun q => gfbFst (gfbSnd q)) hq
  have hφ := congrArg (fun q => gfbSnd (gfbSnd q)) hq
  change kN = gpwN k at hkn
  change φ = gpwEv gfbDB (gbsBareP k j) Tree.tt at hφ
  subst kN
  subst φ
  subst w
  rcases href with ⟨he, _, _⟩ | ⟨_, ha, _⟩
  · exact False.elim (gpbTT_ne_FF he.symm)
  · exact ha

theorem gbpAffordable_second_exact_R3 {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    gbpAxAt t (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k k) Tree.tt))) :=
  gbpAffordable_DB_exact_R3 hk hc hb

/-- Literal native acceptance and stored grade of the necessary R3 leaf,
with the original numeral and original false DB-cooperation sentence. -/
theorem gbpAffordable_second_R3_checked {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ u, let φ := gpwEv gfbDB (gbsBareP k k) Tree.tt
      let cert := gpwPAx u (.stem (.fork (gpwN k) φ))
      gbpAt cert t ∧ gpwChk gpbAx .leaf cert =
        some (gpbR3 gpwSearchT gpbAx (gpwN k) φ, cert.size) ∧ cert.size ≤ c := by
  obtain ⟨u, hu, hleaf⟩ := gbpAxAt_checked (gbpAffordable_second_exact_R3 hk hc hb)
  have hs := gbpAt_size hu
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨u, hu, hleaf, by omega⟩

end Gat
end TreeCalculus
