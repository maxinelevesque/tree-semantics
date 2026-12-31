import TreeCalculus.Programs

namespace TreeCalculus

universe u v

/-! ## A self-interpreter for first-order programs

Programs are coded as trees, and a first-order program evaluates coded
programs. Compiled to a tree, it is a universal program. -/

namespace Tree

/-- A first-order expression as a tree. The six forms have six distinct
shapes, so no numeric tags are needed. -/
def encFO : FO → Tree
  | .var i => stem (num i)
  | .leaf => leaf
  | .stem e => fork leaf (encFO e)
  | .fork a b => fork (stem leaf) (fork (encFO a) (encFO b))
  | .call f e => fork (stem (stem (num f))) (encFO e)
  | .case e e0 e1 e2 => fork (fork (encFO e) (encFO e0)) (fork (encFO e1) (encFO e2))

/-- A program as a tree: the list of its coded bodies. -/
def encProg (P : List FO) : Tree := encEnv (P.map encFO)

/-- Lookup in a coded list. The argument is `fork list index`. A lookup that
fails (the list too short, or the argument not of this shape) calls the
lookup again on the same argument, so it has no run: like `Run`'s own
variable rule, a missing entry gives no result rather than a default one. The
body must be function 1 of the program it is used in. -/
def nthBody : FO :=
  .case (.var 0) (.call 1 (.var 0)) (.call 1 (.var 1))
    (.case (.var 0)
      (.case (.var 1) (.call 1 (.var 2)) (.call 1 (.var 3)) (.var 1))
      (.case (.var 2) (.call 1 (.var 3)) (.call 1 (.var 4)) (.call 1 (.fork (.var 0) (.var 2))))
      (.call 1 (.var 4)))

theorem nth_run {PI : List FO} (hP1 : PI[1]? = some nthBody) :
    ∀ (i : Nat) (l : List Tree) (t : Tree), l[i]? = some t →
      Run PI [fork (encEnv l) (num i)] nthBody t
  | 0, [], t, h => by cases h
  | 0, hd :: tl, t, h => by
    cases h
    exact Run.caseFork (Run.var rfl)
      (Run.caseLeaf (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.var rfl)))
  | i + 1, [], t, h => by cases h
  | i + 1, hd :: tl, t, h =>
    Run.caseFork (Run.var rfl)
      (Run.caseStem (Run.var rfl)
        (Run.caseFork (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) hP1 (nth_run hP1 i tl t h))))

/-- The `case` form: environment `[e0, e, payload, tag, code, env, rest, prog, s]`. -/
def evB5 : FO :=
  .case (.var 2) .leaf .leaf
    (.case (.call 0 (.fork (.var 9) (.fork (.var 7) (.var 3))))
      (.call 0 (.fork (.var 9) (.fork (.var 7) (.var 2))))
      (.call 0 (.fork (.var 10) (.fork (.fork (.var 0) (.var 8)) (.var 2))))
      (.call 0 (.fork (.var 11) (.fork (.fork (.var 0) (.fork (.var 1) (.var 9))) (.var 2)))))

/-- The `fork` and `call` forms: environment `[t, payload, tag, code, env, rest, prog, s]`. -/
def evB4 : FO :=
  .case (.var 0)
    (.case (.var 1) .leaf .leaf
      (.fork (.call 0 (.fork (.var 8) (.fork (.var 6) (.var 1))))
        (.call 0 (.fork (.var 8) (.fork (.var 6) (.var 0))))))
    (.call 0 (.fork (.var 7)
      (.fork (.fork (.call 0 (.fork (.var 7) (.fork (.var 5) (.var 2)))) .leaf)
        (.call 1 (.fork (.var 7) (.var 0))))))
    .leaf

/-- Dispatch on the tag: environment `[payload, tag, code, env, rest, prog, s]`. -/
def evB3 : FO :=
  .case (.var 1) (.stem (.call 0 (.fork (.var 5) (.fork (.var 3) (.var 0))))) evB4 evB5

/-- Dispatch on the code: environment `[code, env, rest, prog, s]`. -/
def evB2 : FO :=
  .case (.var 0) .leaf (.call 1 (.fork (.var 2) (.var 0))) evB3

/-- **The interpreter.** Its argument is `fork prog (fork env code)`. -/
def evalBody : FO :=
  .case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf evB2)

/-- The interpreter simulates every run of every program. -/
theorem eval_run {PI : List FO} (hP0 : PI[0]? = some evalBody) (hP1 : PI[1]? = some nthBody)
    {P : List FO} {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    Run PI [fork (encProg P) (fork (encEnv env) (encFO e))] evalBody r := by
  have pre : ∀ {envT code r : Tree},
      Run PI [code, envT, fork envT code, encProg P, fork (encProg P) (fork envT code)] evB2 r →
      Run PI [fork (encProg P) (fork envT code)] evalBody r :=
    fun h => Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) h)
  induction h with
  | var hv =>
    exact pre (Run.caseStem (Run.var rfl)
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) hP1 (nth_run hP1 _ _ _ hv)))
  | leaf => exact pre (Run.caseLeaf (Run.var rfl) Run.leaf)
  | stem _ ih =>
    exact pre (Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl)
      (Run.stem (Run.call
        (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih))))
  | fork _ _ ih1 ih2 =>
    exact pre (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseLeaf (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.fork
          (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih1)
          (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih2))))))
  | caseLeaf _ _ ih ih0 =>
    exact pre (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseLeaf
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih)
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih0)))))
  | caseStem _ _ ih ih1 =>
    exact pre (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseStem
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih)
        (Run.call (Run.fork (Run.var rfl)
          (Run.fork (Run.fork (Run.var rfl) (Run.var rfl)) (Run.var rfl))) hP0 ih1)))))
  | caseFork _ _ ih ih2 =>
    exact pre (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih)
        (Run.call (Run.fork (Run.var rfl)
          (Run.fork (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
            (Run.var rfl))) hP0 ih2)))))
  | @call env f e a body r _ hP _ ih ihb =>
    have hP' : (P.map encFO)[f]? = some (encFO body) := by simp [hP]
    exact pre (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseStem (Run.var rfl)
        (Run.call
          (Run.fork (Run.var rfl)
            (Run.fork
              (Run.fork
                (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) hP0 ih)
                Run.leaf)
              (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) hP1
                (nth_run hP1 _ _ _ hP'))))
          hP0 ihb))))

end Tree


/-! ## Compilation of first-order programs is exact

For well-formed programs the compiled tree computes nothing that the program
does not. So first-order definable and tree-represented partial functions
are literally the same. -/

namespace Tree
namespace Expr
variable {V : Type}

theorem EvC.ev {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat} (h : EvC ρ e r n) : Ev ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 => exact .app ih1 ih2 h3.eval

/-- Inversion of a closure, with cost: running it runs its body, more cheaply. -/
theorem lam_cost_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvalC (lam ρ e) v r n → ∃ m, EvC (ext ρ v) e r m ∧ m < n := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      have h' : EvalC (fork (stem (stem leaf)) leaf) v r n := h
      cases h' with
      | s h1 h2 h3 =>
        cases h1; cases h2; cases h3
        exact ⟨0, EvC.var none, by omega⟩
    | some x =>
      have h' : EvalC (fork leaf (ρ x)) v r n := h
      cases h'
      exact ⟨0, EvC.var (some x), by omega⟩
  | const a =>
    intro v r n h
    have h' : EvalC (fork leaf a) v r n := h
    cases h'
    exact ⟨0, EvC.const a, by omega⟩
  | app p q ihp ihq =>
    intro v r n h
    have h' : EvalC (fork (stem (lam ρ p)) (lam ρ q)) v r n := h
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨m1, e1, hm1⟩ := ihp h1
      obtain ⟨m2, e2, hm2⟩ := ihq h2
      exact ⟨m1 + m2 + _, EvC.app e1 e2 h3, by omega⟩

end Expr

open Expr

/-- Well-scoped expressions: variables are bound and calls are in range. -/
def WFE (L : Nat) : FO → Nat → Prop
  | .var i, k => i < k
  | .leaf, _ => True
  | .stem e, k => WFE L e k
  | .fork a b, k => WFE L a k ∧ WFE L b k
  | .case e e0 e1 e2, k => WFE L e k ∧ WFE L e0 k ∧ WFE L e1 (k + 1) ∧ WFE L e2 (k + 2)
  | .call f e, k => f < L ∧ WFE L e k

/-- A well-formed program: every body is well-scoped with one free variable. -/
def WFP (P : List FO) : Prop := ∀ (f : Nat) (body : FO), P[f]? = some body → WFE P.length body 1

theorem nthT_conv : ∀ (i : Nat) (env : List Tree) (r : Tree), i < env.length →
    Eval (nthT i) (encEnv env) r → env[i]? = some r
  | _, [], _, hi, _ => by simp at hi
  | 0, v :: vs, r, _, h => by
    have e := h.det (fstT_eval v (encEnv vs))
    subst e
    rfl
  | i + 1, v :: vs, r, hi, h => by
    have h' : Ev (ext ρ0 (encEnv (v :: vs)))
        (.app (.const (nthT i)) (.app (.const sndT) (.var none))) r := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1
      cases h2 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        have e := h6.det (sndT_eval v (encEnv vs))
        subst e
        have := nthT_conv i vs r (by simpa using hi) h3
        simpa using this

/-- The argument built by a one-variable branch. -/
def branch1Arg : Expr (Option (Option Empty)) :=
  .app (.app (.const leaf) (.app (.const fstT) (.var none)))
    (.app (.app (.const leaf) (.var (some none))) (.app (.const sndT) (.var none)))

theorem branch1_eq (c : Tree) : branch1 c = lam ρ0 (abs (.app (.const c) branch1Arg)) := rfl

theorem branch1Arg_ev (s u envT : Tree) :
    Ev (ext (ext ρ0 u) (fork s envT)) branch1Arg (fork s (fork u envT)) :=
  Ev.app (Ev.app (.const leaf) (Ev.app (.const fstT) (Ev.var none) (fstT_eval _ _)) (Eval.leaf _))
    (Ev.app (Ev.app (.const leaf) (Ev.var (some none)) (Eval.leaf _))
      (Ev.app (.const sndT) (Ev.var none) (sndT_eval _ _)) (Eval.stem _ _))
    (Eval.stem _ _)

/-- The argument built by a two-variable branch. -/
def branch2Arg : Expr (Option (Option (Option Empty))) :=
  .app (.app (.const leaf) (.app (.const fstT) (.var none)))
    (.app (.app (.const leaf) (.var (some none)))
      (.app (.app (.const leaf) (.var (some (some none)))) (.app (.const sndT) (.var none))))

theorem branch2_eq (c : Tree) : branch2 c = lam ρ0 (abs (abs (.app (.const c) branch2Arg))) := rfl

theorem branch2Arg_ev (s u v envT : Tree) :
    Ev (ext (ext (ext ρ0 u) v) (fork s envT)) branch2Arg (fork s (fork v (fork u envT))) :=
  Ev.app (Ev.app (.const leaf) (Ev.app (.const fstT) (Ev.var none) (fstT_eval _ _)) (Eval.leaf _))
    (Ev.app (Ev.app (.const leaf) (Ev.var (some none)) (Eval.leaf _))
      (Ev.app (Ev.app (.const leaf) (Ev.var (some (some none))) (Eval.leaf _))
        (Ev.app (.const sndT) (Ev.var none) (sndT_eval _ _)) (Eval.stem _ _))
      (Eval.stem _ _))
    (Eval.stem _ _)

/-- The state a function body is started in. -/
def bodyArg : Expr (Option (Option Empty)) :=
  .app (.app (.const leaf) (.var (some none))) (.app (.app (.const leaf) (.var none)) (.const leaf))

theorem bodyT_eq (b : FO) : bodyT b = lam ρ0 (abs (.app (.const (comp b)) bodyArg)) := rfl

theorem bodyArg_ev (x a : Tree) : Ev (ext (ext ρ0 x) a) bodyArg (fork x (fork a leaf)) :=
  Ev.app (Ev.app (.const leaf) (Ev.var (some none)) (Eval.leaf _))
    (Ev.app (Ev.app (.const leaf) (Ev.var none) (Eval.leaf _)) (.const leaf) (Eval.stem _ _))
    (Eval.stem _ _)

/-- **Compiled code computes nothing the source does not.** By induction on
the cost of the evaluation. -/
theorem comp_exact {P : List FO} {x : Tree} (hWF : WFP P)
    (table : ∀ f body, P[f]? = some body →
      Eval x (num f) (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg))) :
    ∀ (n : Nat) (e : FO) (env : List Tree) (r : Tree), WFE P.length e env.length →
      EvalC (comp e) (fork x (encEnv env)) r n → Run P env e r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro e env r hwf h
    cases e with
    | var i =>
      obtain ⟨m, hev, _⟩ := lam_cost_conv (e := .app (.const (nthT i)) (.app (.const sndT) (.var none))) h
      cases hev with
      | app h1 h2 h3 =>
        cases h1
        cases h2 with
        | app h4 h5 h6 =>
          cases h4; cases h5
          have e1 := h6.eval.det (sndT_eval x (encEnv env))
          subst e1
          exact Run.var (nthT_conv i env r hwf h3.eval)
    | leaf =>
      have h' : EvalC (fork leaf leaf) (fork x (encEnv env)) r n := h
      cases h'
      exact Run.leaf
    | stem e =>
      obtain ⟨m, hev, hm⟩ := lam_cost_conv
        (e := .app (.const leaf) (.app (.const (comp e)) (.var none))) h
      cases hev with
      | app h1 h2 h3 =>
        cases h1
        cases h2 with
        | app h4 h5 h6 =>
          cases h4; cases h5
          cases h3
          exact Run.stem (ih _ (by omega) e env _ hwf h6)
    | fork e1 e2 =>
      obtain ⟨m, hev, hm⟩ := lam_cost_conv
        (e := .app (.app (.const leaf) (.app (.const (comp e1)) (.var none)))
          (.app (.const (comp e2)) (.var none))) h
      cases hev with
      | app h1 h2 h3 =>
        cases h1 with
        | app g1 g2 g3 =>
          cases g1
          cases g2 with
          | app g4 g5 g6 =>
            cases g4; cases g5
            cases g3
            cases h2 with
            | app k4 k5 k6 =>
              cases k4; cases k5
              cases h3
              exact Run.fork (ih _ (by omega) e1 env _ hwf.1 g6) (ih _ (by omega) e2 env _ hwf.2 k6)
    | call f e =>
      obtain ⟨m, hev, hm⟩ := lam_cost_conv
        (e := .app (.app (.app (.const fstT) (.var none)) (.const (num f)))
          (.app (.const (comp e)) (.var none))) h
      cases hev with
      | app h1 h2 h3 =>
        cases h1 with
        | app g1 g2 g3 =>
          cases g2
          cases g1 with
          | app j1 j2 j3 =>
            cases j1; cases j2
            have e1 := j3.eval.det (fstT_eval x (encEnv env))
            subst e1
            cases h2 with
            | app k4 k5 k6 =>
              cases k4; cases k5
              have hwf' : f < P.length ∧ WFE P.length e env.length := hwf
              have hPf : P[f]? = some (P[f]'hwf'.1) := List.getElem?_eq_getElem hwf'.1
              have e2 := g3.eval.det (table f _ hPf)
              subst e2
              obtain ⟨m', hev', hm'⟩ := lam_cost_conv h3
              cases hev' with
              | app q1 q2 q3 =>
                cases q1
                have e3 := q2.ev.det (bodyArg_ev _ _)
                subst e3
                exact Run.call (ih _ (by omega) e env _ hwf'.2 k6) hPf
                  (ih _ (by omega) _ [_] _ (hWF f _ hPf) q3)
    | case e e0 e1 e2 =>
      obtain ⟨hwe, hw0, hw1, hw2⟩ := hwf
      obtain ⟨m, hev, hm⟩ := lam_cost_conv
        (e := .app (.app (tri (.const (comp e0)) (.const (branch1 (comp e1)))
            (.const (branch2 (comp e2)))) (.app (.const (comp e)) (.var none))) (.var none)) h
      cases hev with
      | app h1 h2 h3 =>
        cases h2
        cases h1 with
        | app g1 g2 g3 =>
          have e1 := g1.ev.det (tri_ev (.const _) (.const _) (.const _))
          subst e1
          cases g2 with
          | app k4 k5 k6 =>
            cases k4; cases k5
            have hrun := ih _ (by omega) e env _ hwe k6
            cases g3 with
            | tleaf _ _ _ =>
              exact Run.caseLeaf hrun (ih _ (by omega) e0 env _ hw0 h3)
            | tstem hx =>
              rw [branch1_eq] at hx
              have e2 := hx.eval.det (lam_spec (lam_ev _ _))
              subst e2
              obtain ⟨m', hev', hm'⟩ := lam_cost_conv h3
              cases hev' with
              | app q1 q2 q3 =>
                cases q1
                have e3 := q2.ev.det (branch1Arg_ev _ _ _)
                subst e3
                exact Run.caseStem hrun (ih _ (by omega) e1 (_ :: env) _ hw1 q3)
            | tfork hy hv =>
              rw [branch2_eq] at hy
              have e2 := hy.eval.det (lam_spec (lam_ev _ _))
              subst e2
              have e2' := hv.eval.det (lam_spec (lam_ev _ _))
              subst e2'
              obtain ⟨m', hev', hm'⟩ := lam_cost_conv h3
              cases hev' with
              | app q1 q2 q3 =>
                cases q1
                have e3 := q2.ev.det (branch2Arg_ev _ _ _ _)
                subst e3
                exact Run.caseFork hrun (ih _ (by omega) e2 (_ :: _ :: env) _ hw2 q3)

end Tree


namespace Tree
open Expr

/-- **Exact compilation.** For a well-formed program there is one tree `x`
whose table entries compute exactly the functions of the program. -/
theorem fo_exact (P : List FO) (hWF : WFP P) :
    ∃ x, ∀ (f : Nat) (body : FO), P[f]? = some body →
      ∃ C, Eval x (num f) C ∧ ∀ a r, Run P [a] body r ↔ Eval C a r := by
  let FE : Expr (Option (Option Empty)) :=
    .app (.app (.const (sel P)) (.var none)) (.var (some none))
  obtain ⟨x, hx⟩ := second_recursion (lam ρ0 (abs FE))
  have hFx : Eval (lam ρ0 (abs FE)) x (lam (ext ρ0 x) FE) := lam_spec (lam_ev _ _)
  have table : ∀ (f : Nat) (body : FO), P[f]? = some body →
      Eval x (num f) (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) := by
    intro f body hf
    refine (hx _ hFx _ _).mpr (lam_spec (Ev.app
      (Ev.app (.const _) (Ev.var none) (sel_spec P f body hf)) (Ev.var (some none)) ?_))
    rw [bodyT_eq]
    exact lam_spec (lam_ev _ _)
  have closure_spec : ∀ (body : FO) (a r : Tree), Eval (comp body) (fork x (fork a leaf)) r →
      Eval (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r :=
    fun body a r h => lam_spec (Ev.app (.const _) (bodyArg_ev x a) h)
  refine ⟨x, fun f body hf => ⟨_, table f body hf, fun a r => ⟨fun hrun => ?_, fun hev => ?_⟩⟩⟩
  · exact closure_spec body a r
      (comp_sound (fun f' b' hf' => ⟨_, table f' b' hf', closure_spec b'⟩) hrun)
  · obtain ⟨n, hn⟩ := hev.cost
    obtain ⟨m, hev', _⟩ := lam_cost_conv hn
    cases hev' with
    | app q1 q2 q3 =>
      cases q1
      have e3 := q2.ev.det (bodyArg_ev _ _)
      subst e3
      exact comp_exact hWF table _ body [a] r (hWF f body hf) q3

end Tree


/-! ## The Kleene algebra of first-order programs, and its equivalence with trees

`KApp p v r` reads the tree `p` as the code of a first-order program and runs
it on `v`. This is Kleene's first algebra with trees in place of numbers and
first-order programs in place of machine indices. The tree calculus and this
algebra compute each other's application, uniformly. -/

namespace Tree
open Expr

/-- Application in the Kleene algebra: run function 1 of the program coded by
`p` on the argument `v`. -/
def KApp (p v r : Tree) : Prop :=
  ∃ P body, p = encProg P ∧ P[1]? = some body ∧ Run P [v] body r

/-- Check that a tree is a numeral, returning it. On anything else it calls
itself on the same argument, so it has no run. Function 5 of `interpProg`. -/
def chkNum : FO := .case (.var 0) .leaf (.stem (.call 5 (.var 0))) (.call 5 (.var 2))

/-- Check that a tree is the code of an expression, returning it; no run
otherwise. Function 4 of `interpProg`. -/
def chkExp : FO :=
  .case (.var 0) .leaf (.stem (.call 5 (.var 0)))
    (.case (.var 1)
      (.fork .leaf (.call 4 (.var 0)))
      (.case (.var 0)
        (.case (.var 1) (.call 4 (.var 3)) (.call 4 (.var 4))
          (.fork (.stem .leaf) (.fork (.call 4 (.var 1)) (.call 4 (.var 0)))))
        (.fork (.stem (.stem (.call 5 (.var 0)))) (.call 4 (.var 2)))
        (.call 4 (.var 5)))
      (.case (.var 2) (.call 4 (.var 4)) (.call 4 (.var 5))
        (.fork (.fork (.call 4 (.var 3)) (.call 4 (.var 2)))
          (.fork (.call 4 (.var 1)) (.call 4 (.var 0))))))

/-- Check that a tree is the code of a program, returning it; no run
otherwise. Function 3 of `interpProg`. -/
def chkProg : FO :=
  .case (.var 0) .leaf (.call 3 (.var 1)) (.fork (.call 4 (.var 1)) (.call 3 (.var 0)))

/-- Entry point of the interpreter. The argument is `fork p v`. The code `p`
passes through the check, so the interpreter has no run when `p` codes no
program. -/
def mainBody : FO :=
  .case (.var 0) .leaf .leaf
    (.call 0 (.fork (.call 3 (.var 1))
      (.fork (.fork (.var 0) .leaf) (.call 1 (.fork (.var 1) (.stem .leaf))))))

/-- The interpreter program: evaluation, lookup, entry point, and the three
checks. -/
def interpProg : List FO := [evalBody, nthBody, mainBody, chkProg, chkExp, chkNum]

theorem chkNum_run {PI : List FO} (h5 : PI[5]? = some chkNum) :
    ∀ i, Run PI [num i] chkNum (num i)
  | 0 => Run.caseLeaf (Run.var rfl) Run.leaf
  | i + 1 => Run.caseStem (Run.var rfl) (Run.stem (Run.call (Run.var rfl) h5 (chkNum_run h5 i)))

theorem chkExp_run {PI : List FO} (h4 : PI[4]? = some chkExp) (h5 : PI[5]? = some chkNum) :
    ∀ e : FO, Run PI [encFO e] chkExp (encFO e)
  | .var i => Run.caseStem (Run.var rfl) (Run.stem (Run.call (Run.var rfl) h5 (chkNum_run h5 i)))
  | .leaf => Run.caseLeaf (Run.var rfl) Run.leaf
  | .stem e => Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl)
      (Run.fork Run.leaf (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e))))
  | .fork a b => Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseLeaf (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.fork (Run.stem Run.leaf)
          (Run.fork (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 a))
            (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 b)))))))
  | .call f e => Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseStem (Run.var rfl)
        (Run.fork (Run.stem (Run.stem (Run.call (Run.var rfl) h5 (chkNum_run h5 f))))
          (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e)))))
  | .case e e0 e1 e2 => Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl)
        (Run.fork
          (Run.fork (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e))
            (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e0)))
          (Run.fork (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e1))
            (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 e2))))))

theorem chkProg_run {PI : List FO} (h3 : PI[3]? = some chkProg) (h4 : PI[4]? = some chkExp)
    (h5 : PI[5]? = some chkNum) : ∀ P : List FO, Run PI [encProg P] chkProg (encProg P)
  | [] => Run.caseLeaf (Run.var rfl) Run.leaf
  | b :: P => Run.caseFork (Run.var rfl)
      (Run.fork (Run.call (Run.var rfl) h4 (chkExp_run h4 h5 b))
        (Run.call (Run.var rfl) h3 (chkProg_run h3 h4 h5 P)))

theorem interp_run {p v r : Tree} (h : KApp p v r) :
    Run interpProg [fork p v] mainBody r := by
  obtain ⟨P, body, rfl, hP, hrun⟩ := h
  have hP' : (P.map encFO)[1]? = some (encFO body) := by simp [hP]
  exact Run.caseFork (Run.var rfl)
    (Run.call
      (Run.fork (Run.call (Run.var rfl) rfl (chkProg_run rfl rfl rfl P))
        (Run.fork (Run.fork (Run.var rfl) Run.leaf)
          (Run.call (Run.fork (Run.var rfl) (Run.stem Run.leaf)) rfl
            (nth_run rfl 1 _ _ hP'))))
      rfl (eval_run rfl rfl hrun))

/-! #### The converse: the interpreter computes nothing the program does not -/

section
variable {Q : Nat → Tree → Tree → Prop}

theorem RunS.caseL {env : List Tree} {i : Nat} {e0 e1 e2 : FO} {r : Tree}
    (hv : env[i]? = some Tree.leaf) (h : RunS Q env (.case (.var i) e0 e1 e2) r) :
    RunS Q env e0 r := by
  rcases RunS.case_var_inv h with ⟨_, h0⟩ | ⟨u, hu, _⟩ | ⟨u, w, hu, _⟩
  · exact h0
  · rw [hv] at hu; cases hu
  · rw [hv] at hu; cases hu

theorem RunS.caseS {env : List Tree} {i : Nat} {e0 e1 e2 : FO} {r u : Tree}
    (hv : env[i]? = some (Tree.stem u)) (h : RunS Q env (.case (.var i) e0 e1 e2) r) :
    RunS Q (u :: env) e1 r := by
  rcases RunS.case_var_inv h with ⟨hu, _⟩ | ⟨u', hu, h1⟩ | ⟨u', w, hu, _⟩
  · rw [hv] at hu; cases hu
  · rw [hv] at hu; cases hu; exact h1
  · rw [hv] at hu; cases hu

theorem RunS.caseF {env : List Tree} {i : Nat} {e0 e1 e2 : FO} {r u w : Tree}
    (hv : env[i]? = some (Tree.fork u w)) (h : RunS Q env (.case (.var i) e0 e1 e2) r) :
    RunS Q (w :: u :: env) e2 r := by
  rcases RunS.case_var_inv h with ⟨hu, _⟩ | ⟨u', hu, _⟩ | ⟨u', w', hu, h2⟩
  · rw [hv] at hu; cases hu
  · rw [hv] at hu; cases hu
  · rw [hv] at hu; cases hu; exact h2

theorem RunS.case_inv {env : List Tree} {e e0 e1 e2 : FO} {r : Tree}
    (h : RunS Q env (.case e e0 e1 e2) r) :
    (RunS Q env e Tree.leaf ∧ RunS Q env e0 r)
    ∨ (∃ u, RunS Q env e (Tree.stem u) ∧ RunS Q (u :: env) e1 r)
    ∨ (∃ u w, RunS Q env e (Tree.fork u w) ∧ RunS Q (w :: u :: env) e2 r) := by
  cases h with
  | caseLeaf hs h0 => exact .inl ⟨hs, h0⟩
  | caseStem hs h1 => exact .inr (.inl ⟨_, hs, h1⟩)
  | caseFork hs h2 => exact .inr (.inr ⟨_, _, hs, h2⟩)

theorem RunS.var_eq {env : List Tree} {i : Nat} {t t' : Tree} (h : RunS Q env (.var i) t)
    (hv : env[i]? = some t') : t = t' := by
  have := h.var_inv
  rw [hv] at this
  exact (Option.some.inj this).symm

theorem RunS.leaf_eq {env : List Tree} {t : Tree} (h : RunS Q env .leaf t) : t = Tree.leaf := by
  cases h; rfl

/-- A call whose argument is a variable: the callee's specification at that
variable's value. -/
theorem RunS.call_var {env : List Tree} {f i : Nat} {a r : Tree}
    (h : RunS Q env (.call f (.var i)) r) (hv : env[i]? = some a) : Q f a r := by
  obtain ⟨a', ha', hq⟩ := RunS.call_inv h
  cases ha'.var_eq hv
  exact hq

end

/-- What the lookup computes: the entry of a coded list. -/
def NthSpec (a r : Tree) : Prop :=
  ∀ (l : List Tree) (i : Nat), a = fork (encEnv l) (num i) → l[i]? = some r

/-- **The lookup is exact.** Whatever it returns is the entry; there is no
result when the entry is missing. -/
theorem nth_spec {Q : Nat → Tree → Tree → Prop} (hQ : ∀ a r, Q 1 a r → NthSpec a r)
    {a r : Tree} (h : RunS Q [a] nthBody r) : NthSpec a r := by
  intro l i ha
  subst ha
  have h1 := RunS.caseF rfl h
  cases i with
  | zero =>
    have h2 := RunS.caseL rfl h1
    cases l with
    | nil => exact hQ _ _ (RunS.call_var (RunS.caseL rfl h2) rfl) [] 0 rfl
    | cons hd tl =>
      have := (RunS.caseF rfl h2).var_eq rfl
      subst this
      rfl
  | succ j =>
    have h2 := RunS.caseS rfl h1
    cases l with
    | nil => exact hQ _ _ (RunS.call_var (RunS.caseL rfl h2) rfl) [] (j + 1) rfl
    | cons hd tl =>
      obtain ⟨a', ha', hq⟩ := RunS.call_inv (RunS.caseF rfl h2)
      obtain ⟨t1, t2, rfl, h3, h4⟩ := RunS.fork_inv ha'
      cases h3.var_eq rfl
      cases h4.var_eq rfl
      simpa using hQ _ _ hq tl j rfl

/-- What the numeral check computes. -/
theorem chkNum_spec {Q : Nat → Tree → Tree → Prop}
    (hQ : ∀ a r, Q 5 a r → ∃ i, a = num i ∧ r = a)
    {a r : Tree} (h : RunS Q [a] chkNum r) : ∃ i, a = num i ∧ r = a := by
  cases a with
  | leaf => exact ⟨0, rfl, (RunS.caseL rfl h).leaf_eq⟩
  | stem x =>
    obtain ⟨t, rfl, h1⟩ := RunS.stem_inv (RunS.caseS rfl h)
    obtain ⟨i, rfl, rfl⟩ := hQ _ _ (RunS.call_var h1 rfl)
    exact ⟨i + 1, rfl, rfl⟩
  | fork x y => exact hQ _ _ (RunS.call_var (RunS.caseF rfl h) rfl)

/-- What the expression check computes. -/
theorem chkExp_spec {Q : Nat → Tree → Tree → Prop}
    (hQ4 : ∀ a r, Q 4 a r → ∃ e, a = encFO e ∧ r = a)
    (hQ5 : ∀ a r, Q 5 a r → ∃ i, a = num i ∧ r = a)
    {a r : Tree} (h : RunS Q [a] chkExp r) : ∃ e, a = encFO e ∧ r = a := by
  have loop : ∀ {env : List Tree} {i : Nat} {r : Tree}, env[i]? = some a →
      RunS Q env (.call 4 (.var i)) r → ∃ e, a = encFO e ∧ r = a :=
    fun hv h => hQ4 _ _ (RunS.call_var h hv)
  cases a with
  | leaf => exact ⟨.leaf, rfl, (RunS.caseL rfl h).leaf_eq⟩
  | stem x =>
    obtain ⟨t, rfl, h1⟩ := RunS.stem_inv (RunS.caseS rfl h)
    obtain ⟨i, rfl, rfl⟩ := hQ5 _ _ (RunS.call_var h1 rfl)
    exact ⟨.var i, rfl, rfl⟩
  | fork tag pay =>
    have h1 := RunS.caseF rfl h
    cases tag with
    | leaf =>
      obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseL rfl h1)
      cases g1.leaf_eq
      obtain ⟨e, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g2 rfl)
      exact ⟨.stem e, rfl, rfl⟩
    | stem t =>
      have h2 := RunS.caseS rfl h1
      cases t with
      | leaf =>
        have h3 := RunS.caseL rfl h2
        cases pay with
        | leaf => exact loop rfl (RunS.caseL rfl h3)
        | stem s => exact loop rfl (RunS.caseS rfl h3)
        | fork x y =>
          obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseF rfl h3)
          obtain ⟨s, rfl, g3⟩ := RunS.stem_inv g1
          cases g3.leaf_eq
          obtain ⟨t3, t4, rfl, g4, g5⟩ := RunS.fork_inv g2
          obtain ⟨ea, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g4 rfl)
          obtain ⟨eb, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g5 rfl)
          exact ⟨.fork ea eb, rfl, rfl⟩
      | stem n =>
        obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseS rfl h2)
        obtain ⟨s, rfl, g3⟩ := RunS.stem_inv g1
        obtain ⟨s', rfl, g4⟩ := RunS.stem_inv g3
        obtain ⟨i, rfl, rfl⟩ := hQ5 _ _ (RunS.call_var g4 rfl)
        obtain ⟨e, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g2 rfl)
        exact ⟨.call i e, rfl, rfl⟩
      | fork x y => exact loop rfl (RunS.caseF rfl h2)
    | fork te te0 =>
      have h2 := RunS.caseF rfl h1
      cases pay with
      | leaf => exact loop rfl (RunS.caseL rfl h2)
      | stem s => exact loop rfl (RunS.caseS rfl h2)
      | fork te1 te2 =>
        obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseF rfl h2)
        obtain ⟨t3, t4, rfl, g3, g4⟩ := RunS.fork_inv g1
        obtain ⟨t5, t6, rfl, g5, g6⟩ := RunS.fork_inv g2
        obtain ⟨e, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g3 rfl)
        obtain ⟨e0, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g4 rfl)
        obtain ⟨e1, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g5 rfl)
        obtain ⟨e2, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g6 rfl)
        exact ⟨.case e e0 e1 e2, rfl, rfl⟩

/-- What the program check computes. -/
theorem chkProg_spec {Q : Nat → Tree → Tree → Prop}
    (hQ3 : ∀ a r, Q 3 a r → ∃ P, a = encProg P ∧ r = a)
    (hQ4 : ∀ a r, Q 4 a r → ∃ e, a = encFO e ∧ r = a)
    {a r : Tree} (h : RunS Q [a] chkProg r) : ∃ P, a = encProg P ∧ r = a := by
  cases a with
  | leaf => exact ⟨[], rfl, (RunS.caseL rfl h).leaf_eq⟩
  | stem x => exact hQ3 _ _ (RunS.call_var (RunS.caseS rfl h) rfl)
  | fork b rest =>
    obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseF rfl h)
    obtain ⟨e, rfl, rfl⟩ := hQ4 _ _ (RunS.call_var g1 rfl)
    obtain ⟨P, rfl, rfl⟩ := hQ3 _ _ (RunS.call_var g2 rfl)
    exact ⟨e :: P, rfl, rfl⟩

/-- What the evaluator computes, on the code of a program, an environment and
an expression: a result of the source program. -/
def EvalSpec (a r : Tree) : Prop :=
  ∀ (P : List FO) (env : List Tree) (e : FO),
    a = fork (encProg P) (fork (encEnv env) (encFO e)) → Run P env e r

/-- A call of the evaluator on a code assembled from parts. -/
theorem RunS.call_eval {Q : Nat → Tree → Tree → Prop} (hQ0 : ∀ a r, Q 0 a r → EvalSpec a r)
    {env : List Tree} {i k : Nat} {E : FO} {r : Tree} {P : List FO} {env' : List Tree} {e : FO}
    (h : RunS Q env (.call 0 (.fork (.var i) (.fork E (.var k)))) r)
    (hi : env[i]? = some (encProg P)) (hE : ∀ t, RunS Q env E t → t = encEnv env')
    (hk : env[k]? = some (encFO e)) : Run P env' e r := by
  obtain ⟨a, ha, hq⟩ := RunS.call_inv h
  obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv ha
  obtain ⟨t3, t4, rfl, g3, g4⟩ := RunS.fork_inv g2
  cases g1.var_eq hi
  cases hE _ g3
  cases g4.var_eq hk
  exact hQ0 _ _ hq P env' e rfl

/-- **The evaluator is exact on codes.** Whatever it returns on the code of a
program, an environment and an expression is a result of that expression. -/
theorem eval_spec {Q : Nat → Tree → Tree → Prop} (hQ0 : ∀ a r, Q 0 a r → EvalSpec a r)
    (hQ1 : ∀ a r, Q 1 a r → NthSpec a r) {a r : Tree} (h : RunS Q [a] evalBody r) :
    EvalSpec a r := by
  intro P env e ha
  subst ha
  have h1 := RunS.caseF rfl (RunS.caseF rfl h)
  have hv : ∀ {env0 : List Tree} {j : Nat} {t : Tree}, env0[j]? = some (encEnv env) →
      RunS Q env0 (.var j) t → t = encEnv env := fun hj g => g.var_eq hj
  cases e with
  | var i =>
    obtain ⟨a, ha, hq⟩ := RunS.call_inv (RunS.caseS rfl h1)
    obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv ha
    cases g1.var_eq rfl
    cases g2.var_eq rfl
    exact Run.var (hQ1 _ _ hq env i rfl)
  | leaf =>
    cases (RunS.caseL rfl h1).leaf_eq
    exact Run.leaf
  | stem e =>
    obtain ⟨t, rfl, g⟩ := RunS.stem_inv (RunS.caseL rfl (RunS.caseF rfl h1))
    exact Run.stem (RunS.call_eval hQ0 g rfl (fun _ => hv rfl) rfl)
  | fork a b =>
    have h2 := RunS.caseF rfl (RunS.caseL rfl (RunS.caseS rfl (RunS.caseF rfl h1)))
    obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv h2
    exact Run.fork (RunS.call_eval hQ0 g1 rfl (fun _ => hv rfl) rfl)
      (RunS.call_eval hQ0 g2 rfl (fun _ => hv rfl) rfl)
  | call f e =>
    have h2 := RunS.caseS rfl (RunS.caseS rfl (RunS.caseF rfl h1))
    obtain ⟨a, ha, hq⟩ := RunS.call_inv h2
    obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv ha
    cases g1.var_eq rfl
    obtain ⟨t3, t4, rfl, g3, g4⟩ := RunS.fork_inv g2
    obtain ⟨t5, t6, rfl, g5, g6⟩ := RunS.fork_inv g3
    cases g6.leaf_eq
    have harg := RunS.call_eval hQ0 g5 rfl (fun _ => hv rfl) rfl
    obtain ⟨a', ha', hq'⟩ := RunS.call_inv g4
    obtain ⟨t7, t8, rfl, g7, g8⟩ := RunS.fork_inv ha'
    cases g7.var_eq rfl
    cases g8.var_eq rfl
    have hnth := hQ1 _ _ hq' _ f rfl
    rw [List.getElem?_map] at hnth
    cases hb : P[f]? with
    | none => rw [hb] at hnth; cases hnth
    | some body =>
      rw [hb] at hnth
      cases hnth
      exact Run.call harg hb (hQ0 _ _ hq P [t5] body rfl)
  | case e e0 e1 e2 =>
    have h2 := RunS.caseF rfl (RunS.caseF rfl (RunS.caseF rfl h1))
    rcases RunS.case_inv h2 with ⟨g, g0⟩ | ⟨u, g, g1⟩ | ⟨u, w, g, g2⟩
    · exact Run.caseLeaf (RunS.call_eval hQ0 g rfl (fun _ => hv rfl) rfl)
        (RunS.call_eval hQ0 g0 rfl (fun _ => hv rfl) rfl)
    · refine Run.caseStem (RunS.call_eval hQ0 g rfl (fun _ => hv rfl) rfl)
        (RunS.call_eval hQ0 g1 (env' := u :: env) rfl (fun t gt => ?_) rfl)
      obtain ⟨t1, t2, rfl, k1, k2⟩ := RunS.fork_inv gt
      rw [k1.var_eq rfl, k2.var_eq rfl]
      rfl
    · refine Run.caseFork (RunS.call_eval hQ0 g rfl (fun _ => hv rfl) rfl)
        (RunS.call_eval hQ0 g2 (env' := w :: u :: env) rfl (fun t gt => ?_) rfl)
      obtain ⟨t1, t2, rfl, k1, k2⟩ := RunS.fork_inv gt
      obtain ⟨t3, t4, rfl, k3, k4⟩ := RunS.fork_inv k2
      rw [k1.var_eq rfl, k3.var_eq rfl, k4.var_eq rfl]
      rfl

/-- The specification of each function of the interpreter. -/
def InterpSpec : Nat → Tree → Tree → Prop
  | 0, a, r => EvalSpec a r
  | 1, a, r => NthSpec a r
  | 3, a, r => ∃ P, a = encProg P ∧ r = a
  | 4, a, r => ∃ e, a = encFO e ∧ r = a
  | 5, a, r => ∃ i, a = num i ∧ r = a
  | _, _, _ => True

/-- **The interpreter is exact.** It runs on `fork p v` exactly when `p`
codes a program whose function 1 runs on `v`, with the same result. -/
theorem interp_iff (p v r : Tree) : Run interpProg [fork p v] mainBody r ↔ KApp p v r := by
  refine ⟨fun h => ?_, interp_run⟩
  have hQ : ∀ f body a r, interpProg[f]? = some body → RunS InterpSpec [a] body r →
      InterpSpec f a r := by
    intro f body a r hf hrun
    match f, hf with
    | 0, hf => cases hf; exact eval_spec (fun _ _ h => h) (fun _ _ h => h) hrun
    | 1, hf => cases hf; exact nth_spec (fun _ _ h => h) hrun
    | 2, _ => trivial
    | 3, hf => cases hf; exact chkProg_spec (fun _ _ h => h) (fun _ _ h => h) hrun
    | 4, hf => cases hf; exact chkExp_spec (fun _ _ h => h) (fun _ _ h => h) hrun
    | 5, hf => cases hf; exact chkNum_spec (fun _ _ h => h) hrun
    | _ + 6, hf => simp [interpProg] at hf
  have hS := Run.toSpec hQ h
  obtain ⟨a, ha, hq⟩ := RunS.call_inv (RunS.caseF rfl hS)
  obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv ha
  obtain ⟨P, rfl, rfl⟩ := (RunS.call_var g1 rfl : InterpSpec 3 p t1)
  obtain ⟨t3, t4, rfl, g3, g4⟩ := RunS.fork_inv g2
  obtain ⟨t5, t6, rfl, g5, g6⟩ := RunS.fork_inv g3
  cases g5.var_eq rfl
  cases g6.leaf_eq
  obtain ⟨a', ha', hq'⟩ := RunS.call_inv g4
  obtain ⟨t7, t8, rfl, g7, g8⟩ := RunS.fork_inv ha'
  cases g7.var_eq rfl
  obtain ⟨s, rfl, g9⟩ := RunS.stem_inv g8
  cases g9.leaf_eq
  have hnth : (P.map encFO)[1]? = some t4 := (hq' : NthSpec _ _) _ 1 rfl
  rw [List.getElem?_map] at hnth
  cases hb : P[1]? with
  | none => rw [hb] at hnth; cases hnth
  | some body =>
    rw [hb] at hnth
    cases hnth
    exact ⟨P, body, rfl, hb, (hq : EvalSpec _ _) P [v] body rfl⟩

/-- The interpreter program is well formed. -/
theorem interpProg_wf : WFP interpProg := by
  intro f body h
  match f, h with
  | 0, h => cases h; simp [WFE, evalBody, evB2, evB3, evB4, evB5, interpProg]
  | 1, h => cases h; simp [WFE, nthBody, interpProg]
  | 2, h => cases h; simp [WFE, mainBody, interpProg]
  | 3, h => cases h; simp [WFE, chkProg, interpProg]
  | 4, h => cases h; simp [WFE, chkExp, interpProg]
  | 5, h => cases h; simp [WFE, chkNum, interpProg]
  | _ + 6, h => simp [interpProg] at h

/-- **A universal tree.** One tree interprets every coded first-order
program, exactly: for every tree `p` it yields a tree `m` whose graph is the
Kleene application of `p`. When `p` codes no program, or codes a program
without a function 1, `m` is defined nowhere. -/
theorem exists_universal :
    ∃ u : Tree, ∀ p, ∃ m, Eval u p m ∧ ∀ v r, KApp p v r ↔ Eval m v r := by
  obtain ⟨x, hx⟩ := fo_exact interpProg interpProg_wf
  obtain ⟨C, _, hC⟩ := hx 2 mainBody rfl
  exact ⟨curryT C, fun p => ⟨curryAt C p, curry_eval C p, fun v r =>
    (interp_iff p v r).symm.trans ((hC _ _).trans (curry_beta _ _ _ _).symm)⟩⟩

/-- The program that applies the tree `t` to its argument. -/
def progOf (t : Tree) : List FO := [appBody, .call 0 (.fork (quoteFO t) (.var 0))]

theorem progOf_run_iff (t v r : Tree) :
    Run (progOf t) [v] (.call 0 (.fork (quoteFO t) (.var 0))) r ↔ Eval t v r := by
  constructor
  · intro h
    cases h with
    | call harg hP hbody =>
      cases hP
      cases harg with
      | fork h1 h2 =>
        have e1 := quoteFO_inv h1
        cases h2 with
        | var hv =>
          cases hv
          subst e1
          exact (app_definable rfl).mp hbody
  · intro h
    exact Run.call (Run.fork (quoteFO_run _ _ t) (Run.var rfl)) rfl (app_run rfl h)

theorem kapp_progOf {t v r : Tree} (h : Eval t v r) : KApp (encProg (progOf t)) v r :=
  ⟨progOf t, _, rfl, rfl, (progOf_run_iff t v r).mpr h⟩

/-- Code of the constant expression for a tree, as a first-order program. -/
def qeBody : FO :=
  .case (.var 0) .leaf (.fork .leaf (.call 0 (.var 0)))
    (.fork (.stem .leaf) (.fork (.call 0 (.var 1)) (.call 0 (.var 0))))

theorem qe_run {PQ : List FO} (h0 : PQ[0]? = some qeBody) :
    ∀ a : Tree, Run PQ [a] qeBody (encFO (quoteFO a))
  | leaf => Run.caseLeaf (Run.var rfl) Run.leaf
  | stem u =>
    Run.caseStem (Run.var rfl) (Run.fork Run.leaf (Run.call (Run.var rfl) h0 (qe_run h0 u)))
  | fork u v =>
    Run.caseFork (Run.var rfl)
      (Run.fork (Run.stem Run.leaf)
        (Run.fork (Run.call (Run.var rfl) h0 (qe_run h0 u))
          (Run.call (Run.var rfl) h0 (qe_run h0 v))))

/-- The program that maps a tree `t` to the code of `progOf t`. -/
def quoteMain : FO :=
  .fork (quoteFO (encFO appBody))
    (.fork
      (.fork (.stem (.stem .leaf))
        (.fork (.stem .leaf) (.fork (.call 0 (.var 0)) (.stem .leaf))))
      .leaf)

def quoteProg : List FO := [qeBody, quoteMain]

theorem quote_run (a : Tree) : Run quoteProg [a] quoteMain (encProg (progOf a)) :=
  Run.fork (quoteFO_run _ _ _)
    (Run.fork
      (Run.fork (Run.stem (Run.stem Run.leaf))
        (Run.fork (Run.stem Run.leaf)
          (Run.fork (Run.call (Run.var rfl) rfl (qe_run rfl a)) (Run.stem Run.leaf))))
      Run.leaf)

theorem kapp_quote (a : Tree) : KApp (encProg quoteProg) a (encProg (progOf a)) :=
  ⟨quoteProg, _, rfl, rfl, quote_run a⟩

/-- `IdMorph A B`: the identity on trees is an applicative morphism from the
application `A` to the application `B`. Some element of `B` turns every tree
into a `B`-program that computes what the tree computes under `A`. -/
def IdMorph (A B : Tree → Tree → Tree → Prop) : Prop :=
  ∃ r, ∀ a, ∃ m, B r a m ∧ ∀ a' c, A a a' c → B m a' c

/-- Tree application is computed, uniformly, in the Kleene algebra. -/
theorem eval_to_kleene : IdMorph Eval KApp :=
  ⟨encProg quoteProg, fun a => ⟨_, kapp_quote a, fun _ _ h => kapp_progOf h⟩⟩

/-- Kleene application is computed, uniformly, in the tree calculus. -/
theorem kleene_to_eval : IdMorph KApp Eval := by
  obtain ⟨u, hu⟩ := exists_universal
  exact ⟨u, fun p => by
    obtain ⟨m, hm, hm'⟩ := hu p
    exact ⟨m, hm, fun v r h => (hm' v r).mp h⟩⟩

/-- **Equivalence with the Kleene algebra of first-order programs.** The
identity on trees is an applicative morphism in both directions. -/
theorem kleene_equivalence : IdMorph Eval KApp ∧ IdMorph KApp Eval :=
  ⟨eval_to_kleene, kleene_to_eval⟩

/-- **The Kleene algebra is a partial combinatory algebra.** -/
theorem kleene_pca :
    (∃ k, ∀ a, ∃ ka, KApp k a ka ∧ ∀ b, KApp ka b a)
    ∧ (∃ s, ∀ a, ∃ sa, KApp s a sa ∧ ∀ b, ∃ sab, KApp sa b sab
        ∧ ∀ c ac bc r, KApp a c ac → KApp b c bc → KApp ac bc r → KApp sab c r) := by
  -- A tree computing the code of the program for a tree.
  obtain ⟨x, hx⟩ := fo_representable quoteProg
  obtain ⟨CQ, _, hCQ'⟩ := hx 1 quoteMain rfl
  have hCQ : ∀ t, Eval CQ t (encProg (progOf t)) := fun t => hCQ' _ _ (quote_run t)
  obtain ⟨u, hu⟩ := exists_universal
  constructor
  · let kE : Expr (Option Empty) := .app (.const CQ) (.app (.const (stem leaf)) (.var none))
    refine ⟨encProg (progOf (lam ρ0 kE)), fun a => ⟨encProg (progOf (fork leaf a)), ?_, ?_⟩⟩
    · exact kapp_progOf (lam_spec (Ev.app (.const _)
        (Ev.app (.const _) (Ev.var none) (Eval.stem _ _)) (hCQ _)))
    · intro b
      exact kapp_progOf (Eval.k _ _)
  · let gE : Expr (Option (Option (Option Empty))) :=
      .app (.app (.const u) (.app (.app (.const u) (.var (some (some none)))) (.var none)))
        (.app (.app (.const u) (.var (some none))) (.var none))
    let fE : Expr (Option (Option Empty)) := .app (.const CQ) (abs gE)
    let sE : Expr (Option Empty) := .app (.const CQ) (abs fE)
    refine ⟨encProg (progOf (lam ρ0 sE)), fun a =>
      ⟨encProg (progOf (lam (ext ρ0 a) fE)), ?_, fun b =>
        ⟨encProg (progOf (lam (ext (ext ρ0 a) b) gE)), ?_, ?_⟩⟩⟩
    · exact kapp_progOf (lam_spec (Ev.app (.const _) (lam_ev _ _) (hCQ _)))
    · exact kapp_progOf (lam_spec (Ev.app (.const _) (lam_ev _ _) (hCQ _)))
    · intro c ac bc r hac hbc hr
      obtain ⟨ma, hma, hma'⟩ := hu a
      obtain ⟨mb, hmb, hmb'⟩ := hu b
      obtain ⟨mac, hmac, hmac'⟩ := hu ac
      exact kapp_progOf (lam_spec (Ev.app
        (Ev.app (.const _)
          (Ev.app (Ev.app (.const _) (Ev.var (some (some none))) hma) (Ev.var none)
            ((hma' _ _).mp hac))
          hmac)
        (Ev.app (Ev.app (.const _) (Ev.var (some none)) hmb) (Ev.var none) ((hmb' _ _).mp hbc))
        ((hmac' _ _).mp hr)))

end Tree


/-! ### The Kleene application is a partial function -/

namespace Tree

/-- Runs of first-order programs are deterministic. -/
theorem Run.det {P : List FO} {env : List Tree} {e : FO} {r r' : Tree}
    (h : Run P env e r) (h' : Run P env e r') : r = r' := by
  induction h generalizing r' with
  | var hv =>
    cases h' with
    | var hv' => exact Option.some.inj (hv.symm.trans hv')
  | leaf => cases h'; rfl
  | stem _ ih => cases h' with | stem h1 => rw [ih h1]
  | fork _ _ ih1 ih2 => cases h' with | fork h1 h2 => rw [ih1 h1, ih2 h2]
  | caseLeaf _ _ ih ih0 =>
    cases h' with
    | caseLeaf _ h0 => exact ih0 h0
    | caseStem hs _ => cases ih hs
    | caseFork hs _ => cases ih hs
  | caseStem _ _ ih ih1 =>
    cases h' with
    | caseLeaf hs _ => cases ih hs
    | caseStem hs h1 => cases ih hs; exact ih1 h1
    | caseFork hs _ => cases ih hs
  | caseFork _ _ ih ih2 =>
    cases h' with
    | caseLeaf hs _ => cases ih hs
    | caseStem hs _ => cases ih hs
    | caseFork hs h2 => cases ih hs; exact ih2 h2
  | call _ hP _ ih ihb =>
    cases h' with
    | call ha hP' hb =>
      cases ih ha
      cases hP.symm.trans hP'
      exact ihb hb

theorem num_injective : ∀ i j : Nat, num i = num j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | i + 1, j + 1, h => by
    injection h with h'
    rw [num_injective i j h']

/-- Distinct expressions have distinct codes. -/
theorem encFO_injective : ∀ e e' : FO, encFO e = encFO e' → e = e' := by
  intro e
  induction e with
  | var i =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rw [num_injective _ _ h]
  | leaf =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rfl
  | stem e ih =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rw [ih _ h]
  | fork a b iha ihb =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rw [iha _ h.1, ihb _ h.2]
  | case e e0 e1 e2 ih ih0 ih1 ih2 =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rw [ih _ h.1.1, ih0 _ h.1.2, ih1 _ h.2.1, ih2 _ h.2.2]
  | call f e ih =>
    intro e' h
    cases e' <;> simp [encFO] at h
    rw [num_injective _ _ h.1, ih _ h.2]

theorem encEnv_injective : ∀ l l' : List Tree, encEnv l = encEnv l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: l', h => by
    injection h with h1 h2
    rw [h1, encEnv_injective l l' h2]

theorem map_encFO_injective : ∀ P P' : List FO, P.map encFO = P'.map encFO → P = P'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: P, b :: P', h => by
    injection h with h1 h2
    rw [encFO_injective a b h1, map_encFO_injective P P' h2]

/-- Distinct programs have distinct codes. -/
theorem encProg_injective {P P' : List FO} (h : encProg P = encProg P') : P = P' :=
  map_encFO_injective P P' (encEnv_injective _ _ h)

/-- **Kleene application is a partial function.** -/
theorem KApp.det {p v r r' : Tree} (h : KApp p v r) (h' : KApp p v r') : r = r' := by
  obtain ⟨P, body, hp, hP, hrun⟩ := h
  obtain ⟨P', body', hp', hP', hrun'⟩ := h'
  have e := encProg_injective (hp.symm.trans hp')
  subst e
  cases hP.symm.trans hP'
  exact hrun.det hrun'

/-- The audit example: a program whose function 1 reads a variable that its
environment does not have. It has no Kleene application, and the universal
tree gives none. -/
theorem kapp_missing_var (v r : Tree) : ¬ KApp (encProg [FO.leaf, FO.var 1]) v r := by
  rintro ⟨P, body, hp, hP, hrun⟩
  cases encProg_injective hp
  cases hP
  cases hrun with
  | var hv => simp at hv

/-- On the code of a program with a function 1, Kleene application is a run
of that function. -/
theorem kapp_encProg_iff {P : List FO} {main : FO} (hP : P[1]? = some main) (v r : Tree) :
    KApp (encProg P) v r ↔ Run P [v] main r := by
  constructor
  · rintro ⟨P', body, hp, hP', hrun⟩
    cases encProg_injective hp
    rw [hP] at hP'
    cases hP'
    exact hrun
  · exact fun h => ⟨P, main, rfl, hP, h⟩

/-- The program for a tree computes exactly what the tree computes. -/
theorem kapp_progOf_iff (t v r : Tree) : KApp (encProg (progOf t)) v r ↔ Eval t v r := by
  constructor
  · rintro ⟨P, body, hp, hP, hrun⟩
    have e := encProg_injective hp
    subst e
    cases hP
    exact (progOf_run_iff t v r).mp hrun
  · exact kapp_progOf

end Tree


namespace Tree
open Expr

theorem quoteFO_wf (L : Nat) : ∀ (t : Tree) (k : Nat), WFE L (quoteFO t) k
  | leaf, _ => trivial
  | stem t, k => quoteFO_wf L t k
  | fork t u, k => ⟨quoteFO_wf L t k, quoteFO_wf L u k⟩

/-- The program that defines a tree's behaviour is well-formed. -/
theorem progOf_wf (t : Tree) : WFP (progOf t) := by
  intro f body h
  match f, h with
  | 0, h =>
    cases h
    simp [progOf, WFE, appBody, appL2, appL3, appL4]
  | 1, h =>
    cases h
    exact ⟨Nat.succ_pos 1, quoteFO_wf _ t 1, Nat.succ_pos 0⟩
  | f + 2, h => simp [progOf] at h

/-- **The two classes of partial functions are the same.** A relation on
trees is the graph of a tree exactly when it is the graph of a well-formed
first-order program. -/
theorem exact_correspondence (g : Tree → Tree → Prop) :
    (∃ t, ∀ v r, g v r ↔ Eval t v r)
      ↔ ∃ (P : List FO) (main : FO), WFP P ∧ P[1]? = some main ∧ ∀ v r, g v r ↔ Run P [v] main r := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨progOf t, _, progOf_wf t, rfl, fun v r => (ht v r).trans (progOf_run_iff t v r).symm⟩
  · rintro ⟨P, main, hWF, hP, hg⟩
    obtain ⟨x, hx⟩ := fo_exact P hWF
    obtain ⟨C, _, hC⟩ := hx 1 main hP
    exact ⟨C, fun v r => (hg v r).trans (hC v r)⟩

end Tree


/-! ## Partial recursive functions on numbers are represented by trees

Kleene's definition: zero, successor, projections, composition, primitive
recursion and minimization, on argument lists. Numbers are the numerals
`△ⁿ△`; an argument list is passed as one tree. -/

/-- The list `[f 0, …, f (m-1)]`. -/
def listOf {α : Type} : (m : Nat) → (Fin m → α) → List α
  | 0, _ => []
  | m + 1, f => f 0 :: listOf m (fun i => f i.succ)

theorem listOf_map {α β : Type} (g : α → β) : ∀ (m : Nat) (f : Fin m → α),
    (listOf m f).map g = listOf m (fun i => g (f i))
  | 0, _ => rfl
  | m + 1, f => by
    show g (f 0) :: (listOf m (fun i => f i.succ)).map g = _
    rw [listOf_map g m]
    rfl

/-- Codes for partial recursive functions of several arguments. -/
inductive PRec : Type where
  | zero : PRec
  | succ : PRec
  | proj : Nat → PRec
  | comp : (m : Nat) → PRec → (Fin m → PRec) → PRec
  | prec : PRec → PRec → PRec
  | mu : PRec → PRec

/-- The graph of the function denoted by a code. -/
inductive PRec.Ev : PRec → List Nat → Nat → Prop where
  | zero (xs) : PRec.Ev .zero xs 0
  | succ (x xs) : PRec.Ev .succ (x :: xs) (x + 1)
  | proj {i xs r} : xs[i]? = some r → PRec.Ev (.proj i) xs r
  | comp {m f gs xs r} (ys : Fin m → Nat) :
      (∀ i, PRec.Ev (gs i) xs (ys i)) → PRec.Ev f (listOf m ys) r →
      PRec.Ev (.comp m f gs) xs r
  | precZero {f g xs r} : PRec.Ev f xs r → PRec.Ev (.prec f g) (0 :: xs) r
  | precSucc {f g n xs p r} : PRec.Ev (.prec f g) (n :: xs) p →
      PRec.Ev g (n :: p :: xs) r → PRec.Ev (.prec f g) ((n + 1) :: xs) r
  | mu {f xs n} (vs : Nat → Nat) : PRec.Ev f (n :: xs) 0 →
      (∀ k, k < n → PRec.Ev f (k :: xs) (vs k + 1)) → PRec.Ev (.mu f) xs n

namespace Tree
open Expr

/-- A list of numbers as a tree. -/
def encNats (xs : List Nat) : Tree := encEnv (xs.map num)

/-- A tree that applies each of `ts` to its argument and collects the results. -/
def collect : (m : Nat) → (Fin m → Tree) → Tree
  | 0, _ => fork leaf leaf
  | m + 1, ts =>
    lam ρ0 (.app (.app (.const leaf) (.app (.const (ts 0)) (.var none)))
      (.app (.const (collect m (fun i => ts i.succ))) (.var none)))

theorem collect_spec : ∀ (m : Nat) (ts : Fin m → Tree) (l : Tree) (vs : Fin m → Tree),
    (∀ i, Eval (ts i) l (vs i)) → Eval (collect m ts) l (encEnv (listOf m vs))
  | 0, _, _, _, _ => Eval.k _ _
  | m + 1, ts, l, vs, h =>
    lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (h 0)) (Eval.leaf _))
      (Ev.app (.const _) (Ev.var none)
        (collect_spec m (fun i => ts i.succ) l (fun i => vs i.succ) (fun i => h i.succ)))
      (Eval.stem _ _))

/-- `fork a b` as an expression. -/
def consE {V : Type} (a b : Expr V) : Expr V := .app (.app (.const leaf) a) b

theorem consE_ev {V : Type} {ρ : V → Tree} {a b : Expr V} {a' b' : Tree}
    (ha : Ev ρ a a') (hb : Ev ρ b b') : Ev ρ (consE a b) (fork a' b') :=
  Ev.app (Ev.app (.const _) ha (Eval.leaf _)) hb (Eval.stem _ _)

/-- Primitive recursion, given trees for the base and step functions. -/
theorem prec_tree (tf tg : Tree) : ∃ H : Tree, ∀ (base : List Nat → Nat → Prop)
    (step : List Nat → Nat → Prop),
    (∀ xs r, base xs r → Eval tf (encNats xs) (num r)) →
    (∀ xs r, step xs r → Eval tg (encNats xs) (num r)) →
    ∀ (R : Nat → List Nat → Nat → Prop),
      (∀ xs r, R 0 xs r → base xs r) →
      (∀ n xs r, R (n + 1) xs r → ∃ p, R n xs p ∧ step (n :: p :: xs) r) →
      ∀ n xs r, R n xs r → Eval H (encNats (n :: xs)) (num r) := by
  let A : Tree := lam ρ0 (.app (.const tf) (.app (.const sndT) (.var none)))
  let BI : Expr (Option (Option (Option (Option Empty)))) :=
    .app (.const tg)
      (consE (.var (some none))
        (consE
          (.app (.var (some (some (some none))))
            (consE (.var (some none)) (.app (.const sndT) (.var none))))
          (.app (.const sndT) (.var none))))
  let bodyE : Expr (Option (Option Empty)) :=
    .app (.app (tri (.const A) (abs (abs BI)) (.const leaf))
      (.app (.const fstT) (.var none))) (.var none)
  obtain ⟨H, hH⟩ := second_recursion (lam ρ0 (abs bodyE))
  have hFx : Eval (lam ρ0 (abs bodyE)) H (lam (ext ρ0 H) bodyE) := lam_spec (lam_ev _ _)
  have unfold : ∀ l r, Ev (ext (ext ρ0 H) l) bodyE r → Eval H l r :=
    fun l r h => (hH _ hFx l r).mpr (lam_spec h)
  refine ⟨H, fun base step htf htg R hR0 hRs n => ?_⟩
  induction n with
  | zero =>
    intro xs r h
    exact unfold _ _ (Ev.app
      (Ev.app (tri_ev (.const A) (lam_ev _ _) (.const leaf))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (Eval.tleaf _ _ _))
      (Ev.var none)
      (lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (sndT_eval _ _))
        (htf _ _ (hR0 _ _ h)))))
  | succ n ih =>
    intro xs r h
    obtain ⟨p, hp, hstep⟩ := hRs n xs r h
    have hrec := ih xs p hp
    refine unfold _ _ (Ev.app
      (Ev.app (tri_ev (.const A) (lam_ev _ _) (.const leaf))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _))
        (Eval.tstem (lam_spec (lam_ev _ _))))
      (Ev.var none) (lam_spec ?_))
    exact Ev.app (.const _)
      (consE_ev (Ev.var (some none))
        (consE_ev
          (Ev.app (Ev.var (some (some (some none))))
            (consE_ev (Ev.var (some none))
              (Ev.app (.const _) (Ev.var none) (sndT_eval _ _))) hrec)
          (Ev.app (.const _) (Ev.var none) (sndT_eval _ _))))
      (htg _ _ hstep)

/-- Minimization, given a tree for the function searched. -/
theorem mu_tree (tf : Tree) : ∃ M : Tree, ∀ (fn : List Nat → Nat → Prop),
    (∀ xs r, fn xs r → Eval tf (encNats xs) (num r)) →
    ∀ xs n (vs : Nat → Nat), fn (n :: xs) 0 → (∀ k, k < n → fn (k :: xs) (vs k + 1)) →
      Eval M (encNats xs) (num n) := by
  let A : Tree := lam ρ0 (.app (.const fstT) (.var none))
  let BI : Expr (Option (Option (Option (Option Empty)))) :=
    .app (.var (some (some (some none))))
      (consE (.app (.const leaf) (.app (.const fstT) (.var none)))
        (.app (.const sndT) (.var none)))
  let bodyE : Expr (Option (Option Empty)) :=
    .app (.app (tri (.const A) (abs (abs BI)) (.const leaf))
      (.app (.const tf) (.var none))) (.var none)
  obtain ⟨H, hH⟩ := second_recursion (lam ρ0 (abs bodyE))
  have hFx : Eval (lam ρ0 (abs bodyE)) H (lam (ext ρ0 H) bodyE) := lam_spec (lam_ev _ _)
  have unfold : ∀ l r, Ev (ext (ext ρ0 H) l) bodyE r → Eval H l r :=
    fun l r h => (hH _ hFx l r).mpr (lam_spec h)
  refine ⟨lam ρ0 (.app (.const H) (consE (.const leaf) (.var none))),
    fun fn htf xs n vs h0 hlt => ?_⟩
  have loop : ∀ d k, k + d = n → Eval H (encNats (k :: xs)) (num n) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have e : k = n := by omega
      subst e
      exact unfold _ _ (Ev.app
        (Ev.app (tri_ev (.const A) (lam_ev _ _) (.const leaf))
          (Ev.app (.const _) (Ev.var none) (htf _ _ h0)) (Eval.tleaf _ _ _))
        (Ev.var none)
        (lam_spec (Ev.app (.const _) (Ev.var none) (fstT_eval _ _))))
    | succ d ih =>
      intro k hk
      have hk' : k < n := by omega
      have hrec := ih (k + 1) (by omega)
      refine unfold _ _ (Ev.app
        (Ev.app (tri_ev (.const A) (lam_ev _ _) (.const leaf))
          (Ev.app (.const _) (Ev.var none) (htf _ _ (hlt k hk')))
          (Eval.tstem (lam_spec (lam_ev _ _))))
        (Ev.var none) (lam_spec ?_))
      exact Ev.app (Ev.var (some (some (some none))))
        (consE_ev (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _))
            (Eval.leaf _))
          (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)))
        hrec
  exact lam_spec (Ev.app (.const _) (consE_ev (.const leaf) (Ev.var none)) (loop n 0 (by omega)))

/-- **Every partial recursive function is represented by a tree.** For each
code there is a tree that, applied to the list of arguments as numerals,
evaluates to the numeral of the result whenever the function is defined. Only
this inclusion is stated: the tree may have values where the function has
none. `prec_exact` below gives a tree whose graph is exactly the function. -/
theorem prec_representable : ∀ c : PRec, ∃ t : Tree,
    ∀ xs r, c.Ev xs r → Eval t (encNats xs) (num r) := by
  intro c
  induction c with
  | zero => exact ⟨fork leaf leaf, fun xs r h => by cases h; exact Eval.k _ _⟩
  | succ =>
    refine ⟨lam ρ0 (.app (.const leaf) (.app (.const fstT) (.var none))), fun xs r h => ?_⟩
    cases h
    exact lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _))
      (Eval.leaf _))
  | proj i =>
    refine ⟨nthT i, fun xs r h => ?_⟩
    cases h with
    | proj hv => exact nthT_spec i _ _ (by simp [hv])
  | comp m f gs ihf ihgs =>
    obtain ⟨tf, htf⟩ := ihf
    let ts : Fin m → Tree := fun i => Classical.choose (ihgs i)
    have hts : ∀ i xs r, (gs i).Ev xs r → Eval (ts i) (encNats xs) (num r) :=
      fun i => Classical.choose_spec (ihgs i)
    refine ⟨lam ρ0 (.app (.const tf) (.app (.const (collect m ts)) (.var none))),
      fun xs r h => ?_⟩
    cases h with
    | comp ys hgs hf =>
      have hcol := collect_spec m ts (encNats xs) (fun i => num (ys i))
        (fun i => hts i _ _ (hgs i))
      rw [← listOf_map num m ys] at hcol
      exact lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hcol) (htf _ _ hf))
  | prec f g ihf ihg =>
    obtain ⟨tf, htf⟩ := ihf
    obtain ⟨tg, htg⟩ := ihg
    obtain ⟨H, hH⟩ := prec_tree tf tg
    refine ⟨H, fun xs r h => ?_⟩
    cases xs with
    | nil => cases h
    | cons n xs =>
      refine hH (fun xs r => f.Ev xs r) (fun xs r => g.Ev xs r) htf htg
        (fun n xs r => (PRec.prec f g).Ev (n :: xs) r) ?_ ?_ n xs r h
      · intro xs r h0
        cases h0 with
        | precZero hf => exact hf
      · intro n xs r hs
        cases hs with
        | precSucc hp hg => exact ⟨_, hp, hg⟩
  | mu f ihf =>
    obtain ⟨tf, htf⟩ := ihf
    obtain ⟨M, hM⟩ := mu_tree tf
    refine ⟨M, fun xs r h => ?_⟩
    cases h with
    | mu vs h0 hlt => exact hM (fun xs r => f.Ev xs r) htf xs r vs h0 hlt

end Tree


/-! ## Partial recursive functions are tree graphs, exactly

`prec_representable` gives, for each code, a tree that is defined at least
where the function is. Here the inclusion is made an equality, by a different
route: a first-order program interprets codes of partial recursive functions,
its inverse is proved by the specification method of `Run.toSpec`, and exact
compilation (`fo_exact`) turns it into a tree. The interpreter has no run
where the function is undefined: a missing argument makes the lookup or the
evaluator call itself on the same argument, and minimization searches without
end. -/

namespace Tree

/-- A code of a partial recursive function, as a tree. -/
def encPR : PRec → Tree
  | .zero => leaf
  | .succ => stem leaf
  | .proj i => stem (stem (num i))
  | .comp m f gs => fork leaf (fork (encPR f) (encEnv (listOf m (fun i => encPR (gs i)))))
  | .prec f g => fork (stem leaf) (fork (encPR f) (encPR g))
  | .mu f => fork (fork leaf leaf) (encPR f)

/-- The evaluator for codes. The argument is `fork code arguments`, the
arguments a list of numerals. Function 0. -/
def prEval : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      .leaf
      (.case (.var 0)
        (.case (.var 1) (.call 0 (.var 3)) .leaf (.stem (.var 1)))
        (.call 1 (.fork (.var 2) (.var 0)))
        .leaf)
      (.case (.var 1)
        (.case (.var 0) .leaf .leaf
          (.call 0 (.fork (.var 1) (.call 2 (.fork (.var 0) (.var 4))))))
        (.case (.var 0)
          (.case (.var 1) .leaf .leaf
            (.case (.var 5) (.call 0 (.var 7)) .leaf
              (.case (.var 1)
                (.call 0 (.fork (.var 3) (.var 0)))
                (.call 0 (.fork (.var 3) (.fork (.var 0)
                  (.fork (.call 0 (.fork (.var 9) (.fork (.var 0) (.var 1)))) (.var 1)))))
                .leaf)))
          .leaf .leaf)
        (.call 3 (.fork (.var 2) (.fork .leaf (.var 4))))))

/-- Evaluate a list of codes on the same arguments. The argument is
`fork codes arguments`. Function 2. -/
def prList : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.fork (.call 0 (.fork (.var 1) (.var 2))) (.call 2 (.fork (.var 0) (.var 2)))))

/-- Minimization, searching upward from `k`. The argument is
`fork code (fork k arguments)`. Function 3. -/
def prMu : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 0 (.fork (.var 3) (.fork (.var 1) (.var 0))))
        (.var 1)
        (.call 3 (.fork (.var 4) (.fork (.stem (.var 2)) (.var 1))))
        .leaf))

/-- The program for a code: the interpreter, an entry on an argument list
(function 4), and an entry on a single numeral (function 5). -/
def prProg (c : PRec) : List FO :=
  [prEval, nthBody, prList, prMu, .call 0 (.fork (quoteFO (encPR c)) (.var 0)),
    .call 0 (.fork (quoteFO (encPR c)) (.fork (.var 0) .leaf))]

section
variable {PP : List FO} (h0 : PP[0]? = some prEval) (h1 : PP[1]? = some nthBody)
  (h2 : PP[2]? = some prList) (h3 : PP[3]? = some prMu)
include h0 h1 h2 h3

omit h1 h3 in
theorem prList_run (l : List Nat) : ∀ (m : Nat) (gs : Fin m → PRec) (ys : Fin m → Nat),
    (∀ i, Run PP [fork (encPR (gs i)) (encNats l)] prEval (num (ys i))) →
    Run PP [fork (encEnv (listOf m (fun i => encPR (gs i)))) (encNats l)] prList
      (encNats (listOf m ys))
  | 0, _, _, _ => Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) Run.leaf)
  | m + 1, gs, ys, h => Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 (h 0))
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h2
          (prList_run l m (fun i => gs i.succ) (fun i => ys i.succ) (fun i => h i.succ)))))

omit h1 h2 in
theorem prMu_run {f : PRec} {l : List Nat} {n : Nat} {vs : Nat → Nat}
    (hz : Run PP [fork (encPR f) (encNats (n :: l))] prEval (num 0))
    (hlt : ∀ k, k < n → Run PP [fork (encPR f) (encNats (k :: l))] prEval (num (vs k + 1))) :
    ∀ d k, k + d = n → Run PP [fork (encPR f) (fork (num k) (encNats l))] prMu (num n)
  | 0, k, hk => by
    have e : k = n := by omega
    subst e
    exact Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) h0 hz)
        (Run.var rfl)))
  | d + 1, k, hk =>
    Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.caseStem
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) h0
          (hlt k (by omega)))
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.stem (Run.var rfl)) (Run.var rfl))) h3
          (prMu_run hz hlt d (k + 1) (by omega)))))

/-- The evaluator computes every value of every code. -/
theorem prEval_run {c : PRec} {l : List Nat} {n : Nat} (h : c.Ev l n) :
    Run PP [fork (encPR c) (encNats l)] prEval (num n) := by
  induction h with
  | zero xs => exact Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) Run.leaf)
  | succ x xs =>
    exact Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl) (Run.caseLeaf (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.stem (Run.var rfl)))))
  | @proj i xs r hv =>
    exact Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h1
        (nth_run h1 i (xs.map num) (num r) (by simp [hv])))))
  | @comp m f gs xs r ys _ _ ihg ihf =>
    exact Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl)
      (Run.caseFork (Run.var rfl)
        (Run.call (Run.fork (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h2
            (prList_run h0 h2 xs m gs ys ihg))) h0 ihf))))
  | precZero _ ih =>
    exact Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseLeaf (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseLeaf (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih)))))))
  | precSucc _ _ ihp ihg =>
    exact Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
      (Run.caseLeaf (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseStem (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl)
            (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
              h0 ihp) (Run.var rfl)))) h0 ihg)))))))
  | mu vs _ _ ih0 ihlt =>
    exact Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
      (Run.call (Run.fork (Run.var rfl) (Run.fork Run.leaf (Run.var rfl))) h3
        (prMu_run h0 h3 ih0 ihlt _ 0 (Nat.zero_add _)))))

end

/-- What the evaluator for codes computes. -/
def PREvalSpec (a r : Tree) : Prop :=
  ∀ (c : PRec) (l : List Nat), a = fork (encPR c) (encNats l) → ∃ n, r = num n ∧ c.Ev l n

/-- What the list evaluator computes. -/
def PRListSpec (a r : Tree) : Prop :=
  ∀ (m : Nat) (gs : Fin m → PRec) (l : List Nat),
    a = fork (encEnv (listOf m (fun i => encPR (gs i)))) (encNats l) →
    ∃ ys : Fin m → Nat, r = encNats (listOf m ys) ∧ ∀ i, (gs i).Ev l (ys i)

/-- What the search computes: the least zero at or above `k`. -/
def PRMuSpec (a r : Tree) : Prop :=
  ∀ (f : PRec) (l : List Nat) (k : Nat), a = fork (encPR f) (fork (num k) (encNats l)) →
    ∃ n, r = num n ∧ k ≤ n ∧ f.Ev (n :: l) 0 ∧ ∀ j, k ≤ j → j < n → ∃ v, f.Ev (j :: l) (v + 1)

section
variable {Q : Nat → Tree → Tree → Prop} (hQ0 : ∀ a r, Q 0 a r → PREvalSpec a r)
include hQ0

theorem prList_spec (hQ2 : ∀ a r, Q 2 a r → PRListSpec a r) {a r : Tree}
    (h : RunS Q [a] prList r) : PRListSpec a r := by
  intro m gs l ha
  subst ha
  have h1 := RunS.caseF rfl h
  cases m with
  | zero => exact ⟨fun i => i.elim0, (RunS.caseL rfl h1).leaf_eq, fun i => i.elim0⟩
  | succ m =>
    obtain ⟨t1, t2, rfl, g1, g2⟩ := RunS.fork_inv (RunS.caseF rfl h1)
    obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv g1
    obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
    cases k1.var_eq rfl
    cases k2.var_eq rfl
    obtain ⟨a2, ha2, hq2⟩ := RunS.call_inv g2
    obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv ha2
    cases k3.var_eq rfl
    cases k4.var_eq rfl
    obtain ⟨y0, rfl, hy0⟩ := hQ0 _ _ hq1 (gs 0) l rfl
    obtain ⟨ys, rfl, hys⟩ := hQ2 _ _ hq2 m (fun i => gs i.succ) l rfl
    refine ⟨Fin.cases (motive := fun _ => Nat) y0 ys, rfl, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hy0
    · exact hys j

theorem prMu_spec (hQ3 : ∀ a r, Q 3 a r → PRMuSpec a r) {a r : Tree}
    (h : RunS Q [a] prMu r) : PRMuSpec a r := by
  intro f l k ha
  subst ha
  have h1 := RunS.caseF rfl (RunS.caseF rfl h)
  have hcall : ∀ {t : Tree}, RunS Q [encNats l, num k, fork (num k) (encNats l), encPR f,
      fork (encPR f) (fork (num k) (encNats l))]
      (.call 0 (.fork (.var 3) (.fork (.var 1) (.var 0)))) t → ∃ n, t = num n ∧ f.Ev (k :: l) n := by
    intro t g
    obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv g
    obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
    obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv k2
    cases k1.var_eq rfl
    cases k3.var_eq rfl
    cases k4.var_eq rfl
    exact hQ0 _ _ hq1 f (k :: l) rfl
  rcases RunS.case_inv h1 with ⟨g, g0⟩ | ⟨u, g, g1⟩ | ⟨u, w, g, _⟩
  · obtain ⟨n0, e, hf⟩ := hcall g
    cases n0 with
    | succ => cases e
    | zero =>
      cases g0.var_eq rfl
      exact ⟨k, rfl, Nat.le_refl k, hf, fun j h1 h2 => absurd h2 (by omega)⟩
  · obtain ⟨n0, e, hf⟩ := hcall g
    cases n0 with
    | zero => cases e
    | succ v =>
      cases e
      obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv g1
      obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
      obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv k2
      obtain ⟨s5, rfl, k5⟩ := RunS.stem_inv k3
      cases k1.var_eq rfl
      cases k5.var_eq rfl
      cases k4.var_eq rfl
      obtain ⟨n, rfl, hkn, hz, hlt⟩ := hQ3 _ _ hq1 f l (k + 1) rfl
      refine ⟨n, rfl, by omega, hz, fun j hj1 hj2 => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact ⟨v, hf⟩
      · exact hlt j (by omega) hj2
  · obtain ⟨n0, e, _⟩ := hcall g
    cases n0 <;> cases e

theorem prEval_spec (hQ1 : ∀ a r, Q 1 a r → NthSpec a r) (hQ2 : ∀ a r, Q 2 a r → PRListSpec a r)
    (hQ3 : ∀ a r, Q 3 a r → PRMuSpec a r) {a r : Tree}
    (h : RunS Q [a] prEval r) : PREvalSpec a r := by
  intro c l ha
  subst ha
  have h1 := RunS.caseF rfl h
  have self : ∀ {env : List Tree} {i : Nat}, env[i]? = some (fork (encPR c) (encNats l)) →
      RunS Q env (.call 0 (.var i)) r → ∃ n, r = num n ∧ c.Ev l n :=
    fun hv g => hQ0 _ _ (RunS.call_var g hv) c l rfl
  cases c with
  | zero => exact ⟨0, (RunS.caseL rfl h1).leaf_eq, PRec.Ev.zero l⟩
  | succ =>
    have h2 := RunS.caseL rfl (RunS.caseS rfl h1)
    cases l with
    | nil => exact self rfl (RunS.caseL rfl h2)
    | cons x l =>
      obtain ⟨t, rfl, g⟩ := RunS.stem_inv (RunS.caseF rfl h2)
      cases g.var_eq rfl
      exact ⟨x + 1, rfl, PRec.Ev.succ x l⟩
  | proj i =>
    obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv (RunS.caseS rfl (RunS.caseS rfl h1))
    obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
    cases k1.var_eq rfl
    cases k2.var_eq rfl
    have hn := hQ1 _ _ hq1 (l.map num) i rfl
    rw [List.getElem?_map] at hn
    cases hl : l[i]? with
    | none => rw [hl] at hn; cases hn
    | some n =>
      rw [hl] at hn
      cases hn
      exact ⟨n, rfl, PRec.Ev.proj hl⟩
  | comp m f gs =>
    obtain ⟨a1, ha1, hq1⟩ :=
      RunS.call_inv (RunS.caseF rfl (RunS.caseL rfl (RunS.caseF rfl h1)))
    obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
    cases k1.var_eq rfl
    obtain ⟨a2, ha2, hq2⟩ := RunS.call_inv k2
    obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv ha2
    cases k3.var_eq rfl
    cases k4.var_eq rfl
    obtain ⟨ys, rfl, hys⟩ := hQ2 _ _ hq2 m gs l rfl
    obtain ⟨n, rfl, hf⟩ := hQ0 _ _ hq1 f (listOf m ys) rfl
    exact ⟨n, rfl, PRec.Ev.comp ys hys hf⟩
  | prec f g =>
    have h2 := RunS.caseF rfl (RunS.caseL rfl (RunS.caseS rfl (RunS.caseF rfl h1)))
    cases l with
    | nil => exact self rfl (RunS.caseL rfl h2)
    | cons n l =>
      have h3 := RunS.caseF rfl h2
      cases n with
      | zero =>
        obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv (RunS.caseL rfl h3)
        obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
        cases k1.var_eq rfl
        cases k2.var_eq rfl
        obtain ⟨r', rfl, hf⟩ := hQ0 _ _ hq1 f l rfl
        exact ⟨r', rfl, PRec.Ev.precZero hf⟩
      | succ n =>
        obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv (RunS.caseS rfl h3)
        obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
        cases k1.var_eq rfl
        obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv k2
        cases k3.var_eq rfl
        obtain ⟨s5, s6, rfl, k5, k6⟩ := RunS.fork_inv k4
        cases k6.var_eq rfl
        obtain ⟨a2, ha2, hq2⟩ := RunS.call_inv k5
        obtain ⟨s7, s8, rfl, k7, k8⟩ := RunS.fork_inv ha2
        cases k7.var_eq rfl
        obtain ⟨s9, s10, rfl, k9, k10⟩ := RunS.fork_inv k8
        cases k9.var_eq rfl
        cases k10.var_eq rfl
        obtain ⟨p, rfl, hp⟩ := hQ0 _ _ hq2 (.prec f g) (n :: l) rfl
        obtain ⟨r', rfl, hg⟩ := hQ0 _ _ hq1 g (n :: p :: l) rfl
        exact ⟨r', rfl, PRec.Ev.precSucc hp hg⟩
  | mu f =>
    obtain ⟨a1, ha1, hq1⟩ := RunS.call_inv (RunS.caseF rfl (RunS.caseF rfl h1))
    obtain ⟨s1, s2, rfl, k1, k2⟩ := RunS.fork_inv ha1
    obtain ⟨s3, s4, rfl, k3, k4⟩ := RunS.fork_inv k2
    cases k1.var_eq rfl
    cases k3.leaf_eq
    cases k4.var_eq rfl
    obtain ⟨n, rfl, _, hz, hlt⟩ := hQ3 _ _ hq1 f l 0 rfl
    have hv : ∀ j, j < n → ∃ v, f.Ev (j :: l) (v + 1) := fun j hj => hlt j (Nat.zero_le j) hj
    let vs : Nat → Nat := fun j => if hj : j < n then Classical.choose (hv j hj) else 0
    refine ⟨n, rfl, PRec.Ev.mu vs hz fun j hj => ?_⟩
    have e : vs j = Classical.choose (hv j hj) := by simp [vs, hj]
    rw [e]
    exact Classical.choose_spec (hv j hj)

end

/-- The specification of each function of the interpreter for codes. -/
def PRSpec : Nat → Tree → Tree → Prop
  | 0, a, r => PREvalSpec a r
  | 1, a, r => NthSpec a r
  | 2, a, r => PRListSpec a r
  | 3, a, r => PRMuSpec a r
  | _, _, _ => True

/-- **The interpreter for codes is exact.** -/
theorem prEval_iff {PP : List FO} (h0 : PP[0]? = some prEval) (h1 : PP[1]? = some nthBody)
    (h2 : PP[2]? = some prList) (h3 : PP[3]? = some prMu) (c : PRec) (l : List Nat) (r : Tree) :
    Run PP [fork (encPR c) (encNats l)] prEval r ↔ ∃ n, r = num n ∧ c.Ev l n := by
  refine ⟨fun h => ?_, fun ⟨n, e, hc⟩ => e ▸ prEval_run h0 h1 h2 h3 hc⟩
  have hQ : ∀ f body a r, PP[f]? = some body → RunS PRSpec [a] body r → PRSpec f a r := by
    intro f body a r hf hrun
    match f with
    | 0 =>
      rw [h0] at hf; cases hf
      exact prEval_spec (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hrun
    | 1 => rw [h1] at hf; cases hf; exact nth_spec (fun _ _ h => h) hrun
    | 2 => rw [h2] at hf; cases hf; exact prList_spec (fun _ _ h => h) (fun _ _ h => h) hrun
    | 3 => rw [h3] at hf; cases hf; exact prMu_spec (fun _ _ h => h) (fun _ _ h => h) hrun
    | _ + 4 => trivial
  exact prEval_spec (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (Run.toSpec hQ h) c l rfl

theorem prProg_entry_iff (c : PRec) (E : FO) (a r : Tree) :
    Run (prProg c) [a] (.call 0 (.fork (quoteFO (encPR c)) E)) r
      ↔ ∃ b, Run (prProg c) [a] E b ∧ Run (prProg c) [fork (encPR c) b] prEval r := by
  constructor
  · intro h
    cases h with
    | call harg hP hbody =>
      cases hP
      cases harg with
      | fork h1 h2 =>
        cases quoteFO_inv h1
        exact ⟨_, h2, hbody⟩
  · rintro ⟨b, hb, h⟩
    exact Run.call (Run.fork (quoteFO_run _ _ _) hb) rfl h

theorem prProg_wf (c : PRec) : WFP (prProg c) := by
  intro f body h
  match f, h with
  | 0, h => cases h; simp [WFE, prEval, prProg]
  | 1, h => cases h; simp [WFE, nthBody, prProg]
  | 2, h => cases h; simp [WFE, prList, prProg]
  | 3, h => cases h; simp [WFE, prMu, prProg]
  | 4, h => cases h; exact ⟨by simp [prProg], quoteFO_wf _ _ 1, Nat.succ_pos 0⟩
  | 5, h => cases h; exact ⟨by simp [prProg], quoteFO_wf _ _ 1, Nat.succ_pos 0, trivial⟩
  | _ + 6, h => simp [prProg] at h

/-- **Every partial recursive function is a tree graph, exactly.** For each
code there is a tree that, on the list of arguments as numerals, returns the
numeral of the result when the function is defined, and has no result
otherwise. -/
theorem prec_exact (c : PRec) :
    ∃ t : Tree, ∀ xs v, Eval t (encNats xs) v ↔ ∃ r, v = num r ∧ c.Ev xs r := by
  obtain ⟨x, hx⟩ := fo_exact (prProg c) (prProg_wf c)
  obtain ⟨C, _, hC⟩ := hx 4 _ rfl
  refine ⟨C, fun xs v => (hC _ _).symm.trans ?_⟩
  rw [prProg_entry_iff c]
  constructor
  · rintro ⟨b, hb, h⟩
    cases hb with
    | var hv =>
      cases hv
      exact (prEval_iff rfl rfl rfl rfl c xs v).mp h
  · intro h
    exact ⟨_, Run.var rfl, (prEval_iff rfl rfl rfl rfl c xs v).mpr h⟩

/-- **The same, for one argument given as a numeral.** -/
theorem prec_exact_num (c : PRec) :
    ∃ t : Tree, ∀ m v, Eval t (num m) v ↔ ∃ r, v = num r ∧ c.Ev [m] r := by
  obtain ⟨x, hx⟩ := fo_exact (prProg c) (prProg_wf c)
  obtain ⟨C, _, hC⟩ := hx 5 _ rfl
  refine ⟨C, fun m v => (hC _ _).symm.trans ?_⟩
  rw [prProg_entry_iff c]
  constructor
  · rintro ⟨b, hb, h⟩
    cases hb with
    | fork h1 h2 =>
      cases h1 with
      | var hv =>
        cases hv
        cases h2
        exact (prEval_iff rfl rfl rfl rfl c [m] v).mp h
  · intro h
    exact ⟨_, Run.fork (Run.var rfl) Run.leaf, (prEval_iff rfl rfl rfl rfl c [m] v).mpr h⟩

end Tree


end TreeCalculus
