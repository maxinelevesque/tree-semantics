/-
# disp's evaluator gives the same restriction category

disp evaluates with the K-discard (`Tree.EvalD`): in `△ (△ x) y z` it skips
`y z` when `x z` is a K-closure. `TreeCalculus.RestrictionTrees` showed that
every partial map computed by a tree under `EvalD` is computed by a tree under
`Eval`. This module proves the converse, so the two evaluators have the same
partial functions, and the category of maps computed under `EvalD`, built by
the generic construction of `TreeCalculus.RestrictionPar`, is the tree model
itself: the tracking structures are equal.

The converse goes through first-order programs. Application under `Eval` is a
first-order program (`Tree.exact_correspondence`), and the compiler of
`TreeCalculus.Kleene` is exact under `EvalD` too, with the same compiled trees.
In compiled code every S node either has a function part whose value is a stem,
a fork or a closure, so the discard cannot fire, or an argument that strict
evaluation evaluates anyway (a variable, a constant, or an environment built
from the state), so the discard skips nothing that could diverge. The proof
replays `Tree.comp_exact` with an expression semantics that has the discard
(`Expr.EvDC`).

What is equal is the set of partial functions on each hom-set. What differs is
which trees compute the operations: the composition tree `compT` and the
restriction tree `rstT` of the strict model are wrong under `EvalD`, and
`compTD`, `rstTD` are exact replacements; `pairT` and `appT` are exact under
both.

* `Expr.EvDC`, `Expr.lamD_cost_conv`, `Expr.lamD_spec`   closures under the discard
* **`compD_exact`**, **`fo_exactD`**     the compiler is exact under `EvalD`, same trees
* **`exact_correspondenceD`**            `EvalD`-graphs are first-order definable, and back
* **`eval_interpreterD`**                every `Eval`-graph is an `EvalD`-graph (and an
                                          `Eval`-graph) of one tree
* `evalD_graph_iff`                      the two classes of partial functions are equal
* `evalD_ne_eval`                        but not tree by tree
* `appT_iffD`, `pairT_iffD`, **`compTD_iff`**, **`rstTD_iff`**, `rstT_evalD`
* `trackedBy_evalD_iff`, `treeTD`, `TreeMapD`, **`treeTD_eq`**   disp's model is the tree model
* `ofTreeD`, `ofTreeD_eq_iff`, `comp_ofTreeD`, `rst_ofTreeD`
* **`treeD_isTuringObject`**, `treeD_hasLeastSolutions`, `treeD_leastSol_iff`, `treeD_full`
* `comp_ofTreeD_ne`, `rst_ofTreeD_ne`    `compT`, `rstT` do not compute the operations
                                          under `EvalD`

Not proved here: anything about cost. `compD_exact` uses cost only as an
induction measure; I do not compare the costs of the compiled trees under the two
evaluators. The tree `eval_interpreterD` gives for `t` runs a compiled
interpreter of strict application; nothing is proved about how it compares
with `t` in cost. I have not checked whether `caseT`,
`curryT` and the other trees of `TreeCalculus.RestrictionTrees` are exact under
`EvalD`; the category does not need them, since its operations are transported
along `trackedBy_evalD_iff`.
-/
import TreeCalculus.RestrictionTrees

namespace TreeCalculus
namespace Tree

/-! ## Closures under the discard -/

namespace Expr
variable {V : Type}

/-- Call-by-value evaluation of an expression in an environment, with the
applications done by disp's evaluator and an exact cost. An application whose
function part is a K-closure `△ △ w` answers `w` without evaluating its
argument (`appK`), exactly as `EvalD` does for the S node of a closure. -/
inductive EvDC (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvDC ρ (var x) (ρ x) 0
  | const (t) : EvDC ρ (const t) t 0
  | appK {p q w n} : EvDC ρ p (fork leaf w) n → EvDC ρ (app p q) w (n + 1)
  | app {p q a b r n1 n2 n3} : EvDC ρ p a n1 → (∀ w, a ≠ fork leaf w) → EvDC ρ q b n2 →
      EvalDC a b r n3 → EvDC ρ (app p q) r (n1 + n2 + n3 + 1)

theorem EvDC.det {ρ : V → Tree} {e : Expr V} {a a' : Tree} {n n' : Nat}
    (h : EvDC ρ e a n) (h' : EvDC ρ e a' n') : a = a' ∧ n = n' := by
  induction h generalizing a' n' with
  | var x => cases h'; exact ⟨rfl, rfl⟩
  | const t => cases h'; exact ⟨rfl, rfl⟩
  | appK _ ih =>
    cases h' with
    | appK h1 =>
      obtain ⟨e1, e2⟩ := ih h1
      cases e1; cases e2
      exact ⟨rfl, rfl⟩
    | app h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | app _ hne _ h3 ih1 ih2 =>
    cases h' with
    | appK h1 => exact absurd (ih1 h1).1 (hne _)
    | app h1 _ h2 h3' =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e2 e1' e2'
      obtain ⟨e3, e3'⟩ := h3.det h3'
      subst e3 e3'
      exact ⟨rfl, rfl⟩

/-- Strict evaluation of an expression is also an evaluation under the discard. -/
theorem Ev.evDC {ρ : V → Tree} {e : Expr V} {r : Tree} (h : Ev ρ e r) : ∃ n, EvDC ρ e r n := by
  induction h with
  | var x => exact ⟨0, .var x⟩
  | const t => exact ⟨0, .const t⟩
  | @app e1 e2 a b r _ _ h3 ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    by_cases hK : ∃ w, a = fork leaf w
    · obtain ⟨w, rfl⟩ := hK
      cases h3
      exact ⟨_, .appK h1⟩
    · obtain ⟨n3, h3'⟩ := h3.evalD.cost
      exact ⟨_, .app h1 (fun w hw => hK ⟨w, hw⟩) h2 h3'⟩

/-- So where strict evaluation has a value, the discard has the same one. -/
theorem Ev.evDC_det {ρ : V → Tree} {e : Expr V} {r r' : Tree} {n : Nat} (h : Ev ρ e r)
    (h' : EvDC ρ e r' n) : r' = r := by
  obtain ⟨m, hm⟩ := h.evDC
  exact (h'.det hm).1

/-- **Inversion of a closure under the discard**, with cost. -/
theorem lamD_cost_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvalDC (lam ρ e) v r n → ∃ m, EvDC (ext ρ v) e r m ∧ m < n := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      have h' : EvalDC (fork (stem (stem leaf)) leaf) v r n := h
      cases h' with
      | sk h1 =>
        cases h1
        exact ⟨0, EvDC.var none, by omega⟩
      | s h1 hne _ _ =>
        cases h1
        exact absurd rfl (hne _)
    | some x =>
      have h' : EvalDC (fork leaf (ρ x)) v r n := h
      cases h'
      exact ⟨0, EvDC.var (some x), by omega⟩
  | const a =>
    intro v r n h
    have h' : EvalDC (fork leaf a) v r n := h
    cases h'
    exact ⟨0, EvDC.const a, by omega⟩
  | app p q ihp ihq =>
    intro v r n h
    have h' : EvalDC (fork (stem (lam ρ p)) (lam ρ q)) v r n := h
    cases h' with
    | sk h1 =>
      obtain ⟨m, e1, hm⟩ := ihp h1
      exact ⟨_, EvDC.appK e1, by omega⟩
    | s h1 hne h2 h3 =>
      obtain ⟨m1, e1, hm1⟩ := ihp h1
      obtain ⟨m2, e2, hm2⟩ := ihq h2
      exact ⟨_, EvDC.app e1 hne e2 h3, by omega⟩

theorem EvDC.const_inv {ρ : V → Tree} {c a : Tree} {n : Nat} (h : EvDC ρ (.const c) a n) :
    a = c ∧ n = 0 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- An application whose function part has a strict value that is not a
K-closure: the discard cannot fire, and the argument is evaluated. -/
theorem EvDC.app_inv_of_fun {ρ : V → Tree} {p q : Expr V} {a r : Tree} {n : Nat}
    (h : EvDC ρ (.app p q) r n) (hp : Ev ρ p a) (ha : ∀ w, a ≠ fork leaf w) :
    ∃ b n2 n3, EvDC ρ q b n2 ∧ EvalDC a b r n3 ∧ n2 + n3 < n := by
  cases h with
  | appK h1 => exact absurd (hp.evDC_det h1).symm (ha _)
  | app h1 _ h2 h3 =>
    have e := hp.evDC_det h1
    subst e
    exact ⟨_, _, _, h2, h3, by omega⟩

/-- An application whose argument has a strict value: whether or not the
discard fires, the result is the function part applied to that value. -/
theorem EvDC.app_inv_of_arg {ρ : V → Tree} {p q : Expr V} {b r : Tree} {n : Nat}
    (h : EvDC ρ (.app p q) r n) (hq : Ev ρ q b) :
    ∃ a n1 n3, EvDC ρ p a n1 ∧ EvalDC a b r n3 ∧ n1 + n3 ≤ n := by
  cases h with
  | appK h1 => exact ⟨_, _, 1, h1, EvalDC.k _ _, by omega⟩
  | app h1 _ h2 h3 =>
    have e := hq.evDC_det h2
    subst e
    exact ⟨_, _, _, h1, h3, by omega⟩

/-- `△ p` is a stem, so never a K-closure. -/
theorem EvDC.leaf_app_inv {ρ : V → Tree} {p : Expr V} {r : Tree} {n : Nat}
    (h : EvDC ρ (.app (.const leaf) p) r n) : ∃ a m, EvDC ρ p a m ∧ r = stem a ∧ m < n := by
  obtain ⟨b, n2, n3, h2, h3, hn⟩ := h.app_inv_of_fun (Ev.const leaf) (fun w e => by cases e)
  cases h3
  exact ⟨b, n2, h2, rfl, by omega⟩

/-- `△ p q` is a fork: both parts are evaluated. -/
theorem EvDC.leaf_leaf_inv {ρ : V → Tree} {p q : Expr V} {r : Tree} {n : Nat}
    (h : EvDC ρ (.app (.app (.const leaf) p) q) r n) :
    ∃ a b n1 n2, EvDC ρ p a n1 ∧ EvDC ρ q b n2 ∧ r = fork a b ∧ n1 + n2 < n := by
  cases h with
  | appK h1 =>
    obtain ⟨a, m, _, e, _⟩ := h1.leaf_app_inv
    cases e
  | app h1 _ h2 h3 =>
    obtain ⟨a, m, h4, rfl, hm⟩ := h1.leaf_app_inv
    cases h3
    exact ⟨a, _, m, _, h4, h2, rfl, by omega⟩

/-- Applying a closure under the discard runs its body under the discard. -/
theorem lamD_spec {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvDC (ext ρ v) e r n → EvalD (lam ρ e) v r := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      cases h
      exact idT_evalD v
    | some x =>
      cases h
      exact EvalD.k _ _
  | const a =>
    intro v r n h
    cases h
    exact EvalD.k _ _
  | app p q ihp ihq =>
    intro v r n h
    show EvalD (fork (stem (lam ρ p)) (lam ρ q)) v r
    cases h with
    | appK h1 => exact .sk (ihp h1)
    | app h1 hne h2 h3 => exact .s (ihp h1) hne (ihq h2) h3.evalD

/-- Building an application under the discard from evaluations of its parts. -/
theorem EvDC.mk_app {ρ : V → Tree} {p q : Expr V} {a b r : Tree} {n1 n2 : Nat}
    (h1 : EvDC ρ p a n1) (h2 : EvDC ρ q b n2) (h3 : EvalD a b r) :
    ∃ n, EvDC ρ (.app p q) r n := by
  by_cases hK : ∃ w, a = fork leaf w
  · obtain ⟨w, rfl⟩ := hK
    cases h3
    exact ⟨_, .appK h1⟩
  · obtain ⟨n3, h3'⟩ := h3.cost
    exact ⟨_, .app h1 (fun w hw => hK ⟨w, hw⟩) h2 h3'⟩

end Expr

open Expr

/-! ## The compiler of first-order programs is exact under the discard -/

/-- **Compiled code computes nothing the source does not, under disp's
evaluator.** The same statement as `Tree.comp_exact`, with `EvalD` for `Eval`:
in compiled code the discard either cannot fire (the function part is a stem, a
fork or a closure) or skips an argument that strict evaluation evaluates anyway
(a variable, a constant, or an environment built from the state). -/
theorem compD_exact {P : List FO} {x : Tree} (hWF : WFP P)
    (table : ∀ f body, P[f]? = some body →
      Eval x (num f) (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg))) :
    ∀ (n : Nat) (e : FO) (env : List Tree) (r : Tree), WFE P.length e env.length →
      EvalDC (comp e) (fork x (encEnv env)) r n → Run P env e r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    -- The pattern `comp e` applied to the state.
    have hsub : ∀ {m : Nat} (e : FO) (env : List Tree) (r : Tree), m < n →
        WFE P.length e env.length →
        EvDC (ext ρ0 (fork x (encEnv env))) (.app (.const (comp e)) (.var none)) r m →
        Run P env e r := by
      intro m e env r hm hwf h
      obtain ⟨a, n1, n3, h1, h3, hle⟩ := h.app_inv_of_arg (Ev.var none)
      obtain ⟨rfl, rfl⟩ := h1.const_inv
      exact ih n3 (by omega) e env r hwf h3
    intro e env r hwf h
    cases e with
    | var i =>
      obtain ⟨m, hev, hm⟩ := lamD_cost_conv
        (e := .app (.const (nthT i)) (.app (.const sndT) (.var none))) h
      obtain ⟨a, n1, n3, h1, h3, _⟩ := hev.app_inv_of_arg
        (Ev.app (.const _) (Ev.var (ρ := ext ρ0 (fork x (encEnv env))) none)
          (sndT_eval x (encEnv env)))
      obtain ⟨rfl, rfl⟩ := h1.const_inv
      have hi : i < env.length := hwf
      have hget : env[i]? = some env[i] := List.getElem?_eq_getElem hi
      have e1 := h3.evalD.det (nthT_spec i env _ hget).evalD
      subst e1
      exact Run.var hget
    | leaf =>
      have h' : EvalDC (fork leaf leaf) (fork x (encEnv env)) r n := h
      cases h'
      exact Run.leaf
    | stem e =>
      obtain ⟨m, hev, hm⟩ := lamD_cost_conv
        (e := .app (.const leaf) (.app (.const (comp e)) (.var none))) h
      obtain ⟨a, m', h1, rfl, hm'⟩ := hev.leaf_app_inv
      exact Run.stem (hsub e env a (by omega) hwf h1)
    | fork e1 e2 =>
      obtain ⟨m, hev, hm⟩ := lamD_cost_conv
        (e := .app (.app (.const leaf) (.app (.const (comp e1)) (.var none)))
          (.app (.const (comp e2)) (.var none))) h
      obtain ⟨a, b, n1, n2, h1, h2, rfl, hn⟩ := hev.leaf_leaf_inv
      exact Run.fork (hsub e1 env a (by omega) hwf.1 h1) (hsub e2 env b (by omega) hwf.2 h2)
    | call f e =>
      have hwf' : f < P.length ∧ WFE P.length e env.length := hwf
      have hPf : P[f]? = some (P[f]'hwf'.1) := List.getElem?_eq_getElem hwf'.1
      obtain ⟨m, hev, hm⟩ := lamD_cost_conv
        (e := .app (.app (.app (.const fstT) (.var none)) (.const (num f)))
          (.app (.const (comp e)) (.var none))) h
      obtain ⟨b, n2, n3, h2, h3, hn⟩ := hev.app_inv_of_fun
        (Ev.app (Ev.app (.const _) (Ev.var (ρ := ext ρ0 (fork x (encEnv env))) none)
          (fstT_eval x (encEnv env))) (.const _)
          (table f _ hPf))
        (fun w e => by cases e)
      have hrun := hsub e env b (by omega) hwf'.2 h2
      obtain ⟨m', hev', hm'⟩ := lamD_cost_conv h3
      obtain ⟨a, n1, n4, h4, h5, hle⟩ := hev'.app_inv_of_arg (bodyArg_ev x b)
      obtain ⟨rfl, rfl⟩ := h4.const_inv
      exact Run.call hrun hPf (ih n4 (by omega) _ [b] r (hWF f _ hPf) h5)
    | case e e0 e1 e2 =>
      obtain ⟨hwe, hw0, hw1, hw2⟩ := hwf
      obtain ⟨m, hev, hm⟩ := lamD_cost_conv
        (e := .app (.app (tri (.const (comp e0)) (.const (branch1 (comp e1)))
            (.const (branch2 (comp e2)))) (.app (.const (comp e)) (.var none))) (.var none)) h
      obtain ⟨M, n1, n3, h1, h3, hle⟩ := hev.app_inv_of_arg (Ev.var none)
      obtain ⟨d, n2, n4, h2, h4, hn⟩ := h1.app_inv_of_fun
        (tri_ev (.const _) (.const _) (.const _)) (fun w e => by cases e)
      have hrun := hsub e env d (by omega) hwe h2
      cases h4 with
      | tleaf _ _ _ =>
        exact Run.caseLeaf hrun (ih n3 (by omega) e0 env r hw0 h3)
      | tstem hx =>
        rw [branch1_eq] at hx
        have e2' := hx.evalD.det (lam_spec (lam_ev _ _)).evalD
        subst e2'
        obtain ⟨m', hev', hm'⟩ := lamD_cost_conv h3
        obtain ⟨a, k1, k3, q1, q3, hk⟩ := hev'.app_inv_of_arg (branch1Arg_ev _ _ _)
        obtain ⟨rfl, rfl⟩ := q1.const_inv
        exact Run.caseStem hrun (ih k3 (by omega) e1 (_ :: env) r hw1 q3)
      | tfork hy hv =>
        rw [branch2_eq] at hy
        have e2' := hy.evalD.det (lam_spec (lam_ev _ _)).evalD
        subst e2'
        have e3' := hv.evalD.det (lam_spec (lam_ev _ _)).evalD
        subst e3'
        obtain ⟨m', hev', hm'⟩ := lamD_cost_conv h3
        obtain ⟨a, k1, k3, q1, q3, hk⟩ := hev'.app_inv_of_arg (branch2Arg_ev _ _ _ _)
        obtain ⟨rfl, rfl⟩ := q1.const_inv
        exact Run.caseFork hrun (ih k3 (by omega) e2 (_ :: _ :: env) r hw2 q3)

/-- **Exact compilation, for both evaluators.** For a well-formed program there
is one tree `x` whose table entries compute exactly the functions of the
program, under strict evaluation and under disp's evaluator alike. The trees are
those of `Tree.fo_exact`. -/
theorem fo_exactD (P : List FO) (hWF : WFP P) :
    ∃ x, ∀ (f : Nat) (body : FO), P[f]? = some body →
      ∃ C, Eval x (num f) C ∧
        ∀ a r, (Run P [a] body r ↔ Eval C a r) ∧ (Run P [a] body r ↔ EvalD C a r) := by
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
  have sound : ∀ (f : Nat) (body : FO), P[f]? = some body → ∀ a r, Run P [a] body r →
      Eval (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r :=
    fun f body hf a r hrun => closure_spec body a r
      (comp_sound (fun f' b' hf' => ⟨_, table f' b' hf', closure_spec b'⟩) hrun)
  refine ⟨x, fun f body hf => ⟨_, table f body hf, fun a r =>
    ⟨⟨sound f body hf a r, fun hev => ?_⟩, ⟨fun hrun => (sound f body hf a r hrun).evalD,
      fun hev => ?_⟩⟩⟩⟩
  · obtain ⟨n, hn⟩ := hev.cost
    obtain ⟨m, hev', _⟩ := lam_cost_conv hn
    cases hev' with
    | app q1 q2 q3 =>
      cases q1
      have e3 := q2.ev.det (bodyArg_ev _ _)
      subst e3
      exact comp_exact hWF table _ body [a] r (hWF f body hf) q3
  · obtain ⟨n, hn⟩ := hev.cost
    obtain ⟨m, hev', _⟩ := lamD_cost_conv hn
    obtain ⟨c, n1, n3, h1, h3, _⟩ := hev'.app_inv_of_arg (bodyArg_ev x a)
    obtain ⟨rfl, rfl⟩ := h1.const_inv
    exact compD_exact hWF table _ body [a] r (hWF f body hf) h3

/-- **First-order definable is `EvalD`-represented.** A relation on trees is the
graph of a tree under disp's evaluator exactly when it is the graph of a
well-formed first-order program. With `Tree.exact_correspondence`, the graphs of
trees under `EvalD` and under `Eval` are the same class of partial functions. -/
theorem exact_correspondenceD (g : Tree → Tree → Prop) :
    (∃ t, ∀ v r, g v r ↔ EvalD t v r)
      ↔ ∃ (P : List FO) (main : FO), WFP P ∧ P[1]? = some main ∧
          ∀ v r, g v r ↔ Run P [v] main r := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨C, hC⟩ := evalD_interpreter t
    exact (exact_correspondence g).mp ⟨C, fun v r => (ht v r).trans (hC v r)⟩
  · rintro ⟨P, main, hWF, hP, hg⟩
    obtain ⟨x, hx⟩ := fo_exactD P hWF
    obtain ⟨C, _, hC⟩ := hx 1 main hP
    exact ⟨C, fun v r => (hg v r).trans (hC v r).2⟩

/-- **Strict evaluation is simulated exactly by disp's evaluator.** For every
tree `t` there is a tree `C` that computes under `EvalD`, and also under `Eval`,
exactly what `t` computes under `Eval`. The converse of
`Tree.evalD_interpreter`. -/
theorem eval_interpreterD (t : Tree) :
    ∃ C : Tree, ∀ a b, (EvalD C a b ↔ Eval t a b) ∧ (Eval C a b ↔ Eval t a b) := by
  obtain ⟨P, main, hWF, hP, hrun⟩ := (exact_correspondence (Eval t)).mp ⟨t, fun _ _ => Iff.rfl⟩
  obtain ⟨x, hx⟩ := fo_exactD P hWF
  obtain ⟨C, _, hC⟩ := hx 1 main hP
  exact ⟨C, fun a b => ⟨(hC a b).2.symm.trans (hrun a b).symm,
    (hC a b).1.symm.trans (hrun a b).symm⟩⟩

/-- **The two evaluators compute the same partial functions.** -/
theorem evalD_graph_iff (g : Tree → Tree → Prop) :
    (∃ t, ∀ a b, g a b ↔ EvalD t a b) ↔ ∃ t, ∀ a b, g a b ↔ Eval t a b := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨C, hC⟩ := evalD_interpreter e
    exact ⟨C, fun a b => (he a b).trans (hC a b)⟩
  · rintro ⟨t, ht⟩
    obtain ⟨C, hC⟩ := eval_interpreterD t
    exact ⟨C, fun a b => (ht a b).trans (hC a b).1.symm⟩

/-- The tree `C` of `eval_interpreterD` cannot in general be `t` itself: some
trees compute strictly more under `EvalD` than under `Eval`. -/
theorem evalD_ne_eval : ¬ ∀ t a b, EvalD t a b ↔ Eval t a b := by
  intro h
  obtain ⟨f, v, hf, hd⟩ := evalD_strictly_more_defined
  exact hf ⟨_, (h f v leaf).mp hd⟩

/-! ## Combinators that are exact under the discard

`compT` and `rstT` are not (`compT_evalD_not_strict`, `rstT_evalD`): in both,
a K-closure in function position skips a run that strict evaluation makes. The
variants below put every run whose definedness matters under a `△ · ·` node,
which evaluates both parts. -/

/-- Uncurried application is exact under the discard as well. -/
theorem appT_iffD {a b r : Tree} : EvalD appT (fork a b) r ↔ EvalD a b r := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨m, hev, _⟩ := lamD_cost_conv
      (e := .app (.app (.const fstT) (.var none)) (.app (.const sndT) (.var none))) hn
    obtain ⟨a', n1, n3, h1, h3, _⟩ := hev.app_inv_of_arg
      (Ev.app (.const _) (Ev.var (ρ := ext ρ0 (fork a b)) none) (sndT_eval a b))
    obtain ⟨c, k1, k3, q1, q3, _⟩ := h1.app_inv_of_arg (Ev.var (ρ := ext ρ0 (fork a b)) none)
    obtain ⟨rfl, rfl⟩ := q1.const_inv
    have e := q3.evalD.det (fstT_eval a b).evalD
    subst e
    exact h3.evalD
  · intro h
    obtain ⟨_, h1⟩ := EvDC.mk_app (EvDC.const fstT) (EvDC.var (ρ := ext ρ0 (fork a b)) none)
      (fstT_eval a b).evalD
    obtain ⟨_, h2⟩ := EvDC.mk_app (EvDC.const sndT) (EvDC.var (ρ := ext ρ0 (fork a b)) none)
      (sndT_eval a b).evalD
    obtain ⟨_, h3⟩ := EvDC.mk_app h1 h2 h
    exact lamD_spec h3

/-- `f` applied to the argument, inside a closure. -/
theorem EvDC.run_var_iff {f v b : Tree} :
    (∃ n, EvDC (ext ρ0 v) (.app (.const f) (.var none)) b n) ↔ EvalD f v b := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨a, n1, n3, h1, h3, _⟩ := h.app_inv_of_arg (Ev.var (ρ := ext ρ0 v) none)
    obtain ⟨rfl, rfl⟩ := h1.const_inv
    exact h3.evalD
  · intro h
    exact EvDC.mk_app (EvDC.const f) (EvDC.var (ρ := ext ρ0 v) none) h

/-- Pairing is exact under the discard, with the tree of the strict model. -/
theorem pairT_iffD {f g a d : Tree} :
    EvalD (pairT f g) a d ↔ ∃ b c, EvalD f a b ∧ EvalD g a c ∧ d = fork b c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨m, hev, _⟩ := lamD_cost_conv
      (e := consE (.app (.const f) (.var none)) (.app (.const g) (.var none))) hn
    obtain ⟨b, c, n1, n2, h1, h2, rfl, _⟩ := hev.leaf_leaf_inv
    exact ⟨b, c, EvDC.run_var_iff.mp ⟨_, h1⟩, EvDC.run_var_iff.mp ⟨_, h2⟩, rfl⟩
  · rintro ⟨b, c, h1, h2, rfl⟩
    obtain ⟨_, k1⟩ := EvDC.run_var_iff.mpr h1
    obtain ⟨_, k2⟩ := EvDC.run_var_iff.mpr h2
    obtain ⟨_, k3⟩ := EvDC.mk_app (EvDC.const leaf) k1 (EvalD.leaf b)
    obtain ⟨_, k4⟩ := EvDC.mk_app k3 k2 (EvalD.stem b c)
    exact lamD_spec k4

/-- Composition for disp's evaluator: run `f`, pair `g` with the result, and
apply. -/
def compTD (g f : Tree) : Tree :=
  lam ρ0 (.app (.const appT) (consE (.const g) (.app (.const f) (.var none))))

/-- **Composition under the discard is exact.** -/
theorem compTD_iff {f g a c : Tree} :
    EvalD (compTD g f) a c ↔ ∃ b, EvalD f a b ∧ EvalD g b c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨m, hev, _⟩ := lamD_cost_conv
      (e := .app (.const appT) (consE (.const g) (.app (.const f) (.var none)))) hn
    obtain ⟨p, n2, n3, h2, h3, _⟩ := hev.app_inv_of_fun (Ev.const appT) (fun w e => by cases e)
    obtain ⟨g', b, n1, n2', q1, q2, rfl, _⟩ := h2.leaf_leaf_inv
    obtain ⟨rfl, rfl⟩ := q1.const_inv
    exact ⟨b, EvDC.run_var_iff.mp ⟨_, q2⟩, appT_iffD.mp h3.evalD⟩
  · rintro ⟨b, h1, h2⟩
    obtain ⟨_, k1⟩ := EvDC.run_var_iff.mpr h1
    obtain ⟨_, k3⟩ := EvDC.mk_app (EvDC.const leaf) (EvDC.const (ρ := ext ρ0 a) g) (EvalD.leaf g)
    obtain ⟨_, k4⟩ := EvDC.mk_app k3 k1 (EvalD.stem g b)
    obtain ⟨_, k5⟩ := EvDC.mk_app (EvDC.const appT) k4 (appT_iffD.mpr h2)
    exact lamD_spec k5

/-- Restriction for disp's evaluator: pair the argument with the run of `f`,
and keep the argument. -/
def rstTD (f : Tree) : Tree :=
  lam ρ0 (.app (.const fstT) (consE (.var none) (.app (.const f) (.var none))))

/-- **Restriction under the discard is exact.** -/
theorem rstTD_iff {f a b : Tree} : EvalD (rstTD f) a b ↔ b = a ∧ ∃ c, EvalD f a c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨m, hev, _⟩ := lamD_cost_conv
      (e := .app (.const fstT) (consE (.var none) (.app (.const f) (.var none)))) hn
    obtain ⟨p, n2, n3, h2, h3, _⟩ := hev.app_inv_of_fun (Ev.const fstT) (fun w e => by cases e)
    obtain ⟨a', c, n1, n2', q1, q2, rfl, _⟩ := h2.leaf_leaf_inv
    cases q1
    exact ⟨h3.evalD.det (fstT_eval _ _).evalD, c, EvDC.run_var_iff.mp ⟨_, q2⟩⟩
  · rintro ⟨rfl, c, hc⟩
    obtain ⟨_, k1⟩ := EvDC.run_var_iff.mpr hc
    obtain ⟨_, k3⟩ := EvDC.mk_app (EvDC.const leaf) (EvDC.var (ρ := ext ρ0 b) none) (EvalD.leaf b)
    obtain ⟨_, k4⟩ := EvDC.mk_app k3 k1 (EvalD.stem b c)
    obtain ⟨_, k5⟩ := EvDC.mk_app (EvDC.const fstT) k4 (fstT_eval b c).evalD
    exact lamD_spec k5

/-- Under disp's evaluator the restriction tree is the identity: the K-closure
`K a` discards the run of `f`. -/
theorem rstT_evalD (f a : Tree) : EvalD (rstT f) a a := by
  show EvalD (fork (stem (fork (stem (fork leaf kT)) (fork (stem (stem leaf)) leaf)))
    (fork (stem (fork leaf f)) (fork (stem (stem leaf)) leaf))) a a
  exact .sk (.s (.k _ _) (fun w h => by cases h) (idT_evalD a) (.stem _ _))

end Tree

namespace Restriction
namespace Par

open Tree RCat CartRCat TreeCat

/-! ## The category of maps computed under disp's evaluator -/

/-- **A relation is tracked under `EvalD` exactly when it is tracked under
`Eval`**, on every object. -/
theorem trackedBy_evalD_iff {X : Ob} {rel : Tree → Tree → Prop} :
    TrackedBy EvalD X rel ↔ TrackedBy Eval X rel := by
  constructor
  · exact trackedBy_evalD
  · rintro ⟨t, ht⟩
    obtain ⟨C, hC⟩ := eval_interpreterD t
    exact ⟨C, fun a ha b => (ht a ha b).trans (hC a b).1.symm⟩

/-- The maps computed by trees under disp's evaluator, with the generic
construction. Each closure property is transported from `treeT` along
`trackedBy_evalD_iff`; the tracking trees are not those of `treeT`
(`compT_evalD_not_strict`, `rstT_evalD`). -/
def treeTD : Tracking treeK where
  Trk := TrackedBy EvalD
  trk_id X := trackedBy_evalD_iff.mpr (treeT.trk_id X)
  trk_comp hf hg hcod := trackedBy_evalD_iff.mpr
    (treeT.trk_comp (trackedBy_evalD_iff.mp hf) (trackedBy_evalD_iff.mp hg) hcod)
  trk_rst hf := trackedBy_evalD_iff.mpr (treeT.trk_rst (trackedBy_evalD_iff.mp hf))
  trk_bang X := trackedBy_evalD_iff.mpr (treeT.trk_bang X)
  trk_fst X Y := trackedBy_evalD_iff.mpr (treeT.trk_fst X Y)
  trk_snd X Y := trackedBy_evalD_iff.mpr (treeT.trk_snd X Y)
  trk_pair hf hg := trackedBy_evalD_iff.mpr
    (treeT.trk_pair (trackedBy_evalD_iff.mp hf) (trackedBy_evalD_iff.mp hg))
  trk_lf := trackedBy_evalD_iff.mpr treeT.trk_lf
  trk_st := trackedBy_evalD_iff.mpr treeT.trk_st
  trk_fk := trackedBy_evalD_iff.mpr treeT.trk_fk
  trk_case h0 h1 h2 := trackedBy_evalD_iff.mpr
    (treeT.trk_case (trackedBy_evalD_iff.mp h0) (trackedBy_evalD_iff.mp h1)
      (trackedBy_evalD_iff.mp h2))

/-- **disp's tree model**: objects `1`, `D` and their products, maps the partial
maps computed by trees under `EvalD`. -/
abbrev TreeMapD : Type := Obj treeTD

example : TreeCat TreeMapD := inferInstance

/-- Two tracking predicates with the same graphs are the same structure. -/
theorem Tracking.ext' {K : Carrier} {T T' : Tracking K} (h : T.Trk = T'.Trk) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- **disp's tree model is the tree model.** The tracking structures are equal,
so the categories `TreeMapD = Obj treeTD` and `TreeMap = Obj treeT` have the
same hom-sets, the same composition, restriction, products, tree object and
case analysis. -/
theorem treeTD_eq : treeTD = treeT :=
  Tracking.ext' (funext fun _ => funext fun _ => propext trackedBy_evalD_iff)

theorem pmap_treeTD_eq (X Y : Ob) : PMap treeTD X Y = PMap treeT X Y := by
  rw [treeTD_eq]

/-- The map `D ⇀ D` computed by a tree under disp's evaluator. -/
def ofTreeD (t : Tree) : PMap treeTD .tree .tree where
  rel := EvalD t
  dom _ := trivial
  cod _ := trivial
  fn h h' := h.det h'
  trk := ⟨t, fun _ _ _ => Iff.rfl⟩

/-- Every map `D ⇀ D` of disp's model is computed by a tree under `EvalD`. -/
theorem eq_ofTreeD (f : PMap treeTD .tree .tree) : ∃ t, f = ofTreeD t := by
  obtain ⟨t, ht⟩ := f.trk
  exact ⟨t, PMap.ext fun a b => ht a trivial b⟩

/-- Kleene equality of trees under disp's evaluator. -/
def KleeneEqD (t s : Tree) : Prop :=
  ∀ v, ((∃ r, EvalD t v r) ↔ (∃ r, EvalD s v r)) ∧ ∀ r r', EvalD t v r → EvalD s v r' → r = r'

/-- Two trees give the same map of disp's model exactly when they are Kleene
equal under `EvalD`. -/
theorem ofTreeD_eq_iff {t s : Tree} : ofTreeD t = ofTreeD s ↔ KleeneEqD t s := by
  constructor
  · intro h v
    have hv := fun r => PMap.rel_congr h v r
    exact ⟨⟨fun ⟨r, hr⟩ => ⟨r, (hv r).mp hr⟩, fun ⟨r, hr⟩ => ⟨r, (hv r).mpr hr⟩⟩,
      fun r r' h1 h2 => ((hv r).mp h1).det h2⟩
  · intro h
    refine PMap.ext fun v r => ⟨fun h1 => ?_, fun h2 => ?_⟩
    · obtain ⟨r', h2⟩ := (h v).1.mp ⟨r, h1⟩
      rw [(h v).2 r r' h1 h2]
      exact h2
    · obtain ⟨r', h1⟩ := (h v).1.mpr ⟨r, h2⟩
      rw [← (h v).2 r' r h1 h2]
      exact h1

/-- The graphs of `ofTreeD` are the graphs of `ofTree`, through different
trees. -/
theorem ofTreeD_graph (t : Tree) : ∃ C, (ofTreeD t).rel = (ofTree C).rel := by
  obtain ⟨C, hC⟩ := evalD_interpreter t
  exact ⟨C, funext fun a => funext fun b => propext (hC a b)⟩

theorem ofTree_graph (t : Tree) : ∃ C, (ofTree t).rel = (ofTreeD C).rel := by
  obtain ⟨C, hC⟩ := eval_interpreterD t
  exact ⟨C, funext fun a => funext fun b => propext (hC a b).1.symm⟩

/-- In disp's model, composition is computed under `EvalD` by `compTD`. -/
theorem comp_ofTreeD (t s : Tree) :
    RCat.comp (C := TreeMapD) (ofTreeD t) (ofTreeD s) = ofTreeD (compTD s t) :=
  PMap.ext fun _ _ => compTD_iff.symm

/-- In disp's model, restriction is computed under `EvalD` by `rstTD`. -/
theorem rst_ofTreeD (t : Tree) : RCat.rst (C := TreeMapD) (ofTreeD t) = ofTreeD (rstTD t) :=
  PMap.ext fun a b => by
    show True ∧ b = a ∧ (∃ c, EvalD t a c) ↔ EvalD (rstTD t) a b
    rw [rstTD_iff]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- Transport along `treeTD_eq`. -/
theorem of_treeT {Φ : Tracking treeK → Prop} (h : Φ treeT) : Φ treeTD := treeTD_eq ▸ h

/-- **`D` is a Turing object of disp's model.** -/
theorem treeD_isTuringObject : IsTuringObject (C := TreeMapD) Ob.tree :=
  of_treeT (Φ := fun T => IsTuringObject (C := Obj T) Ob.tree) tree_isTuringObject

theorem treeD_isTuringCat : IsTuringCat TreeMapD := ⟨_, treeD_isTuringObject⟩

/-- **disp's model satisfies the iteration axiom.** -/
theorem treeD_hasLeastSolutions : HasLeastSolutions TreeMapD :=
  of_treeT (Φ := fun T => HasLeastSolutions (Obj T)) tree_hasLeastSolutions

/-- **Adequacy in disp's model.** -/
theorem treeD_leastSol_iff {P : List FO} (hP : WFP P) {φ : Nat → PMap treeTD .tree .tree}
    (hφ : IsLeastSol (C := TreeMapD) P φ) (f : Nat) (a r : Tree) :
    (φ f).rel a r ↔ ∃ body, P[f]? = some body ∧ Run P [a] body r :=
  of_treeT (Φ := fun T => ∀ φ : Nat → PMap T .tree .tree, IsLeastSol (C := Obj T) P φ →
      ((φ f).rel a r ↔ ∃ body, P[f]? = some body ∧ Run P [a] body r))
    (fun _ hφ => tree_leastSol_iff hP hφ f a r) φ hφ

/-- **Every map `D ⇀ D` of disp's model interprets a first-order program.** -/
theorem treeD_full (g : PMap treeTD .tree .tree) :
    ∃ P : List FO, WFP P ∧ ∀ φ, IsLeastSol (C := TreeMapD) P φ → φ 1 = g :=
  of_treeT (Φ := fun T => ∀ g : PMap T .tree .tree,
      ∃ P : List FO, WFP P ∧ ∀ φ, IsLeastSol (C := Obj T) P φ → φ 1 = g) tree_full g

/-! ### What differs: the trees computing the operations -/

/-- **The composition tree does not compute composition under `EvalD`.** The
composite of `ω = S I I` with a constant map is undefined at `ω`, while the
composition tree, run by disp's evaluator, answers `△` there. -/
theorem comp_ofTreeD_ne :
    RCat.comp (C := TreeMapD) (ofTreeD omegaT) (ofTreeD (fork leaf leaf))
      ≠ ofTreeD (compT (fork leaf leaf) omegaT) := by
  intro h
  obtain ⟨b, hb, _⟩ := (PMap.rel_congr h omegaT leaf).mpr compT_evalD_not_strict.1
  exact omegaT_div b hb

/-- **The restriction tree does not compute restriction under `EvalD`**: it is
the identity (`rstT_evalD`), while the restriction of `ω` is undefined at `ω`. -/
theorem rst_ofTreeD_ne :
    RCat.rst (C := TreeMapD) (ofTreeD omegaT) ≠ ofTreeD (rstT omegaT) := by
  intro h
  obtain ⟨_, _, c, hc⟩ := (PMap.rel_congr h omegaT omegaT).mpr (rstT_evalD omegaT omegaT)
  exact omegaT_div c hc

/-! ### Concrete checks, by evaluation -/

/-- disp's evaluator runs the restriction tree of `ω` at `ω`; strict evaluation
does not, at any fuel tried. -/
example : apD 10 (rstT omegaT) omegaT = some omegaT := by decide
example : ap 200 (rstT omegaT) omegaT = none := by decide

/-- Compiled code in which the discard fires (`comp .leaf` is the K-closure
`△ △ △`, applied to the state) gives the strict answer. The program is
`case x of △ ↦ △ | △ u ↦ △ △ | △ u v ↦ △ △ v`, run on `[△ tt ff]`. -/
example : apD 60 (comp (.case (.var 0) .leaf (.stem .leaf) (.fork .leaf (.var 0))))
    (fork leaf (encEnv [fork tt ff])) = some (fork leaf ff) := by decide
example : ap 60 (comp (.case (.var 0) .leaf (.stem .leaf) (.fork .leaf (.var 0))))
    (fork leaf (encEnv [fork tt ff])) = some (fork leaf ff) := by decide

/-- `compTD` does not discard a divergent first factor. -/
theorem compTD_omega_div : ¬ ∃ r, EvalD (compTD (fork leaf leaf) omegaT) omegaT r := by
  rintro ⟨r, h⟩
  obtain ⟨b, hb, _⟩ := compTD_iff.mp h
  exact omegaT_div b hb

/-- The same contrast, by evaluation: `compT` answers at fuel 10, `compTD` has
no answer at fuel 300. -/
example : apD 10 (compT (fork leaf leaf) omegaT) omegaT = some leaf := by decide
example : apD 300 (compTD (fork leaf leaf) omegaT) omegaT = none := by decide
example : apD 30 (compTD notT notT) tt = some tt := by decide
example : apD 30 (rstTD notT) tt = some tt := by decide

end Par
end Restriction

end TreeCalculus
