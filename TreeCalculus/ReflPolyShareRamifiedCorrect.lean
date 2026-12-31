/-
# Structural equations realized by the literal binary-fold compiler

**`rps14ExprFO_run`** realizes accepted local expressions under actual call
oracles, retaining complete safe tuples. **`rps14Compile_run`** discharges
those oracles by structural induction on the normal tree. It derives actual
`Run` executions from checker acceptance and the independently defined
structural equations; no source cost or correctness annotation is assumed.

Not proved here. General compiled key coverage and memo-polynomial bounds
still require an activation/trace proof. This initial two-tier single-group
syntax does not yet implement arbitrary tier composition or simultaneous
groups. Safe inspection is bounded local triage, not arbitrary safe-tree
size or equality traversal.
-/
import TreeCalculus.ReflPolyShareRamified

namespace TreeCalculus
namespace Tree

/-- A checked expression realizes its independent interpretation. Child calls
use only present normal children and the original complete safe root. -/
theorem rps14ExprFO_run {P : List FO} {f : Nat} {body : FO}
    (hf : P[f]? = some body) {phase : rps14Phase} {e : rps14Expr}
    (h : rps14CheckE phase e=true) {n s l r : Tree} {R : Bool → Tree → Tree}
    (hc : ∀ side, rps14Allowed phase side=true → ∀ z,
      Run P [.fork (if side then r else l) z] body (R side z)) :
    ∀ {env : List Tree} {ni si li ri : Nat}, env[ni]?=some n → env[si]?=some s →
      env[li]?=some l → env[ri]?=some r →
      Run P env (rps14ExprFO f ni si li ri e) (rps14ExprValue n s R e) := by
  induction e with
  | normal => intro env ni si li ri hn hs hl hr; exact .var hn
  | safe => intro env ni si li ri hn hs hl hr; exact .var hs
  | leaf => intro env ni si li ri hn hs hl hr; exact .leaf
  | stem e ih =>
    intro env ni si li ri hn hs hl hr
    exact .stem (ih h hn hs hl hr)
  | fork a b iha ihb =>
    intro env ni si li ri hn hs hl hr
    have hab : rps14CheckE phase a=true ∧ rps14CheckE phase b=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    exact .fork (iha hab.1 hn hs hl hr) (ihb hab.2 hn hs hl hr)
  | peek e a b c ihe iha ihb ihc =>
    intro env ni si li ri hn hs hl hr
    have he : rps14CheckE phase e=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have ha : rps14CheckE phase a=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hb : rps14CheckE phase b=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hc' : rps14CheckE phase c=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hev := ihe he hn hs hl hr
    cases hv : rps14ExprValue n s R e with
    | leaf =>
      simp only [rps14ExprValue,hv]
      exact .caseLeaf (by simpa only [hv] using hev) (iha ha hn hs hl hr)
    | stem u =>
      simp only [rps14ExprValue,hv]
      apply Run.caseStem (by simpa only [hv] using hev)
      exact ihb hb (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
    | fork u v =>
      simp only [rps14ExprValue,hv]
      apply Run.caseFork (by simpa only [hv] using hev)
      exact ihc hc' (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
  | recur side arg ih =>
    intro env ni si li ri hn hs hl hr
    have hh : rps14Allowed phase side=true ∧ decide (arg=rps14Expr.safe)=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    obtain ⟨hside,harg⟩ := hh
    have hEq : arg=rps14Expr.safe := of_decide_eq_true harg
    subst arg
    refine Run.call (Run.fork (Run.var ?_) (Run.var hs)) hf (hc side hside s)
    cases side <;> assumption

/-- The checker, rather than an assumed realization field, establishes all
structural recursive call obligations. -/
theorem rps14Compile_run (d : rps14Def) (hd : rps14Check d=true) (n s : Tree) :
    Run (rps14Prog d) [.fork n s] (rps14Body 0 d) (rps14Value d n s) := by
  have h0 : rps14CheckE .zero d.zero=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  have h1 : rps14CheckE .unary d.unary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  have h2 : rps14CheckE .binary d.binary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
  induction n generalizing s with
  | leaf =>
    apply Run.caseFork (Run.var rfl)
    apply Run.caseLeaf (Run.var rfl)
    apply rps14ExprFO_run rfl h0 (n := .leaf) (s := s) (l := .leaf) (r := .leaf)
      (R := fun _ _ => .leaf) ?_ rfl rfl rfl rfl
    intro side hside
    cases side <;> cases hside
  | stem u ih =>
    apply Run.caseFork (Run.var rfl)
    apply Run.caseStem (Run.var rfl)
    apply rps14ExprFO_run rfl h1 (n := .stem u) (s := s) (l := u) (r := u)
      (R := fun side z => if side then .leaf else rps14Value d u z) ?_ rfl rfl rfl rfl
    intro side hside z
    cases side with
    | false => exact ih z
    | true => cases hside
  | fork u v ihu ihv =>
    apply Run.caseFork (Run.var rfl)
    apply Run.caseFork (Run.var rfl)
    apply rps14ExprFO_run rfl h2 (n := .fork u v) (s := s) (l := u) (r := v)
      (R := fun side z => if side then rps14Value d v z else rps14Value d u z) ?_ rfl rfl rfl rfl
    intro side hside z
    cases side with
    | false => exact ihu z
    | true => exact ihv z

/-- Accepted folds terminate as the actual compiled tree, for every normal
input and arbitrarily large safe tuple. No complexity bound is assumed. -/
theorem rps14Compile_correct (d : rps14Def) (hd : rps14Check d=true) (n s : Tree) :
    (∃ k, EvalC (rps14Compile d) (.fork n s) (rps14Value d n s) k) ∧
    EvalD (rps14Compile d) (.fork n s) (rps14Value d n s) := by
  obtain ⟨k,w,hr⟩ := gcRunC_of_run (rps14Compile_run d hd n s)
  have ht := gcEntry (gcSim hr)
  exact ⟨⟨_,ht⟩,ht.eval.evalD⟩

end Tree
end TreeCalculus
