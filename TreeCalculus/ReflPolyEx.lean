/-
# Programs that inspect code, checked for polynomial time

Examples for `Tree.ReflPoly`: one checked program `rptExDefs` with ten
functions, whose arguments are trees and so, in tree calculus, programs. Every
function is checked by `rptCheck` (`rptEx_check`), so by `rpt_poly_time` each
runs, as a tree, in a number of `EvalC` steps polynomial in its input, with
the degree read off its signature; each is also proved to compute what it is
meant to, on every input, as a tree.

* `rptSizeT`  (function 2) the size of a tree, as the numeral `num |x|`, by a
  recursion that threads the count through the traversal. Degree 1.
* `rptEqT`    (function 7) **equality of codes**: on `fork x y` it answers
  `tt` if `x = y` and `ff` otherwise. The recursion runs on `x` with `y` as a
  parameter that descends (first child at a stem or the left of a fork, second
  child at the right of a fork), threading the verdict. Degree 1: the analysis
  gives a linear bound, better than the quadratic one sometimes quoted.
* `rptClassT` (function 8) which rule a tree fires when applied (leaf, stem,
  K, S, triage), as a numeral. Degree 0.
* `rptDispT`  (function 9) **a triage dispatcher**: on a leaf it answers a
  leaf, on `stem u` the size of `u`, on `fork u v` whether `u = v`: one
  analysis per shape of the code it is given. Degree 1.

* `rptExDefs`, **`rptEx_check`**  the program and its signatures, computed by the kernel
* `rptEx_deg`                     the degrees of the step polynomials: 1 for size, equality
                                  and the dispatcher, 0 for the classifier
* `rptExW`                        the price of a step, `rptW (rptProg rptExDefs) = 684`
* **`rptSizeT_spec`**, **`rptEqT_spec`**, `rptClassT_spec`, `rptDispT_spec`   what the trees
                                  compute, on every input
* `rptEx_eq_sig`, **`rptEqT_poly`**, `rptSizeT_poly`   explicit bounds: equality of `x` and
                                  `y` in at most `684 · 535 · (|x| + |y| + 2) + 18` tree steps,
                                  size of `x` in at most `684 · 632 · (|x| + 1) + 18`

Not proved here. The constants of the bounds are large (the analysis composes
and adds generously), and no lower bound is given. Equality is decided on
trees; nothing is said about extensional equality of the programs they code.
-/
import TreeCalculus.ReflPoly

namespace TreeCalculus
namespace Tree

/-! ## The program -/

/-- A boolean as a first-order expression: `tt = △ △`, `ff = △`. -/
def rptBoolE (b : Bool) : FO := if b then .stem .leaf else .leaf

/-- A boolean as a tree. -/
def rptB (b : Bool) : Tree := if b then stem leaf else leaf

/-- The numeral `n` as a first-order expression. -/
def rptNumE : Nat → FO
  | 0 => .leaf
  | n + 1 => .stem (rptNumE n)

/-- `acc ∧ (p has shape k)` on `fork (fork x p) acc`: `k = 0` a leaf, `1` a
stem, `2` a fork. -/
def rptAccTest (k : Nat) : FO :=
  .case (.var 1) .leaf .leaf
    (.case (.var 2) .leaf
      (.case (.var 1) (rptBoolE (k == 0)) (rptBoolE (k == 1)) (rptBoolE (k == 2)))
      .leaf)

/-- The rule a tree fires: `0` leaf, `1` stem, `2` K, `3` S, `4` triage. -/
def rptClassifyB : FO :=
  .case (.var 1) (rptNumE 0) (rptNumE 1)
    (.case (.var 1) (rptNumE 2) (rptNumE 3) (rptNumE 4))

/-- The dispatcher: leaf ↦ leaf, `stem u` ↦ size of `u`, `fork u v` ↦ `u = v`. -/
def rptDispatchB : FO :=
  .case (.var 1) .leaf
    (.call 2 (.fork (.var 0) .leaf))
    (.call 7 (.fork (.fork (.var 1) (.var 0)) .leaf))

/-- **The program.** -/
def rptExDefs : List RptDef :=
  [ .plain (.stem (.var 0)),                                -- 0: s ↦ stem s
    .fold 0 0 0 .keep .keep .keep,                          -- 1: stem^|x| s
    .plain (.call 1 (.fork (.fork (.var 1) .leaf) .leaf)),  -- 2: size
    .plain (rptAccTest 0),                                  -- 3
    .plain (rptAccTest 1),                                  -- 4
    .plain (rptAccTest 2),                                  -- 5
    .fold 3 4 5 .fst .fst .snd,                             -- 6: acc ∧ x = y
    .plain (.call 6 (.fork (.var 1) (.stem .leaf))),        -- 7: equality
    .plain rptClassifyB,                                    -- 8: classify
    .plain rptDispatchB ]                                   -- 9: dispatch

/-- The signatures. -/
def rptExSigs : List RptSig := (rptCheck rptExDefs).getD []

/-- **The program is checked.** -/
theorem rptEx_check : rptCheck rptExDefs = some rptExSigs := by decide

/-- The degrees of the step polynomials, function by function. -/
theorem rptEx_deg : rptExSigs.map (fun σ => σ.st.deg) = [0, 1, 1, 0, 0, 0, 1, 1, 0, 1] := by
  decide

/-- The safe coefficients. -/
theorem rptEx_c : rptExSigs.map (fun σ => σ.c) = [1, 1, 0, 0, 0, 0, 1, 0, 0, 0] := by decide

/-- The price of a first-order step in tree steps. -/
theorem rptExW : rptW (rptProg rptExDefs) = 684 := by decide

/-- The program as a list of first-order bodies. -/
abbrev rptExP : List FO := rptProg rptExDefs

/-! ## Running it -/

syntax "rpt_step" : tactic
macro_rules
  | `(tactic| rpt_step) => `(tactic| first
    | exact Tree.Run.var rfl
    | exact Tree.Run.leaf
    | refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    | refine Tree.Run.stem ?_
    | refine Tree.Run.fork ?_ ?_
    | refine Tree.Run.call ?_ rfl (by assumption))

/-- `stem` applied `n` times. -/
def rptStems : Nat → Tree → Tree
  | 0, s => s
  | n + 1, s => stem (rptStems n s)

theorem rptStems_add (a b : Nat) (s : Tree) : rptStems a (rptStems b s) = rptStems (b + a) s := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [rptStems, ih]; rfl

theorem rptStems_num (n : Nat) : rptStems n leaf = num n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rptStems, ih, num]

theorem rptEx_f0 (n s : Tree) : Run rptExP [fork n s] ((RptDef.plain (.stem (.var 0))).body 0) (stem s) := by
  repeat rpt_step

/-- The size recursion: `stem^|x| s`. -/
theorem rptEx_f1 : ∀ (x p s : Tree),
    Run rptExP [fork (fork x p) s] (rptFoldBody 1 0 0 0 .keep .keep .keep) (rptStems (size x) s)
  | leaf, p, s => by
    have h0 := rptEx_f0 (fork leaf p) s
    repeat rpt_step
  | stem u, p, s => by
    have ih := rptEx_f1 u p s
    have h0 := rptEx_f0 (fork (stem u) p) (rptStems (size u) s)
    repeat rpt_step
  | fork u v, p, s => by
    have ihu := rptEx_f1 u p s
    have ihv := rptEx_f1 v p (rptStems (size u) s)
    have h0 := rptEx_f0 (fork (fork u v) p) (rptStems (size v) (rptStems (size u) s))
    have e : rptStems (size (fork u v)) s = stem (rptStems (size v) (rptStems (size u) s)) := by
      rw [rptStems_add]; rfl
    rw [e]
    repeat rpt_step

theorem rptEx_f2 (n s : Tree) :
    Run rptExP [fork n s] ((RptDef.plain (.call 1 (.fork (.fork (.var 1) .leaf) .leaf))).body 2)
      (num (size n)) := by
  have h := rptEx_f1 n leaf leaf
  rw [rptStems_num] at h
  repeat rpt_step

/-- The shape tests on a boolean accumulator. -/
def rptShape (k : Nat) : Tree → Bool
  | leaf => k == 0
  | stem _ => k == 1
  | fork _ _ => k == 2

theorem rptEx_test (k : Nat) (hk : k < 3) (x p : Tree) (a : Bool) :
    Run rptExP [fork (fork x p) (rptB a)] ((RptDef.plain (rptAccTest k)).body (k + 3))
      (rptB (a && rptShape k p)) := by
  match k, hk with
  | 0, _ =>
    cases a <;> cases p <;>
      (simp only [RptDef.body, rptAccTest, rptBoolE, rptB, rptShape, Bool.true_and, Bool.false_and]
       repeat rpt_step)
  | 1, _ =>
    cases a <;> cases p <;>
      (simp only [RptDef.body, rptAccTest, rptBoolE, rptB, rptShape, Bool.true_and, Bool.false_and]
       repeat rpt_step)
  | 2, _ =>
    cases a <;> cases p <;>
      (simp only [RptDef.body, rptAccTest, rptBoolE, rptB, rptShape, Bool.true_and, Bool.false_and]
       repeat rpt_step)

theorem rptEx_desc (m : RptMode) {env : List Tree} {i : Nat} {t : Tree} (h : env[i]? = some t) :
    Run rptExP env (rptDesc m (.var i)) (rptProj m t) := by
  obtain ⟨_, _, hr, _⟩ := rptDesc_run rptExP m h
  exact rptRunC_run hr

/-- **The equality recursion**: `acc ∧ x = y`. -/
theorem rptEx_f6 : ∀ (x y : Tree) (a : Bool),
    Run rptExP [fork (fork x y) (rptB a)] (rptFoldBody 6 3 4 5 .fst .fst .snd)
      (rptB (a && decide (x = y)))
  | leaf, y, a => by
    have h0 := rptEx_test 0 (by decide) leaf y a
    have e : (a && rptShape 0 y) = (a && decide (leaf = y)) := by cases y <;> simp [rptShape]
    rw [← e]
    repeat rpt_step
  | stem u, y, a => by
    have hd := rptEx_desc (env := [u, y, stem u, rptB a, fork (stem u) y,
      fork (fork (stem u) y) (rptB a)]) .fst (i := 1) rfl
    have ih := rptEx_f6 u (rptProj .fst y) a
    have h1 := rptEx_test 1 (by decide) (stem u) y (a && decide (u = rptProj .fst y))
    have e : (a && decide (u = rptProj .fst y) && rptShape 1 y) = (a && decide (stem u = y)) := by
      cases y <;> cases a <;> simp [rptShape, rptProj] <;> congr
    rw [← e]
    refine .caseFork (.var rfl) (.caseFork (.var rfl) (.caseStem (.var rfl) ?_))
    exact .call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hd) (.var rfl)) rfl ih)) rfl h1
  | fork u v, y, a => by
    have hl := rptEx_desc (env := [v, u, y, fork u v, rptB a, fork (fork u v) y,
      fork (fork (fork u v) y) (rptB a)]) .fst (i := 2) rfl
    have hr := rptEx_desc (env := [v, u, y, fork u v, rptB a, fork (fork u v) y,
      fork (fork (fork u v) y) (rptB a)]) .snd (i := 2) rfl
    have ihu := rptEx_f6 u (rptProj .fst y) a
    have ihv := rptEx_f6 v (rptProj .snd y) (a && decide (u = rptProj .fst y))
    have h2 := rptEx_test 2 (by decide) (fork u v) y
      (a && decide (u = rptProj .fst y) && decide (v = rptProj .snd y))
    have e : (a && decide (u = rptProj .fst y) && decide (v = rptProj .snd y) && rptShape 2 y)
        = (a && decide (fork u v = y)) := by
      cases y <;> cases a <;> simp [rptShape, rptProj] <;> congr
    rw [← e]
    refine .caseFork (.var rfl) (.caseFork (.var rfl) (.caseFork (.var rfl) ?_))
    exact .call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hr)
      (.call (.fork (.fork (.var rfl) hl) (.var rfl)) rfl ihu)) rfl ihv)) rfl h2

theorem rptEx_f7 (x y s : Tree) :
    Run rptExP [fork (fork x y) s] ((RptDef.plain (.call 6 (.fork (.var 1) (.stem .leaf)))).body 7)
      (rptB (decide (x = y))) := by
  have h := rptEx_f6 x y true
  simp only [Bool.true_and] at h
  repeat rpt_step

theorem rptEx_f8 (n s : Tree) :
    Run rptExP [fork n s] ((RptDef.plain rptClassifyB).body 8)
      (match n with
       | leaf => num 0
       | stem _ => num 1
       | fork leaf _ => num 2
       | fork (stem _) _ => num 3
       | fork (fork _ _) _ => num 4) := by
  rcases n with _ | _ | ⟨_ | _ | ⟨_, _⟩, _⟩ <;>
    (simp only [RptDef.body, rptClassifyB, rptNumE, num]; repeat rpt_step)

theorem rptEx_f9 (n s : Tree) :
    Run rptExP [fork n s] ((RptDef.plain rptDispatchB).body 9)
      (match n with
       | leaf => leaf
       | stem u => num (size u)
       | fork u v => rptB (decide (u = v))) := by
  cases n with
  | leaf => repeat rpt_step
  | stem u =>
    have h := rptEx_f2 u leaf
    repeat rpt_step
  | fork u v =>
    have h := rptEx_f7 u v leaf
    repeat rpt_step

/-! ## The trees -/

/-- Size, as a tree. -/
def rptSizeT : Tree := fxEntry rptExP 2
/-- Equality of codes, as a tree. -/
def rptEqT : Tree := fxEntry rptExP 7
/-- The classifier, as a tree. -/
def rptClassT : Tree := fxEntry rptExP 8
/-- The dispatcher, as a tree. -/
def rptDispT : Tree := fxEntry rptExP 9

theorem rptSizeT_spec (x s : Tree) : Eval rptSizeT (fork x s) (num (size x)) :=
  (rpt_eval_iff rptEx_check (f := 2) rfl _ _).1 (rptEx_f2 x s)

/-- **Equality of codes, on every pair of trees.** -/
theorem rptEqT_spec (x y s : Tree) : Eval rptEqT (fork (fork x y) s) (rptB (decide (x = y))) :=
  (rpt_eval_iff rptEx_check (f := 7) rfl _ _).1 (rptEx_f7 x y s)

theorem rptClassT_spec (n s : Tree) : Eval rptClassT (fork n s)
    (match n with
     | leaf => num 0
     | stem _ => num 1
     | fork leaf _ => num 2
     | fork (stem _) _ => num 3
     | fork (fork _ _) _ => num 4) :=
  (rpt_eval_iff rptEx_check (f := 8) rfl _ _).1 (rptEx_f8 n s)

theorem rptDispT_spec (n s : Tree) : Eval rptDispT (fork n s)
    (match n with
     | leaf => leaf
     | stem u => num (size u)
     | fork u v => rptB (decide (u = v))) :=
  (rpt_eval_iff rptEx_check (f := 9) rfl _ _).1 (rptEx_f9 n s)

/-- The step polynomials of equality and size: degree 1, coefficients 535 and 632. -/
theorem rptEx_eq_sig : ∃ σ, rptExSigs[7]? = some σ ∧ σ.st.deg = 1 ∧ σ.st.coef = 535 :=
  ⟨_, rfl, by decide⟩

theorem rptEx_size_sig : ∃ σ, rptExSigs[2]? = some σ ∧ σ.st.deg = 1 ∧ σ.st.coef = 632 :=
  ⟨_, rfl, by decide⟩

/-- **Equality of codes runs in linear time**: at most
`684 · 535 · (|x| + |y| + 2) + 18` tree steps on `fork (fork x y) s`. -/
theorem rptEqT_poly (x y s : Tree) : ∃ m, EvalC rptEqT (fork (fork x y) s) (rptB (decide (x = y))) m ∧
    m ≤ 684 * 535 * (size x + size y + 2) + 18 := by
  obtain ⟨σ, hσ, hd, hc⟩ := rptEx_eq_sig
  obtain ⟨r, m, hE, hm⟩ := rpt_poly_deg rptEx_check hσ (fork x y) s
  have e := hE.eval.det (rptEqT_spec x y s)
  subst e
  rw [hd, hc, rptExW, Nat.pow_one] at hm
  exact ⟨m, hE, by simp only [size] at hm; omega⟩

/-- **Size runs in linear time**: at most `684 · 632 · (|x| + 1) + 18` tree steps. -/
theorem rptSizeT_poly (x s : Tree) : ∃ m, EvalC rptSizeT (fork x s) (num (size x)) m ∧
    m ≤ 684 * 632 * (size x + 1) + 18 := by
  obtain ⟨σ, hσ, hd, hc⟩ := rptEx_size_sig
  obtain ⟨r, m, hE, hm⟩ := rpt_poly_deg rptEx_check hσ x s
  have e := hE.eval.det (rptSizeT_spec x s)
  subst e
  rw [hd, hc, rptExW, Nat.pow_one] at hm
  exact ⟨m, hE, hm⟩

end Tree
end TreeCalculus
