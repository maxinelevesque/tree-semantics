/-
# The exact cost of compiled first-order programs

`GatRun` compiles a first-order program `P` to the tree `fxCompile P` and
measured, on examples, 112 to 131 tree steps per step of the first-order
program. Here the cost of compiled code is computed exactly, for every
program and every run.

**Weights.** `gcRunC P env e r k n` is a run of the first-order expression
`e` with `k` nodes (the steps counted by `fxFO`, `gcRunC_of_fxFO`) and weight
`n`, the sum over the nodes of:

| rule                            | weight (tree steps)                                      |
|---------------------------------|----------------------------------------------------------|
| variable `i`                    | `14 i + 17` (environments are fork-lists; `gcNth`)       |
| `leaf`, `stem`, `fork`          | 1, 9, 17                                                  |
| `case` on a leaf, stem, fork    | 26, 130, 425 (the branch closures, `gcBranch1`, `gcBranch2`) |
| `call f`                        | `f + 163` (the fixed point and `sel`, `gcTable`, `f + 127`; entering the body, 18) |

**Exact simulation** (`gcSim`): the compiled expression, on the state
`fork (fxCompile P) env`, costs exactly the weight, and entering a function
costs 18 more (`gcEntry`, `gcEntry_sim`). The constants come from the exact,
static cost of closures (`lam_cost`) and of building them (`gcAbs_cost`). Every
run has its counts (`gcRunC_of_run`); a weighted interpreter `gcFOW` computes
them (`gcFOW_sound`).

**The checker.** Every run of `gxCheckT`, on any tree, costs exactly 18 plus
the weight of the first-order run of `gtChkF` (`gcCheckT_cost`); likewise
`gxPresT` and `gtPresF` (`gcPresT_cost`). A variable costs at most
`14 V + 17` for `V` the largest variable index, and every variable of `gtProg`
is at most 30 (`gcProg_vars`); calls cost at most `L + 162` for `L` functions;
so each step costs between 1 and 437 tree steps (`gcRunC_le`), and a run of
`k` first-order steps costs between `k + 18` and `437 k + 18` tree steps
(`gcCheckT_cost`, `gcCheckT_fxFO`).

**Against the measurements.** The weights reproduce every tree-step count of
`GatRun`'s table exactly (`GatCostDemo`), from `⊢ [] tele` (28 first-order
steps, 3,659 tree steps) to the presentation of categories (6,964,097 and
782,997,529) and the CwF fragment (18,165,068 and 2,043,706,749), whose tree
runs take 8 and 20 minutes in the interpreter and whose weighted first-order
runs take seconds. For the kernel's two runs this is a theorem
(`gcCheckT_kernel_runs`): 3,659 = 3,641 + 18 and 43,864 = 43,846 + 18, for
first-order runs of 28 and 375 steps (`gcFO_teleNil`, `gcFO_wrong`, by the
kernel). The measured ratios, 112 to 131, are well inside `[1, 437]`: most
steps of the checker are cheap; 437 is the price of variable 30.

* `gcAbsCost`, **`gcAbs_cost`**, `gcFst`, `gcSnd`, `gcNth`, `gcTri`, `gcBodyArg`,
  `gcBranch1Arg`, `gcBranch2Arg`, `gcBranch1`, `gcBranch2`, `gcSel`, **`gcTable`**, `gcEntry`
                                  the cost of each piece of compiled code
* **`gcRunC`**, **`gcSim`**        **`gcRunC P env e r k n → EvalC (comp e) (fork (fxCompile P) (encEnv env)) r n`**
* `gcRunC_of_run`, `gcRunC_of_fxFO`, `gcFOW`, `gcFOW_sound`
* `gcVarsLe`, **`gcRunC_le`**      `k ≤ n ≤ W k` when `W` bounds the weights
* `gcProg_vars`, `gcCheckT_eq`, `gcEntry_sim`, `gcCheckT_sim`, `gcCheckT_predict`
* **`gcCheckT_cost`**              **`EvalC gxCheckT a r m → ∃ k n, gcRunC gtProg [a] gtChkF r k n ∧
                                  m = n + 18 ∧ k + 18 ≤ m ∧ m ≤ 437 * k + 18`**
* `gcCheckT_fxFO`, `gcPresT_sim`, `gcPresT_predict`, `gcPresT_cost`
* `gcFO_teleNil`, `gcFO_wrong`, **`gcCheckT_kernel_runs`**

Not proved here. Nothing about the number of first-order steps: that is
`GatCostFO`. The table's agreement beyond the two kernel runs is checked by
`#eval` in `GatCostDemo`, not as theorems. The constants are those of this
compiler; dispatch linear in the function index and environments as
fork-lists are what make `call` and variables cost what they do.
-/
import TreeCalculus.GatCost

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Closures, with their costs -/

theorem gcEvC_cast {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} {n m : Nat}
    (h : EvC ρ e r n) (h' : n = m) : EvC ρ e r m :=
  h' ▸ h

section
variable {V : Type}

/-- The cost of building a closure: bracket abstraction evaluates in
`gcAbsCost e` steps (three per application node, one per outer variable). -/
def gcAbsCost : Expr (Option V) → Nat
  | .var none => 0
  | .var (some _) => 1
  | .const _ => 0
  | .app p q => gcAbsCost p + gcAbsCost q + 3

/-- **Building a closure has an exact cost.** -/
theorem gcAbs_cost (ρ : V → Tree) : ∀ e : Expr (Option V), EvC ρ (abs e) (lam ρ e) (gcAbsCost e)
  | .var none => EvC.const _
  | .var (some x) => gcEvC_cast (EvC.app (EvC.const _) (EvC.var x) (EvalC.stem _ _)) (by simp [gcAbsCost])
  | .const _ => EvC.const _
  | .app p q => gcEvC_cast
      (EvC.app (EvC.app (EvC.const _) (EvC.app (EvC.const _) (gcAbs_cost ρ p) (EvalC.leaf _))
        (EvalC.leaf _)) (gcAbs_cost ρ q) (EvalC.stem _ _))
      (by simp only [gcAbsCost]; omega)

end

theorem gcFst (a b : Tree) : EvalC fstT (fork a b) a 3 := by
  have h : EvalC (fork (fork leaf leaf) (stem leaf)) (fork a b) a (1 + 1 + 1) :=
    EvalC.tfork (EvalC.stem _ _) (EvalC.k _ _)
  exact h

theorem gcSnd (a b : Tree) : EvalC sndT (fork a b) b 6 := by
  have hid : EvalC (fork (stem (stem leaf)) leaf) b b (1 + 1 + 1 + 1) :=
    EvalC.s (EvalC.stem _ _) (EvalC.leaf _) (EvalC.k _ _)
  have h : EvalC (fork (fork leaf leaf) (fork leaf idT)) (fork a b) b (1 + (1 + 1 + 1 + 1) + 1) :=
    EvalC.tfork (EvalC.k _ _) hid
  exact h

/-- Looking up entry `i` of an encoded environment costs `14 i + 3`. -/
theorem gcNth : ∀ (i : Nat) (env : List Tree) (t : Tree), env[i]? = some t →
    EvalC (nthT i) (encEnv env) t (14 * i + 3)
  | 0, [], t, h => by cases h
  | 0, v :: vs, t, h => by
    cases h
    exact gcFst v (encEnv vs)
  | i + 1, [], t, h => by cases h
  | i + 1, v :: vs, t, h => by
    have hb : EvC (ext ρ0 (encEnv (v :: vs))) (.app (.const (nthT i)) (.app (.const sndT) (.var none)))
        t (0 + (0 + 0 + 6) + (14 * i + 3)) :=
      EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd v (encEnv vs)))
        (gcNth i vs t h)
    exact (lam_cost hb).cast (by simp only [overhead]; omega)

theorem gcTri {V : Type} (ρ : V → Tree) (w x y : Tree) :
    EvC ρ (tri (.const w) (.const x) (.const y)) (fork (fork w x) y) 4 :=
  gcEvC_cast (EvC.app (EvC.app (EvC.const _)
    (EvC.app (EvC.app (EvC.const _) (EvC.const w) (EvalC.leaf w)) (EvC.const x) (EvalC.stem w x))
    (EvalC.leaf _)) (EvC.const y) (EvalC.stem _ y)) (by omega)

theorem gcBodyArg (x a : Tree) : EvC (ext (ext ρ0 x) a) bodyArg (fork x (fork a leaf)) 4 :=
  gcEvC_cast (EvC.app (EvC.app (EvC.const _) (EvC.var (some none)) (EvalC.leaf x))
    (EvC.app (EvC.app (EvC.const _) (EvC.var none) (EvalC.leaf a)) (EvC.const leaf)
      (EvalC.stem a leaf)) (EvalC.stem x _)) (by omega)

theorem gcBranch1Arg (s u envT : Tree) :
    EvC (ext (ext ρ0 u) (fork s envT)) branch1Arg (fork s (fork u envT)) 13 :=
  gcEvC_cast (EvC.app
    (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst s envT)) (EvalC.leaf s))
    (EvC.app (EvC.app (EvC.const _) (EvC.var (some none)) (EvalC.leaf u))
      (EvC.app (EvC.const _) (EvC.var none) (gcSnd s envT)) (EvalC.stem u envT))
    (EvalC.stem s _)) (by omega)

theorem gcBranch2Arg (s u v envT : Tree) :
    EvC (ext (ext (ext ρ0 u) v) (fork s envT)) branch2Arg (fork s (fork v (fork u envT))) 15 :=
  gcEvC_cast (EvC.app
    (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst s envT)) (EvalC.leaf s))
    (EvC.app (EvC.app (EvC.const _) (EvC.var (some none)) (EvalC.leaf v))
      (EvC.app (EvC.app (EvC.const _) (EvC.var (some (some none))) (EvalC.leaf u))
        (EvC.app (EvC.const _) (EvC.var none) (gcSnd s envT)) (EvalC.stem u envT))
      (EvalC.stem v _))
    (EvalC.stem s _)) (by omega)

/-- The one-variable branch of a `case`: 70 steps to take the bound value,
34 more to start the branch. -/
theorem gcBranch1 {c s u envT r : Tree} {n : Nat} (h : EvalC c (fork s (fork u envT)) r n) :
    EvalC (branch1 c) u (lam (ext ρ0 u) (.app (.const c) branch1Arg)) 70 ∧
      EvalC (lam (ext ρ0 u) (.app (.const c) branch1Arg)) (fork s envT) r (n + 34) := by
  refine ⟨?_, ?_⟩
  · rw [branch1_eq]
    exact (lam_cost (gcAbs_cost (ext ρ0 u) (.app (.const c) branch1Arg))).cast
      (by simp only [gcAbsCost, overhead, Expr.abs, branch1Arg] <;> omega)
  · exact (lam_cost (EvC.app (EvC.const c) (gcBranch1Arg s u envT) h)).cast
      (by simp only [overhead, branch1Arg] <;> omega)

/-- The two-variable branch of a `case`: 359 steps to take the two bound
values, 40 more to start the branch. -/
theorem gcBranch2 {c s u v envT r : Tree} {n : Nat}
    (h : EvalC c (fork s (fork v (fork u envT))) r n) :
    ∃ m1 m2 k1 k2, EvalC (branch2 c) u m1 k1 ∧ EvalC m1 v m2 k2 ∧ k1 + k2 = 359 ∧
      EvalC m2 (fork s envT) r (n + 40) := by
  rw [branch2_eq]
  refine ⟨_, _, _, _, lam_cost (gcAbs_cost (ext ρ0 u) (abs (.app (.const c) branch2Arg))),
    lam_cost (gcAbs_cost (ext (ext ρ0 u) v) (.app (.const c) branch2Arg)), ?_,
    (lam_cost (EvC.app (EvC.const c) (gcBranch2Arg s u v envT) h)).cast
      (by simp only [overhead, branch2Arg] <;> omega)⟩
  simp only [gcAbsCost, overhead, Expr.abs, branch2Arg] <;> omega

/-- Dispatch on a function index costs `f + 1`. -/
theorem gcSel : ∀ (P : List FO) (f : Nat) (body : FO), P[f]? = some body →
    EvalC (sel P) (num f) (bodyT body) (f + 1)
  | [], f, body, h => by cases h
  | b :: bs, 0, body, h => by
    cases h
    exact EvalC.tleaf _ _ _
  | b :: bs, f + 1, body, h => EvalC.tstem (gcSel bs f body h)

/-- **The function table**: `fxCompile P` maps `num f` to the closure of
function `f` in `f + 127` steps (the fixed point unfolds once, then `sel`
walks `f` entries). -/
theorem gcTable (P : List FO) {f : Nat} {body : FO} (hf : P[f]? = some body) :
    EvalC (fxCompile P) (num f) (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg))
      (f + 127) := by
  have hbody : EvalC (bodyT body) (fxCompile P)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) 52 := by
    rw [bodyT_eq]
    exact (lam_cost (gcAbs_cost (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg))).cast
      (by simp only [gcAbsCost, overhead, Expr.abs, bodyArg] <;> omega)
  have hfx : EvalC (lam (ext ρ0 (fxCompile P)) (fxFE P)) (num f)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) (f + 61) := by
    have hb : EvC (ext (ext ρ0 (fxCompile P)) (num f)) (fxFE P)
        (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) (0 + 0 + (f + 1) + 0 + 52) :=
      EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcSel P f body hf)) (EvC.var (some none)) hbody
    exact (lam_cost hb).cast (by simp only [overhead, fxFE] <;> omega)
  have hF : EvalC (lam ρ0 (abs (fxFE P))) (fxCompile P) (lam (ext ρ0 (fxCompile P)) (fxFE P)) 25 :=
    (lam_cost (gcAbs_cost (ext ρ0 (fxCompile P)) (fxFE P))).cast
      (by simp only [gcAbsCost, overhead, Expr.abs, fxFE] <;> omega)
  have hω : EvalC (fxOmega (lam ρ0 (abs (fxFE P)))) (fxOmega (lam ρ0 (abs (fxFE P))))
      (lam (ext ρ0 (fxCompile P)) (fxFE P)) 58 :=
    (lam_cost (EvC.app (EvC.const _) (gcAbs_cost (ext ρ0 (fxOmega (lam ρ0 (abs (fxFE P))))) fxInner)
      hF)).cast (by simp only [gcAbsCost, overhead, Expr.abs, fxInner] <;> omega)
  have hb : EvC (ext (ext ρ0 (fxOmega (lam ρ0 (abs (fxFE P))))) (num f)) fxInner
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) (0 + 0 + 58 + 0 + (f + 61)) :=
    EvC.app (EvC.app (EvC.var (some none)) (EvC.var (some none)) hω) (EvC.var none) hfx
  exact (lam_cost hb).cast (by simp only [overhead, fxInner] <;> omega)

/-- **Entering a function**: the closure of a body runs it after 18 steps. -/
theorem gcEntry {x a r : Tree} {body : FO} {m : Nat}
    (h : EvalC (comp body) (fork x (fork a leaf)) r m) :
    EvalC (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r (m + 18) :=
  (lam_cost (EvC.app (EvC.const _) (gcBodyArg x a) h)).cast
    (by simp only [overhead, bodyArg] <;> omega)

/-! ## Weighted runs of first-order programs -/

/-- **A run of a first-order program with two counts**: `k`, its number of
nodes (the FO steps counted by `fxFO`), and `n`, a weight per node, which is
what the compiled tree pays for it: a variable `i` costs `14 i + 17`, a leaf
`1`, a stem `9`, a fork `17`, a `case` `26`, `130` or `425` by the shape of the
scrutinee, a call of function `f` costs `f + 163`. -/
inductive gcRunC (P : List FO) : List Tree → FO → Tree → Nat → Nat → Prop where
  | var {env i t} : env[i]? = some t → gcRunC P env (.var i) t 1 (14 * i + 17)
  | leaf {env} : gcRunC P env .leaf Tree.leaf 1 1
  | stem {env e t k n} : gcRunC P env e t k n → gcRunC P env (.stem e) (Tree.stem t) (k + 1) (n + 9)
  | fork {env e1 e2 t1 t2 k1 k2 n1 n2} : gcRunC P env e1 t1 k1 n1 → gcRunC P env e2 t2 k2 n2 →
      gcRunC P env (.fork e1 e2) (Tree.fork t1 t2) (k1 + k2 + 1) (n1 + n2 + 17)
  | caseLeaf {env e e0 e1 e2 r k k' n n'} : gcRunC P env e Tree.leaf k n →
      gcRunC P env e0 r k' n' → gcRunC P env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 26)
  | caseStem {env e e0 e1 e2 u r k k' n n'} : gcRunC P env e (Tree.stem u) k n →
      gcRunC P (u :: env) e1 r k' n' → gcRunC P env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 130)
  | caseFork {env e e0 e1 e2 u v r k k' n n'} : gcRunC P env e (Tree.fork u v) k n →
      gcRunC P (v :: u :: env) e2 r k' n' →
      gcRunC P env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 425)
  | call {env f e a body r k k' n n'} : gcRunC P env e a k n → P[f]? = some body →
      gcRunC P [a] body r k' n' → gcRunC P env (.call f e) r (k + k' + 1) (n + n' + f + 163)

/-- **Exact simulation.** The compiled expression, on the state
`fork (fxCompile P) env`, costs exactly the weight of the run. -/
theorem gcSim {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gcRunC P env e r k n) : EvalC (comp e) (fork (fxCompile P) (encEnv env)) r n := by
  induction h with
  | @var env i t hv =>
    have hb : EvC (ext ρ0 (fork (fxCompile P) (encEnv env)))
        (.app (.const (nthT i)) (.app (.const sndT) (.var none))) t (0 + (0 + 0 + 6) + (14 * i + 3)) :=
      EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) (gcNth i env t hv)
    exact (lam_cost hb).cast (by simp only [overhead]; omega)
  | leaf => exact EvalC.k _ _
  | stem _ ih =>
    exact (lam_cost (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) ih)
      (EvalC.leaf _))).cast (by simp only [overhead] <;> omega)
  | fork _ _ ih1 ih2 =>
    exact (lam_cost (EvC.app
      (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) ih1) (EvalC.leaf _))
      (EvC.app (EvC.const _) (EvC.var none) ih2) (EvalC.stem _ _))).cast
      (by simp only [overhead] <;> omega)
  | caseLeaf _ _ ih ih0 =>
    exact (lam_cost (EvC.app (EvC.app (gcTri _ _ _ _)
      (EvC.app (EvC.const _) (EvC.var none) ih) (EvalC.tleaf _ _ _)) (EvC.var none) ih0)).cast
      (by simp only [overhead, tri] <;> omega)
  | caseStem _ _ ih ih1 =>
    obtain ⟨hb1, hb2⟩ := gcBranch1 ih1
    exact (lam_cost (EvC.app (EvC.app (gcTri _ _ _ _)
      (EvC.app (EvC.const _) (EvC.var none) ih) (EvalC.tstem hb1)) (EvC.var none) hb2)).cast
      (by simp only [overhead, tri] <;> omega)
  | caseFork _ _ ih ih2 =>
    obtain ⟨m1, m2, k1, k2, h1, h2, hk, h3⟩ := gcBranch2 ih2
    exact (lam_cost (EvC.app (EvC.app (gcTri _ _ _ _)
      (EvC.app (EvC.const _) (EvC.var none) ih) (EvalC.tfork h1 h2)) (EvC.var none) h3)).cast
      (by simp only [overhead, tri] <;> omega)
  | call _ hP _ ih ihb =>
    exact (lam_cost (EvC.app
      (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _)) (EvC.const _) (gcTable _ hP))
      (EvC.app (EvC.const _) (EvC.var none) ih) (gcEntry ihb))).cast
      (by simp only [overhead] <;> omega)

/-- Every run has its counts. -/
theorem gcRunC_of_run {P : List FO} {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    ∃ k n, gcRunC P env e r k n := by
  induction h with
  | var hv => exact ⟨_, _, .var hv⟩
  | leaf => exact ⟨_, _, .leaf⟩
  | stem _ ih => obtain ⟨k, n, h⟩ := ih; exact ⟨_, _, .stem h⟩
  | fork _ _ ih1 ih2 =>
    obtain ⟨k1, n1, h1⟩ := ih1; obtain ⟨k2, n2, h2⟩ := ih2; exact ⟨_, _, .fork h1 h2⟩
  | caseLeaf _ _ ih ih0 =>
    obtain ⟨k1, n1, h1⟩ := ih; obtain ⟨k2, n2, h2⟩ := ih0; exact ⟨_, _, .caseLeaf h1 h2⟩
  | caseStem _ _ ih ih1 =>
    obtain ⟨k1, n1, h1⟩ := ih; obtain ⟨k2, n2, h2⟩ := ih1; exact ⟨_, _, .caseStem h1 h2⟩
  | caseFork _ _ ih ih2 =>
    obtain ⟨k1, n1, h1⟩ := ih; obtain ⟨k2, n2, h2⟩ := ih2; exact ⟨_, _, .caseFork h1 h2⟩
  | call _ hP _ ih ihb =>
    obtain ⟨k1, n1, h1⟩ := ih; obtain ⟨k2, n2, h2⟩ := ihb; exact ⟨_, _, .call h1 hP h2⟩

/-- The step count of `fxFO` is the node count of a run. -/
theorem gcRunC_of_fxFO (P : List FO) : ∀ (fuel : Nat) (env : List Tree) (e : FO) (r : Tree) (k : Nat),
    fxFO P fuel env e = some (r, k) → ∃ n, gcRunC P env e r k n := by
  intro fuel
  induction fuel with
  | zero => intro env e r k h; simp [fxFO] at h
  | succ fuel ih =>
    intro env e r k h
    cases e with
    | var i =>
      simp only [fxFO] at h
      cases hi : env[i]? with
      | none => simp [hi] at h
      | some t =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, .var hi⟩
    | leaf =>
      simp only [fxFO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, .leaf⟩
    | stem e =>
      simp only [fxFO] at h
      cases h1 : fxFO P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1⟩ := p
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨n, hn⟩ := ih _ _ _ _ h1
        exact ⟨_, .stem hn⟩
    | fork e1 e2 =>
      simp only [fxFO] at h
      cases h1 : fxFO P fuel env e1 with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t1, k1⟩ := p
        cases h2 : fxFO P fuel env e2 with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨t2, k2⟩ := q
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n1, hn1⟩ := ih _ _ _ _ h1
          obtain ⟨n2, hn2⟩ := ih _ _ _ _ h2
          exact ⟨_, .fork hn1 hn2⟩
    | case e e0 e1 e2 =>
      simp only [fxFO] at h
      cases h1 : fxFO P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1⟩ := p
        obtain ⟨n1, hn1⟩ := ih _ _ _ _ h1
        cases t with
        | leaf =>
          cases h2 : fxFO P fuel env e0 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n2, hn2⟩ := ih _ _ _ _ h2
            exact ⟨_, .caseLeaf hn1 hn2⟩
        | stem u =>
          cases h2 : fxFO P fuel (u :: env) e1 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n2, hn2⟩ := ih _ _ _ _ h2
            exact ⟨_, .caseStem hn1 hn2⟩
        | fork u v =>
          cases h2 : fxFO P fuel (v :: u :: env) e2 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n2, hn2⟩ := ih _ _ _ _ h2
            exact ⟨_, .caseFork hn1 hn2⟩
    | call f e =>
      simp only [fxFO] at h
      cases h1 : fxFO P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, k1⟩ := p
        cases hP : P[f]? with
        | none => simp [h1, hP] at h
        | some body =>
          cases h2 : fxFO P fuel [a] body with
          | none => simp [h1, hP, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, hP, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n1, hn1⟩ := ih _ _ _ _ h1
            obtain ⟨n2, hn2⟩ := ih _ _ _ _ h2
            exact ⟨_, .call hn1 hP hn2⟩

/-! ## A weighted interpreter -/

/-- **The first-order interpreter with both counts**: the result, the number of
steps (as `fxFO`) and the weight, which is what the compiled tree pays. -/
def gcFOW (P : List FO) : Nat → List Tree → FO → Option (Tree × Nat × Nat)
  | 0, _, _ => none
  | _ + 1, env, .var i =>
    match env[i]? with
    | some t => some (t, 1, 14 * i + 17)
    | none => none
  | _ + 1, _, .leaf => some (.leaf, 1, 1)
  | n + 1, env, .stem e =>
    match gcFOW P n env e with
    | some (t, k, w) => some (.stem t, k + 1, w + 9)
    | none => none
  | n + 1, env, .fork e1 e2 =>
    match gcFOW P n env e1 with
    | some (t1, k1, w1) =>
      match gcFOW P n env e2 with
      | some (t2, k2, w2) => some (.fork t1 t2, k1 + k2 + 1, w1 + w2 + 17)
      | none => none
    | none => none
  | n + 1, env, .case e e0 e1 e2 =>
    match gcFOW P n env e with
    | some (.leaf, k, w) =>
      match gcFOW P n env e0 with
      | some (r, k', w') => some (r, k + k' + 1, w + w' + 26)
      | none => none
    | some (.stem u, k, w) =>
      match gcFOW P n (u :: env) e1 with
      | some (r, k', w') => some (r, k + k' + 1, w + w' + 130)
      | none => none
    | some (.fork u v, k, w) =>
      match gcFOW P n (v :: u :: env) e2 with
      | some (r, k', w') => some (r, k + k' + 1, w + w' + 425)
      | none => none
    | none => none
  | n + 1, env, .call f e =>
    match gcFOW P n env e with
    | some (a, k, w) =>
      match P[f]? with
      | some body =>
        match gcFOW P n [a] body with
        | some (r, k', w') => some (r, k + k' + 1, w + w' + f + 163)
        | none => none
      | none => none
    | none => none

theorem gcFOW_sound (P : List FO) : ∀ (fuel : Nat) (env : List Tree) (e : FO) (r : Tree) (k w : Nat),
    gcFOW P fuel env e = some (r, k, w) → gcRunC P env e r k w := by
  intro fuel
  induction fuel with
  | zero => intro env e r k w h; simp [gcFOW] at h
  | succ fuel ih =>
    intro env e r k w h
    cases e with
    | var i =>
      simp only [gcFOW] at h
      cases hi : env[i]? with
      | none => simp [hi] at h
      | some t =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .var hi
    | leaf =>
      simp only [gcFOW, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .leaf
    | stem e =>
      simp only [gcFOW] at h
      cases h1 : gcFOW P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1, w1⟩ := p
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .stem (ih _ _ _ _ _ h1)
    | fork e1 e2 =>
      simp only [gcFOW] at h
      cases h1 : gcFOW P fuel env e1 with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t1, k1, w1⟩ := p
        cases h2 : gcFOW P fuel env e2 with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨t2, k2, w2⟩ := q
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .fork (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
    | case e e0 e1 e2 =>
      simp only [gcFOW] at h
      cases h1 : gcFOW P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1, w1⟩ := p
        cases t with
        | leaf =>
          cases h2 : gcFOW P fuel env e0 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2, w2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .caseLeaf (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
        | stem u =>
          cases h2 : gcFOW P fuel (u :: env) e1 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2, w2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .caseStem (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
        | fork u v =>
          cases h2 : gcFOW P fuel (v :: u :: env) e2 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2, w2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .caseFork (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
    | call f e =>
      simp only [gcFOW] at h
      cases h1 : gcFOW P fuel env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, k1, w1⟩ := p
        cases hP : P[f]? with
        | none => simp [h1, hP] at h
        | some body =>
          cases h2 : gcFOW P fuel [a] body with
          | none => simp [h1, hP, h2] at h
          | some q =>
            obtain ⟨r', k2, w2⟩ := q
            simp only [h1, hP, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .call (ih _ _ _ _ _ h1) hP (ih _ _ _ _ _ h2)

/-! ## The overhead per step is bounded -/

/-- Every variable of the expression is at most `V`. -/
def gcVarsLe (V : Nat) : FO → Bool
  | .var i => decide (i ≤ V)
  | .leaf => true
  | .stem e => gcVarsLe V e
  | .fork a b => gcVarsLe V a && gcVarsLe V b
  | .case e e0 e1 e2 => gcVarsLe V e && gcVarsLe V e0 && gcVarsLe V e1 && gcVarsLe V e2
  | .call _ e => gcVarsLe V e

/-- **Each step costs between 1 and `W` tree steps**, where `W` bounds the
weights: `425` (a `case` on a fork), `14 V + 17` (a variable, `V` the largest
variable index of the program) and `L + 162` (a call, `L` functions). -/
theorem gcRunC_le {P : List FO} {V W : Nat} (hW : 425 ≤ W) (hV : 14 * V + 17 ≤ W)
    (hL : P.length + 162 ≤ W) (hP : ∀ (f : Nat) (body : FO), P[f]? = some body → gcVarsLe V body = true)
    {env : List Tree} {e : FO} {r : Tree} {k n : Nat} (h : gcRunC P env e r k n) :
    gcVarsLe V e = true → k ≤ n ∧ n ≤ W * k := by
  induction h with
  | var hv =>
    intro he
    simp only [gcVarsLe, decide_eq_true_eq] at he
    omega
  | leaf => intro _; omega
  | stem _ ih =>
    intro he
    simp only [gcVarsLe] at he
    have := ih he
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  | fork _ _ ih1 ih2 =>
    intro he
    simp only [gcVarsLe, Bool.and_eq_true] at he
    have := ih1 he.1
    have := ih2 he.2
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  | caseLeaf _ _ ih ih0 =>
    intro he
    simp only [gcVarsLe, Bool.and_eq_true] at he
    have := ih he.1.1.1
    have := ih0 he.1.1.2
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  | caseStem _ _ ih ih1 =>
    intro he
    simp only [gcVarsLe, Bool.and_eq_true] at he
    have := ih he.1.1.1
    have := ih1 he.1.2
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  | caseFork _ _ ih ih2 =>
    intro he
    simp only [gcVarsLe, Bool.and_eq_true] at he
    have := ih he.1.1.1
    have := ih2 he.2
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  | @call env f e a body r k k' n n' _ hb _ ih ihb =>
    intro he
    simp only [gcVarsLe] at he
    have := ih he
    have := ihb (hP f body hb)
    have hf : f < P.length := by
      apply Nat.lt_of_not_le
      intro hc
      rw [List.getElem?_eq_none hc] at hb
      cases hb
    simp only [Nat.mul_add, Nat.mul_one]
    omega

end Tree

namespace Gat
open Examples

/-! ## The checker tree -/

/-- Every variable index in `gtProg` is at most 30. -/
theorem gcProg_vars : ∀ (f : Nat) (body : Tree.FO), gtProg[f]? = some body → Tree.gcVarsLe 30 body = true := by
  intro f body h
  have hall : gtProg.all (Tree.gcVarsLe 30) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

/-- **Entering any compiled function** costs 18 steps more than its run. -/
theorem gcEntry_sim {P : List Tree.FO} {f : Nat} {body : Tree.FO} (hf : P[f]? = some body)
    {a r : Tree} {k n : Nat} (h : Tree.gcRunC P [a] body r k n) :
    Tree.EvalC (Tree.fxEntry P f) a r (n + 18) := by
  rw [Tree.fxEntry_eq hf]
  exact Tree.gcEntry (Tree.gcSim h)

theorem gcCheckT_eq : gxCheckT =
    Tree.Expr.lam (Tree.Expr.ext Tree.ρ0 (Tree.fxCompile gtProg))
      (.app (.const (Tree.comp gtChkF)) Tree.bodyArg) :=
  Tree.fxEntry_eq rfl

/-- **The checker tree costs exactly 18 plus the weight of the first-order
run**, on every input. -/
theorem gcCheckT_sim {a r : Tree} {k n : Nat} (h : Tree.gcRunC gtProg [a] gtChkF r k n) :
    Tree.EvalC gxCheckT a r (n + 18) := by
  rw [gcCheckT_eq]
  exact Tree.gcEntry (Tree.gcSim h)

/-- **Simulation overhead of the checker tree.** Every run of `gxCheckT`, on
any tree, costs `18 + n` steps where `n` is the weight of the first-order run
of `gtChkF`, which has `k` steps, and `k + 18 ≤ cost ≤ 437 k + 18`. -/
theorem gcCheckT_cost {a r : Tree} {m : Nat} (h : Tree.EvalC gxCheckT a r m) :
    ∃ k n, Tree.gcRunC gtProg [a] gtChkF r k n ∧ m = n + 18 ∧ k + 18 ≤ m ∧ m ≤ 437 * k + 18 := by
  have hrun := (gxCheckT_run a r).2 h.eval
  obtain ⟨k, n, hc⟩ := Tree.gcRunC_of_run hrun
  have e := (h.det (gcCheckT_sim hc)).2
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel) gcProg_vars hc
    (by decide +kernel)
  exact ⟨k, n, hc, e, by omega, by omega⟩

/-- **In terms of the step-counting interpreter**: if `fxFO` runs the checker
in `k` first-order steps, the tree runs it in between `k + 18` and
`437 k + 18` steps. -/
theorem gcCheckT_fxFO {fuel : Nat} {a r : Tree} {k : Nat}
    (h : Tree.fxFO gtProg fuel [a] gtChkF = some (r, k)) :
    ∃ m, Tree.EvalC gxCheckT a r m ∧ k + 18 ≤ m ∧ m ≤ 437 * k + 18 := by
  obtain ⟨n, hn⟩ := Tree.gcRunC_of_fxFO gtProg fuel [a] gtChkF r k h
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel) gcProg_vars hn
    (by decide +kernel)
  exact ⟨n + 18, gcCheckT_sim hn, by omega, by omega⟩

/-- **The weighted interpreter predicts the tree's exact cost.** -/
theorem gcCheckT_predict {fuel : Nat} {a r : Tree} {k w : Nat}
    (h : Tree.gcFOW gtProg fuel [a] gtChkF = some (r, k, w)) :
    Tree.EvalC gxCheckT a r (w + 18) :=
  gcCheckT_sim (Tree.gcFOW_sound _ _ _ _ _ _ _ h)

/-- The presentation checker tree, likewise: 18 plus the weight. -/
theorem gcPresT_sim {a r : Tree} {k n : Nat} (h : Tree.gcRunC gtProg [a] gtPresF r k n) :
    Tree.EvalC gxPresT a r (n + 18) :=
  gcEntry_sim (P := gtProg) (f := 30) rfl h

theorem gcPresT_predict {fuel : Nat} {a r : Tree} {k w : Nat}
    (h : Tree.gcFOW gtProg fuel [a] gtPresF = some (r, k, w)) :
    Tree.EvalC gxPresT a r (w + 18) :=
  gcPresT_sim (Tree.gcFOW_sound _ _ _ _ _ _ _ h)

/-- Every run of the presentation checker tree costs 18 plus the weight of the
first-order run, between `k + 18` and `437 k + 18` for `k` first-order steps. -/
theorem gcPresT_cost {a r : Tree} {m : Nat} (h : Tree.EvalC gxPresT a r m) :
    ∃ k n, Tree.gcRunC gtProg [a] gtPresF r k n ∧ m = n + 18 ∧ k + 18 ≤ m ∧ m ≤ 437 * k + 18 := by
  have hrun := (gxPresT_run a r).2 h.eval
  obtain ⟨k, n, hc⟩ := Tree.gcRunC_of_run hrun
  have e := (h.det (gcPresT_sim hc)).2
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel) gcProg_vars hc
    (by decide +kernel)
  exact ⟨k, n, hc, e, by omega, by omega⟩

/-! ## Against the kernel-checked runs -/

/-- The first-order checker accepts `⊢ [] tele` in 28 steps (kernel). -/
theorem gcFO_teleNil :
    Tree.fxFO gtProg 100 [gtEnc Mon.pres (.tele [] []) .teleNil] gtChkF = some (Tree.tt, 28) := by
  decide +kernel

/-- The first-order checker rejects the misapplied axiom in 375 steps (kernel). -/
theorem gcFO_wrong :
    Tree.fxFO gtProg 100
      [gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0])]
      gtChkF = some (Tree.ff, 375) := by
  decide +kernel

/-- **The kernel's two runs of the tree, read through the simulation**: the
first-order run accepting `⊢ [] tele` has 28 steps of total weight 3,641, and
the tree's 3,659 steps are 18 more; the rejection has 375 steps of weight
43,846, and the tree's 43,864 steps are 18 more. Both lie between `k + 18`
and `437 k + 18`. -/
theorem gcCheckT_kernel_runs :
    (∃ n, Tree.gcRunC gtProg [gtEnc Mon.pres (.tele [] []) .teleNil] gtChkF Tree.tt 28 n ∧
      n = 3641) ∧
    (∃ n, Tree.gcRunC gtProg
      [gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
        (axD Mon.pres [Mon.M] 3 [v 0])] gtChkF Tree.ff 375 n ∧ n = 43846) := by
  constructor
  · obtain ⟨n, hn⟩ := Tree.gcRunC_of_fxFO gtProg _ _ _ _ _ gcFO_teleNil
    exact ⟨n, hn, by have := ((gcCheckT_sim hn).det gxCheckT_teleNil_cost).2; omega⟩
  · obtain ⟨n, hn⟩ := Tree.gcRunC_of_fxFO gtProg _ _ _ _ _ gcFO_wrong
    exact ⟨n, hn, by have := ((gcCheckT_sim hn).det gxCheckT_wrong_cost).2; omega⟩

end Gat
end TreeCalculus
