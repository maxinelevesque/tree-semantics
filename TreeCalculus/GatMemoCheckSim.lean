/-
# Compiled first-order programs on disp's count, with and without a cache

`GatCostSim` computes the `EvalC` cost of a compiled first-order program
exactly: a run whose nodes weigh `14 i + 17` (variable `i`), 1, 9, 17 (leaf,
stem, fork), 26, 130, 425 (`case`) and `f + 163` (a call of function `f`)
costs that weight on the compiled tree (`gcSim`). This module carries the
simulation to disp's evaluator, in two forms.

**Disp's count, memo off.** disp's count never exceeds `EvalC`'s
(`gshDisp_of_evalC`), so the checker tree, on a first-order run of `k` steps
and weight `n`, is run by disp within `n + 18 ≤ 437 k + 18` dispatches
(`gmoCheckT_disp`), for every presentation and derivation within
`437 (gcChkB P J d + 100) + 18` (`gmoCheckT_disp_upper`). The lower bound,
in the other direction, is `GatMemoCheckLower`.

**Cut runs.** For the memo, a call should be counted once. `gmoRunC P c O`
is a weighted first-order run with one more rule, `cut`: a call of the
distinguished function `c` on an argument `a` whose result `r` is supplied by
an oracle (`O a r`) costs the evaluation of its argument and `c + 145`, the
price of looking the function up, but not its body. Its simulation
(`gmoSim`) is a run of the compiled tree with optional cache hits
(`gmoCR` of `GatMemoCheck`) in which the call's application, the closure of
`c` applied to `a`, is answered from any cache holding the oracle's answers;
everything else costs exactly `gcSim`'s weights. Node counts (`gmoRunLe`,
with a weakening rule) give weights between 1 and 437 per node, as for the
checker (`gmoRunC_le`).

**The checker.** With `c = 5` (the function `gtChkF`, whose closure is the
checker tree `gxCheckT` itself) and the cache `gmoChkC O` holding the
checker's own answers on the oracle's arguments: a cut run of `gtChkF` on
`a` of `k` nodes gives a run of `gxCheckT a` that costs at most `437 k + 18`
outside the hits (`gmoCheckT_cut`). With `GatMemoCheck`, this is the bound
on one node of the checker with its recursive calls taken from the memo.

* `Expr.gmoEv`, `Expr.gmoEv.ofC`, **`Expr.gmoLam_cost`**   expression runs with optional
                                   hits; a closure costs its body plus bracket abstraction's
                                   static overhead, as `lam_cost`
* `gmoBranch1`, `gmoBranch2`, `gmoEntry`   the compiled pieces that run a sub-expression
* **`gmoRunC`**, **`gmoSim`**      **`P[c]? = some bc → (∀ a r, O a r → C (closure of bc) a r) →
                                   gmoRunC P c O env e r k n →
                                   gmoCR C (comp e) (fork (fxCompile P) (encEnv env)) r n`**
* `gmoRunLe`, `gmoRunLe.toRunC`, `gmoRunLe.ofGc`, `gmoRunC_le`
* `gmoChkC`, **`gmoCheckT_cut`**   **`gmoRunLe gtProg 5 O [a] gtChkF r k →
                                   gmoCR (gmoChkC O) gxCheckT a r (437 k + 18)`**
* **`gmoCheckT_disp`**, `gmoCheckT_disp_upper`   disp's count of the checker tree is at most
                                   18 plus the weight of the first-order run

Not proved here. A lower bound on disp's count (see `GatMemoCheckLower`).
The cut rule covers calls of one function only; that is all the checker
needs. The weights are those of this compiler: a cut call still pays the
lookup of the function in the table (`gcTable`, `c + 127`), which the memo
answers for free after its first occurrence; the bound does not use that.
-/
import TreeCalculus.GatMemoCheck
import TreeCalculus.GatCostFO
import TreeCalculus.GatShareCache

namespace TreeCalculus
namespace Tree
open Expr

namespace Expr
variable {V : Type}

/-- Evaluation of an expression whose applications are runs with optional
cache hits. -/
inductive gmoEv (C : Tree → Tree → Tree → Prop) (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : gmoEv C ρ (Expr.var x) (ρ x) 0
  | const (t) : gmoEv C ρ (Expr.const t) t 0
  | app {e1 e2 a b r n1 n2 n3} : gmoEv C ρ e1 a n1 → gmoEv C ρ e2 b n2 → gmoCR C a b r n3 →
      gmoEv C ρ (Expr.app e1 e2) r (n1 + n2 + n3)

theorem gmoEv.ofC {C : Tree → Tree → Tree → Prop} {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat}
    (h : EvC ρ e r n) : gmoEv C ρ e r n := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 => exact .app ih1 ih2 (gmoCR.ofC h3)

/-- **A closure costs its body plus the static overhead**, with cache hits
allowed inside the body. -/
theorem gmoLam_cost {C : Tree → Tree → Tree → Prop} {ρ : V → Tree} :
    ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    gmoEv C (ext ρ v) e r n → gmoCR C (lam ρ e) v r (n + overhead e) := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      cases h
      exact (gmoCR.s (gmoCR.stem _ _) (gmoCR.leaf _) (gmoCR.k _ _)).cast (by simp [overhead])
    | some x =>
      cases h
      exact (gmoCR.k _ _).cast (by simp [overhead])
  | const a =>
    intro v r n h
    cases h
    exact (gmoCR.k _ _).cast (by simp [overhead])
  | app p q ihp ihq =>
    intro v r n h
    cases h with
    | app h1 h2 h3 =>
      exact (gmoCR.s (ihp h1) (ihq h2) h3).cast (by simp [overhead]; omega)

end Expr

/-! ## The compiled pieces -/

theorem gmoBranch1 {C : Tree → Tree → Tree → Prop} {c s u envT r : Tree} {n : Nat}
    (h : gmoCR C c (fork s (fork u envT)) r n) :
    gmoCR C (branch1 c) u (lam (ext ρ0 u) (.app (.const c) branch1Arg)) 70 ∧
      gmoCR C (lam (ext ρ0 u) (.app (.const c) branch1Arg)) (fork s envT) r (n + 34) := by
  refine ⟨?_, ?_⟩
  · rw [branch1_eq]
    exact gmoCR.ofC ((lam_cost (gcAbs_cost (ext ρ0 u) (.app (.const c) branch1Arg))).cast
      (by simp only [gcAbsCost, overhead, Expr.abs, branch1Arg] <;> omega))
  · exact (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.const c)
      (Expr.gmoEv.ofC (gcBranch1Arg s u envT)) h)).cast
      (by simp only [overhead, branch1Arg] <;> omega)

theorem gmoBranch2 {C : Tree → Tree → Tree → Prop} {c s u v envT r : Tree} {n : Nat}
    (h : gmoCR C c (fork s (fork v (fork u envT))) r n) :
    ∃ m1 m2 k1 k2, gmoCR C (branch2 c) u m1 k1 ∧ gmoCR C m1 v m2 k2 ∧ k1 + k2 = 359 ∧
      gmoCR C m2 (fork s envT) r (n + 40) := by
  rw [branch2_eq]
  refine ⟨_, _, _, _,
    gmoCR.ofC (lam_cost (gcAbs_cost (ext ρ0 u) (abs (.app (.const c) branch2Arg)))),
    gmoCR.ofC (lam_cost (gcAbs_cost (ext (ext ρ0 u) v) (.app (.const c) branch2Arg))), ?_,
    (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.const c)
      (Expr.gmoEv.ofC (gcBranch2Arg s u v envT)) h)).cast
      (by simp only [overhead, branch2Arg] <;> omega)⟩
  simp only [gcAbsCost, overhead, Expr.abs, branch2Arg] <;> omega

/-- Entering a function body: 18 steps besides the body's run. -/
theorem gmoEntry {C : Tree → Tree → Tree → Prop} {x a r : Tree} {body : FO} {m : Nat}
    (h : gmoCR C (comp body) (fork x (fork a leaf)) r m) :
    gmoCR C (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r (m + 18) :=
  (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.ofC (gcBodyArg x a)) h)).cast
    (by simp only [overhead, bodyArg] <;> omega)

/-! ## Cut runs -/

/-- **A weighted first-order run with cut calls**: `gcRunC`'s rules and
weights, and a call of the function `c` on an argument whose result the
oracle `O` supplies costs its argument and `c + 145`, not its body. -/
inductive gmoRunC (P : List FO) (c : Nat) (O : Tree → Tree → Prop) :
    List Tree → FO → Tree → Nat → Nat → Prop where
  | var {env i t} : env[i]? = some t → gmoRunC P c O env (.var i) t 1 (14 * i + 17)
  | leaf {env} : gmoRunC P c O env .leaf Tree.leaf 1 1
  | stem {env e t k n} : gmoRunC P c O env e t k n →
      gmoRunC P c O env (.stem e) (Tree.stem t) (k + 1) (n + 9)
  | fork {env e1 e2 t1 t2 k1 k2 n1 n2} : gmoRunC P c O env e1 t1 k1 n1 →
      gmoRunC P c O env e2 t2 k2 n2 →
      gmoRunC P c O env (.fork e1 e2) (Tree.fork t1 t2) (k1 + k2 + 1) (n1 + n2 + 17)
  | caseLeaf {env e e0 e1 e2 r k k' n n'} : gmoRunC P c O env e Tree.leaf k n →
      gmoRunC P c O env e0 r k' n' → gmoRunC P c O env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 26)
  | caseStem {env e e0 e1 e2 u r k k' n n'} : gmoRunC P c O env e (Tree.stem u) k n →
      gmoRunC P c O (u :: env) e1 r k' n' →
      gmoRunC P c O env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 130)
  | caseFork {env e e0 e1 e2 u v r k k' n n'} : gmoRunC P c O env e (Tree.fork u v) k n →
      gmoRunC P c O (v :: u :: env) e2 r k' n' →
      gmoRunC P c O env (.case e e0 e1 e2) r (k + k' + 1) (n + n' + 425)
  | call {env f e a body r k k' n n'} : gmoRunC P c O env e a k n → P[f]? = some body →
      gmoRunC P c O [a] body r k' n' →
      gmoRunC P c O env (.call f e) r (k + k' + 1) (n + n' + f + 163)
  | cut {env e a r k n} : gmoRunC P c O env e a k n → O a r →
      gmoRunC P c O env (.call c e) r (k + 1) (n + c + 145)

/-- **Simulation of cut runs.** The compiled expression costs the weight of
the cut run, the cut calls being answered by the cache. -/
theorem gmoSim {P : List FO} {c : Nat} {O : Tree → Tree → Prop} {C : Tree → Tree → Tree → Prop}
    {bc : FO} (hc : P[c]? = some bc)
    (hO : ∀ a r, O a r → C (lam (ext ρ0 (fxCompile P)) (.app (.const (comp bc)) bodyArg)) a r)
    {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gmoRunC P c O env e r k n) : gmoCR C (comp e) (fork (fxCompile P) (encEnv env)) r n := by
  induction h with
  | var hv => exact gmoCR.ofC (gcSim (.var hv))
  | leaf => exact gmoCR.k _ _
  | stem _ ih =>
    exact (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.const _)
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih)
      (gmoCR.leaf _))).cast (by simp only [overhead] <;> omega)
  | fork _ _ ih1 ih2 =>
    exact (Expr.gmoLam_cost (Expr.gmoEv.app
      (Expr.gmoEv.app (Expr.gmoEv.const _)
        (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih1) (gmoCR.leaf _))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih2) (gmoCR.stem _ _))).cast
      (by simp only [overhead] <;> omega)
  | caseLeaf _ _ ih ih0 =>
    exact (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.app (Expr.gmoEv.ofC (gcTri _ _ _ _))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih) (gmoCR.tleaf _ _ _))
      (Expr.gmoEv.var none) ih0)).cast
      (by simp only [overhead, tri] <;> omega)
  | caseStem _ _ ih ih1 =>
    obtain ⟨hb1, hb2⟩ := gmoBranch1 ih1
    exact (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.app (Expr.gmoEv.ofC (gcTri _ _ _ _))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih) (gmoCR.tstem hb1))
      (Expr.gmoEv.var none) hb2)).cast
      (by simp only [overhead, tri] <;> omega)
  | caseFork _ _ ih ih2 =>
    obtain ⟨m1, m2, k1, k2, h1, h2, hk, h3⟩ := gmoBranch2 ih2
    exact (Expr.gmoLam_cost (Expr.gmoEv.app (Expr.gmoEv.app (Expr.gmoEv.ofC (gcTri _ _ _ _))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih) (gmoCR.tfork h1 h2))
      (Expr.gmoEv.var none) h3)).cast
      (by simp only [overhead, tri] <;> omega)
  | call _ hP _ ih ihb =>
    exact (Expr.gmoLam_cost (Expr.gmoEv.app
      (Expr.gmoEv.app (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none)
        (gmoCR.ofC (gcFst _ _))) (Expr.gmoEv.const _) (gmoCR.ofC (gcTable _ hP)))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih) (gmoEntry ihb))).cast
      (by simp only [overhead] <;> omega)
  | cut _ ho ih =>
    exact (Expr.gmoLam_cost (Expr.gmoEv.app
      (Expr.gmoEv.app (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none)
        (gmoCR.ofC (gcFst _ _))) (Expr.gmoEv.const _) (gmoCR.ofC (gcTable _ hc)))
      (Expr.gmoEv.app (Expr.gmoEv.const _) (Expr.gmoEv.var none) ih)
      (gmoCR.hit (n := 0) (hO _ _ ho)))).cast
      (by simp only [overhead] <;> omega)

/-- **A cut run in at most `k` steps.** -/
inductive gmoRunLe (P : List FO) (c : Nat) (O : Tree → Tree → Prop) :
    List Tree → FO → Tree → Nat → Prop where
  | var {env i t} : env[i]? = some t → gmoRunLe P c O env (.var i) t 1
  | leaf {env} : gmoRunLe P c O env .leaf Tree.leaf 1
  | stem {env e t k} : gmoRunLe P c O env e t k → gmoRunLe P c O env (.stem e) (Tree.stem t) (k + 1)
  | fork {env e1 e2 t1 t2 k1 k2} : gmoRunLe P c O env e1 t1 k1 → gmoRunLe P c O env e2 t2 k2 →
      gmoRunLe P c O env (.fork e1 e2) (Tree.fork t1 t2) (k1 + k2 + 1)
  | caseLeaf {env e e0 e1 e2 r k k'} : gmoRunLe P c O env e Tree.leaf k →
      gmoRunLe P c O env e0 r k' → gmoRunLe P c O env (.case e e0 e1 e2) r (k + k' + 1)
  | caseStem {env e e0 e1 e2 u r k k'} : gmoRunLe P c O env e (Tree.stem u) k →
      gmoRunLe P c O (u :: env) e1 r k' → gmoRunLe P c O env (.case e e0 e1 e2) r (k + k' + 1)
  | caseFork {env e e0 e1 e2 u v r k k'} : gmoRunLe P c O env e (Tree.fork u v) k →
      gmoRunLe P c O (v :: u :: env) e2 r k' →
      gmoRunLe P c O env (.case e e0 e1 e2) r (k + k' + 1)
  | call {env f e a body r k k'} : gmoRunLe P c O env e a k → P[f]? = some body →
      gmoRunLe P c O [a] body r k' → gmoRunLe P c O env (.call f e) r (k + k' + 1)
  | cut {env e a r k} : gmoRunLe P c O env e a k → O a r →
      gmoRunLe P c O env (.call c e) r (k + 1)
  | weaken {env e r k k'} : gmoRunLe P c O env e r k → k ≤ k' → gmoRunLe P c O env e r k'

theorem gmoRunLe.toRunC {P : List FO} {c : Nat} {O : Tree → Tree → Prop} {env : List Tree}
    {e : FO} {r : Tree} {k : Nat} (h : gmoRunLe P c O env e r k) :
    ∃ k' n, gmoRunC P c O env e r k' n ∧ k' ≤ k := by
  induction h with
  | var hv => exact ⟨_, _, .var hv, Nat.le_refl _⟩
  | leaf => exact ⟨_, _, .leaf, Nat.le_refl _⟩
  | stem _ ih =>
    obtain ⟨k', n, h, hk⟩ := ih
    exact ⟨_, _, .stem h, by omega⟩
  | fork _ _ ih1 ih2 =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih1
    obtain ⟨k2, n2, h2, hk2⟩ := ih2
    exact ⟨_, _, .fork h1 h2, by omega⟩
  | caseLeaf _ _ ih ih0 =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih
    obtain ⟨k2, n2, h2, hk2⟩ := ih0
    exact ⟨_, _, .caseLeaf h1 h2, by omega⟩
  | caseStem _ _ ih ih1 =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih
    obtain ⟨k2, n2, h2, hk2⟩ := ih1
    exact ⟨_, _, .caseStem h1 h2, by omega⟩
  | caseFork _ _ ih ih2 =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih
    obtain ⟨k2, n2, h2, hk2⟩ := ih2
    exact ⟨_, _, .caseFork h1 h2, by omega⟩
  | call _ hP _ ih ihb =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih
    obtain ⟨k2, n2, h2, hk2⟩ := ihb
    exact ⟨_, _, .call h1 hP h2, by omega⟩
  | cut _ ho ih =>
    obtain ⟨k1, n1, h1, hk1⟩ := ih
    exact ⟨_, _, .cut h1 ho, by omega⟩
  | weaken _ hk ih =>
    obtain ⟨k', n, h, hk'⟩ := ih
    exact ⟨k', n, h, by omega⟩

/-- A run with a step bound is a cut run with that bound (it cuts nothing). -/
theorem gmoRunLe.ofGc {P : List FO} {c : Nat} {O : Tree → Tree → Prop} {env : List Tree}
    {e : FO} {r : Tree} {k : Nat} (h : gcRunLe P env e r k) : gmoRunLe P c O env e r k := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih hP ihb
  | weaken _ hk ih => exact .weaken ih hk

/-- **Each step of a cut run costs between 1 and `W` tree steps**, as
`gcRunC_le`, with `c + 145 ≤ W` for the cut calls. -/
theorem gmoRunC_le {P : List FO} {c : Nat} {O : Tree → Tree → Prop} {V W : Nat} (hW : 425 ≤ W)
    (hV : 14 * V + 17 ≤ W) (hL : P.length + 162 ≤ W) (hc : c + 145 ≤ W)
    (hP : ∀ (f : Nat) (body : FO), P[f]? = some body → gcVarsLe V body = true)
    {env : List Tree} {e : FO} {r : Tree} {k n : Nat} (h : gmoRunC P c O env e r k n) :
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
  | cut _ _ ih =>
    intro he
    simp only [gcVarsLe] at he
    have := ih he
    simp only [Nat.mul_add, Nat.mul_one]
    omega

end Tree

namespace Gat
open Examples

/-! ## The checker tree -/

/-- The cache of the checker's own answers on the oracle's arguments. -/
def gmoChkC (O : Tree → Tree → Prop) : Tree → Tree → Tree → Prop :=
  fun x a r => x = gxCheckT ∧ O a r

/-- **One node of the checker, its recursive calls cut**: a cut run of
`gtChkF` of `k` steps is a run of the checker tree that costs at most
`437 k + 18` outside the hits on the checker's own answers. -/
theorem gmoCheckT_cut {O : Tree → Tree → Prop} {a r : Tree} {k : Nat}
    (h : Tree.gmoRunLe gtProg 5 O [a] gtChkF r k) :
    Tree.gmoCR (gmoChkC O) gxCheckT a r (437 * k + 18) := by
  obtain ⟨k', n, hc, hk⟩ := h.toRunC
  have hb := Tree.gmoRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel)
    (by omega) gcProg_vars hc (by decide +kernel)
  have hs := Tree.gmoSim (C := gmoChkC O) (bc := gtChkF) rfl
    (fun a r ho => ⟨gcCheckT_eq.symm, ho⟩) hc
  rw [gcCheckT_eq]
  exact .weaken (Tree.gmoEntry hs) (by omega)

/-- **Disp's count of the checker tree, memo off, from the first-order run**:
at most 18 plus the run's weight, so at most `437 k + 18` for `k` first-order
steps. -/
theorem gmoCheckT_disp {a r : Tree} {k n : Nat} (h : Tree.gcRunC gtProg [a] gtChkF r k n) :
    ∃ m, Tree.EvalDisp gxCheckT a r m ∧ m ≤ n + 18 ∧ m ≤ 437 * k + 18 := by
  obtain ⟨m, hm, hd⟩ := gshDisp_of_evalC (gcCheckT_sim h)
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel)
    gcProg_vars h (by decide +kernel)
  exact ⟨m, hd, hm, by omega⟩

/-- For every presentation, judgement and derivation, disp's count of the
checker tree (memo off) is at most `437 (gcChkB P J d + 100) + 18`. -/
theorem gmoCheckT_disp_upper (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ m, Tree.EvalDisp gxCheckT (gtEnc P J d) (gtBool (check P J d)) m ∧
      m ≤ 437 * (gcChkB P J d + 100) + 18 := by
  obtain ⟨m, hc, hm⟩ := gcCheckT_upper P J d
  obtain ⟨m', hm', hd⟩ := gshDisp_of_evalC hc
  exact ⟨m', hd, by omega⟩

end Gat
end TreeCalculus
