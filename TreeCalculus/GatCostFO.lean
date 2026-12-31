/-
# An upper bound on the cost of the checker tree

`GatCostSim` shows that `gxCheckT` costs 18 plus the weight of the
first-order run of `gtChkF`, between 1 and 437 tree steps per first-order
step. Here the first-order steps are bounded, by following `gtChk_run` of
`GatTree` with step counts, and the two bounds combine into an explicit upper
bound on the cost of the tree.

**Runs with a step bound.** `gcRunLe P env e r k` is a `Run` with at most `k`
nodes (a weakening rule makes it an upper bound), and gives a `gcRunC` with at
most `k` nodes (`gcRunLe.toRunC`). The tactic `gc_step` builds such runs as
`gt_step` builds runs, leaving the counts to unification, and `gc_run` checks
the count with `omega`; the proofs of the rules are `GatTree`'s, with
`gc_run` for `repeat gt_step`.

**The helpers are linear.** Equality of trees takes at most 40 steps per node
of its second argument (`gcEq_cost`), lookup of entry `k` at most `40 (k + 1)`
(`gcNth_cost`), append at most 40 per node of the first list (`gcApp_cost`),
substitution at most 40 per node of the term substituted into (`gcSubst_cost`,
`gcSubstS_cost`): the values substituted are shared, not copied.

**The checker.** At a node with goal `J` and derivation `d`, the handler of
the rule does at most 500 steps besides its helper calls and the calls on the
subderivations, and the arguments of its helpers are parts of `J`, of the
data recorded at the node, or of a declaration of `P`. So a node costs at most

  `gcLoc P J d = 500 + 40 (|J| + gcMaxDecl P + gcNodeSz d)`,

where `|J|` is the size of the code of `J`, `gcMaxDecl P` that of the largest
declaration and `gcNodeSz d` that of the node's data (a sort, a term, an index
and a substitution). `gcChkB P J d` is the sum of `gcLoc` over the nodes of
`d`, each with the goal `check` gives it: it follows `check`'s recursion.
Then the first-order checker runs within `gcChkB P J d + 100` steps
(`gcChk_cost`), and the tree (`gcCheckT_upper`):

  `∃ m, EvalC gxCheckT (gtEnc P J d) (gtBool (check P J d)) m ∧ m ≤ 437 (gcChkB P J d + 100) + 18`.

The bound is linear in the total size of the goals at the nodes: `gcChkB`
sums `gcLoc` over every node of `d`, including nodes the checker skips after
an earlier rejection, each with the goal `check` would give it. On the examples it is above the measured costs by
a factor of 200 to 550 (`GatCostDemo`).

* `gcSz`, `gcSz_num`, `gcSz_get`, **`gcRunLe`**, `gcRunLe.toRunC`, `gc_and`, `gc_and_false`,
  `gcCall`, `gc_step`, `gc_arith`, `gc_run`
* **`gcEq_cost`**, `gcNth_cost`, `gcApp_cost`, **`gcSubst_cost`**, `gcSubstL_cost`,
  `gcSubstS_cost`, `gcEqTm_cost`, `gcEqSrt_cost`, `gcEqNat_cost`, `gcNthP_cost`, `gcNthC_cost`
* `gcMaxDecl`, `gcDecl_le`, `gcNodeSz`, **`gcLoc`**, **`gcChkB`**, `gcIH`
* `gcTeleNil_cost`, …, `gcArgsEqCons_cost`   one per rule, as in `GatTree`
* **`gcChk_cost`**                 **`gcRunLe gtProg [gtEnc P J d] gtChkF (gtBool (check P J d))
                                  (gcChkB P J d + 100)`**
* **`gcCheckT_upper`**

Not proved here. A bound in the sizes of `P`, `J` and `d` alone (proved
later for linear presentations, cubic, in `GatCostSizePoly`). The goals
at the nodes are not part of the input: `check` builds them by appending to
contexts, taking subterms, and substituting into the sorts of argument
contexts (`argsCons`, `argsEqCons`). A sort built by substitution can be taken
apart by `sortCong` and its arguments substituted again; in a well-formed
presentation each round lowers the sort symbol, so the nesting is at most the
number of sort symbols, but `check` does not ask the presentation to be well
formed, and nothing here bounds the sizes of the goals by the sizes of the
input. Linearity in the goal sizes is a reading of the definition of `gcChkB`,
not a separate theorem. The constants are generous, not optimal.
-/
import TreeCalculus.GatCostSim

namespace TreeCalculus
namespace Tree

/-- The size of a tree: its number of nodes. -/
def gcSz : Tree → Nat
  | leaf => 1
  | stem t => gcSz t + 1
  | fork a b => gcSz a + gcSz b + 1

theorem gcSz_num : ∀ n : Nat, gcSz (num n) = n + 1
  | 0 => rfl
  | n + 1 => by simp only [num, gcSz, gcSz_num n]

/-- An entry of a list weighs at most its code. -/
theorem gcSz_get {α : Type} (f : α → Tree) : ∀ (l : List α) (k : Nat) (x : α), l[k]? = some x →
    gcSz (f x) ≤ gcSz (encEnv (l.map f))
  | [], _, _, h => by simp at h
  | y :: l, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.map_cons, encEnv, gcSz]
    omega
  | y :: l, k + 1, x, h => by
    have := gcSz_get f l k x (by simpa using h)
    simp only [List.map_cons, encEnv, gcSz]
    omega

/-- **A run in at most `k` steps** (nodes of the `Run` derivation). -/
inductive gcRunLe (P : List FO) : List Tree → FO → Tree → Nat → Prop where
  | var {env i t} : env[i]? = some t → gcRunLe P env (.var i) t 1
  | leaf {env} : gcRunLe P env .leaf Tree.leaf 1
  | stem {env e t k} : gcRunLe P env e t k → gcRunLe P env (.stem e) (Tree.stem t) (k + 1)
  | fork {env e1 e2 t1 t2 k1 k2} : gcRunLe P env e1 t1 k1 → gcRunLe P env e2 t2 k2 →
      gcRunLe P env (.fork e1 e2) (Tree.fork t1 t2) (k1 + k2 + 1)
  | caseLeaf {env e e0 e1 e2 r k k'} : gcRunLe P env e Tree.leaf k → gcRunLe P env e0 r k' →
      gcRunLe P env (.case e e0 e1 e2) r (k + k' + 1)
  | caseStem {env e e0 e1 e2 u r k k'} : gcRunLe P env e (Tree.stem u) k →
      gcRunLe P (u :: env) e1 r k' → gcRunLe P env (.case e e0 e1 e2) r (k + k' + 1)
  | caseFork {env e e0 e1 e2 u v r k k'} : gcRunLe P env e (Tree.fork u v) k →
      gcRunLe P (v :: u :: env) e2 r k' → gcRunLe P env (.case e e0 e1 e2) r (k + k' + 1)
  | call {env f e a body r k k'} : gcRunLe P env e a k → P[f]? = some body →
      gcRunLe P [a] body r k' → gcRunLe P env (.call f e) r (k + k' + 1)
  | weaken {env e r k k'} : gcRunLe P env e r k → k ≤ k' → gcRunLe P env e r k'

/-- A run in at most `k` steps is a run with at most `k` nodes. -/
theorem gcRunLe.toRunC {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k : Nat}
    (h : gcRunLe P env e r k) : ∃ k' n, gcRunC P env e r k' n ∧ k' ≤ k := by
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
  | weaken _ hk ih =>
    obtain ⟨k', n, h, hk'⟩ := ih
    exact ⟨k', n, h, by omega⟩

end Tree

namespace Gat
open Examples

/-! ## Building runs with a step bound -/

theorem gc_and {Q : List Tree.FO} {env : List Tree} {e1 e2 : Tree.FO} {b1 b2 : Bool} {k1 k2 : Nat}
    (h1 : Tree.gcRunLe Q env e1 (gtBool b1) k1)
    (h2 : b1 = true → Tree.gcRunLe Q (.leaf :: env) e2 (gtBool b2) k2) :
    Tree.gcRunLe Q env (.case e1 .leaf e2 .leaf) (gtBool (b1 && b2)) (k1 + k2 + 2) := by
  cases b1
  · exact .weaken (.caseLeaf h1 .leaf) (by omega)
  · exact .weaken (.caseStem h1 (h2 rfl)) (by omega)

theorem gc_and_false {Q : List Tree.FO} {env : List Tree} {e1 e2 : Tree.FO} {k1 : Nat}
    (h1 : Tree.gcRunLe Q env e1 (gtBool false) k1) :
    Tree.gcRunLe Q env (.case e1 .leaf e2 .leaf) (gtBool false) (k1 + 1 + 1) :=
  .caseLeaf h1 .leaf

/-- A call, with its premises in the order the tactic below solves them. -/
theorem gcCall {Q : List Tree.FO} {env : List Tree} {f : Nat} {e body : Tree.FO} {a r : Tree}
    {k k' : Nat} (hP : Q[f]? = some body) (hb : Tree.gcRunLe Q [a] body r k')
    (he : Tree.gcRunLe Q env e a k) : Tree.gcRunLe Q env (.call f e) r (k + k' + 1) :=
  .call he hP hb

/-- One step of a run, as `gt_step` of `GatTree`. Step counts are left to
unification: `apply` puts them after the runs that determine them. -/
syntax "gc_step" : tactic
macro_rules
  | `(tactic| gc_step) => `(tactic| first
    | exact Tree.gcRunLe.var rfl
    | exact Tree.gcRunLe.leaf
    | (apply Tree.gcRunLe.caseLeaf; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseStem; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseFork; exact Tree.gcRunLe.var rfl)
    | apply Tree.gcRunLe.stem
    | apply Tree.gcRunLe.fork
    | (apply Tree.gcRunLe.caseLeaf; apply gcCall; exact rfl; assumption)
    | (apply Tree.gcRunLe.caseStem; apply gcCall; exact rfl; assumption)
    | (apply Tree.gcRunLe.caseFork; apply gcCall; exact rfl; assumption)
    | apply gc_and
    | apply gc_and_false
    | (apply gcCall; exact rfl; assumption)
    | intro _)

/-- The largest declaration of a presentation (size of its code). -/
def gcMaxDecl (P : Pres) : Nat := (P.map fun D => Tree.gcSz (gtDecl D)).foldr max 0

theorem gcDecl_le : ∀ {P : Pres} {k : Nat} {D : Decl}, P[k]? = some D →
    Tree.gcSz (gtDecl D) ≤ gcMaxDecl P
  | [], _, _, h => by simp at h
  | D' :: P, 0, D, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [gcMaxDecl, List.map_cons, List.foldr_cons]
    exact Nat.le_max_left _ _
  | D' :: P, k + 1, D, h => by
    have := gcDecl_le (P := P) (k := k) (by simpa using h)
    simp only [gcMaxDecl, List.map_cons, List.foldr_cons] at this ⊢
    exact Nat.le_trans this (Nat.le_max_right _ _)

/-- The data a derivation node records besides its subderivations (a sort,
a term, an index and a substitution), as the size of its code. -/
def gcNodeSz : Deriv → Nat
  | .conv A _ _ => Tree.gcSz (gtSrt A)
  | .trans u _ _ => Tree.gcSz (gtTm u)
  | .convEq A _ _ => Tree.gcSz (gtSrt A)
  | .ax k σ _ => k + 1 + Tree.gcSz (gtTms σ)
  | .sortTrans B _ _ => Tree.gcSz (gtSrt B)
  | .sortAx k σ _ => k + 1 + Tree.gcSz (gtTms σ)
  | _ => 0

/-- **The local cost of a node**: 500 steps, and 40 per node of the codes of
its judgement, of the largest declaration of the presentation, and of the data
of the derivation node. -/
def gcLoc (P : Pres) (J : Judgement) (d : Deriv) : Nat :=
  500 + 40 * (Tree.gcSz (gtJ J) + gcMaxDecl P + gcNodeSz d)

/-- Arithmetic closing a step bound. -/
syntax "gc_arith" : tactic
macro_rules
  | `(tactic| gc_arith) => `(tactic| first
    | omega
    | ((simp only [gcLoc, gcNodeSz, gtJ, gtDeriv, gtSrt, gtCtx, gtTm, gtTms, gtDecl, Tree.gcSz,
        Tree.gcSz_num, List.map_cons, List.map_nil, Tree.encEnv] at *) <;> omega))

/-- Build a run, then check its step count. -/
syntax "gc_run" : tactic
macro_rules
  | `(tactic| gc_run) => `(tactic| exact Tree.gcRunLe.weaken (by repeat gc_step) (by gc_arith))

/-! ## The helper functions -/

/-- Equality of trees costs at most 40 steps per node of the second tree. -/
theorem gcEq_cost : ∀ a b : Tree,
    Tree.gcRunLe gtProg [.fork a b] gtEqF (gtBool (decide (a = b))) (40 * Tree.gcSz b)
  | .leaf, .leaf => by gc_run
  | .leaf, .stem _ => by gc_run
  | .leaf, .fork _ _ => by gc_run
  | .stem _, .leaf => by gc_run
  | .stem a, .stem b => by
    have ih := gcEq_cost a b
    simp only [Tree.stem.injEq]
    gc_run
  | .stem _, .fork _ _ => by gc_run
  | .fork _ _, .leaf => by gc_run
  | .fork _ _, .stem _ => by gc_run
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gcEq_cost a1 b1
    have ih2 := gcEq_cost a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    gc_run

/-- Lookup of entry `k` costs at most `40 (k + 1)` steps. -/
theorem gcNth_cost {α : Type} (f : α → Tree) :
    ∀ (l : List α) (k : Nat) (o : Option α), l[k]? = o →
    Tree.gcRunLe gtProg [.fork (Tree.num k) (Tree.encEnv (l.map f))] gtNthF (gtOpt f o)
      (40 * Tree.gcSz (Tree.num k))
  | [], k, o, h => by
    simp only [List.getElem?_nil] at h
    subst h
    gc_run
  | x :: l, 0, o, h => by
    simp only [List.getElem?_cons_zero] at h
    subst h
    gc_run
  | x :: l, k + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := gcNth_cost f l k o h
    gc_run

/-- Appending costs at most 40 steps per node of the first list. -/
theorem gcApp_cost {α : Type} (f : α → Tree) : ∀ (l1 l2 : List α),
    Tree.gcRunLe gtProg [.fork (Tree.encEnv (l1.map f)) (Tree.encEnv (l2.map f))] gtAppF
      (Tree.encEnv ((l1 ++ l2).map f)) (40 * Tree.gcSz (Tree.encEnv (l1.map f)))
  | [], l2 => by gc_run
  | x :: l1, l2 => by
    have ih := gcApp_cost f l1 l2
    gc_run

mutual
/-- Substitution costs at most 40 steps per node of the term. -/
theorem gcSubst_cost (σ : List Tm) : ∀ t : Tm,
    Tree.gcRunLe gtProg [.fork (gtTms σ) (gtTm t)] gtSubstF (gtTm (t.subst σ)) (40 * Tree.gcSz (gtTm t))
  | .var i => by
    have hn := gcNth_cost gtTm σ i σ[i]? rfl
    rw [← gtTms_encEnv] at hn
    cases h : σ[i]? with
    | none =>
      rw [h] at hn
      have e : (Tm.var i).subst σ = .var i := by simp [List.getD_eq_getElem?_getD, h]
      rw [e]
      gc_run
    | some u =>
      rw [h] at hn
      have e : (Tm.var i).subst σ = u := by simp [List.getD_eq_getElem?_getD, h]
      rw [e]
      gc_run
  | .op f ts => by
    have ih := gcSubstL_cost σ ts
    have e : (Tm.op f ts).subst σ = .op f (Tm.substL σ ts) := by simp only [Tm.subst]
    rw [e]
    gc_run
theorem gcSubstL_cost (σ : List Tm) : ∀ ts : List Tm,
    Tree.gcRunLe gtProg [.fork (gtTms σ) (gtTms ts)] gtSubstLF (gtTms (Tm.substL σ ts))
      (40 * Tree.gcSz (gtTms ts))
  | [] => by
    have e : Tm.substL σ [] = [] := by simp only [Tm.substL]
    rw [e]
    gc_run
  | t :: ts => by
    have ih1 := gcSubst_cost σ t
    have ih2 := gcSubstL_cost σ ts
    have e : Tm.substL σ (t :: ts) = t.subst σ :: Tm.substL σ ts := by simp only [Tm.substL]
    rw [e]
    gc_run
end

theorem gcSubstS_cost (σ : List Tm) (A : Srt) :
    Tree.gcRunLe gtProg [.fork (gtTms σ) (gtSrt A)] gtSubstF (gtSrt (A.subst σ))
      (40 * Tree.gcSz (gtSrt A)) := by
  have h := gcSubst_cost σ (.op A.sym A.args)
  have e : (Tm.op A.sym A.args).subst σ = .op A.sym (Tm.substL σ A.args) := by
    simp only [Tm.subst]
  rw [e] at h
  exact h

theorem gcEqTm_cost (a b : Tm) :
    Tree.gcRunLe gtProg [.fork (gtTm a) (gtTm b)] gtEqF (gtBool (a.beq b)) (40 * Tree.gcSz (gtTm b)) := by
  have h := gcEq_cost (gtTm a) (gtTm b)
  have e : decide (gtTm a = gtTm b) = a.beq b := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Tm.beq_iff, gtTm_eq]
  rwa [e] at h

theorem gcEqSrt_cost (A B : Srt) :
    Tree.gcRunLe gtProg [.fork (gtSrt A) (gtSrt B)] gtEqF (gtBool (A.beq B)) (40 * Tree.gcSz (gtSrt B)) := by
  have h := gcEq_cost (gtSrt A) (gtSrt B)
  have e : decide (gtSrt A = gtSrt B) = A.beq B := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Srt.beq_iff, gtSrt_eq]
  rwa [e] at h

theorem gcEqNat_cost (m n : Nat) :
    Tree.gcRunLe gtProg [.fork (Tree.num m) (Tree.num n)] gtEqF (gtBool (m == n))
      (40 * Tree.gcSz (Tree.num n)) := by
  have h := gcEq_cost (Tree.num m) (Tree.num n)
  have e : decide (Tree.num m = Tree.num n) = (m == n) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, gt_num_eq]
  rwa [e] at h

theorem gcNthP_cost (P : Pres) (k : Nat) (o : Option Decl) (h : P[k]? = o) :
    Tree.gcRunLe gtProg [.fork (Tree.num k) (gtPres P)] gtNthF (gtOpt gtDecl o)
      (40 * Tree.gcSz (Tree.num k)) :=
  gcNth_cost gtDecl P k o h

theorem gcNthC_cost (Γ : Ctx) (i : Nat) (o : Option Srt) (h : Γ[i]? = o) :
    Tree.gcRunLe gtProg [.fork (Tree.num i) (gtCtx Γ)] gtNthF (gtOpt gtSrt o)
      (40 * Tree.gcSz (Tree.num i)) :=
  gcNth_cost gtSrt Γ i o h

theorem gcPres_get {P : Pres} {k : Nat} {D : Decl} (h : P[k]? = some D) :
    Tree.gcSz (gtDecl D) ≤ Tree.gcSz (gtPres P) :=
  Tree.gcSz_get gtDecl P k D h

/-! ## The checker -/

/-- **The step bound of the checker**, by recursion on the derivation as
`check` goes: `gcLoc` at every node, the children with the judgements `check`
gives them. -/
def gcChkB (P : Pres) (J : Judgement) : Deriv → Nat
  | .teleNil => gcLoc P J .teleNil
  | .teleCons dA dΔ => gcLoc P J (.teleCons dA dΔ) + match J with
    | .tele Γ (A :: Δ) => gcChkB P (.sort Γ A) dA + gcChkB P (.tele (Γ ++ [A]) Δ) dΔ
    | _ => 0
  | .sortSym dσ => gcLoc P J (.sortSym dσ) + match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => gcChkB P (.args Γ σ σ Δ) dσ
      | _ => 0
    | _ => 0
  | .var dΓ => gcLoc P J (.var dΓ) + match J with
    | .tm Γ (.var _) _ => gcChkB P (.ctx Γ) dΓ
    | _ => 0
  | .op dσ => gcLoc P J (.op dσ) + match J with
    | .tm Γ (.op f σ) _ => match P[f]? with
      | some (.op Δ _) => gcChkB P (.args Γ σ σ Δ) dσ
      | _ => 0
    | _ => 0
  | .conv A dt dAB => gcLoc P J (.conv A dt dAB) + match J with
    | .tm Γ t B => gcChkB P (.tm Γ t A) dt + gcChkB P (.sortEq Γ A B) dAB
    | _ => 0
  | .refl dt => gcLoc P J (.refl dt) + match J with
    | .tmEq Γ t _ A => gcChkB P (.tm Γ t A) dt
    | _ => 0
  | .symm d => gcLoc P J (.symm d) + match J with
    | .tmEq Γ t u A => gcChkB P (.tmEq Γ u t A) d
    | _ => 0
  | .trans u d1 d2 => gcLoc P J (.trans u d1 d2) + match J with
    | .tmEq Γ t v A => gcChkB P (.tmEq Γ t u A) d1 + gcChkB P (.tmEq Γ u v A) d2
    | _ => 0
  | .convEq A d dAB => gcLoc P J (.convEq A d dAB) + match J with
    | .tmEq Γ t u B => gcChkB P (.tmEq Γ t u A) d + gcChkB P (.sortEq Γ A B) dAB
    | _ => 0
  | .opCong d => gcLoc P J (.opCong d) + match J with
    | .tmEq Γ (.op f σ) (.op _ τ) _ => match P[f]? with
      | some (.op Δ _) => gcChkB P (.argsEq Γ σ σ τ Δ) d
      | _ => 0
    | _ => 0
  | .ax k σ dσ => gcLoc P J (.ax k σ dσ) + match J with
    | .tmEq Γ _ _ _ => match P[k]? with
      | some (.ax Δ _ _ _) => gcChkB P (.args Γ σ σ Δ) dσ
      | _ => 0
    | _ => 0
  | .sortRefl d => gcLoc P J (.sortRefl d) + match J with
    | .sortEq Γ A _ => gcChkB P (.sort Γ A) d
    | _ => 0
  | .sortSymm d => gcLoc P J (.sortSymm d) + match J with
    | .sortEq Γ A B => gcChkB P (.sortEq Γ B A) d
    | _ => 0
  | .sortTrans B d1 d2 => gcLoc P J (.sortTrans B d1 d2) + match J with
    | .sortEq Γ A C => gcChkB P (.sortEq Γ A B) d1 + gcChkB P (.sortEq Γ B C) d2
    | _ => 0
  | .sortCong d => gcLoc P J (.sortCong d) + match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨_, τ⟩ => match P[S]? with
      | some (.sort Δ) => gcChkB P (.argsEq Γ σ σ τ Δ) d
      | _ => 0
    | _ => 0
  | .sortAx k σ dσ => gcLoc P J (.sortAx k σ dσ) + match J with
    | .sortEq Γ _ _ => match P[k]? with
      | some (.sortAx Δ _ _) => gcChkB P (.args Γ σ σ Δ) dσ
      | _ => 0
    | _ => 0
  | .argsNil dΓ => gcLoc P J (.argsNil dΓ) + match J with
    | .args Γ _ [] [] => gcChkB P (.ctx Γ) dΓ
    | _ => 0
  | .argsCons d ds => gcLoc P J (.argsCons d ds) + match J with
    | .args Γ σ (t :: ts) (A :: Δ) =>
      gcChkB P (.tm Γ t (A.subst σ)) d + gcChkB P (.args Γ σ ts Δ) ds
    | _ => 0
  | .argsEqNil dΓ => gcLoc P J (.argsEqNil dΓ) + match J with
    | .argsEq Γ _ [] [] [] => gcChkB P (.ctx Γ) dΓ
    | _ => 0
  | .argsEqCons d ds => gcLoc P J (.argsEqCons d ds) + match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      gcChkB P (.tmEq Γ s t (A.subst σ)) d + gcChkB P (.argsEq Γ σ ss ts Δ) ds
    | _ => 0

/-- What the checker costs on a derivation, for every goal. -/
def gcIH (P : Pres) (d : Deriv) : Prop :=
  ∀ J, Tree.gcRunLe gtProg [gtEnc P J d] gtChkF (gtBool (check P J d)) (gcChkB P J d + 100)

/-! ### The rules -/

theorem gcTeleNil_cost (P : Pres) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J .leaf] gtTeleNilF (gtBool (check P J .teleNil)) (gcChkB P J .teleNil) := by
  cases J with
  | tele Γ Δ => cases Δ <;> (simp only [check, gcChkB]; gc_run)
  | _ => simp only [check, gcChkB]; gc_run

theorem gcTeleCons_cost (P : Pres) (dA dΔ : Deriv) (ihA : gcIH P dA) (ihΔ : gcIH P dΔ)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtDeriv dA) (gtDeriv dΔ))] gtTeleConsF
      (gtBool (check P J (.teleCons dA dΔ))) (gcChkB P J (.teleCons dA dΔ)) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [check, gcChkB]; gc_run
    | cons A Δ =>
      have h1 := ihA (.sort Γ A)
      have h2 := ihΔ (.tele (Γ ++ [A]) Δ)
      have h3 := gcApp_cost gtSrt Γ [A]
      simp only [check, gcChkB]
      gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortSym_cost (P : Pres) (dσ : Deriv) (ih : gcIH P dσ) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dσ)] gtSortSymF (gtBool (check P J (.sortSym dσ))) (gcChkB P J (.sortSym dσ)) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, σ⟩ := A
    cases hS : P[S]? with
    | none =>
      have hn := gcNthP_cost P S _ hS
      simp only [check, gcChkB, hS]
      gc_run
    | some D =>
      have hn := gcNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.args Γ σ σ Δ)
        simp only [check, gcChkB, hS]
        gc_run
      | _ => simp only [check, gcChkB, hS]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcVar_cost (P : Pres) (dΓ : Deriv) (ih : gcIH P dΓ) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dΓ)] gtVarF (gtBool (check P J (.var dΓ))) (gcChkB P J (.var dΓ)) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      have h := ih (.ctx Γ)
      cases hi : Γ[i]? with
      | none =>
        have hn := gcNthC_cost Γ i _ hi
        simp only [check, gcChkB, hi]
        gc_run
      | some B =>
        have hn := gcNthC_cost Γ i _ hi
        have he := gcEqSrt_cost B A
        simp only [check, gcChkB, hi]
        gc_run
    | op f σ => simp only [check, gcChkB]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcOp_cost (P : Pres) (dσ : Deriv) (ih : gcIH P dσ) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dσ)] gtOpF (gtBool (check P J (.op dσ))) (gcChkB P J (.op dσ)) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f σ =>
      cases hf : P[f]? with
      | none =>
        have hn := gcNthP_cost P f _ hf
        simp only [check, gcChkB, hf]
        gc_run
      | some D =>
        have hn := gcNthP_cost P f _ hf
        cases D with
        | op Δ B =>
          have hD := gcDecl_le hf
          have h1 := gcEqSrt_cost (B.subst σ) A
          have h2 := gcSubstS_cost σ B
          have h3 := ih (.args Γ σ σ Δ)
          simp only [check, gcChkB, hf]
          gc_run
        | _ => simp only [check, gcChkB, hf]; gc_run
    | var i => simp only [check, gcChkB]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcConv_cost (P : Pres) (A : Srt) (dt dAB : Deriv) (iht : gcIH P dt) (ihAB : gcIH P dAB)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] gtConvF
      (gtBool (check P J (.conv A dt dAB))) (gcChkB P J (.conv A dt dAB)) := by
  cases J with
  | tm Γ t B =>
    have h1 := iht (.tm Γ t A)
    have h2 := ihAB (.sortEq Γ A B)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcRefl_cost (P : Pres) (dt : Deriv) (ih : gcIH P dt) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dt)] gtReflF (gtBool (check P J (.refl dt))) (gcChkB P J (.refl dt)) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := gcEqTm_cost t u
    have h2 := ih (.tm Γ t A)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSymm_cost (P : Pres) (d : Deriv) (ih : gcIH P d) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv d)] gtSymmF (gtBool (check P J (.symm d))) (gcChkB P J (.symm d)) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tmEq Γ u t A)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcTrans_cost (P : Pres) (u : Tm) (d1 d2 : Deriv) (ih1 : gcIH P d1) (ih2 : gcIH P d2)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtTm u) (.fork (gtDeriv d1) (gtDeriv d2)))] gtTransF
      (gtBool (check P J (.trans u d1 d2))) (gcChkB P J (.trans u d1 d2)) := by
  cases J with
  | tmEq Γ t v A =>
    have h1 := ih1 (.tmEq Γ t u A)
    have h2 := ih2 (.tmEq Γ u v A)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcConvEq_cost (P : Pres) (A : Srt) (d dAB : Deriv) (ih : gcIH P d) (ihAB : gcIH P dAB)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv d) (gtDeriv dAB)))] gtConvEqF
      (gtBool (check P J (.convEq A d dAB))) (gcChkB P J (.convEq A d dAB)) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := ih (.tmEq Γ t u A)
    have h2 := ihAB (.sortEq Γ A B)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcOpCong_cost (P : Pres) (d : Deriv) (ih : gcIH P d) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv d)] gtOpCongF (gtBool (check P J (.opCong d))) (gcChkB P J (.opCong d)) := by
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
          simp only [check, gcChkB, hf]
          gc_run
        | some D =>
          have hn := gcNthP_cost P f _ hf
          cases D with
          | op Δ B =>
            have hD := gcDecl_le hf
            have h1 := gcEqSrt_cost (B.subst σ) A
            have h2 := gcSubstS_cost σ B
            have h3 := ih (.argsEq Γ σ σ τ Δ)
            simp only [check, gcChkB, hf]
            gc_run
          | _ => simp only [check, gcChkB, hf]; gc_run
      | var j => simp only [check, gcChkB]; gc_run
    | var i => cases u <;> (simp only [check, gcChkB]; gc_run)
  | _ => simp only [check, gcChkB]; gc_run

theorem gcAx_cost (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : gcIH P dσ)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtAxF
      (gtBool (check P J (.ax k σ dσ))) (gcChkB P J (.ax k σ dσ)) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none =>
      have hn := gcNthP_cost P k _ hk
      simp only [check, gcChkB, hk]
      gc_run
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
        have h7 := ih (.args Γ σ σ Δ)
        simp only [check, gcChkB, hk]
        gc_run
      | _ => simp only [check, gcChkB, hk]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortRefl_cost (P : Pres) (d : Deriv) (ih : gcIH P d) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv d)] gtSortReflF (gtBool (check P J (.sortRefl d))) (gcChkB P J (.sortRefl d)) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := gcEqSrt_cost A B
    have h2 := ih (.sort Γ A)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortSymm_cost (P : Pres) (d : Deriv) (ih : gcIH P d) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv d)] gtSortSymmF (gtBool (check P J (.sortSymm d))) (gcChkB P J (.sortSymm d)) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sortEq Γ B A)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortTrans_cost (P : Pres) (B : Srt) (d1 d2 : Deriv) (ih1 : gcIH P d1) (ih2 : gcIH P d2)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtSrt B) (.fork (gtDeriv d1) (gtDeriv d2)))] gtSortTransF
      (gtBool (check P J (.sortTrans B d1 d2))) (gcChkB P J (.sortTrans B d1 d2)) := by
  cases J with
  | sortEq Γ A C =>
    have h1 := ih1 (.sortEq Γ A B)
    have h2 := ih2 (.sortEq Γ B C)
    simp only [check, gcChkB]
    gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortCong_cost (P : Pres) (d : Deriv) (ih : gcIH P d) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv d)] gtSortCongF (gtBool (check P J (.sortCong d))) (gcChkB P J (.sortCong d)) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    have he := gcEqNat_cost S S'
    cases hS : P[S]? with
    | none =>
      have hn := gcNthP_cost P S _ hS
      simp only [check, gcChkB, hS]
      gc_run
    | some D =>
      have hn := gcNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.argsEq Γ σ σ τ Δ)
        simp only [check, gcChkB, hS]
        gc_run
      | _ => simp only [check, gcChkB, hS]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcSortAx_cost (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : gcIH P dσ)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtSortAxF
      (gtBool (check P J (.sortAx k σ dσ))) (gcChkB P J (.sortAx k σ dσ)) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none =>
      have hn := gcNthP_cost P k _ hk
      simp only [check, gcChkB, hk]
      gc_run
    | some D =>
      have hn := gcNthP_cost P k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have hD := gcDecl_le hk
        have h1 := gcEqSrt_cost (A'.subst σ) A
        have h2 := gcEqSrt_cost (B'.subst σ) B
        have h3 := gcSubstS_cost σ A'
        have h4 := gcSubstS_cost σ B'
        have h5 := ih (.args Γ σ σ Δ)
        simp only [check, gcChkB, hk]
        gc_run
      | _ => simp only [check, gcChkB, hk]; gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcArgsNil_cost (P : Pres) (dΓ : Deriv) (ih : gcIH P dΓ) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dΓ)] gtArgsNilF (gtBool (check P J (.argsNil dΓ))) (gcChkB P J (.argsNil dΓ)) := by
  cases J with
  | args Γ σ ts Δ =>
    have h := ih (.ctx Γ)
    cases ts <;> cases Δ <;> (simp only [check, gcChkB]; gc_run)
  | _ => simp only [check, gcChkB]; gc_run

theorem gcArgsCons_cost (P : Pres) (d ds : Deriv) (ih1 : gcIH P d) (ih2 : gcIH P ds)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsConsF
      (gtBool (check P J (.argsCons d ds))) (gcChkB P J (.argsCons d ds)) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp only [check, gcChkB]; gc_run
    | cons t ts =>
      cases Δ with
      | nil => simp only [check, gcChkB]; gc_run
      | cons A Δ =>
        have h1 := ih1 (.tm Γ t (A.subst σ))
        have h2 := ih2 (.args Γ σ ts Δ)
        have h3 := gcSubstS_cost σ A
        simp only [check, gcChkB]
        gc_run
  | _ => simp only [check, gcChkB]; gc_run

theorem gcArgsEqNil_cost (P : Pres) (dΓ : Deriv) (ih : gcIH P dΓ) (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (gtDeriv dΓ)] gtArgsEqNilF
      (gtBool (check P J (.argsEqNil dΓ))) (gcChkB P J (.argsEqNil dΓ)) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    have h := ih (.ctx Γ)
    cases ss <;> cases ts <;> cases Δ <;> (simp only [check, gcChkB]; gc_run)
  | _ => simp only [check, gcChkB]; gc_run

theorem gcArgsEqCons_cost (P : Pres) (d ds : Deriv) (ih1 : gcIH P d) (ih2 : gcIH P ds)
    (J : Judgement) :
    Tree.gcRunLe gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsEqConsF
      (gtBool (check P J (.argsEqCons d ds))) (gcChkB P J (.argsEqCons d ds)) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => cases ts <;> cases Δ <;> (simp only [check, gcChkB]; gc_run)
    | cons s ss =>
      cases ts with
      | nil => cases Δ <;> (simp only [check, gcChkB]; gc_run)
      | cons t ts =>
        cases Δ with
        | nil => simp only [check, gcChkB]; gc_run
        | cons A Δ =>
          have h1 := ih1 (.tmEq Γ s t (A.subst σ))
          have h2 := ih2 (.argsEq Γ σ ss ts Δ)
          have h3 := gcSubstS_cost σ A
          simp only [check, gcChkB]
          gc_run
  | _ => simp only [check, gcChkB]; gc_run

/-! ### The checker -/

/-- **The first-order checker runs within `gcChkB P J d + 100` steps.** -/
theorem gcChk_cost (P : Pres) (d : Deriv) : gcIH P d := by
  induction d with
  | teleNil => intro J; have h := gcTeleNil_cost P J; gc_run
  | teleCons dA dΔ ihA ihΔ => intro J; have h := gcTeleCons_cost P dA dΔ ihA ihΔ J; gc_run
  | sortSym d ih => intro J; have h := gcSortSym_cost P d ih J; gc_run
  | var d ih => intro J; have h := gcVar_cost P d ih J; gc_run
  | op d ih => intro J; have h := gcOp_cost P d ih J; gc_run
  | conv A d1 d2 ih1 ih2 => intro J; have h := gcConv_cost P A d1 d2 ih1 ih2 J; gc_run
  | refl d ih => intro J; have h := gcRefl_cost P d ih J; gc_run
  | symm d ih => intro J; have h := gcSymm_cost P d ih J; gc_run
  | trans u d1 d2 ih1 ih2 => intro J; have h := gcTrans_cost P u d1 d2 ih1 ih2 J; gc_run
  | convEq A d1 d2 ih1 ih2 => intro J; have h := gcConvEq_cost P A d1 d2 ih1 ih2 J; gc_run
  | opCong d ih => intro J; have h := gcOpCong_cost P d ih J; gc_run
  | ax k σ d ih => intro J; have h := gcAx_cost P k σ d ih J; gc_run
  | sortRefl d ih => intro J; have h := gcSortRefl_cost P d ih J; gc_run
  | sortSymm d ih => intro J; have h := gcSortSymm_cost P d ih J; gc_run
  | sortTrans B d1 d2 ih1 ih2 => intro J; have h := gcSortTrans_cost P B d1 d2 ih1 ih2 J; gc_run
  | sortCong d ih => intro J; have h := gcSortCong_cost P d ih J; gc_run
  | sortAx k σ d ih => intro J; have h := gcSortAx_cost P k σ d ih J; gc_run
  | argsNil d ih => intro J; have h := gcArgsNil_cost P d ih J; gc_run
  | argsCons d1 d2 ih1 ih2 => intro J; have h := gcArgsCons_cost P d1 d2 ih1 ih2 J; gc_run
  | argsEqNil d ih => intro J; have h := gcArgsEqNil_cost P d ih J; gc_run
  | argsEqCons d1 d2 ih1 ih2 => intro J; have h := gcArgsEqCons_cost P d1 d2 ih1 ih2 J; gc_run

/-- **An upper bound on the cost of the checker tree**: on the code of
`(P, J, d)` it answers within `437 (gcChkB P J d + 100) + 18` steps. -/
theorem gcCheckT_upper (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ m, Tree.EvalC gxCheckT (gtEnc P J d) (gtBool (check P J d)) m ∧
      m ≤ 437 * (gcChkB P J d + 100) + 18 := by
  obtain ⟨k, n, hc, hk⟩ := (gcChk_cost P d J).toRunC
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel)
    gcProg_vars hc (by decide +kernel)
  exact ⟨n + 18, gcCheckT_sim hc, by omega⟩

end Gat
end TreeCalculus
