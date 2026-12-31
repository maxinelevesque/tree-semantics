/-
# The assistant: the evaluation core of the normalizer as a tree

The normalizer of `GatAsstNbE` is a Lean function. Here its *evaluation*
half is written as a first-order program of the language `Tree.FO`
(`Programs`) and compiled by `fxCompile` (`GatRun`) into closed, runnable
trees, with exactness theorems. On closed booleans evaluation is the whole
normalizer (the normal form is the value), so this makes round 4's decision
procedure for closed boolean equations a tree:

  `Eval gjDecT (code t, code u) tt ↔ Derivable TT.pres (◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool)`   (`gjDecT_iff`).

**The program** `gjProg` has four functions: `gjEvalF` evaluates a coded term
in an environment of values (call by value, environments as fork-lists,
variables as de Bruijn indices), `gjLookupF` looks a variable up,
`gjApplyF` applies a closure, and `gjDecF` evaluates two closed booleans and
compares them. Values are `gtBool` booleans, closures `(environment, body)`
and pairs; terms are coded by `gjCode`, one numeral tag per constructor.

**Correctness** is proved by a Tait-style logical relation `GjCV` between the
trees the program returns and the values of the standard semantics `gnEval`
(at `Bool` the code of the boolean; at `A ⇒ B`, applying the closure to any
related argument *terminates* with a related result; at `A × B`, a pair of
related trees). The fundamental lemma `gjFundC` shows that evaluating any
term, open or closed, of any type, in a related environment terminates with a
related value; for closed booleans the value is the code of `gnEval t`
(`gjEval_run`), and by determinism of runs the program is exact. With the
compiler's exactness (`fxCompile_exact`) the trees `gjEvalT` and `gjDecT`
compute exactly these functions (`gjEvalT_spec`, `gjDecT_spec`), and with
round 4's `gnDecide_iff` the decision tree decides derivability
(`gjDecT_iff`, `gjDecT_ff_iff`). The kernel runs the tree on an example with
the stack machine `fxRun` (`gjRun_beta`).

* `gjCode`                       codes of terms
* `gjEvalF`, `gjLookupF`, `gjApplyF`, `gjDecF`, **`gjProg`**, `gjProg_wf`
* **`GjCV`**, `GjCEnv`, `gjLookup_run`, **`gjFundC`**   the relation and the fundamental lemma
* **`gjEval_run`**, `gjEval_run_iff`, `gjDec_run`, `gjDec_run_iff`
* `gjEvalT`, `gjDecT`, **`gjEvalT_spec`**, **`gjDecT_spec`**, **`gjDecT_iff`**, `gjDecT_ff_iff`
* `gjRun_beta`                   the kernel runs `gjDecT` on `(λx. x) true` against `true`

Not proved here. Only the evaluation half of the normalizer is compiled. The
read-back of open terms (neutral terms, η-expansion at function and pair
types, `if` on a neutral boolean) is not written as a program, so the trees
decide closed boolean equations only; normal forms of open terms, and the
assistant's decision stage on them, are computed in Lean (`gjNorm`), not by a
tree. Nothing is said about trees that are not codes of well-typed terms. The
cost of the trees is not bounded.
-/
import TreeCalculus.GatAsstNbE
import TreeCalculus.GatNbESem
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## Codes of terms -/

/-- **The code of a term**: `△ (num tag) payload`, a variable as its de Bruijn index. -/
def gjCode : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → Tree
  | _, _, .var x => .fork .leaf (Tree.num (gjVarIdx x))
  | _, _, .lam t => .fork (Tree.num 1) (gjCode t)
  | _, _, .app t u => .fork (Tree.num 2) (.fork (gjCode t) (gjCode u))
  | _, _, .pair x y => .fork (Tree.num 3) (.fork (gjCode x) (gjCode y))
  | _, _, .fst t => .fork (Tree.num 4) (gjCode t)
  | _, _, .snd t => .fork (Tree.num 5) (gjCode t)
  | _, _, .tt => .fork (Tree.num 6) .leaf
  | _, _, .ff => .fork (Tree.num 7) .leaf
  | _, _, .ite b x y => .fork (Tree.num 8) (.fork (gjCode b) (.fork (gjCode x) (gjCode y)))

/-! ## The program

The bodies are written with de Bruijn indices: a `case` on `fork u v` binds
`v` as `var 0` and `u` as `var 1` above the enclosing variables. In `gjEvalF`
the argument is `fork E T`, then `T = fork TAG PL`, and the tag is read one
`stem` at a time; at depth `k` of the tag the environment is
`[Tk, …, T1, PL, TAG, T, E, arg]`. -/

/-- `if`: `PL = fork b (fork x y)`; evaluate `b`, then one branch. -/
def gjEvIte : Tree.FO :=
  .case (.var 8) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 0 (.fork (.var 15) (.var 3)))
        (.call 0 (.fork (.var 15) (.var 0)))
        (.call 0 (.fork (.var 16) (.var 2)))
        .leaf))

def gjEvT8 : Tree.FO := .case (.var 0) gjEvIte .leaf .leaf
def gjEvT7 : Tree.FO := .case (.var 0) .leaf gjEvT8 .leaf
def gjEvT6 : Tree.FO := .case (.var 0) (.stem .leaf) gjEvT7 .leaf
def gjEvT5 : Tree.FO := .case (.var 0) (.case (.call 0 (.fork (.var 8) (.var 5))) .leaf .leaf (.var 0)) gjEvT6 .leaf
def gjEvT4 : Tree.FO := .case (.var 0) (.case (.call 0 (.fork (.var 7) (.var 4))) .leaf .leaf (.var 1)) gjEvT5 .leaf
def gjEvT3 : Tree.FO :=
  .case (.var 0)
    (.case (.var 3) .leaf .leaf (.fork (.call 0 (.fork (.var 8) (.var 1))) (.call 0 (.fork (.var 8) (.var 0)))))
    gjEvT4 .leaf
def gjEvT2 : Tree.FO :=
  .case (.var 0)
    (.case (.var 2) .leaf .leaf
      (.call 2 (.fork (.call 0 (.fork (.var 7) (.var 1))) (.call 0 (.fork (.var 7) (.var 0))))))
    gjEvT3 .leaf
def gjEvT1 : Tree.FO := .case (.var 0) (.fork (.var 4) (.var 1)) gjEvT2 .leaf
def gjEvT0 : Tree.FO := .case (.var 1) (.call 1 (.fork (.var 0) (.var 3))) gjEvT1 .leaf

/-- Function 0: **evaluation**. Argument `fork E (code t)`. -/
def gjEvalF : Tree.FO := .case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf gjEvT0)

/-- Function 1: lookup. Argument `fork (num i) E`. -/
def gjLookupF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) .leaf .leaf (.var 1))
      (.case (.var 1) .leaf .leaf (.call 1 (.fork (.var 2) (.var 0))))
      .leaf)

/-- Function 2: application of a closure `fork E body` to a value. -/
def gjApplyF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf (.call 0 (.fork (.fork (.var 2) (.var 1)) (.var 0))))

/-- Function 3: **the decision**. Argument `fork (code t) (code u)`; evaluates both in the
empty environment and compares the booleans. -/
def gjDecF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 0 (.fork .leaf (.var 1)))
      (.case (.call 0 (.fork .leaf (.var 0))) (.stem .leaf) .leaf .leaf)
      (.case (.call 0 (.fork .leaf (.var 1))) .leaf (.stem .leaf) .leaf)
      .leaf)

/-- **The program.** -/
def gjProg : List Tree.FO := [gjEvalF, gjLookupF, gjApplyF, gjDecF]

theorem gjProg_wf : Tree.WFP gjProg := by
  intro f body h
  have hall : gjProg.all (fun b => gtWfeB gjProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-! ## The logical relation -/

/-- **Trees related to values**: at `Bool` the code of the boolean; at `A ⇒ B`,
applying the tree to any related argument terminates with a related result;
at `A × B`, a pair of related trees. -/
@[reducible] def GjCV : (A : GnTy) → Tree → GnDen A → Prop
  | .bool, r, b => r = gtBool b
  | .arr A B, f, g => ∀ (a : Tree) (x : GnDen A), GjCV A a x →
      ∃ r, Tree.Run gjProg [.fork f a] gjApplyF r ∧ GjCV B r (g x)
  | .prod A B, p, q => ∃ a b, p = .fork a b ∧ GjCV A a q.1 ∧ GjCV B b q.2

/-- Environments of related trees, as fork-lists. -/
@[reducible] def GjCEnv : (Γ : List GnTy) → Tree → GnEnv Γ → Prop
  | [], e, _ => e = .leaf
  | A :: Γ, e, ρ => ∃ v rest, e = .fork v rest ∧ GjCV A v ρ.2 ∧ GjCEnv Γ rest ρ.1

theorem gjLookup_run : ∀ {Γ : List GnTy} {A : GnTy} (x : GnVar Γ A) (e : Tree) (ρ : GnEnv Γ),
    GjCEnv Γ e ρ → ∃ v, Tree.Run gjProg [.fork (Tree.num (gjVarIdx x)) e] gjLookupF v ∧ GjCV A v (gnLook x ρ)
  | _, _, .zero, _, _, h => by
    obtain ⟨v, rest, rfl, hv, _⟩ := h
    exact ⟨v, by unfold gjLookupF; repeat gt_step, hv⟩
  | _, _, .succ x, _, _, h => by
    obtain ⟨v, rest, rfl, _, hr⟩ := h
    obtain ⟨w, hw, cw⟩ := gjLookup_run x rest _ hr
    exact ⟨w, by unfold gjLookupF; repeat gt_step, cw⟩

/-- **The fundamental lemma**: evaluating a term in a related environment
terminates with a related value. -/
theorem gjFundC : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) (e : Tree) (ρ : GnEnv Γ), GjCEnv Γ e ρ →
    ∃ r, Tree.Run gjProg [.fork e (gjCode t)] gjEvalF r ∧ GjCV A r (gnEval t ρ)
  | _, _, .var x, e, ρ, h => by
    obtain ⟨v, hv, cv⟩ := gjLookup_run x e ρ h
    exact ⟨v, by unfold gjEvalF gjEvT0; repeat gt_step, cv⟩
  | _, _, @GnTm.lam _ A B t, e, ρ, h => by
    refine ⟨.fork e (gjCode t), by unfold gjEvalF gjEvT0 gjEvT1; repeat gt_step, ?_⟩
    intro a x ha
    obtain ⟨r, hr, cr⟩ := gjFundC t (.fork a e) ⟨ρ, x⟩ ⟨a, e, rfl, ha, h⟩
    exact ⟨r, by unfold gjApplyF; repeat gt_step, cr⟩
  | _, _, @GnTm.app _ A B t u, e, ρ, h => by
    obtain ⟨rf, hf, cf⟩ := gjFundC t e ρ h
    obtain ⟨ru, hu, cu⟩ := gjFundC u e ρ h
    obtain ⟨r, hr, cr⟩ := cf ru (gnEval u ρ) cu
    exact ⟨r, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2; repeat gt_step, cr⟩
  | _, _, @GnTm.pair _ A B x y, e, ρ, h => by
    obtain ⟨rx, hx, cx⟩ := gjFundC x e ρ h
    obtain ⟨ry, hy, cy⟩ := gjFundC y e ρ h
    exact ⟨.fork rx ry, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3; repeat gt_step, rx, ry, rfl, cx, cy⟩
  | _, _, @GnTm.fst _ A B t, e, ρ, h => by
    obtain ⟨rt, ht, ct⟩ := gjFundC t e ρ h
    obtain ⟨a, b, rfl, ca, _⟩ := ct
    exact ⟨a, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4; repeat gt_step, ca⟩
  | _, _, @GnTm.snd _ A B t, e, ρ, h => by
    obtain ⟨rt, ht, ct⟩ := gjFundC t e ρ h
    obtain ⟨a, b, rfl, _, cb⟩ := ct
    exact ⟨b, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4 gjEvT5; repeat gt_step, cb⟩
  | _, _, .tt, e, ρ, _ =>
    ⟨.stem .leaf, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4 gjEvT5 gjEvT6; repeat gt_step, rfl⟩
  | _, _, .ff, e, ρ, _ =>
    ⟨.leaf, by unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4 gjEvT5 gjEvT6 gjEvT7; repeat gt_step, rfl⟩
  | _, _, .ite b x y, e, ρ, h => by
    obtain ⟨rb, hb, cb⟩ := gjFundC b e ρ h
    obtain ⟨rx, hx, cx⟩ := gjFundC x e ρ h
    obtain ⟨ry, hy, cy⟩ := gjFundC y e ρ h
    have cb' : rb = gtBool (gnEval b ρ) := cb
    cases hbv : gnEval b ρ with
    | true =>
      rw [hbv] at cb'
      subst cb'
      refine ⟨rx, ?_, by simp only [gnEval, hbv, Bool.cond_true]; exact cx⟩
      unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4 gjEvT5 gjEvT6 gjEvT7 gjEvT8 gjEvIte
      simp only [gtBool] at hb
      repeat gt_step
    | false =>
      rw [hbv] at cb'
      subst cb'
      refine ⟨ry, ?_, by simp only [gnEval, hbv, Bool.cond_false]; exact cy⟩
      unfold gjEvalF gjEvT0 gjEvT1 gjEvT2 gjEvT3 gjEvT4 gjEvT5 gjEvT6 gjEvT7 gjEvT8 gjEvIte
      simp only [gtBool] at hb
      repeat gt_step

/-! ## Exactness on closed booleans -/

/-- **Evaluation of a closed boolean** returns the code of its value. -/
theorem gjEval_run (t : GnTm [] .bool) :
    Tree.Run gjProg [.fork .leaf (gjCode t)] gjEvalF (gtBool (gnEval t PUnit.unit)) := by
  obtain ⟨r, hr, cr⟩ := gjFundC t .leaf PUnit.unit rfl
  have e : r = gtBool (gnEval t PUnit.unit) := cr
  exact e ▸ hr

theorem gjEval_run_iff (t : GnTm [] .bool) (r : Tree) :
    Tree.Run gjProg [.fork .leaf (gjCode t)] gjEvalF r ↔ r = gtBool (gnEval t PUnit.unit) :=
  ⟨fun h => Tree.Run.det h (gjEval_run t), fun h => h ▸ gjEval_run t⟩

theorem gjDec_run (t u : GnTm [] .bool) :
    Tree.Run gjProg [.fork (gjCode t) (gjCode u)] gjDecF (gtBool (gnDecide t u)) := by
  have ht := gjEval_run t
  have hu := gjEval_run u
  unfold gnDecide gjDecF
  cases hvt : gnEval t PUnit.unit <;> cases hvu : gnEval u PUnit.unit <;> rw [hvt] at ht <;> rw [hvu] at hu
  · exact Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl ht)
        (Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hu)
          (Tree.Run.stem Tree.Run.leaf)))
  · exact Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl ht)
        (Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hu)
          Tree.Run.leaf))
  · exact Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl ht)
        (Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hu)
          Tree.Run.leaf))
  · exact Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl ht)
        (Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hu)
          (Tree.Run.stem Tree.Run.leaf)))

theorem gjDec_run_iff (t u : GnTm [] .bool) (r : Tree) :
    Tree.Run gjProg [.fork (gjCode t) (gjCode u)] gjDecF r ↔ r = gtBool (gnDecide t u) :=
  ⟨fun h => Tree.Run.det h (gjDec_run t u), fun h => h ▸ gjDec_run t u⟩

/-! ## The trees -/

/-- **The evaluation tree.** -/
def gjEvalT : Tree := Tree.fxEntry gjProg 0

/-- **The decision tree** for closed boolean equations. -/
def gjDecT : Tree := Tree.fxEntry gjProg 3

theorem gjEvalT_spec (t : GnTm [] .bool) (r : Tree) :
    Tree.Eval gjEvalT (.fork .leaf (gjCode t)) r ↔ r = gtBool (gnEval t PUnit.unit) :=
  ((Tree.fxCompile_exact gjProg gjProg_wf (f := 0) (body := gjEvalF) rfl).2 _ r).symm.trans
    (gjEval_run_iff t r)

theorem gjDecT_spec (t u : GnTm [] .bool) (r : Tree) :
    Tree.Eval gjDecT (.fork (gjCode t) (gjCode u)) r ↔ r = gtBool (gnDecide t u) :=
  ((Tree.fxCompile_exact gjProg gjProg_wf (f := 3) (body := gjDecF) rfl).2 _ r).symm.trans
    (gjDec_run_iff t u r)

/-- **The tree decides closed boolean equations of the fragment in `TT.pres`.** -/
theorem gjDecT_iff (t u : GnTm [] .bool) :
    Tree.Eval gjDecT (.fork (gjCode t) (gjCode u)) Tree.tt ↔
      Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) := by
  rw [gjDecT_spec, ← gnDecide_iff]
  cases gnDecide t u <;> simp [gtBool, Tree.tt]

theorem gjDecT_ff_iff (t u : GnTm [] .bool) :
    Tree.Eval gjDecT (.fork (gjCode t) (gjCode u)) Tree.ff ↔
      ¬ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) := by
  rw [gjDecT_spec, ← gnDecide_iff]
  cases gnDecide t u <;> simp [gtBool, Tree.ff]

/-! ## A run in the kernel -/

/-- `(λx. x) true`. -/
def gjEx_idTrue : GnTm [] .bool := .app (.lam (.var .zero)) .tt

/-- **The kernel runs the decision tree**: `(λx. x) true` against `true`, answer `tt`. -/
theorem gjRun_beta :
    ((Tree.fxRun 400000 gjDecT (.fork (gjCode gjEx_idTrue) (gjCode (.tt : GnTm [] .bool)))).map Prod.fst) =
      some Tree.tt := by
  decide +kernel

/-- The same answer, from the theorems: the run gives the derivability. -/
theorem gjRun_beta_derivable :
    Derivable TT.pres (.tmEq [] (gnTm gjEx_idTrue) (gnTm (.tt : GnTm [] .bool)) (TmS emp gnB0)) := by
  cases h : Tree.fxRun 400000 gjDecT (.fork (gjCode gjEx_idTrue) (gjCode (.tt : GnTm [] .bool))) with
  | none => have h1 := gjRun_beta; rw [h] at h1; cases h1
  | some p =>
    obtain ⟨r, k⟩ := p
    have h1 := gjRun_beta
    rw [h] at h1
    have hr : r = Tree.tt := by simpa using h1
    have hE := (Tree.fxRun_sound h).eval
    rw [hr] at hE
    exact (gjDecT_iff _ _).1 hE

end Gat
end TreeCalculus
