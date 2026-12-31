/-
# One typing judgement on disp's evaluator, with interval-graded dependent functions

`Tree.GTyped` folds the Löb rule into a judgement, but its index is the cost
of strict evaluation. On disp's evaluator, `slob_disp` and `fix_total` are
semantic rules, and the usage interval `[lo, hi]` of `Usage.ITyped` lives in a
separate simply typed language. This module puts them in one judgement.

Expressions are `Tree.Expr`, with λ compiled by the affine bracket abstraction
`absA` / `lamA`, and are evaluated as disp runs compiled code: with the
K-discard and disp's step count (`EvKD`). A type is a pair of a skeleton, an
`ITy` carrying the intervals exactly as `Usage.ITyped` does, and a meaning, a
step-indexed type that may depend on the environment. The judgement
`JTyped tot Γ e T U` carries a totality flag and a usage vector. With
`tot = false` it is read as partial correctness in disp's units and has the
Löb rule; with `tot = true` it is read as termination with correctness on
`EvalD`, and the only recursion rule is the induction rule. The function type
`Π_[lo,hi] a : A. B a` says, at `lo ≥ 1`, that its values are never constant
functions `△ △ w`: this is what disp's K-discard looks at, so the S node of an
application of such a function can be speculated.

One point is new on disp's evaluator. If the function position of `e₁ e₂` is
a constant function, disp never evaluates `e₂`, so a dependent result type
cannot be taken at `e₂`'s value. The result type `SType.atArg` therefore
allows, at `lo = 0` only, a result that has `B a` for every `a`; at `lo ≥ 1`
it is `B` at the argument's value (`SType.atArg_relevant`). The partial
function type `SType.piP` asks of a constant function `△ △ w` that `w` have
`B a` at the full index, since disp's discard costs nothing. The triage former
`△ (△ w x) y s` is the opposite case: the node `△ (△ w x) y` is never a
constant function (`triage_not_K`), so the scrutinee is always evaluated and
the result type is `B` at its value (`SType.atVal`), with no `lo = 0`
alternative. In the partial reading its branches may be typed one step later,
since the triage step is paid for in disp's count.

* `Expr.lamA_disp_conv`, `Expr.lamA_disp_le`   an affine closure costs disp strictly
                                     more than its body, and at most its body plus `overhead`
* `fixA`, `fixA_unfold`, `fixA_fold`   the fixed point `fixT (λg. λy. e)` of affine closures;
                                     building it costs at most `fixBuild` (`fixA_evKD`)
* `SType.piP`, `SType.piT`, `SType.atArg`   partial and total dependent functions with a
                                     lower bound `lo`, in disp's units; the result of an
                                     application under the K-discard
* `Expr.triageE`, `Expr.EvKD.triage_inv`   the triage former and its runs in disp's units
* `JTy`, `JTy.pi`                    **types: an interval skeleton and a meaning; the
                                     interval-graded dependent function type**
* `JTyped`                           **the judgement**: variables, constants at a semantic
                                     type, application, application of a later function,
                                     dependent abstraction (checking `lo` and `hi` as
                                     `Usage.ITyped` does), `fix` by the Löb rule, `fix` by
                                     the induction rule, dependent triage, subsumption
* `SemP`, `SemT`, `JTyped.sound`     **soundness of every rule, in both readings**
* `SemP.triage`, `SemT.triage`       **the triage rule is sound in both readings**
* `JTyped.partial_correct`           partial correctness on `EvalD`
* `JTyped.total_correct`             **termination and correctness on `EvalD`** for the total
                                     reading
* `SType.piC`, `JTypedC`, `JTypedC.sound`, `JTypedC.total_cost`   **the judgement with
                                     costs**: function types carry a bound on each call in
                                     disp's count, derivations a bound on evaluation, and the
                                     induction rule takes the cost recurrence of
                                     `fix_total_cost`; sound for `EvalDisp`
* `JTyped.not_const`, `jCert_ok`     **values of a function type with `lo ≥ 1` are never
                                     constant functions, so the certificate that speculates
                                     at their application nodes is correct**
* `judged_schedule`                  Brent's bound in disp's units with that certificate
                                     joined to `Usage.relCert`
* `JTyped.occ_le`, `JTyped.lam_no_copy`   the usage of a variable bounds its occurrences;
                                     a λ with `hi ≤ 1` compiles to a closure that adds no
                                     essential copy
* `JTypedS`, `JTypedS.toJ`, `JTypedS.erase`, `JTypedS.inputs_bounded`   **on compiled source
                                     programs of the heap language, without recursion or
                                     triage, derivations are derivations of `JTyped`, erase
                                     to `Usage.ITyped`, and their usage bounds reads of the
                                     heap**
* `twice_judged`, `twice_judged_omega`   a program whose input occurs once is typed, and
                                     every derivation charges that input `ω`: it is read twice
* `const_lam_rejected`, `loop_partial_not_total`   the two negative checks: a λ that
                                     ignores its argument has no type with `lo ≥ 1`, and
                                     `fix g y. g y` is typed in the partial reading at a
                                     type it does not have in the total one
* `count_judged_total`, `count_judged_partial`, `count_judged`, `count_judged_costed`,
  `count_judged_cost`                the count-down of `Tree.count_total`, derived by the
                                     induction rule and by the Löb rule, and derived with its
                                     cost `73 (k + 1)`
* `countT_judged_total`, `countT_judged_partial`, `countT_judged_costed`, `countT_judged`
                                     the count-down written with triage, derived in all three
                                     judgements; in the Löb derivation the recursive variable
                                     is a branch, guarded by the triage step
* `countT_run`, `countT_cost_needed`   its run on `3` costs `152`, so every cost function
                                     derivable for it is at least `152` there
* `JTy.per`, `JCtx`, `JCtx_extJ`, `JTyped.coherent`, `coarse_incoherent`   dependent contexts
                                     and `Tree.Further`'s coherence: the judgement's context
                                     relation is the diagonal, over which every type is
                                     coherent and extension is `CtxR.snoc`; a coarser relation
                                     makes a derivable type incoherent

What is not proved. Costs are carried only in the total reading (`JTypedC`),
which has no Löb rule and no application of a later function; its cost side
conditions (on the argument of an application, on the scrutinee of a triage
and the recurrence of the induction rule) are semantic premises, like those
of `const` and `sub`, and the measure and cost function of the induction
rule are given in advance. `JTypedC` is a separate judgement with the same
rules as the total reading of `JTyped` plus costs; no map from its
derivations to `JTyped`'s is given, only `SemC.semT`. The upper end `hi`
bounds reads of the heap only through `JTypedS`, a fragment on source terms
of `Tree.Usage`'s heap language without the fixed point, the Löb rule and
triage, since the heap language has neither; on other expressions it bounds
syntactic occurrences (`JTyped.occ_le`), hence essential copies per closure.
In `JTypedS` a tree used as a function must be a constant or an application
of one, with arguments of skeleton `.base`, matching `Usage.ITyped.tapp`. The
grades of a constant are taken on trust (its `lo` is checked semantically,
its `hi` is not). Coherence in the sense of `Tree.Further` holds because the
judgement is unary and its context relation is the diagonal; there is no
relational reading of the judgement in which coherence would be a real
condition, and relational Löb and improvement induction are still not
rules of the judgement. The triage rule eliminates trees by shape only;
other data elimination enters as constants with semantic types.
-/
import TreeCalculus.Relational

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Compiled closures in disp's units -/

namespace Expr
variable {V : Type}

/-- Evaluation with the K-discard is determined, value and count. -/
theorem EvKD.det {ρ : V → Tree} {e : Expr V} {r r' : Tree} {m m' : Nat}
    (h : EvKD ρ e r m) (h' : EvKD ρ e r' m') : r = r' ∧ m = m' := by
  induction h generalizing r' m' with
  | var x => cases h'; exact ⟨rfl, rfl⟩
  | const t => cases h'; exact ⟨rfl, rfl⟩
  | appK _ ih =>
    cases h' with
    | appK h1 =>
      obtain ⟨e, f⟩ := ih h1
      injection e with _ e
      exact ⟨e, f⟩
    | app h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | app _ hne _ h3 ih1 ih2 =>
    cases h' with
    | appK h1 => exact absurd (ih1 h1).1 (hne _)
    | app h1 _ h2 h3' =>
      obtain ⟨e1, f1⟩ := ih1 h1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e1 e2 f1 f2
      obtain ⟨e3, f3⟩ := h3.det h3'
      exact ⟨e3, by omega⟩

/-- Every evaluation with the K-discard has a count in disp's units. -/
theorem EvK.evKD {ρ : V → Tree} {e : Expr V} {r : Tree} (h : EvK ρ e r) :
    ∃ m, EvKD ρ e r m := by
  induction h with
  | var x => exact ⟨0, .var x⟩
  | const t => exact ⟨0, .const t⟩
  | appK _ ih => obtain ⟨m, h⟩ := ih; exact ⟨m, .appK h⟩
  | app _ hne _ h3 ih1 ih2 =>
    obtain ⟨m1, h1⟩ := ih1
    obtain ⟨m2, h2⟩ := ih2
    obtain ⟨m3, h3⟩ := h3.disp
    exact ⟨_, .app h1 hne h2 h3⟩

/-- Building an affine closure is free in disp's units. -/
theorem absA_evKD (ρ : V → Tree) : ∀ e : Expr (Option V), EvKD ρ (absA e) (lamA ρ e) 0
  | var none => .const _
  | var (some x) => .app (.const _) (stem_ne_K _) (.var x) (EvalDisp.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) leaf_ne_K
        (.app (.const _) leaf_ne_K (absA_evKD ρ p) (EvalDisp.leaf _))
        (EvalDisp.leaf _))
      (stem_ne_K _) (absA_evKD ρ q) (EvalDisp.stem _ _)

/-- An affine closure written as a constant function has a body that costs
nothing. -/
theorem EvKD.zero_of_isKA {ρ : V → Tree} {σ : Option V → Tree} {e : Expr (Option V)}
    {r : Tree} {m : Nat} (hk : isKLit (lamA ρ e) = true) (h : EvKD σ e r m) : m = 0 := by
  cases e with
  | var x =>
    cases x with
    | none => simp [lamA, isKLit] at hk
    | some x => exact h.var_inv.2
  | const t => cases h; rfl
  | app p q => simp [lamA, isKLit] at hk

theorem le_kcA {ρ : V → Tree} {σ : Option V → Tree} {e : Expr (Option V)} {r : Tree}
    {m n : Nat} (h : EvKD σ e r m) (hm : m < n) : m ≤ kc (lamA ρ e) n := by
  unfold kc
  split
  · rename_i hk; exact Nat.le_of_eq (h.zero_of_isKA hk)
  · omega

/-- **An affine closure costs disp strictly more than its body.** -/
theorem lamA_disp_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvalDisp (lamA ρ e) v r n → ∃ m, EvKD (ext ρ v) e r m ∧ m < n
  | var none, v, r, n, h => by
    have h' : EvalDisp (fork (fork leaf leaf) leaf) v r n := h
    cases v with
    | leaf => cases h'; exact ⟨0, .var none, by omega⟩
    | stem u => cases h' with | tstem h1 => cases h1; exact ⟨0, .var none, by omega⟩
    | fork u w =>
      cases h' with | tfork h1 h2 => cases h1; cases h2; exact ⟨0, .var none, by omega⟩
  | var (some x), v, r, n, h => by
    have h' : EvalDisp (fork leaf (ρ x)) v r n := h
    cases h'
    exact ⟨0, .var (some x), by omega⟩
  | const a, v, r, n, h => by
    have h' : EvalDisp (fork leaf a) v r n := h
    cases h'
    exact ⟨0, .const a, by omega⟩
  | app p q, v, r, n, h => by
    have h' : EvalDisp (fork (stem (lamA ρ p)) (lamA ρ q)) v r n := h
    cases h' with
    | sk h1 =>
      obtain ⟨m1, e1, l1⟩ := lamA_disp_conv h1
      have := le_kcA (ρ := ρ) e1 l1
      exact ⟨m1, .appK e1, by omega⟩
    | s h1 hne h2 h3 =>
      obtain ⟨m1, e1, l1⟩ := lamA_disp_conv h1
      obtain ⟨m2, e2, l2⟩ := lamA_disp_conv h2
      have := le_kcA (ρ := ρ) e1 l1
      have := le_kcA (ρ := ρ) e2 l2
      exact ⟨_, .app e1 hne e2 h3, by omega⟩

/-- The triage identity `△ (△ △ △) △` returns its argument in one step. -/
theorem idA_disp (v : Tree) : EvalDisp (fork (fork leaf leaf) leaf) v v 1 := by
  cases v with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u w => exact .tfork (.leaf u) (.stem u w)

/-- **Running an affine closure costs at most its body plus `overhead`.** -/
theorem lamA_disp_le {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {m : Nat},
    EvKD (ext ρ v) e r m → ∃ n, EvalDisp (lamA ρ e) v r n ∧ n ≤ m + overhead e
  | var none, v, r, m, h => by
    obtain ⟨e1, e2⟩ := h.var_inv
    subst e1 e2
    exact ⟨1, idA_disp _, by simp [overhead]⟩
  | var (some x), v, r, m, h => by
    obtain ⟨e1, e2⟩ := h.var_inv
    subst e1 e2
    exact ⟨_, EvalDisp.k _ _, by simp [overhead]⟩
  | const a, v, r, m, h => by
    cases h
    exact ⟨_, EvalDisp.k _ _, by simp [overhead]⟩
  | app p q, v, r, m, h => by
    cases h with
    | appK h1 =>
      obtain ⟨n1, e1, l1⟩ := lamA_disp_le h1
      have := kc_le (lamA ρ p) n1
      exact ⟨_, EvalDisp.sk (y := lamA ρ q) e1, by simp only [overhead]; omega⟩
    | app h1 hne h2 h3 =>
      obtain ⟨n1, e1, l1⟩ := lamA_disp_le h1
      obtain ⟨n2, e2, l2⟩ := lamA_disp_le h2
      have := kc_le (lamA ρ p) n1
      have := kc_le (lamA ρ q) n2
      exact ⟨_, EvalDisp.s e1 hne e2 h3, by simp only [overhead]; omega⟩

/-- An affine closure computes its body on disp's evaluator. -/
theorem lamA_evalD {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree} (h : EvK (ext ρ v) e r) :
    EvalD (lamA ρ e) v r := by
  obtain ⟨m, hm⟩ := h.evKD
  obtain ⟨n, hn, _⟩ := lamA_disp_le hm
  exact hn.evalD

end Expr

/-! ## The fixed point of an affine step function -/

theorem fixT_not_K (w : Tree) : fixT ≠ fork leaf w := by
  simp [fixT, fixBody, lam]

theorem fixOf_not_K (f w : Tree) : fixOf f ≠ fork leaf w := by
  simp [fixOf, selfApp, lam]

/-- What building the fixed point `fixT f` can cost, whatever `f` is. -/
def fixBuild : Nat := overhead (abs selfApp) + overhead fixBody

theorem fixBuild_eq : fixBuild = 133 := by decide

/-- `fixT f` evaluates to the fixed point on disp's evaluator, within
`fixBuild` steps. -/
theorem fixT_evalDisp (f : Tree) : ∃ n, EvalDisp fixT f (fixOf f) n ∧ n ≤ fixBuild := by
  obtain ⟨n3, h3, l3⟩ := lam_disp_le (ρ := ext ρ0 f) (v := omegaOf f) (abs_evKD _ selfApp)
  have hne : ∀ w, lam (ext ρ0 f) (abs selfApp) ≠ fork leaf w := by
    intro w; simp [lam, abs, selfApp]
  have hb : EvKD (ext ρ0 f) fixBody (fixOf f) (0 + 0 + n3) :=
    .app (abs_evKD _ (abs selfApp)) hne (abs_evKD _ omegaBody) h3
  obtain ⟨n, hn, l⟩ := lam_disp_le hb
  exact ⟨n, hn, by unfold fixBuild; omega⟩

/-- The fixed point of the two-argument body `e`, compiled with affine
closures: `fixT (λg. λy. e)`. -/
def fixA {V : Type} (e : Expr (Option (Option V))) : Expr V :=
  .app (.const fixT) (absA (absA e))

/-- The step function of `fixA e` in the environment `ρ`. -/
def stepA {V : Type} (ρ : V → Tree) (e : Expr (Option (Option V))) : Tree :=
  lamA ρ (absA e)

/-- The affine fixed point evaluates, within `fixBuild` steps. -/
theorem fixA_evKD {V : Type} (ρ : V → Tree) (e : Expr (Option (Option V))) :
    ∃ m, EvKD ρ (fixA e) (fixOf (stepA ρ e)) m ∧ m ≤ fixBuild := by
  obtain ⟨n, hn, l⟩ := fixT_evalDisp (stepA ρ e)
  exact ⟨_, .app (.const fixT) fixT_not_K (absA_evKD ρ (absA e)) hn, by omega⟩

theorem fixA_val {V : Type} {ρ : V → Tree} {e : Expr (Option (Option V))} {r : Tree} {m : Nat}
    (h : EvKD ρ (fixA e) r m) : r = fixOf (stepA ρ e) := by
  obtain ⟨m', h', _⟩ := fixA_evKD ρ e
  exact (h.det h').1

theorem fixA_evK {V : Type} (ρ : V → Tree) (e : Expr (Option (Option V))) :
    EvK ρ (fixA e) (fixOf (stepA ρ e)) := by
  obtain ⟨m, h, _⟩ := fixA_evKD ρ e
  exact h.evK

/-- The step function applied to `X` builds the closure of the body. -/
theorem stepA_eval {V : Type} {ρ : V → Tree} {e : Expr (Option (Option V))} {X fx : Tree}
    (h : EvalD (stepA ρ e) X fx) : fx = lamA (ext ρ X) e :=
  (lamA_evalD_conv h).det (absA_evK _ e)

theorem stepA_evalD {V : Type} (ρ : V → Tree) (e : Expr (Option (Option V))) (X : Tree) :
    EvalD (stepA ρ e) X (lamA (ext ρ X) e) :=
  lamA_evalD (absA_evK _ e)

/-- **Unfolding the affine fixed point, in disp's units**: a call of the fixed
point runs the body with the fixed point and the argument bound, at a count
strictly below the call's. -/
theorem fixA_unfold {V : Type} {ρ : V → Tree} {e : Expr (Option (Option V))} {a r : Tree}
    {M : Nat} (h : EvalDisp (fixOf (stepA ρ e)) a r M) :
    ∃ m, EvKD (ext (ext ρ (fixOf (stepA ρ e))) a) e r m ∧ m < M := by
  obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold_disp h
  cases stepA_eval hfx
  obtain ⟨m, hm, l⟩ := lamA_disp_conv h'
  exact ⟨m, hm, by omega⟩

/-- **Folding**: the fixed point answers whatever the body answers. -/
theorem fixA_fold {V : Type} {ρ : V → Tree} {e : Expr (Option (Option V))} {a r : Tree}
    (h : EvK (ext (ext ρ (fixOf (stepA ρ e))) a) e r) : EvalD (fixOf (stepA ρ e)) a r :=
  fixT_fold_evalD (stepA_evalD ρ e _) (lamA_evalD h)

/-! ## Semantic types in disp's units -/

open Usage (Gr ITy)

/-- **Partial dependent functions with a lower usage bound, in disp's units.**
At index `n`, `f` is not a constant function if `lo ≥ 1`; if `f` is a
constant function `△ △ w`, then `w` has every type `B a` at the full index
(disp discards the argument and the K step for free); and a call on an
argument of `A` that costs `m ≤ j` steps of disp's count returns a result of
`B a` at `j - m`. -/
def SType.piP (lo : Gr) (A : SType) (B : Tree → SType) : SType where
  P := fun n f => (lo ≠ .zero → ∀ w, f ≠ fork leaf w)
    ∧ (∀ w, f = fork leaf w → ∀ j, j ≤ n → ∀ a, A.P j a → (B a).P j w)
    ∧ (∀ j, j ≤ n → ∀ a, A.P j a → ∀ r m, EvalDisp f a r m → m ≤ j → (B a).P (j - m) r)
  mono := fun ⟨h1, h2, h3⟩ =>
    ⟨h1, fun w hw j hj => h2 w hw j (by omega), fun j hj => h3 j (by omega)⟩

/-- **Total dependent functions with a lower usage bound.** A call on an
argument of `A` at index `j` terminates on disp's evaluator with a result of
`B a` at the same index. -/
def SType.piT (lo : Gr) (A : SType) (B : Tree → SType) : SType where
  P := fun n f => (lo ≠ .zero → ∀ w, f ≠ fork leaf w)
    ∧ ∀ j, j ≤ n → ∀ a, A.P j a → ∃ r, EvalD f a r ∧ (B a).P j r
  mono := fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (by omega)⟩

/-- The function type of the judgement with totality flag `tot`. -/
def SType.piF : Bool → Gr → SType → (Tree → SType) → SType
  | false => SType.piP
  | true => SType.piT

/-- A total function is a partial one. -/
theorem SType.piT_le_piP {lo : Gr} {A : SType} {B : Tree → SType} {n : Nat} {f : Tree}
    (h : (SType.piT lo A B).P n f) : (SType.piP lo A B).P n f := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro w hw j hj a ha
    subst hw
    obtain ⟨r, hr, hB⟩ := h2 j hj a ha
    cases hr
    exact hB
  · intro j hj a ha r m hm hmj
    obtain ⟨r', hr', hB⟩ := h2 j hj a ha
    cases hm.evalD.det hr'
    exact (B a).mono_le (by omega) hB

/-- The result type of an application `e₁ e₂` whose function has type
`Π a : A. B a` with lower bound `lo`: either `B` at the value of `e₂`, or, when
`lo = 0` and `e₁` was a constant function so that disp never evaluated `e₂`,
a result of `B a` for every `a` in `A`. -/
def SType.atArg {V : Type} (lo : Gr) (A : SType) (B : Tree → SType) (e : Expr V)
    (ρ : V → Tree) : SType where
  P := fun k r => (∃ a, EvK ρ e a ∧ (B a).P k r)
    ∨ (lo = .zero ∧ ∀ j, j ≤ k → ∀ a, A.P j a → (B a).P j r)
  mono := fun h => match h with
    | .inl ⟨a, ha, hB⟩ => .inl ⟨a, ha, (B a).mono hB⟩
    | .inr ⟨hlo, h⟩ => .inr ⟨hlo, fun j hj => h j (by omega)⟩

/-- **With `lo ≥ 1` the argument is always evaluated**: the result type is `B`
at the argument's value. -/
theorem SType.atArg_relevant {V : Type} {lo : Gr} {A : SType} {B : Tree → SType} {e : Expr V}
    {ρ : V → Tree} {k : Nat} {r : Tree} (hlo : lo ≠ .zero) (h : (SType.atArg lo A B e ρ).P k r) :
    ∃ a, EvK ρ e a ∧ (B a).P k r := by
  rcases h with h | ⟨h0, _⟩
  · exact h
  · exact absurd h0 hlo

/-- The arguments of `A` whose measure is below that of `c`. -/
def SType.below (μ : Tree → Nat) (c : Tree) (A : SType) : SType where
  P := fun n a => A.P n a ∧ μ a < μ c
  mono := fun ⟨h, l⟩ => ⟨A.mono h, l⟩

/-! ## The triage former -/

namespace Expr
variable {V : Type}

/-- **The triage former** applied to a scrutinee: `△ (△ w x) y s`. The three
branches are evaluated first (they are values, usually closures), the tree
`△ (△ w x) y` is built from them at no cost in disp's count, and it is then
applied to the scrutinee. -/
def triageE (w x y s : Expr V) : Expr V :=
  .app (.app (.app (.const leaf) (.app (.app (.const leaf) w) x)) y) s

theorem EvKD.cast {ρ : V → Tree} {e : Expr V} {r : Tree} {m m' : Nat} (h : EvKD ρ e r m)
    (hm : m = m') : EvKD ρ e r m' := hm ▸ h

/-- **The triage node is never a constant function**, so disp's K-discard
never skips the scrutinee: it is always evaluated. -/
theorem triage_not_K (w x y v : Tree) : fork (fork w x) y ≠ fork leaf v := fun h => by cases h

/-- Running the triage former, with disp's count: the branches and the
scrutinee cost what they cost, and the triage step what it costs. -/
theorem EvKD.triage {ρ : V → Tree} {w x y s : Expr V} {tw tx ty a r : Tree}
    {mw mx my ms mc : Nat} (hw : EvKD ρ w tw mw) (hx : EvKD ρ x tx mx) (hy : EvKD ρ y ty my)
    (hs : EvKD ρ s a ms) (hc : EvalDisp (fork (fork tw tx) ty) a r mc) :
    EvKD ρ (triageE w x y s) r (mw + mx + my + ms + mc) := by
  have h1 : EvKD ρ (.app (.app (.const leaf) w) x) (fork tw tx) (0 + mw + 0 + mx + 0) :=
    .app (.app (.const _) leaf_ne_K hw (EvalDisp.leaf _)) (stem_ne_K _) hx (EvalDisp.stem _ _)
  have h2 : EvKD ρ (.app (.app (.const leaf) (.app (.app (.const leaf) w) x)) y)
      (fork (fork tw tx) ty) (0 + (0 + mw + 0 + mx + 0) + 0 + my + 0) :=
    .app (.app (.const _) leaf_ne_K h1 (EvalDisp.leaf _)) (stem_ne_K _) hy (EvalDisp.stem _ _)
  exact (EvKD.app h2 (triage_not_K _ _ _) hs hc).cast (by omega)

/-- **Inverting the triage former.** Every run evaluates the three branches
and the scrutinee, then applies the triage node to the scrutinee's value. -/
theorem EvKD.triage_inv {ρ : V → Tree} {w x y s : Expr V} {r : Tree} {m : Nat}
    (h : EvKD ρ (triageE w x y s) r m) :
    ∃ tw tx ty a mw mx my ms mc, EvKD ρ w tw mw ∧ EvKD ρ x tx mx ∧ EvKD ρ y ty my
      ∧ EvKD ρ s a ms ∧ EvalDisp (fork (fork tw tx) ty) a r mc
      ∧ m = mw + mx + my + ms + mc := by
  have key : ∀ {t : Tree} {k : Nat},
      EvKD ρ (.app (.app (.const leaf) (.app (.app (.const leaf) w) x)) y) t k →
      ∃ tw tx ty mw mx my, EvKD ρ w tw mw ∧ EvKD ρ x tx mx ∧ EvKD ρ y ty my
        ∧ t = fork (fork tw tx) ty ∧ k = mw + mx + my := by
    intro t k h
    cases h with
    | appK h1 =>
      cases h1 with
      | appK h2 => cases h2
      | app h2 _ _ h4 => cases h2; cases h4
    | app h1 _ h2 h3 =>
      cases h1 with
      | appK h4 => cases h4
      | app h4 _ h5 h6 =>
        cases h4
        cases h6
        cases h5 with
        | appK h7 =>
          cases h7 with
          | appK h8 => cases h8
          | app h8 _ _ h9 => cases h8; cases h9
        | app h7 _ h8 h9 =>
          cases h7 with
          | appK h10 => cases h10
          | app h10 _ h11 h12 =>
            cases h10
            cases h12
            cases h9
            cases h3
            exact ⟨_, _, _, _, _, _, h11, h8, h2, rfl, by omega⟩
  cases h with
  | appK h1 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := key h1
    exact absurd e (triage_not_K _ _ _ _).symm
  | app h1 _ h2 h3 =>
    obtain ⟨tw, tx, ty, mw, mx, my, hw, hx, hy, rfl, rfl⟩ := key h1
    exact ⟨tw, tx, ty, _, mw, mx, my, _, _, hw, hx, hy, h2, h3, by omega⟩

/-- The triage former on disp's evaluator, without the count. -/
theorem EvK.triage {ρ : V → Tree} {w x y s : Expr V} {tw tx ty a r : Tree}
    (hw : EvK ρ w tw) (hx : EvK ρ x tx) (hy : EvK ρ y ty) (hs : EvK ρ s a)
    (hc : EvalD (fork (fork tw tx) ty) a r) : EvK ρ (triageE w x y s) r := by
  obtain ⟨_, hw⟩ := hw.evKD
  obtain ⟨_, hx⟩ := hx.evKD
  obtain ⟨_, hy⟩ := hy.evKD
  obtain ⟨_, hs⟩ := hs.evKD
  obtain ⟨_, hc⟩ := hc.disp
  exact (EvKD.triage hw hx hy hs hc).evK

end Expr

/-- The trees `u` with `△ u` in `A`. -/
def SType.ofStem (A : SType) : SType where
  P := fun n u => A.P n (stem u)
  mono := A.mono

/-- The trees `u` with `△ u v` in `A` for some `v`. -/
def SType.forkL (A : SType) : SType where
  P := fun n u => ∃ v, A.P n (fork u v)
  mono := fun ⟨v, h⟩ => ⟨v, A.mono h⟩

/-- The trees `v` with `△ u v` in `A`. -/
def SType.forkR (A : SType) (u : Tree) : SType where
  P := fun n v => A.P n (fork u v)
  mono := A.mono

/-- The guard on the branches of triage: `▷` in the partial reading, where the
triage step itself pays for it, and nothing in the total reading. -/
def SType.guardF : Bool → SType → SType
  | false, A => A.later
  | true, A => A

/-- The result type of triage: `B` at the scrutinee's value. Since the triage
node is never a constant function (`triage_not_K`), the scrutinee is always
evaluated and no `lo = 0` alternative is needed, unlike `SType.atArg`. -/
def SType.atVal {V : Type} (B : Tree → SType) (e : Expr V) (ρ : V → Tree) : SType where
  P := fun k r => ∃ a, EvK ρ e a ∧ (B a).P k r
  mono := fun ⟨a, ha, h⟩ => ⟨a, ha, (B a).mono h⟩

/-! ## Types, contexts and the judgement -/

/-- A type of the judgement: the skeleton `sk` records the usage intervals,
exactly as the types of `Usage.ITyped` do; `S` is the meaning, a step-indexed
type that may depend on the environment. -/
structure JTy (V : Type) where
  sk : ITy
  S : (V → Tree) → SType

/-- **The interval-graded dependent function type**
`Π_[lo, hi] a : A. B a`, partial or total according to `tot`. -/
def JTy.pi {V : Type} (tot : Bool) (lo hi : Gr) (A : JTy V) (kB : ITy)
    (B : (V → Tree) → Tree → SType) : JTy V :=
  ⟨.arr lo hi A.sk kB, fun ρ => SType.piF tot lo (A.S ρ) (B ρ)⟩

/-- The type of the leaf branch of a triage with result family `B`: `B △`,
one step later in the partial reading. -/
def JTy.leafBr {V : Type} (tot : Bool) (kB : ITy) (B : (V → Tree) → Tree → SType) : JTy V :=
  ⟨kB, fun ρ => (B ρ leaf).guardF tot⟩

/-- The type of the stem branch: a function sending each `u` with `△ u` in
`A` to `B (△ u)`, one step later in the partial reading. -/
def JTy.stemBr {V : Type} (tot : Bool) (lo hi : Gr) (A : JTy V) (kB : ITy)
    (B : (V → Tree) → Tree → SType) : JTy V :=
  ⟨.arr lo hi .base kB, fun ρ => (SType.piF tot lo (A.S ρ).ofStem (fun u => B ρ (stem u))).guardF tot⟩

/-- The type of the fork branch: a curried function sending `u` and `v` with
`△ u v` in `A` to `B (△ u v)`, one step later in the partial reading. -/
def JTy.forkBr {V : Type} (tot : Bool) (lo hi lo' hi' : Gr) (A : JTy V) (kB : ITy)
    (B : (V → Tree) → Tree → SType) : JTy V :=
  ⟨.arr lo hi .base (.arr lo' hi' .base kB), fun ρ => (SType.piF tot lo (A.S ρ).forkL
    (fun u => SType.piF tot lo' ((A.S ρ).forkR u) (fun v => B ρ (fork u v)))).guardF tot⟩

/-- A type, under one more binder. -/
def JTy.wk {V : Type} (T : JTy V) : JTy (Option V) :=
  ⟨T.sk, fun σ => T.S (fun x => σ (some x))⟩

/-- Extend a context. -/
def extJ {V : Type} (Γ : V → JTy V) (A : JTy V) : Option V → JTy (Option V)
  | none => A.wk
  | some x => (Γ x).wk

/-- The context of the body of `fixA e`: the recursive variable, whose type
`G ρ y` may depend on the argument `y`, then the argument. -/
def fixCtx {V : Type} (Γ : V → JTy V) (gsk : ITy) (G : (V → Tree) → Tree → SType) (A : JTy V) :
    Option (Option V) → JTy (Option (Option V))
  | none => ⟨A.sk, fun σ => A.S (fun x => σ (some (some x)))⟩
  | some none => ⟨gsk, fun σ => G (fun x => σ (some (some x))) (σ none)⟩
  | some (some x) => ⟨(Γ x).sk, fun σ => (Γ x).S (fun x => σ (some (some x)))⟩

/-- An environment inhabits a context at an index. -/
def JOk {V : Type} (Γ : V → JTy V) (n : Nat) (ρ : V → Tree) : Prop :=
  ∀ x, ((Γ x).S ρ).P n (ρ x)

theorem JOk.mono_le {V : Type} {Γ : V → JTy V} {m n : Nat} {ρ : V → Tree} (hρ : JOk Γ n ρ)
    (h : m ≤ n) : JOk Γ m ρ :=
  fun x => ((Γ x).S ρ).mono_le h (hρ x)

theorem JOk.extend {V : Type} {Γ : V → JTy V} {A : JTy V} {n : Nat} {ρ : V → Tree} {a : Tree}
    (hρ : JOk Γ n ρ) (ha : (A.S ρ).P n a) : JOk (extJ Γ A) n (ext ρ a)
  | none => ha
  | some x => hρ x

theorem JOk.fix {V : Type} {Γ : V → JTy V} {gsk : ITy} {G : (V → Tree) → Tree → SType}
    {A : JTy V} {n : Nat} {ρ : V → Tree} {X a : Tree} (hρ : JOk Γ n ρ) (hX : (G ρ a).P n X)
    (ha : (A.S ρ).P n a) : JOk (fixCtx Γ gsk G A) n (ext (ext ρ X) a)
  | none => ha
  | some none => hX
  | some (some x) => hρ x

/-- **The judgement** `Γ ⊢_tot e : T ▷ U`, with usage vector `U`. With
`tot = false` it is read as partial correctness in disp's units and has the
Löb rule; with `tot = true` it is read as total correctness and has only the
induction rule for recursion. Abstraction compiles by the affine bracket
abstraction `absA`, and the λ rule checks the interval as `Usage.ITyped`
does: the body's usage of the variable is at most `hi`, and its source
mentions the variable at least `lo` times. The triage rule takes a scrutinee
of any type `A` and a result family `B` over trees: the leaf branch has
`B △`, the stem branch sends `u` with `△ u` in `A` to `B (△ u)`, the fork
branch sends `u` and then `v` with `△ u v` in `A` to `B (△ u v)`, each one
step later in the partial reading; the result has `B` at the scrutinee's
value, and the usages of the four parts add up. -/
inductive JTyped : {V : Type} → Bool → (V → JTy V) → Expr V → JTy V → (V → Gr) → Prop where
  | var {V : Type} {tot : Bool} (Γ : V → JTy V) (x : V) {U : V → Gr} :
      Gr.one ≤ U x → JTyped tot Γ (.var x) (Γ x) U
  | const {V : Type} {tot : Bool} {Γ : V → JTy V} {t : Tree} {T : JTy V} {U : V → Gr} :
      (∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) → JTyped tot Γ (.const t) T U
  | app {V : Type} {tot : Bool} {Γ : V → JTy V} {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {U1 U2 : V → Gr} :
      JTyped tot Γ e1 (JTy.pi tot lo hi A kB B) U1 → JTyped tot Γ e2 A U2 →
      JTyped tot Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) e2 ρ⟩
        (fun x => U1 x + hi.atLeastOne * U2 x)
  | lapp {V : Type} {Γ : V → JTy V} {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {U1 U2 : V → Gr} :
      JTyped false Γ e1 ⟨.arr lo hi A.sk kB, fun ρ => (SType.piP lo (A.S ρ) (B ρ)).later⟩ U1 →
      JTyped false Γ e2 A U2 →
      JTyped false Γ (.app e1 e2) ⟨kB, fun ρ => (SType.atArg lo (A.S ρ) (B ρ) e2 ρ).later⟩
        (fun x => U1 x + hi.atLeastOne * U2 x)
  | lam {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr (Option V)} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {U : Option V → Gr} :
      JTyped tot (extJ Γ A) e ⟨kB, fun σ => B (fun x => σ (some x)) (σ none)⟩ U →
      U none ≤ hi → lo ≤ Gr.ofCount (occ e) →
      JTyped tot Γ (absA e) (JTy.pi tot lo hi A kB B) (fun x => U (some x))
  | fixL {V : Type} {Γ : V → JTy V} {e : Expr (Option (Option V))} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {U : Option (Option V) → Gr} :
      JTyped false (fixCtx Γ (.arr lo hi A.sk kB) (fun ρ _ => (SType.piP lo (A.S ρ) (B ρ)).later) A)
        e ⟨kB, fun σ => (B (fun x => σ (some (some x))) (σ none)).later⟩ U →
      U none ≤ hi →
      JTyped false Γ (fixA e) (JTy.pi false lo hi A kB B) (fun x => U (some (some x)))
  | fixI {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr (Option (Option V))} {lo hi : Gr}
      {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType} {U : Option (Option V) → Gr}
      (μ : Tree → Nat) :
      JTyped tot (fixCtx Γ (.arr lo hi A.sk kB)
          (fun ρ y => SType.piF tot lo ((A.S ρ).below μ y) (B ρ)) A)
        e ⟨kB, fun σ => B (fun x => σ (some (some x))) (σ none)⟩ U →
      U none ≤ hi →
      JTyped tot Γ (fixA e) (JTy.pi tot lo hi A kB B) (fun x => U (some (some x)))
  | triage {V : Type} {tot : Bool} {Γ : V → JTy V} {w x y s : Expr V} {A : JTy V} {kB : ITy}
      {B : (V → Tree) → Tree → SType} {lox hix loy hiy loz hiz : Gr} {Uw Ux Uy Us : V → Gr} :
      JTyped tot Γ w (JTy.leafBr tot kB B) Uw →
      JTyped tot Γ x (JTy.stemBr tot lox hix A kB B) Ux →
      JTyped tot Γ y (JTy.forkBr tot loy hiy loz hiz A kB B) Uy →
      JTyped tot Γ s A Us →
      JTyped tot Γ (triageE w x y s) ⟨kB, fun ρ => SType.atVal (B ρ) s ρ⟩
        (fun v => Uw v + Ux v + Uy v + Us v)
  | sub {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr V} {k : ITy}
      {S S' : (V → Tree) → SType} {U U' : V → Gr} :
      JTyped tot Γ e ⟨k, S⟩ U →
      (∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ e r → (S ρ).P n r → (S' ρ).P n r) →
      (∀ x, U x ≤ U' x) → JTyped tot Γ e ⟨k, S'⟩ U'

/-! ## Semantic typing -/

/-- **Partial semantic typing in disp's units.** In an environment that
inhabits the context at `n`, an evaluation with the K-discard costing
`m ≤ n` steps of disp's count returns an inhabitant at `n - m`. -/
def SemP {V : Type} (Γ : V → JTy V) (e : Expr V) (T : JTy V) : Prop :=
  ∀ n ρ, JOk Γ n ρ → ∀ r m, EvKD ρ e r m → m ≤ n → (T.S ρ).P (n - m) r

/-- **Total semantic typing.** In an environment that inhabits the context at
`n`, the expression evaluates, with the K-discard, to an inhabitant at `n`. -/
def SemT {V : Type} (Γ : V → JTy V) (e : Expr V) (T : JTy V) : Prop :=
  ∀ n ρ, JOk Γ n ρ → ∃ r, EvK ρ e r ∧ (T.S ρ).P n r

/-- Semantic typing, by the totality flag. -/
def SemJ {V : Type} : Bool → (V → JTy V) → Expr V → JTy V → Prop
  | false => SemP
  | true => SemT

section Sound
variable {V : Type} {Γ : V → JTy V}

theorem lamA_K_body {ρ : V → Tree} {e : Expr (Option V)} {w : Tree}
    (h : lamA ρ e = fork leaf w) (v : Tree) : EvKD (ext ρ v) e w 0 := by
  cases e with
  | var x =>
    cases x with
    | none => simp [lamA] at h
    | some x =>
      simp only [lamA, fork.injEq, true_and] at h
      subst h
      exact .var (some x)
  | const a =>
    simp only [lamA, fork.injEq, true_and] at h
    subst h
    exact .const a
  | app p q => simp [lamA] at h

theorem not_zero_of {lo : Gr} {f : Tree} (h : lo ≠ .zero → ∀ w, f ≠ fork leaf w) (w : Tree)
    (hw : f = fork leaf w) : lo = .zero :=
  Decidable.byContradiction fun hlo => h hlo w hw

theorem SemP.var (Γ : V → JTy V) (x : V) : SemP Γ (.var x) (Γ x) := by
  intro n ρ hρ r m h _
  cases h
  exact hρ x

theorem SemT.var (Γ : V → JTy V) (x : V) : SemT Γ (.var x) (Γ x) :=
  fun _ ρ hρ => ⟨ρ x, .var x, hρ x⟩

theorem SemP.const {t : Tree} {T : JTy V} (ht : ∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) :
    SemP Γ (.const t) T := by
  intro n ρ hρ r m h _
  cases h
  exact ht n ρ hρ

theorem SemT.const {t : Tree} {T : JTy V} (ht : ∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) :
    SemT Γ (.const t) T :=
  fun n ρ hρ => ⟨t, .const t, ht n ρ hρ⟩

theorem SemP.app {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h1 : SemP Γ e1 (JTy.pi false lo hi A kB B)) (h2 : SemP Γ e2 A) :
    SemP Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) e2 ρ⟩ := by
  intro n ρ hρ r m hev hm
  cases hev with
  | appK he1 =>
    obtain ⟨hnk, hK, _⟩ := h1 n ρ hρ _ m he1 hm
    exact .inr ⟨not_zero_of hnk _ rfl, fun j hj a ha => hK _ rfl j hj a ha⟩
  | @app _ _ f b _ m1 m2 m3 he1 hne he2 h3 =>
    obtain ⟨_, _, hD⟩ := h1 n ρ hρ f m1 he1 (by omega)
    have hb := h2 n ρ hρ b m2 he2 (by omega)
    refine .inl ⟨b, he2.evK, ?_⟩
    have := hD (n - m1 - m2) (by omega) b ((A.S ρ).mono_le (by omega) hb) r m3 h3 (by omega)
    rwa [show n - m1 - m2 - m3 = n - (m1 + m2 + m3) by omega] at this

theorem SemT.app {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h1 : SemT Γ e1 (JTy.pi true lo hi A kB B)) (h2 : SemT Γ e2 A) :
    SemT Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) e2 ρ⟩ := by
  intro n ρ hρ
  obtain ⟨f, he1, _, hf⟩ := h1 n ρ hρ
  obtain ⟨b, he2, hb⟩ := h2 n ρ hρ
  obtain ⟨r, hr, hB⟩ := hf n (Nat.le_refl n) b hb
  by_cases hK : ∃ w, f = fork leaf w
  · obtain ⟨w, rfl⟩ := hK
    cases hr
    exact ⟨_, .appK he1, .inl ⟨b, he2, hB⟩⟩
  · exact ⟨r, .app he1 (fun w e => hK ⟨w, e⟩) he2 hr, .inl ⟨b, he2, hB⟩⟩

theorem SemP.lapp {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h1 : SemP Γ e1 ⟨.arr lo hi A.sk kB, fun ρ => (SType.piP lo (A.S ρ) (B ρ)).later⟩)
    (h2 : SemP Γ e2 A) :
    SemP Γ (.app e1 e2) ⟨kB, fun ρ => (SType.atArg lo (A.S ρ) (B ρ) e2 ρ).later⟩ := by
  intro n ρ hρ r m hev hm
  cases hev with
  | appK he1 =>
    have hf := h1 n ρ hρ _ m he1 hm
    intro k hk
    obtain ⟨hnk, hK, _⟩ := hf k hk
    exact .inr ⟨not_zero_of hnk _ rfl, fun j hj a ha => hK _ rfl j hj a ha⟩
  | @app _ _ f b _ m1 m2 m3 he1 hne he2 h3 =>
    have hf := h1 n ρ hρ f m1 he1 (by omega)
    have hb := h2 n ρ hρ b m2 he2 (by omega)
    intro k hk
    obtain ⟨_, _, hD⟩ := hf (k + m3) (by omega)
    refine .inl ⟨b, he2.evK, ?_⟩
    have := hD (k + m3) (Nat.le_refl _) b ((A.S ρ).mono_le (by omega) hb) r m3 h3 (by omega)
    rwa [Nat.add_sub_cancel] at this

theorem SemP.lam {e : Expr (Option V)} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h : SemP (extJ Γ A) e ⟨kB, fun σ => B (fun x => σ (some x)) (σ none)⟩)
    (hlo : lo ≤ Gr.ofCount (occ e)) : SemP Γ (absA e) (JTy.pi false lo hi A kB B) := by
  intro n ρ hρ r m hev hm
  obtain ⟨e1, e2⟩ := hev.det (absA_evKD ρ e)
  subst e1 e2
  refine ⟨fun hz w => lamA_not_const (Usage.pos_of_lo hz hlo) w, ?_, ?_⟩
  · intro w hw j hj a ha
    exact h j (ext ρ a) ((hρ.mono_le (by omega)).extend ha) w 0 (lamA_K_body hw a)
      (Nat.zero_le _)
  · intro j hj a ha r M hM hMj
    obtain ⟨m', hm', l⟩ := lamA_disp_conv hM
    have := h j (ext ρ a) ((hρ.mono_le (by omega)).extend ha) r m' hm' (by omega)
    exact (B ρ a).mono_le (by omega) this

theorem SemT.lam {e : Expr (Option V)} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h : SemT (extJ Γ A) e ⟨kB, fun σ => B (fun x => σ (some x)) (σ none)⟩)
    (hlo : lo ≤ Gr.ofCount (occ e)) : SemT Γ (absA e) (JTy.pi true lo hi A kB B) := by
  intro n ρ hρ
  refine ⟨lamA ρ e, (absA_evKD ρ e).evK, fun hz w => lamA_not_const (Usage.pos_of_lo hz hlo) w,
    ?_⟩
  intro j hj a ha
  obtain ⟨r, hr, hB⟩ := h j (ext ρ a) ((hρ.mono_le hj).extend ha)
  exact ⟨r, lamA_evalD hr, hB⟩

/-- **The Löb rule, in disp's units.** -/
theorem SemP.fixL {e : Expr (Option (Option V))} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType}
    (h : SemP (fixCtx Γ (.arr lo hi A.sk kB) (fun ρ _ => (SType.piP lo (A.S ρ) (B ρ)).later) A)
      e ⟨kB, fun σ => (B (fun x => σ (some (some x))) (σ none)).later⟩) :
    SemP Γ (fixA e) (JTy.pi false lo hi A kB B) := by
  intro n ρ hρ r m hev hm
  cases fixA_val hev
  suffices key : ∀ k, k ≤ n → (SType.piP lo (A.S ρ) (B ρ)).P k (fixOf (stepA ρ e)) from
    key (n - m) (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => fixOf_not_K _, fun w hw => absurd hw (fixOf_not_K _ w),
      fun j hj a _ r M hM hMj => absurd (fixOf_pos hM) (by omega)⟩
  | succ k ih =>
    intro hk
    refine ⟨fun _ => fixOf_not_K _, fun w hw => absurd hw (fixOf_not_K _ w), ?_⟩
    intro j hj a ha r M hM hMj
    obtain ⟨m', hm', l⟩ := fixA_unfold hM
    have hX : (SType.piP lo (A.S ρ) (B ρ)).later.P j (fixOf (stepA ρ e)) :=
      fun i hi => (SType.piP lo (A.S ρ) (B ρ)).mono_le (by omega) (ih (by omega))
    have := h j _ (JOk.fix (hρ.mono_le (by omega)) hX ha) r m' hm' (by omega)
    exact this (j - M) (by omega)

/-- **The induction rule, partial reading.** -/
theorem SemP.fixI {e : Expr (Option (Option V))} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType} (μ : Tree → Nat)
    (h : SemP (fixCtx Γ (.arr lo hi A.sk kB)
        (fun ρ y => SType.piF false lo ((A.S ρ).below μ y) (B ρ)) A)
      e ⟨kB, fun σ => B (fun x => σ (some (some x))) (σ none)⟩) :
    SemP Γ (fixA e) (JTy.pi false lo hi A kB B) := by
  intro n ρ hρ r m hev hm
  cases fixA_val hev
  have key : ∀ c a, μ a < c → ∀ j, j ≤ n → (A.S ρ).P j a → ∀ r M,
      EvalDisp (fixOf (stepA ρ e)) a r M → M ≤ j → (B ρ a).P (j - M) r := by
    intro c
    induction c with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ c ih =>
      intro a hac j hj ha r M hM hMj
      obtain ⟨m', hm', l⟩ := fixA_unfold hM
      have hX : (SType.piP lo ((A.S ρ).below μ a) (B ρ)).P j (fixOf (stepA ρ e)) :=
        ⟨fun _ => fixOf_not_K _, fun w hw => absurd hw (fixOf_not_K _ w),
         fun j' hj' a' ha' r' M' hM' hM'j =>
           ih a' (by have := ha'.2; omega) j' (by omega) ha'.1 r' M' hM' hM'j⟩
      have := h j _ (JOk.fix (hρ.mono_le hj) hX ha) r m' hm' (by omega)
      exact (B ρ a).mono_le (by omega) this
  exact ⟨fun _ => fixOf_not_K _, fun w hw => absurd hw (fixOf_not_K _ w),
    fun j hj a ha r M hM hMj => key (μ a + 1) a (by omega) j (by omega) ha r M hM hMj⟩

/-- **The induction rule, total reading**: termination on disp's evaluator. -/
theorem SemT.fixI {e : Expr (Option (Option V))} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType} (μ : Tree → Nat)
    (h : SemT (fixCtx Γ (.arr lo hi A.sk kB)
        (fun ρ y => SType.piF true lo ((A.S ρ).below μ y) (B ρ)) A)
      e ⟨kB, fun σ => B (fun x => σ (some (some x))) (σ none)⟩) :
    SemT Γ (fixA e) (JTy.pi true lo hi A kB B) := by
  intro n ρ hρ
  refine ⟨fixOf (stepA ρ e), fixA_evK ρ e, fun _ => fixOf_not_K _, ?_⟩
  have key : ∀ c a, μ a < c → ∀ j, j ≤ n → (A.S ρ).P j a →
      ∃ r, EvalD (fixOf (stepA ρ e)) a r ∧ (B ρ a).P j r := by
    intro c
    induction c with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ c ih =>
      intro a hac j hj ha
      have hX : (SType.piT lo ((A.S ρ).below μ a) (B ρ)).P j (fixOf (stepA ρ e)) :=
        ⟨fun _ => fixOf_not_K _,
         fun j' hj' a' ha' => ih a' (by have := ha'.2; omega) j' (by omega) ha'.1⟩
      obtain ⟨r, hr, hB⟩ := h j _ (JOk.fix (hρ.mono_le hj) hX ha)
      exact ⟨r, fixA_fold hr, hB⟩
  exact fun j hj a ha => key (μ a + 1) a (by omega) j hj ha

/-- **The triage rule, partial reading.** The branches may be typed one step
later, since the triage step on a stem or a fork, and the step that returns
the leaf branch, are paid for in disp's count. -/
theorem SemP.triage {w x y s : Expr V} {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType}
    {lox hix loy hiy loz hiz : Gr}
    (hw : SemP Γ w (JTy.leafBr false kB B)) (hx : SemP Γ x (JTy.stemBr false lox hix A kB B))
    (hy : SemP Γ y (JTy.forkBr false loy hiy loz hiz A kB B)) (hs : SemP Γ s A) :
    SemP Γ (triageE w x y s) ⟨kB, fun ρ => SType.atVal (B ρ) s ρ⟩ := by
  intro n ρ hρ r m hev hm
  obtain ⟨tw, tx, ty, a, mw, mx, my, ms, mc, ew, ex, ey, es, ec, hmeq⟩ := hev.triage_inv
  have ha := hs n ρ hρ a ms es (by omega)
  refine ⟨a, es.evK, ?_⟩
  cases ec with
  | tleaf =>
    exact hw n ρ hρ r mw ew (by omega) _ (by omega)
  | @tstem _ _ _ u _ n' h1 =>
    have hX := hx n ρ hρ tx mx ex (by omega) (n - m + n') (by omega)
    have := hX.2.2 (n - m + n') (Nat.le_refl _) u ((A.S ρ).mono_le (by omega) ha) r n' h1
      (by omega)
    rwa [Nat.add_sub_cancel] at this
  | @tfork _ _ _ u v yu _ n1 n2 h1 h2 =>
    have hY := hy n ρ hρ ty my ey (by omega) (n - m + n1 + n2) (by omega)
    have hyu := hY.2.2 (n - m + n1 + n2) (Nat.le_refl _) u ⟨v, (A.S ρ).mono_le (by omega) ha⟩
      yu n1 h1 (by omega)
    have := hyu.2.2 (n - m + n1 + n2 - n1) (Nat.le_refl _) v ((A.S ρ).mono_le (by omega) ha)
      r n2 h2 (by omega)
    rwa [show n - m + n1 + n2 - n1 - n2 = n - m by omega] at this

/-- **The triage rule, total reading.** -/
theorem SemT.triage {w x y s : Expr V} {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType}
    {lox hix loy hiy loz hiz : Gr}
    (hw : SemT Γ w (JTy.leafBr true kB B)) (hx : SemT Γ x (JTy.stemBr true lox hix A kB B))
    (hy : SemT Γ y (JTy.forkBr true loy hiy loz hiz A kB B)) (hs : SemT Γ s A) :
    SemT Γ (triageE w x y s) ⟨kB, fun ρ => SType.atVal (B ρ) s ρ⟩ := by
  intro n ρ hρ
  obtain ⟨tw, ew, hw⟩ := hw n ρ hρ
  obtain ⟨tx, ex, hx⟩ := hx n ρ hρ
  obtain ⟨ty, ey, hy⟩ := hy n ρ hρ
  obtain ⟨a, es, ha⟩ := hs n ρ hρ
  cases a with
  | leaf => exact ⟨tw, EvK.triage ew ex ey es (.tleaf _ _ _), leaf, es, hw⟩
  | stem u =>
    obtain ⟨r, hr, hB⟩ := hx.2 n (Nat.le_refl n) u ha
    exact ⟨r, EvK.triage ew ex ey es (.tstem hr), _, es, hB⟩
  | fork u v =>
    obtain ⟨yu, hyu, hY⟩ := hy.2 n (Nat.le_refl n) u ⟨v, ha⟩
    obtain ⟨r, hr, hB⟩ := hY.2 n (Nat.le_refl n) v ha
    exact ⟨r, EvK.triage ew ex ey es (.tfork hyu hr), _, es, hB⟩

theorem SemP.sub {e : Expr V} {k : ITy} {S S' : (V → Tree) → SType}
    (h : SemP Γ e ⟨k, S⟩) (hs : ∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ e r → (S ρ).P n r → (S' ρ).P n r) :
    SemP Γ e ⟨k, S'⟩ :=
  fun n ρ hρ r m hev hm =>
    hs (n - m) ρ (hρ.mono_le (by omega)) r hev.evK (h n ρ hρ r m hev hm)

theorem SemT.sub {e : Expr V} {k : ITy} {S S' : (V → Tree) → SType}
    (h : SemT Γ e ⟨k, S⟩) (hs : ∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ e r → (S ρ).P n r → (S' ρ).P n r) :
    SemT Γ e ⟨k, S'⟩ := by
  intro n ρ hρ
  obtain ⟨r, hr, hS⟩ := h n ρ hρ
  exact ⟨r, hr, hs n ρ hρ r hr hS⟩

end Sound

/-- **Soundness.** Every derivation is a semantic typing: partial correctness
in disp's units for `tot = false`, termination with correctness for
`tot = true`. -/
theorem JTyped.sound {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr V} {T : JTy V}
    {U : V → Gr} (h : JTyped tot Γ e T U) : SemJ tot Γ e T := by
  induction h with
  | @var _ tot Γ x _ _ =>
    cases tot
    · exact SemP.var Γ x
    · exact SemT.var Γ x
  | @const _ tot _ _ _ _ ht =>
    cases tot
    · exact SemP.const ht
    · exact SemT.const ht
  | @app _ tot _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    cases tot
    · exact SemP.app ih1 ih2
    · exact SemT.app ih1 ih2
  | lapp _ _ ih1 ih2 => exact SemP.lapp ih1 ih2
  | @lam _ tot _ _ _ _ _ _ _ _ _ _ hlo ih =>
    cases tot
    · exact SemP.lam ih hlo
    · exact SemT.lam ih hlo
  | fixL _ _ ih => exact SemP.fixL ih
  | @fixI _ tot _ _ _ _ _ _ _ _ μ _ _ ih =>
    cases tot
    · exact SemP.fixI μ ih
    · exact SemT.fixI μ ih
  | @triage _ tot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihw ihx ihy ihs =>
    cases tot
    · exact SemP.triage ihw ihx ihy ihs
    · exact SemT.triage ihw ihx ihy ihs
  | @sub _ tot _ _ _ _ _ _ _ _ hs _ ih =>
    cases tot
    · exact SemP.sub ih hs
    · exact SemT.sub ih hs

theorem JTyped.soundP {V : Type} {Γ : V → JTy V} {e : Expr V} {T : JTy V} {U : V → Gr}
    (h : JTyped false Γ e T U) : SemP Γ e T := h.sound

theorem JTyped.soundT {V : Type} {Γ : V → JTy V} {e : Expr V} {T : JTy V} {U : V → Gr}
    (h : JTyped true Γ e T U) : SemT Γ e T := h.sound

/-! ## What a derivation guarantees -/

/-- **Values of a function type with `lo ≥ 1` are never constant functions**,
in either reading, in any environment that inhabits the context at every
index. -/
theorem JTyped.not_const {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr V} {lo hi : Gr}
    {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType} {U : V → Gr}
    (h : JTyped tot Γ e (JTy.pi tot lo hi A kB B) U) (hlo : lo ≠ .zero) {ρ : V → Tree}
    (hρ : ∀ n, JOk Γ n ρ) {f : Tree} (hev : EvK ρ e f) : ∀ w, f ≠ fork leaf w := by
  cases tot
  · obtain ⟨m, hm⟩ := hev.evKD
    exact (h.soundP m ρ (hρ m) f m hm (Nat.le_refl m)).1 hlo
  · obtain ⟨r, hr, hT⟩ := h.soundT 0 ρ (hρ 0)
    cases hev.det hr
    exact hT.1 hlo

/-- The empty context. -/
def emptyJ : Empty → JTy Empty := fun x => nomatch x

theorem emptyJ_ok (n : Nat) : JOk emptyJ n ρ0 := fun x => nomatch x

/-- **Adequacy, partial reading.** The value of a closed expression inhabits
its type at every index. -/
theorem JTyped.adequateP {e : Expr Empty} {T : JTy Empty} {U : Empty → Gr}
    (h : JTyped false emptyJ e T U) {r : Tree} {m : Nat} (hev : EvKD ρ0 e r m) :
    ∀ n, (T.S ρ0).P n r := by
  intro n
  have := h.soundP (n + m) ρ0 (emptyJ_ok _) r m hev (by omega)
  rwa [Nat.add_sub_cancel] at this

/-- **Adequacy, total reading.** A closed expression evaluates, and its value
inhabits its type at every index. -/
theorem JTyped.adequateT {e : Expr Empty} {T : JTy Empty} {U : Empty → Gr}
    (h : JTyped true emptyJ e T U) : ∃ r, EvK ρ0 e r ∧ ∀ n, (T.S ρ0).P n r := by
  obtain ⟨r, hr, _⟩ := h.soundT 0 ρ0 (emptyJ_ok 0)
  refine ⟨r, hr, fun n => ?_⟩
  obtain ⟨r', hr', hT⟩ := h.soundT n ρ0 (emptyJ_ok n)
  cases hr.det hr'
  exact hT

/-- **Partial correctness on disp's evaluator.** A closed expression typed in
the partial reading at `Π_[lo,hi] a : C. D a`, with `C` and `D` index-free,
evaluates only to trees whose every result on an argument satisfying `C`
satisfies `D`. -/
theorem JTyped.partial_correct {e : Expr Empty} {lo hi : Gr} {kA kB : ITy} {C : Tree → Prop}
    {D : Tree → Tree → Prop} {U : Empty → Gr}
    (h : JTyped false emptyJ e
      (JTy.pi false lo hi ⟨kA, fun _ => SType.ofPred C⟩ kB (fun _ a => SType.ofPred (D a))) U)
    {f : Tree} (hev : EvK ρ0 e f) : ∀ a r, C a → EvalD f a r → D a r := by
  obtain ⟨m, hm⟩ := hev.evKD
  intro a r ha hr
  obtain ⟨M, hM⟩ := hr.disp
  exact (h.adequateP hm M).2.2 M (Nat.le_refl M) a ha r M hM (Nat.le_refl M)

/-- **Termination and correctness on disp's evaluator.** A closed expression
typed in the total reading, where the only recursion rule is the induction
rule, evaluates to a tree that answers every argument satisfying `C`, on
`EvalD`, with a result satisfying `D`. -/
theorem JTyped.total_correct {e : Expr Empty} {lo hi : Gr} {kA kB : ITy} {C : Tree → Prop}
    {D : Tree → Tree → Prop} {U : Empty → Gr}
    (h : JTyped true emptyJ e
      (JTy.pi true lo hi ⟨kA, fun _ => SType.ofPred C⟩ kB (fun _ a => SType.ofPred (D a))) U) :
    ∃ f, EvK ρ0 e f ∧ ∀ a, C a → ∃ r, EvalD f a r ∧ D a r := by
  obtain ⟨f, hf, hT⟩ := h.adequateT
  exact ⟨f, hf, fun a ha => (hT 0).2 0 (Nat.le_refl 0) a ha⟩

/-! ## Costs in the judgement

The total reading with costs. A function type carries a bound on what a call
costs in disp's count, as a function of the argument, and a derivation
carries a bound on what evaluating the expression costs, as a function of
the environment. The induction rule takes a cost function `c` and asks that
the body, with recursive calls at `c` on smaller arguments, plus one
unfolding (the two `overhead`s and `fixOverhead`), fit in `c` at the
argument: this is the recurrence of `fix_total_cost`, whose bound
`T (μ a)` is the case `c ρ a = T (μ a)`. -/

/-- **Total dependent functions with a cost bound.** At index `n`, `f` is not
a constant function if `lo ≥ 1`, and a call on an argument `a` of `A` at an
index `j ≤ n` runs on disp's evaluator within `c a` steps to a result of
`B a` at `j`. -/
def SType.piC (lo : Gr) (A : SType) (B : Tree → SType) (c : Tree → Nat) : SType where
  P := fun n f => (lo ≠ .zero → ∀ w, f ≠ fork leaf w)
    ∧ ∀ j, j ≤ n → ∀ a, A.P j a → ∃ r m, EvalDisp f a r m ∧ m ≤ c a ∧ (B a).P j r
  mono := fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (by omega)⟩

/-- A function with a cost bound is a total function. -/
theorem SType.piC_le_piT {lo : Gr} {A : SType} {B : Tree → SType} {c : Tree → Nat} {n : Nat}
    {f : Tree} (h : (SType.piC lo A B c).P n f) : (SType.piT lo A B).P n f :=
  ⟨h.1, fun j hj a ha => by
    obtain ⟨r, m, hm, _, hB⟩ := h.2 j hj a ha
    exact ⟨r, hm.evalD, hB⟩⟩

/-- The function type with a cost bound, `Π_[lo,hi] a : A. B a` within
`c a` steps. -/
def JTy.piC {V : Type} (lo hi : Gr) (A : JTy V) (kB : ITy) (B : (V → Tree) → Tree → SType)
    (c : (V → Tree) → Tree → Nat) : JTy V :=
  ⟨.arr lo hi A.sk kB, fun ρ => SType.piC lo (A.S ρ) (B ρ) (c ρ)⟩

/-- What the triage step and the branch call cost on a scrutinee, when the
stem branch costs `cx`, the fork branch `cy` on its first argument and the
function it returns `cz` on its second. -/
def triCost (cx : Tree → Nat) (cy : Tree → Nat) (cz : Tree → Tree → Nat) : Tree → Nat
  | leaf => 1
  | stem u => cx u + 1
  | fork u v => cy u + cz u v + 1

/-- **The judgement with costs**, `Γ ⊢ e : T ▷ U ⊳ K`, in the total reading:
`K ρ` bounds what evaluating `e` in `ρ` costs in disp's count. Variables,
constants and closures cost nothing to evaluate; an application costs its
two parts and the call, where the call is bounded by the function type's
cost at the argument's value; the triage former costs its parts and
`triCost`; the fixed point costs `fixBuild` to build, and its calls are
bounded by the cost function of the induction rule. The side conditions on
costs are semantic, as the premises of `const` and `sub` are. -/
inductive JTypedC : {V : Type} → (V → JTy V) → Expr V → JTy V → (V → Gr) →
    ((V → Tree) → Nat) → Prop where
  | var {V : Type} (Γ : V → JTy V) (x : V) {U : V → Gr} :
      Gr.one ≤ U x → JTypedC Γ (.var x) (Γ x) U (fun _ => 0)
  | const {V : Type} {Γ : V → JTy V} {t : Tree} {T : JTy V} {U : V → Gr} :
      (∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) → JTypedC Γ (.const t) T U (fun _ => 0)
  | app {V : Type} {Γ : V → JTy V} {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {c : (V → Tree) → Tree → Nat}
      {U1 U2 : V → Gr} {K1 K2 K3 : (V → Tree) → Nat} :
      JTypedC Γ e1 (JTy.piC lo hi A kB B c) U1 K1 → JTypedC Γ e2 A U2 K2 →
      (∀ n ρ, JOk Γ n ρ → ∀ a, EvK ρ e2 a → (A.S ρ).P n a → c ρ a ≤ K3 ρ) →
      JTypedC Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) e2 ρ⟩
        (fun x => U1 x + hi.atLeastOne * U2 x) (fun ρ => K1 ρ + K2 ρ + K3 ρ)
  | lam {V : Type} {Γ : V → JTy V} {e : Expr (Option V)} {lo hi : Gr} {A : JTy V}
      {kB : ITy} {B : (V → Tree) → Tree → SType} {U : Option V → Gr}
      {K : (Option V → Tree) → Nat} :
      JTypedC (extJ Γ A) e ⟨kB, fun σ => B (fun x => σ (some x)) (σ none)⟩ U K →
      U none ≤ hi → lo ≤ Gr.ofCount (occ e) →
      JTypedC Γ (absA e) (JTy.piC lo hi A kB B (fun ρ a => K (ext ρ a) + overhead e))
        (fun x => U (some x)) (fun _ => 0)
  | fixI {V : Type} {Γ : V → JTy V} {e : Expr (Option (Option V))} {lo hi : Gr}
      {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType} {U : Option (Option V) → Gr}
      {K : (Option (Option V) → Tree) → Nat} (μ : Tree → Nat) (c : (V → Tree) → Tree → Nat) :
      JTypedC (fixCtx Γ (.arr lo hi A.sk kB)
          (fun ρ y => SType.piC lo ((A.S ρ).below μ y) (B ρ) (c ρ)) A)
        e ⟨kB, fun σ => B (fun x => σ (some (some x))) (σ none)⟩ U K →
      U none ≤ hi →
      (∀ n ρ X a, JOk Γ n ρ → (A.S ρ).P n a →
        K (ext (ext ρ X) a) + overhead (absA e) + overhead e + fixOverhead ≤ c ρ a) →
      JTypedC Γ (fixA e) (JTy.piC lo hi A kB B c) (fun x => U (some (some x)))
        (fun _ => fixBuild)
  | triage {V : Type} {Γ : V → JTy V} {w x y s : Expr V} {A : JTy V} {kB : ITy}
      {B : (V → Tree) → Tree → SType} {lox hix loy hiy loz hiz : Gr}
      {cx cy : (V → Tree) → Tree → Nat} {cz : (V → Tree) → Tree → Tree → Nat}
      {Uw Ux Uy Us : V → Gr} {Kw Kx Ky Ks Kc : (V → Tree) → Nat} :
      JTypedC Γ w ⟨kB, fun ρ => B ρ leaf⟩ Uw Kw →
      JTypedC Γ x ⟨.arr lox hix .base kB,
        fun ρ => SType.piC lox (A.S ρ).ofStem (fun u => B ρ (stem u)) (cx ρ)⟩ Ux Kx →
      JTypedC Γ y ⟨.arr loy hiy .base (.arr loz hiz .base kB),
        fun ρ => SType.piC loy (A.S ρ).forkL
          (fun u => SType.piC loz ((A.S ρ).forkR u) (fun v => B ρ (fork u v)) (cz ρ u))
          (cy ρ)⟩ Uy Ky →
      JTypedC Γ s A Us Ks →
      (∀ n ρ, JOk Γ n ρ → ∀ a, EvK ρ s a → (A.S ρ).P n a →
        triCost (cx ρ) (cy ρ) (cz ρ) a ≤ Kc ρ) →
      JTypedC Γ (triageE w x y s) ⟨kB, fun ρ => SType.atVal (B ρ) s ρ⟩
        (fun v => Uw v + Ux v + Uy v + Us v) (fun ρ => Kw ρ + Kx ρ + Ky ρ + Ks ρ + Kc ρ)
  | sub {V : Type} {Γ : V → JTy V} {e : Expr V} {k : ITy}
      {S S' : (V → Tree) → SType} {U U' : V → Gr} {K K' : (V → Tree) → Nat} :
      JTypedC Γ e ⟨k, S⟩ U K →
      (∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ e r → (S ρ).P n r → (S' ρ).P n r) →
      (∀ x, U x ≤ U' x) → (∀ n ρ, JOk Γ n ρ → K ρ ≤ K' ρ) → JTypedC Γ e ⟨k, S'⟩ U' K'

/-- **Semantic typing with costs.** In an environment that inhabits the
context at `n`, the expression evaluates with the K-discard, within `K ρ`
steps of disp's count, to an inhabitant at `n`. -/
def SemC {V : Type} (Γ : V → JTy V) (e : Expr V) (T : JTy V) (K : (V → Tree) → Nat) : Prop :=
  ∀ n ρ, JOk Γ n ρ → ∃ r m, EvKD ρ e r m ∧ m ≤ K ρ ∧ (T.S ρ).P n r

theorem SemC.semT {V : Type} {Γ : V → JTy V} {e : Expr V} {T : JTy V} {K : (V → Tree) → Nat}
    (h : SemC Γ e T K) : SemT Γ e T := fun n ρ hρ => by
  obtain ⟨r, m, hm, _, hT⟩ := h n ρ hρ
  exact ⟨r, hm.evK, hT⟩

section SoundC
variable {V : Type} {Γ : V → JTy V}

theorem SemC.var (Γ : V → JTy V) (x : V) : SemC Γ (.var x) (Γ x) (fun _ => 0) :=
  fun _ ρ hρ => ⟨ρ x, 0, .var x, Nat.le_refl _, hρ x⟩

theorem SemC.const {t : Tree} {T : JTy V} (ht : ∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) :
    SemC Γ (.const t) T (fun _ => 0) :=
  fun n ρ hρ => ⟨t, 0, .const t, Nat.le_refl _, ht n ρ hρ⟩

theorem SemC.app {e1 e2 : Expr V} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType} {c : (V → Tree) → Tree → Nat} {K1 K2 K3 : (V → Tree) → Nat}
    (h1 : SemC Γ e1 (JTy.piC lo hi A kB B c) K1) (h2 : SemC Γ e2 A K2)
    (h3 : ∀ n ρ, JOk Γ n ρ → ∀ a, EvK ρ e2 a → (A.S ρ).P n a → c ρ a ≤ K3 ρ) :
    SemC Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) e2 ρ⟩
      (fun ρ => K1 ρ + K2 ρ + K3 ρ) := by
  intro n ρ hρ
  obtain ⟨f, m1, he1, l1, _, hf⟩ := h1 n ρ hρ
  obtain ⟨b, m2, he2, l2, hb⟩ := h2 n ρ hρ
  obtain ⟨r, m3, hr, l3, hB⟩ := hf n (Nat.le_refl n) b hb
  have l3' := h3 n ρ hρ b he2.evK hb
  by_cases hK : ∃ w, f = fork leaf w
  · obtain ⟨w, rfl⟩ := hK
    cases hr
    exact ⟨_, m1, .appK he1, by dsimp only; omega, .inl ⟨b, he2.evK, hB⟩⟩
  · exact ⟨r, _, .app he1 (fun w e => hK ⟨w, e⟩) he2 hr, by dsimp only; omega, .inl ⟨b, he2.evK, hB⟩⟩

theorem SemC.lam {e : Expr (Option V)} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType} {K : (Option V → Tree) → Nat}
    (h : SemC (extJ Γ A) e ⟨kB, fun σ => B (fun x => σ (some x)) (σ none)⟩ K)
    (hlo : lo ≤ Gr.ofCount (occ e)) :
    SemC Γ (absA e) (JTy.piC lo hi A kB B (fun ρ a => K (ext ρ a) + overhead e))
      (fun _ => 0) := by
  intro n ρ hρ
  refine ⟨lamA ρ e, 0, absA_evKD ρ e, Nat.le_refl _,
    fun hz w => lamA_not_const (Usage.pos_of_lo hz hlo) w, fun j hj a ha => ?_⟩
  obtain ⟨r, m, hm, l, hB⟩ := h j (ext ρ a) ((hρ.mono_le hj).extend ha)
  obtain ⟨N, hN, lN⟩ := lamA_disp_le hm
  exact ⟨r, N, hN, by dsimp only; omega, hB⟩

/-- **The induction rule with a cost recurrence**, on disp's evaluator: the
argument of `fix_total_cost`, inside the judgement. -/
theorem SemC.fixI {e : Expr (Option (Option V))} {lo hi : Gr} {A : JTy V} {kB : ITy}
    {B : (V → Tree) → Tree → SType} {K : (Option (Option V) → Tree) → Nat} (μ : Tree → Nat)
    (c : (V → Tree) → Tree → Nat)
    (h : SemC (fixCtx Γ (.arr lo hi A.sk kB)
        (fun ρ y => SType.piC lo ((A.S ρ).below μ y) (B ρ) (c ρ)) A)
      e ⟨kB, fun σ => B (fun x => σ (some (some x))) (σ none)⟩ K)
    (hK : ∀ n ρ X a, JOk Γ n ρ → (A.S ρ).P n a →
      K (ext (ext ρ X) a) + overhead (absA e) + overhead e + fixOverhead ≤ c ρ a) :
    SemC Γ (fixA e) (JTy.piC lo hi A kB B c) (fun _ => fixBuild) := by
  intro n ρ hρ
  obtain ⟨m0, h0, l0⟩ := fixA_evKD ρ e
  refine ⟨fixOf (stepA ρ e), m0, h0, l0, fun _ => fixOf_not_K _, ?_⟩
  have key : ∀ k a, μ a < k → ∀ j, j ≤ n → (A.S ρ).P j a →
      ∃ r m, EvalDisp (fixOf (stepA ρ e)) a r m ∧ m ≤ c ρ a ∧ (B ρ a).P j r := by
    intro k
    induction k with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro a hak j hj ha
      have hX : (SType.piC lo ((A.S ρ).below μ a) (B ρ) (c ρ)).P j (fixOf (stepA ρ e)) :=
        ⟨fun _ => fixOf_not_K _,
         fun j' hj' a' ha' => ih a' (by have := ha'.2; omega) j' (by omega) ha'.1⟩
      obtain ⟨r, m, hm, l, hB⟩ := h j _ (JOk.fix (hρ.mono_le hj) hX ha)
      obtain ⟨n1, e1, l1⟩ :=
        lamA_disp_le (ρ := ρ) (v := fixOf (stepA ρ e)) (absA_evKD (ext ρ (fixOf (stepA ρ e))) e)
      obtain ⟨n2, e2, l2⟩ := lamA_disp_le hm
      obtain ⟨N, eN, lN⟩ := fixT_fold_disp e1 e2
      have := hK j ρ (fixOf (stepA ρ e)) a (hρ.mono_le hj) ha
      exact ⟨r, N, eN, by omega, hB⟩
  exact fun j hj a ha => key (μ a + 1) a (by omega) j hj ha

theorem SemC.triage {w x y s : Expr V} {A : JTy V} {kB : ITy} {B : (V → Tree) → Tree → SType}
    {lox hix loy hiy loz hiz : Gr} {cx cy : (V → Tree) → Tree → Nat}
    {cz : (V → Tree) → Tree → Tree → Nat} {Kw Kx Ky Ks Kc : (V → Tree) → Nat}
    (hw : SemC Γ w ⟨kB, fun ρ => B ρ leaf⟩ Kw)
    (hx : SemC Γ x ⟨.arr lox hix .base kB,
      fun ρ => SType.piC lox (A.S ρ).ofStem (fun u => B ρ (stem u)) (cx ρ)⟩ Kx)
    (hy : SemC Γ y ⟨.arr loy hiy .base (.arr loz hiz .base kB),
      fun ρ => SType.piC loy (A.S ρ).forkL
        (fun u => SType.piC loz ((A.S ρ).forkR u) (fun v => B ρ (fork u v)) (cz ρ u))
        (cy ρ)⟩ Ky)
    (hs : SemC Γ s A Ks)
    (hc : ∀ n ρ, JOk Γ n ρ → ∀ a, EvK ρ s a → (A.S ρ).P n a →
      triCost (cx ρ) (cy ρ) (cz ρ) a ≤ Kc ρ) :
    SemC Γ (triageE w x y s) ⟨kB, fun ρ => SType.atVal (B ρ) s ρ⟩
      (fun ρ => Kw ρ + Kx ρ + Ky ρ + Ks ρ + Kc ρ) := by
  intro n ρ hρ
  obtain ⟨tw, mw, ew, lw, hw⟩ := hw n ρ hρ
  obtain ⟨tx, mx, ex, lx, hx⟩ := hx n ρ hρ
  obtain ⟨ty, my, ey, ly, hy⟩ := hy n ρ hρ
  obtain ⟨a, ms, es, ls, ha⟩ := hs n ρ hρ
  have lc := hc n ρ hρ a es.evK ha
  cases a with
  | leaf =>
    simp only [triCost] at lc
    exact ⟨tw, _, EvKD.triage ew ex ey es (.tleaf _ _ _), by dsimp only; omega, leaf, es.evK, hw⟩
  | stem u =>
    simp only [triCost] at lc
    obtain ⟨r, m, hr, l, hB⟩ := hx.2 n (Nat.le_refl n) u ha
    exact ⟨r, _, EvKD.triage ew ex ey es (.tstem hr), by dsimp only; omega, _, es.evK, hB⟩
  | fork u v =>
    simp only [triCost] at lc
    obtain ⟨yu, m1, hyu, l1, hY⟩ := hy.2 n (Nat.le_refl n) u ⟨v, ha⟩
    obtain ⟨r, m2, hr, l2, hB⟩ := hY.2 n (Nat.le_refl n) v ha
    exact ⟨r, _, EvKD.triage ew ex ey es (.tfork hyu hr), by dsimp only; omega, _, es.evK, hB⟩

theorem SemC.sub {e : Expr V} {k : ITy} {S S' : (V → Tree) → SType} {K K' : (V → Tree) → Nat}
    (h : SemC Γ e ⟨k, S⟩ K)
    (hs : ∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ e r → (S ρ).P n r → (S' ρ).P n r)
    (hK : ∀ n ρ, JOk Γ n ρ → K ρ ≤ K' ρ) : SemC Γ e ⟨k, S'⟩ K' := by
  intro n ρ hρ
  obtain ⟨r, m, hm, l, hS⟩ := h n ρ hρ
  exact ⟨r, m, hm, Nat.le_trans l (hK n ρ hρ), hs n ρ hρ r hm.evK hS⟩

end SoundC

/-- **Soundness of the judgement with costs**: every derivation gives
termination, correctness and its cost bound on disp's evaluator. -/
theorem JTypedC.sound {V : Type} {Γ : V → JTy V} {e : Expr V} {T : JTy V} {U : V → Gr}
    {K : (V → Tree) → Nat} (h : JTypedC Γ e T U K) : SemC Γ e T K := by
  induction h with
  | var Γ x _ => exact SemC.var Γ x
  | const ht => exact SemC.const ht
  | app _ _ h3 ih1 ih2 => exact SemC.app ih1 ih2 h3
  | lam _ _ hlo ih => exact SemC.lam ih hlo
  | fixI μ c _ _ hK ih => exact SemC.fixI μ c ih hK
  | triage _ _ _ _ hc ihw ihx ihy ihs => exact SemC.triage ihw ihx ihy ihs hc
  | sub _ hs _ hK ih => exact SemC.sub ih hs hK

/-- **Termination, correctness and cost on disp's evaluator.** A closed
expression typed with costs at `Π_[lo,hi] a : C. D a` within `c a` steps
evaluates, within `K ρ0` steps, to a tree that answers every argument `a`
satisfying `C` within `c a` steps of disp's count, with a result satisfying
`D a`. -/
theorem JTypedC.total_cost {e : Expr Empty} {lo hi : Gr} {kA kB : ITy} {C : Tree → Prop}
    {D : Tree → Tree → Prop} {c : Tree → Nat} {U : Empty → Gr} {K : (Empty → Tree) → Nat}
    (h : JTypedC emptyJ e (JTy.piC lo hi ⟨kA, fun _ => SType.ofPred C⟩ kB
      (fun _ a => SType.ofPred (D a)) (fun _ => c)) U K) :
    ∃ f m, EvKD ρ0 e f m ∧ m ≤ K ρ0
      ∧ ∀ a, C a → ∃ r m', EvalDisp f a r m' ∧ m' ≤ c a ∧ D a r := by
  obtain ⟨f, m, hm, l, hT⟩ := h.sound 0 ρ0 (emptyJ_ok 0)
  exact ⟨f, m, hm, l, fun a ha => hT.2 0 (Nat.le_refl 0) a ha⟩

/-! ## The lower end: a speculation certificate -/

/-- Speculate at an S node whose first branch is the compiled function
position `p` of an application, when the judgement gives `p` a function type
with `lo ≥ 1`, in an environment that inhabits the context, and the argument
met there inhabits the binder's type. -/
def jCert (x _y z : Tree) : Prop :=
  ∃ (V : Type) (tot : Bool) (Γ : V → JTy V) (A : JTy V) (p : Expr (Option V)) (lo hi : Gr)
    (C : JTy (Option V)) (kD : ITy) (D : (Option V → Tree) → Tree → SType)
    (U : Option V → Gr) (ρ : V → Tree),
    JTyped tot (extJ Γ A) p (JTy.pi tot lo hi C kD D) U ∧ lo ≠ .zero ∧ (∀ n, JOk Γ n ρ)
      ∧ (∀ n, (A.S ρ).P n z) ∧ x = lamA ρ p

/-- **The certificate is correct.** -/
theorem jCert_ok : CertOK jCert := by
  rintro x y z w ⟨V, tot, Γ, A, p, lo, hi, C, kD, D, U, ρ, hp, hlo, hρ, hz, rfl⟩ hev
  exact hp.not_const hlo (fun n => (hρ n).extend (hz n)) (lamA_evalD_conv hev) w rfl

/-- Two correct certificates may be combined. -/
theorem CertOK.or {c c' : Tree → Tree → Tree → Prop} (h : CertOK c) (h' : CertOK c') :
    CertOK (fun x y z => c x y z ∨ c' x y z) := by
  rintro x y z w (hc | hc) hev
  · exact h x y z w hc hev
  · exact h' x y z w hc hev

/-- **The S node compiled from an application whose function has `lo ≥ 1` is
certified.** -/
theorem judged_node_certified {V : Type} {tot : Bool} {Γ : V → JTy V} {A : JTy V}
    {p q : Expr (Option V)} {lo hi : Gr} {C : JTy (Option V)} {kD : ITy}
    {D : (Option V → Tree) → Tree → SType} {U : Option V → Gr}
    (hp : JTyped tot (extJ Γ A) p (JTy.pi tot lo hi C kD D) U) (hlo : lo ≠ .zero)
    {ρ : V → Tree} (hρ : ∀ n, JOk Γ n ρ) {z : Tree} (hz : ∀ n, (A.S ρ).P n z) :
    lamA ρ (.app p q) = fork (stem (lamA ρ p)) (lamA ρ q) ∧ jCert (lamA ρ p) (lamA ρ q) z :=
  ⟨rfl, V, tot, Γ, A, p, lo, hi, C, kD, D, U, ρ, hp, hlo, hρ, hz, rfl⟩

/-- **Scheduling a run of judged code**: speculating where either this
judgement or `Usage.ITyped` certifies the function position, a greedy
scheduler on `p + 1` cores meets Brent's bound with work equal to disp's
count. -/
theorem judged_schedule {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (p : Nat) :
    ∃ g, EvalG (fun x y z => Usage.relCert x y z ∨ jCert x y z) a b r g ∧ g.work = n
      ∧ (p + 1) * SP.greedy p g ≤ n + (p + 1) * g.span
      ∧ g.span ≤ SP.greedy p g
      ∧ n ≤ (p + 1) * SP.greedy p g
      ∧ n ≤ (g.pars + 1) * g.span :=
  disp_schedule (CertOK.or Usage.relCert_ok jCert_ok) h p

/-! ## The upper end: occurrences and essential copies -/

/-- **The usage of a variable bounds its occurrences**, counting an occurrence
under a λ or a fixed point once. Here `P` picks out at most the variable
`x`. -/
theorem JTyped.occ_le {V : Type} {tot : Bool} {Γ : V → JTy V} {e : Expr V} {T : JTy V}
    {U : V → Gr} (h : JTyped tot Γ e T U) :
    ∀ (x : V) (P : V → Bool), (∀ y, P y = true → y = x) → Gr.ofCount (vcount P e) ≤ U x := by
  induction h with
  | @var _ _ _ y U hU =>
    intro x P hP
    simp only [vcount]
    split
    · rename_i hy
      cases hP y hy
      exact hU
    · exact Gr.zero_le _
  | const _ => intro x P _; exact Gr.zero_le _
  | app _ _ ih1 ih2 =>
    intro x P hP
    simp only [vcount, Gr.ofCount_add]
    exact Gr.add_le_add (ih1 x P hP) (Gr.le_trans (ih2 x P hP) (Usage.le_atLeastOne_mul _ _))
  | lapp _ _ ih1 ih2 =>
    intro x P hP
    simp only [vcount, Gr.ofCount_add]
    exact Gr.add_le_add (ih1 x P hP) (Gr.le_trans (ih2 x P hP) (Usage.le_atLeastOne_mul _ _))
  | lam _ _ _ ih =>
    intro x P hP
    rw [vcount_absA]
    refine ih (some x) (liftP P) fun y hy => ?_
    cases y with
    | none => simp [liftP] at hy
    | some y => rw [hP y hy]
  | fixL _ _ ih =>
    intro x P hP
    simp only [fixA, vcount, vcount_absA, Nat.zero_add]
    refine ih (some (some x)) (liftP (liftP P)) fun y hy => ?_
    rcases y with _ | _ | y
    · simp [liftP] at hy
    · simp [liftP] at hy
    · simp only [liftP] at hy; rw [hP y hy]
  | fixI _ _ _ ih =>
    intro x P hP
    simp only [fixA, vcount, vcount_absA, Nat.zero_add]
    refine ih (some (some x)) (liftP (liftP P)) fun y hy => ?_
    rcases y with _ | _ | y
    · simp [liftP] at hy
    · simp [liftP] at hy
    · simp only [liftP] at hy; rw [hP y hy]
  | triage _ _ _ _ ihw ihx ihy ihs =>
    intro x P hP
    simp only [triageE, vcount, Gr.ofCount_add, Nat.zero_add]
    exact Gr.add_le_add (Gr.add_le_add (Gr.add_le_add (ihw x P hP) (ihx x P hP)) (ihy x P hP))
      (ihs x P hP)
  | sub _ _ hU ih => intro x P hP; exact Gr.le_trans (ih x P hP) (hU x)

/-- **The grade check of the λ rule bounds copies**: a body whose usage of the
bound variable is at most `hi ≤ 1` has no application node that uses the
variable on both sides. -/
theorem JTyped.lam_affine {V : Type} {tot : Bool} {Γ : Option V → JTy (Option V)}
    {e : Expr (Option V)} {T : JTy (Option V)} {U : Option V → Gr} {hi : Gr}
    (h : JTyped tot Γ e T U) (hU : U none ≤ hi) (hhi : hi ≤ .one) : ecopies e = 0 := by
  apply ecopies_affine
  have := h.occ_le none (fun x => x.isNone) (fun y hy => by cases y <;> simp_all)
  rw [occ_eq_vcount]
  exact Gr.ofCount_le_one (Gr.le_trans this (Gr.le_trans hU hhi))

/-- **So the compiled closure adds no essential copy**: called on any
argument, it makes exactly the essential copies its body makes (the count is
determined, `EvalE.det`). -/
theorem JTyped.lam_no_copy {V : Type} {tot : Bool} {Γ : Option V → JTy (Option V)}
    {e : Expr (Option V)} {T : JTy (Option V)} {U : Option V → Gr} {hi : Gr}
    (h : JTyped tot Γ e T U) (hU : U none ≤ hi) (hhi : hi ≤ .one) {ρ : V → Tree}
    {v r : Tree} {n : Nat} (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r n :=
  lamA_ecopies_zero (h.lam_affine hU hhi) hb

/-! ## The upper end: reads of the heap, for compiled source programs

`Usage.ITyped` types source terms of the heap language `Usage.Tm`, whose
evaluator records every read of the heap (`Usage.Ev`). The judgement types
their compiled code `Usage.tr e`. `JTypedS` is the fragment of the
judgement on compiled source programs, without recursion and triage: its
rules are those of `JTyped` stated on source terms, plus a mode bit `m` that
records whether the value is a tree (`m = true`: constants, and applications
of trees) or may be a closure. In the heap language a tree applied to a tree
is `tapp`, and a function-typed value is a closure; so a constant used as a
function erases to `.base`. Every derivation embeds into `JTyped`
(`JTypedS.toJ`) and erases to `Usage.ITyped` (`JTypedS.erase`), so its usage
vector bounds the reads of the heap that the source program makes
(`JTypedS.inputs_bounded`). -/

namespace Usage

/-- The variables of a source term are below `n`. -/
def Tm.Scoped : Nat → Tm → Prop
  | n, .var i => i < n
  | _, .const _ => True
  | n, .app a b => Tm.Scoped n a ∧ Tm.Scoped n b
  | n, .lam b => Tm.Scoped (n + 1) b

end Usage

namespace Expr
variable {V W X : Type}

theorem rename_absA (f : V → W) :
    ∀ e : Expr (Option V), rename f (absA e) = absA (rename (Option.map f) e)
  | var none => rfl
  | var (some _) => rfl
  | const _ => rfl
  | app p q => by simp only [absA, rename, rename_absA f p, rename_absA f q]

theorem rename_rename (f : W → X) (g : V → W) :
    ∀ e : Expr V, rename f (rename g e) = rename (fun x => f (g x)) e
  | var _ => rfl
  | const _ => rfl
  | app p q => by simp only [rename, rename_rename f g p, rename_rename f g q]

theorem rename_id : ∀ e : Expr V, rename (fun x => x) e = e
  | var _ => rfl
  | const _ => rfl
  | app p q => by simp only [rename, rename_id p, rename_id q]

end Expr

/-- Move a type along a map of variables: `T.ren f` at `σ` is `T` at `σ ∘ f`. -/
def JTy.ren {W : Type} (f : Nat → W) (T : JTy Nat) : JTy W :=
  ⟨T.sk, fun σ => T.S (fun i => σ (f i))⟩

/-- A type of the outer context, seen under one more de Bruijn binder. -/
def JTy.up (T : JTy Nat) : JTy Nat := ⟨T.sk, fun ρ => T.S (fun i => ρ (i + 1))⟩

/-- Extend a de Bruijn context by `A` at index `0`. -/
def consJ (A : JTy Nat) (Γ : Nat → JTy Nat) : Nat → JTy Nat
  | 0 => A.up
  | i + 1 => (Γ i).up

/-- **The judgement on compiled source programs**, `Γ ⊢ e : T ▷ U` with mode
`m` (`true`: the value is a tree), for source terms of `Usage.Tm`. The rules
are `JTyped`'s variable, constant, application and abstraction rules, and
subsumption; application is split by the mode of the function: a closure
(`app`) or a tree (`tapp`, which asks for an argument of skeleton `.base`, as
`Usage.ITyped.tapp` does). An argument or body in tree mode must have
skeleton `.base`. -/
inductive JTypedS (tot : Bool) : (Nat → JTy Nat) → Usage.Tm → JTy Nat → (Nat → Gr) → Bool →
    Prop where
  | var (Γ : Nat → JTy Nat) (i : Nat) {U : Nat → Gr} :
      Gr.one ≤ U i → JTypedS tot Γ (.var i) (Γ i) U false
  | const {Γ : Nat → JTy Nat} {t : Tree} {T : JTy Nat} {U : Nat → Gr} :
      (∀ n ρ, JOk Γ n ρ → (T.S ρ).P n t) → JTypedS tot Γ (.const t) T U true
  | app {Γ : Nat → JTy Nat} {e1 e2 : Usage.Tm} {lo hi : Gr} {A : JTy Nat} {kB : ITy}
      {B : (Nat → Tree) → Tree → SType} {U1 U2 : Nat → Gr} {m2 : Bool} :
      JTypedS tot Γ e1 (JTy.pi tot lo hi A kB B) U1 false → JTypedS tot Γ e2 A U2 m2 →
      (m2 = true → A.sk = .base) →
      JTypedS tot Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) (Usage.tr e2) ρ⟩
        (fun i => U1 i + hi.atLeastOne * U2 i) false
  | tapp {Γ : Nat → JTy Nat} {e1 e2 : Usage.Tm} {lo hi : Gr} {A : JTy Nat} {kB : ITy}
      {B : (Nat → Tree) → Tree → SType} {U1 U2 : Nat → Gr} {m2 : Bool} :
      JTypedS tot Γ e1 (JTy.pi tot lo hi A kB B) U1 true → JTypedS tot Γ e2 A U2 m2 →
      A.sk = .base →
      JTypedS tot Γ (.app e1 e2) ⟨kB, fun ρ => SType.atArg lo (A.S ρ) (B ρ) (Usage.tr e2) ρ⟩
        (fun i => U1 i + hi.atLeastOne * U2 i) true
  | lam {Γ : Nat → JTy Nat} {b : Usage.Tm} {lo hi : Gr} {A : JTy Nat} {kB : ITy}
      {B : (Nat → Tree) → Tree → SType} {U : Nat → Gr} {m : Bool} :
      JTypedS tot (consJ A Γ) b ⟨kB, fun ρ => B (fun i => ρ (i + 1)) (ρ 0)⟩ U m →
      U 0 ≤ hi → lo ≤ Gr.ofCount (Usage.tcnt (fun j => j == 0) b) → (m = true → kB = .base) →
      JTypedS tot Γ (.lam b) (JTy.pi tot lo hi A kB B) (fun i => U (i + 1)) false
  | sub {Γ : Nat → JTy Nat} {e : Usage.Tm} {k : ITy} {S S' : (Nat → Tree) → SType}
      {U U' : Nat → Gr} {m : Bool} :
      JTypedS tot Γ e ⟨k, S⟩ U m →
      (∀ n ρ, JOk Γ n ρ → ∀ r, EvK ρ (Usage.tr e) r → (S ρ).P n r → (S' ρ).P n r) →
      (∀ i, U i ≤ U' i) → JTypedS tot Γ e ⟨k, S'⟩ U' m

/-- An environment inhabiting a context moved along a bijection gives one
inhabiting the original. -/
theorem JOk.ren {W : Type} {f : Nat → W} {g : W → Nat} (hgf : ∀ i, g (f i) = i)
    {Γ : Nat → JTy Nat} {Γ' : W → JTy W} (hΓ : ∀ w, Γ' w = (Γ (g w)).ren f) {n : Nat}
    {σ : W → Tree} (h : JOk Γ' n σ) : JOk Γ n (fun i => σ (f i)) := by
  intro i
  have := h (f i)
  rw [hΓ, hgf] at this
  exact this

/-- **Derivations on source terms are derivations of `JTyped` on their
compiled code**, moved along any bijection of variables. -/
theorem JTypedS.toJ_ren {tot : Bool} {Γ : Nat → JTy Nat} {e : Usage.Tm} {T : JTy Nat}
    {U : Nat → Gr} {m : Bool} (h : JTypedS tot Γ e T U m) :
    ∀ {W : Type} (f : Nat → W) (g : W → Nat), (∀ w, f (g w) = w) → (∀ i, g (f i) = i) →
      ∀ (Γ' : W → JTy W), (∀ w, Γ' w = (Γ (g w)).ren f) →
      JTyped tot Γ' (rename f (Usage.tr e)) (T.ren f) (fun w => U (g w)) := by
  induction h with
  | @var Γ i U hU =>
    intro W f g hfg hgf Γ' hΓ
    have h := JTyped.var (tot := tot) (U := fun w => U (g w)) Γ' (f i) (by rw [hgf]; exact hU)
    rw [hΓ, hgf] at h
    exact h
  | const ht =>
    intro W f g hfg hgf Γ' hΓ
    exact .const (fun n σ hσ => ht n _ (JOk.ren hgf hΓ hσ))
  | @app Γ e1 e2 lo hi A kB B U1 U2 m2 _ _ _ ih1 ih2 =>
    intro W f g hfg hgf Γ' hΓ
    have h := JTyped.app (ih1 f g hfg hgf Γ' hΓ) (ih2 f g hfg hgf Γ' hΓ)
    refine .sub h (fun n σ _ r _ hr => ?_) (fun _ => Gr.le_refl _)
    rcases hr with ⟨a, ha, hB⟩ | h'
    · exact .inl ⟨a, evK_rename ha, hB⟩
    · exact .inr h'
  | @tapp Γ e1 e2 lo hi A kB B U1 U2 m2 _ _ _ ih1 ih2 =>
    intro W f g hfg hgf Γ' hΓ
    have h := JTyped.app (ih1 f g hfg hgf Γ' hΓ) (ih2 f g hfg hgf Γ' hΓ)
    refine .sub h (fun n σ _ r _ hr => ?_) (fun _ => Gr.le_refl _)
    rcases hr with ⟨a, ha, hB⟩ | h'
    · exact .inl ⟨a, evK_rename ha, hB⟩
    · exact .inr h'
  | @lam Γ b lo hi A kB B U m _ hU hlo _ ih =>
    intro W f g hfg hgf Γ' hΓ
    let f' : Nat → Option W := fun i => Option.map f (Usage.shift i)
    let g' : Option W → Nat := fun w => match w with
      | none => 0
      | some w => g w + 1
    have hfg' : ∀ w, f' (g' w) = w := by
      intro w; cases w with
      | none => rfl
      | some w => simp only [f', g', Usage.shift, Option.map, hfg]
    have hgf' : ∀ i, g' (f' i) = i := by
      intro i; cases i with
      | zero => rfl
      | succ i => simp only [f', g', Usage.shift, Option.map, hgf]
    have hΓ' : ∀ w, extJ Γ' (A.ren f) w = (consJ A Γ (g' w)).ren f' := by
      intro w; cases w with
      | none => rfl
      | some w => simp only [extJ, g', consJ, hΓ w]; rfl
    have hb := ih f' g' hfg' hgf' (extJ Γ' (A.ren f)) hΓ'
    have hocc : occ (rename f' (Usage.tr b)) = Usage.tcnt (fun j => j == 0) b := by
      rw [occ_eq_vcount, vcount_rename, Usage.vcount_tr]
      exact Usage.tcnt_congr (fun j => by cases j <;> rfl) b
    have e : rename f (Usage.tr (.lam b)) = absA (rename f' (Usage.tr b)) := by
      simp only [Usage.tr, rename_absA, rename_rename]
      rfl
    rw [e]
    exact JTyped.lam (B := fun σ y => B (fun i => σ (f i)) y) hb hU (by rw [hocc]; exact hlo)
  | sub _ hs hU ih =>
    intro W f g hfg hgf Γ' hΓ
    exact .sub (ih f g hfg hgf Γ' hΓ)
      (fun n σ hσ r hr hS => hs n _ (JOk.ren hgf hΓ hσ) r (evK_rename hr) hS)
      (fun w => hU (g w))

/-- **Every derivation on a source term is a derivation of `JTyped`** on its
compiled code, with the same type and usage; so every theorem about `JTyped`
applies to it. -/
theorem JTypedS.toJ {tot : Bool} {Γ : Nat → JTy Nat} {e : Usage.Tm} {T : JTy Nat}
    {U : Nat → Gr} {m : Bool} (h : JTypedS tot Γ e T U m) : JTyped tot Γ (Usage.tr e) T U := by
  have := h.toJ_ren (fun i => i) (fun i => i) (fun _ => rfl) (fun _ => rfl) Γ (fun _ => rfl)
  rwa [rename_id] at this

/-- **The erasure to `Usage.ITyped`.** A derivation on a source term whose
variables lie in a list context of the same skeletons gives an `ITyped`
derivation of the source term, at the skeleton of its type (at `.base` in
tree mode), with the same usage. -/
theorem JTypedS.erase {tot : Bool} {Γ : Nat → JTy Nat} {e : Usage.Tm} {T : JTy Nat}
    {U : Nat → Gr} {m : Bool} (h : JTypedS tot Γ e T U m) :
    ∀ Δ : List ITy, Usage.Tm.Scoped Δ.length e → (∀ i, i < Δ.length → Δ[i]? = some (Γ i).sk) →
      Usage.ITyped Δ e (if m then .base else T.sk) U := by
  induction h with
  | var Γ i hU =>
    intro Δ hsc hΔ
    refine .sub (.var (hΔ i hsc)) (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simpa using hU
    · simp only [hj]; exact Gr.zero_le _
  | const _ =>
    intro Δ _ _
    exact .sub (.const Δ _) (fun _ => Gr.zero_le _)
  | @app Γ e1 e2 lo hi A kB B U1 U2 m2 _ _ hm2 ih1 ih2 =>
    intro Δ hsc hΔ
    have h1 : Usage.ITyped Δ e1 (.arr lo hi A.sk kB) U1 := ih1 Δ hsc.1 hΔ
    have h2 := ih2 Δ hsc.2 hΔ
    have h2' : Usage.ITyped Δ e2 A.sk U2 := by
      cases m2 with
      | false => exact h2
      | true => rw [hm2 rfl]; exact h2
    exact .app h1 h2'
  | @tapp Γ e1 e2 lo hi A kB B U1 U2 m2 _ _ hA ih1 ih2 =>
    intro Δ hsc hΔ
    have h1 : Usage.ITyped Δ e1 .base U1 := ih1 Δ hsc.1 hΔ
    have h2 := ih2 Δ hsc.2 hΔ
    have h2' : Usage.ITyped Δ e2 .base U2 := by
      cases m2 with
      | false => rw [← hA]; exact h2
      | true => exact h2
    exact .sub (.tapp h1 h2') (fun i => Gr.add_le_add (Gr.le_refl _)
      (Usage.le_atLeastOne_mul _ _))
  | @lam Γ b lo hi A kB B U m _ hU hlo hm ih =>
    intro Δ hsc hΔ
    have hb := ih (A.sk :: Δ) hsc (fun i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem?_cons_succ]
        exact hΔ i (by simpa using hi))
    have hb' : Usage.ITyped (A.sk :: Δ) b kB U := by
      cases m with
      | false => exact hb
      | true => rw [hm rfl]; exact hb
    exact .lam hb' hU hlo
  | sub _ _ hU ih =>
    intro Δ hsc hΔ
    exact .sub (ih Δ hsc hΔ) hU

/-- **The usage of a derivation bounds reads of the heap.** A source program
typed in a context whose first `n` variables have skeleton `.base`, with
its variables below `n`, run by the heap evaluator of `Tree.Usage` on `n`
tree inputs at locations `0, …, n - 1`, reads location `i` within the bound
of `U i`: never at grade `0`, at most once at grade `1`. Reads made from
inside closures count, however often the closures are called. The same
derivation types the compiled program in `JTyped` (`JTypedS.toJ`). -/
theorem JTypedS.inputs_bounded {tot : Bool} {Γ : Nat → JTy Nat} {e : Usage.Tm} {T : JTy Nat}
    {U : Nat → Gr} {m : Bool} (h : JTypedS tot Γ e T U m) {ts : List Tree}
    (hΓ : ∀ i, i < ts.length → (Γ i).sk = .base) (hsc : Usage.Tm.Scoped ts.length e)
    {v : Usage.Val} {H : List Usage.Val} {L : List Nat}
    (hev : Usage.Ev (ts.map .tree) (List.range ts.length) e v H L) :
    ∀ i, i < ts.length → Usage.Gr.Bound (U i) (L.count i) := by
  have hI := h.erase (List.replicate ts.length .base) (by simpa using hsc) (fun i hi => by
    simp only [List.length_replicate] at hi
    simp [hi, hΓ i hi])
  exact Usage.ITyped.inputs_bounded hI hev

/-! ## Examples: the upper end bounds reads, not occurrences -/

/-- Any tree. -/
def topT : SType := SType.ofPred fun _ => True

/-- Trees, as a type of the judgement. -/
def anyJ : JTy Nat := ⟨.base, fun _ => topT⟩

/-- A context of trees. -/
def anyCtx : Nat → JTy Nat := fun _ => anyJ

/-- The type of `λz. x`: total functions from trees to trees. -/
def capT : JTy Nat := JTy.pi true .zero .one anyJ .base (fun _ _ => topT)

/-- `λz. x` is typed with the input `x` at grade `1`. -/
theorem captureX_judged :
    JTypedS true anyCtx Usage.captureX capT (fun i => if i + 1 = 1 then .one else .zero) false :=
  .lam (B := fun _ _ => topT) (kB := .base) (U := fun j => if j = 1 then .one else .zero)
    (.var _ 1 (by decide)) (by decide) (by decide) (fun h => by cases h)

/-- `△` as a total curried function of two trees. -/
theorem leaf_piT (n : Nat) :
    (SType.piF true .zero topT (fun _ => SType.piF true .zero topT (fun _ => topT))).P n leaf :=
  ⟨fun h => absurd rfl h, fun _ _ a _ =>
    ⟨stem a, .leaf a, fun h => absurd rfl h, fun _ _ b _ => ⟨fork a b, .stem a b, trivial⟩⟩⟩

/-- **`(λf. △ (f △) (f △)) (λz. x)` is typed by the judgement on source terms**
(so, by `JTypedS.toJ`, its compiled code is typed by `JTyped`), in the total
reading. -/
theorem twice_judged : ∃ T U m, JTypedS true anyCtx (.app Usage.callTwice Usage.captureX) T U m := by
  let Γ1 := consJ capT anyCtx
  have hf : JTypedS true Γ1 (.var 0) (JTy.pi true .zero .one anyJ.up .base (fun _ _ => topT))
      (fun j => if j = 0 then .one else .zero) false := .var Γ1 0 (by decide)
  have hl : JTypedS true Γ1 (.const leaf) anyJ.up (fun _ => .zero) true :=
    .const (fun _ _ _ => trivial)
  have hfx0 := JTypedS.app hf hl (fun _ => rfl)
  have hfx : JTypedS true Γ1 (.app (.var 0) (.const leaf)) anyJ.up _ false :=
    .sub hfx0 (fun _ _ _ _ _ _ => trivial) (fun _ => Gr.le_refl _)
  have hL : JTypedS true Γ1 (.const leaf)
      (JTy.pi true .zero .one anyJ.up (.arr .zero .one .base .base)
        (fun _ _ => SType.piF true .zero topT (fun _ => topT))) (fun _ => .zero) true :=
    .const (fun n _ _ => leaf_piT n)
  have hp10 := JTypedS.tapp hL hfx rfl
  have hp1 : JTypedS true Γ1 (.app (.const leaf) (.app (.var 0) (.const leaf)))
      (JTy.pi true .zero .one anyJ.up .base (fun _ _ => topT)) _ true :=
    .sub hp10 (fun n _ _ _ _ h => by
      rcases h with ⟨_, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) leaf trivial) (fun _ => Gr.le_refl _)
  have hp20 := JTypedS.tapp hp1 hfx rfl
  have hp2 : JTypedS true Γ1 (.app (.app (.const leaf) (.app (.var 0) (.const leaf)))
      (.app (.var 0) (.const leaf))) anyJ.up _ true :=
    .sub hp20 (fun _ _ _ _ _ _ => trivial) (fun _ => Gr.le_refl _)
  have hct : JTypedS true anyCtx Usage.callTwice
      (JTy.pi true .one .omega capT .base (fun _ _ => topT)) _ false :=
    .lam (B := fun _ _ => topT) (kB := .base) hp2 (Gr.le_refl _) (by decide) (fun _ => rfl)
  exact ⟨_, _, _, JTypedS.app hct captureX_judged (fun h => by cases h)⟩

/-- **Every derivation charges the captured input `ω`**: the closure that
captures it is called twice, so it is read twice (`Usage.callTwice_reads_twice`).
Grade `1` would be consistent with its occurrences: it occurs once in the
compiled program. -/
theorem twice_judged_omega {tot : Bool} {Γ : Nat → JTy Nat} {T : JTy Nat} {U : Nat → Gr}
    {m : Bool} (hΓ : (Γ 0).sk = .base)
    (h : JTypedS tot Γ (.app Usage.callTwice Usage.captureX) T U m) :
    U 0 = .omega ∧ vcount (fun i => i == 0) (Usage.tr (.app Usage.callTwice Usage.captureX)) = 1 := by
  refine ⟨?_, by decide⟩
  have hI := h.erase [.base] (by simp [Usage.Tm.Scoped, Usage.callTwice, Usage.captureX])
    (fun i hi => by
    cases i with
    | zero => simp [hΓ]
    | succ i => simp at hi)
  exact Usage.twice_not_linear hI.toU

/-! ## Examples: the lower end -/

/-- Usage `1` at the recursive variable. -/
def gUse {V : Type} : Option (Option V) → Gr
  | some none => .one
  | _ => .zero

/-- Usage `1` at the newest variable. -/
def yUse {V : Type} : Option V → Gr
  | none => .one
  | _ => .zero

/-- The identity has a function type with `lo = hi = 1`. -/
theorem id_judged {V : Type} (tot : Bool) (Γ : V → JTy V) (A : JTy V) :
    JTyped tot Γ (absA (.var none)) (JTy.pi tot .one .one A A.sk (fun ρ _ => A.S ρ))
      (fun _ => .zero) :=
  .lam (U := yUse) (.var _ none (Gr.le_refl _)) (Gr.le_refl _) (Gr.le_refl _)

/-- **A λ that ignores its argument is rejected at `lo ≥ 1`.** Its compiled
closure `△ △ c` is a constant function, so no derivation gives it such a type,
in either reading. -/
theorem const_lam_rejected (tot : Bool) (c : Tree) (hi : Gr) (A : JTy Empty) (kB : ITy)
    (B : (Empty → Tree) → Tree → SType) (U : Empty → Gr) :
    ¬ JTyped tot emptyJ (absA (.const c)) (JTy.pi tot .one hi A kB B) U :=
  fun h => h.not_const (by decide) emptyJ_ok (.const _) c rfl

/-- The syntactic check of the λ rule is what fails. -/
theorem const_lam_check_fails (c : Tree) :
    ¬ (Gr.one ≤ Gr.ofCount (occ (.const c : Expr (Option Empty)))) := by
  show ¬ (Gr.one ≤ Gr.zero)
  decide

/-- The compiled closures, checked by evaluation: `λx. c` is a constant
function and `λx. (△ △ c) x` is not. -/
theorem lamA_K_check (c : Tree) :
    isKLit (lamA ρ0 (.const c : Expr (Option Empty))) = true
      ∧ isKLit (lamA ρ0 (.app (.const (fork leaf c)) (.var none) : Expr (Option Empty))) = false :=
  ⟨rfl, rfl⟩

/-! ## Examples: recursion by the Löb rule -/

/-- `g y`, the body of a recursive function that calls itself on its
argument. -/
def loopE {V : Type} : Expr (Option (Option V)) := .app (.var (some none)) (.var none)

/-- **A derivation by the Löb rule.** `fix g y. g y` has every partial function
type with `hi ≥ 1`: the recursive call goes through `▷`. -/
theorem loop_judged {V : Type} (Γ : V → JTy V) (lo hi : Gr) (hhi : hi ≠ .zero) (A : JTy V)
    (kB : ITy) (B : (V → Tree) → Tree → SType) :
    JTyped false Γ (fixA loopE) (JTy.pi false lo hi A kB B) (fun _ => .zero) := by
  have hb := JTyped.lapp (A := ⟨A.sk, fun σ => A.S (fun x => σ (some (some x)))⟩)
    (B := fun σ => B (fun x => σ (some (some x)))) (kB := kB) (lo := lo) (hi := hi)
    (Γ := fixCtx Γ (.arr lo hi A.sk kB) (fun ρ _ => (SType.piP lo (A.S ρ) (B ρ)).later) A)
    (.var _ (some none) (U := gUse) (Gr.le_refl _)) (.var _ none (U := yUse) (Gr.le_refl _))
  have hb' := JTyped.sub (S' := fun σ => (B (fun x => σ (some (some x))) (σ none)).later) hb
    (fun n σ hσ r _ h k hk => by
      rcases h k hk with ⟨a, ha, hB⟩ | ⟨_, hall⟩
      · cases ha; exact hB
      · exact hall k (Nat.le_refl k) (σ none) ((A.S _).mono_le (by omega) (hσ none)))
    (fun x => Gr.le_refl _)
  refine .sub (JTyped.fixL hb' ?_) (fun _ _ _ _ _ h => h) (fun x => ?_)
  · cases hi
    · exact absurd rfl hhi
    · exact Gr.le_refl _
    · exact Gr.le_refl _
  · cases hi <;> exact Gr.le_refl _

/-- **The Löb rule has no total reading.** The same program at the same type
with an empty codomain is derivable in the partial reading and not in the
total one. -/
theorem loop_partial_not_total (U : Empty → Gr) :
    JTyped false emptyJ (fixA loopE) (JTy.pi false .zero .one
        ⟨.base, fun _ => SType.ofPred fun _ => True⟩ .base (fun _ _ => SType.ofPred fun _ => False))
        (fun _ => .zero)
      ∧ ¬ JTyped true emptyJ (fixA loopE) (JTy.pi true .zero .one
        ⟨.base, fun _ => SType.ofPred fun _ => True⟩ .base (fun _ _ => SType.ofPred fun _ => False))
        U := by
  refine ⟨loop_judged emptyJ _ _ (by decide) _ _ _, fun h => ?_⟩
  obtain ⟨_, _, hf⟩ := h.total_correct
  obtain ⟨_, _, hr⟩ := hf leaf trivial
  exact hr

/-! ## Examples: counting down, by either recursion rule -/

/-- Numerals. -/
def numT : SType := SType.ofPred fun a => ∃ k, a = num k

/-- The answer `△`. -/
def leafT : SType := SType.ofPred fun r => r = leaf

/-- Numerals no larger than `c`. -/
def numLeT (c : Tree) : SType := SType.ofPred fun a => (∃ k, a = num k) ∧ size a ≤ size c

/-- `countStep g y`: the step of `Tree.count_total` applied to the recursive
call, then to the argument. -/
def countE : Expr (Option (Option Empty)) :=
  .app (.app (.const countStep) (.var (some none))) (.var none)

/-- The count-down, as a fixed point of affine closures. -/
def countJ : Expr Empty := fixA countE

theorem countStep_not_K (w : Tree) : countStep ≠ fork leaf w := by
  simp [countStep, countBody, lam]

theorem countFn_not_K (X w : Tree) : countFn X ≠ fork leaf w := by
  simp [countFn]

/-- What `countStep` does, for the induction rule: given a function that
answers `△` on every numeral of measure below `c`, it builds one that answers
`△` on every numeral up to `c`, terminating. -/
theorem countStep_piT (c : Tree) (n : Nat) :
    (SType.piT .zero (SType.piT .zero (numT.below size c) (fun _ => leafT))
      (fun _ => SType.piT .zero (numLeT c) (fun _ => leafT))).P n countStep := by
  refine ⟨fun h => absurd rfl h, fun j _ X hX => ⟨countFn X, countStep_evalD X,
    fun h => absurd rfl h, fun j' hj' a ha => ?_⟩⟩
  obtain ⟨⟨k, rfl⟩, hs⟩ := ha
  cases k with
  | zero => exact ⟨leaf, .tleaf _ _ _, rfl⟩
  | succ k =>
    have hlt : size (num k) < size c := by
      have := size_num k
      have := size_num (k + 1)
      omega
    obtain ⟨r, hr, hB⟩ := hX.2 j' (by omega) (num k) ⟨⟨k, rfl⟩, hlt⟩
    exact ⟨r, .tstem hr, hB⟩

/-- What `countStep` does, for the Löb rule: given a function that answers `△`
on numerals later, it builds one that answers `△` on numerals now. -/
theorem countStep_piP (n : Nat) :
    (SType.piP .zero (SType.piP .zero numT (fun _ => leafT)).later
      (fun _ => SType.piP .zero numT (fun _ => leafT))).P n countStep := by
  refine ⟨fun h => absurd rfl h, fun w hw => absurd hw (countStep_not_K w), ?_⟩
  intro j _ X hX r m hm hmj
  cases hm.evalD.det (countStep_evalD X)
  have hpos : 1 ≤ m := by
    simp only [countStep, countBody, lam] at hm
    exact EvalDisp.s_pos hm
  refine ⟨fun h => absurd rfl h, fun w hw => absurd hw (countFn_not_K X w), ?_⟩
  intro j' hj' a ha r' M hM hMj'
  obtain ⟨k, rfl⟩ := ha
  cases k with
  | zero => cases hM; rfl
  | succ k =>
    cases hM with
    | @tstem _ _ _ _ _ M' h1 =>
      obtain ⟨_, _, hD⟩ := hX (j - m) (by omega)
      exact hD j' (by omega) (num k) ⟨k, rfl⟩ r' M' h1 (by omega)

/-- The context of the count-down's body for the induction rule. -/
def countCtxT : Option (Option Empty) → JTy (Option (Option Empty)) :=
  fixCtx emptyJ (.arr .zero .one .base .base)
    (fun _ y => SType.piF true .zero (numT.below size y) (fun _ => leafT)) ⟨.base, fun _ => numT⟩

/-- The context of the count-down's body for the Löb rule. -/
def countCtxP : Option (Option Empty) → JTy (Option (Option Empty)) :=
  fixCtx emptyJ (.arr .zero .one .base .base)
    (fun _ _ => (SType.piP .zero numT (fun _ => leafT)).later) ⟨.base, fun _ => numT⟩

/-- **A derivation by the induction rule**: the count-down, typed in the total
reading with measure `size`, at `Π_[0,1] n : ℕ. {△}`. -/
theorem count_judged_total :
    JTyped true emptyJ countJ
      (JTy.pi true .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT))
      (fun _ => .zero) := by
  have hg := JTyped.var (tot := true) (U := gUse) countCtxT (some none) (Gr.le_refl _)
  have hc : JTyped true countCtxT (.const countStep)
      (JTy.pi true .zero .one (countCtxT (some none)) (.arr .zero .one .base .base)
        (fun σ _ => SType.piT .zero (numLeT (σ none)) (fun _ => leafT))) (fun _ => .zero) :=
    .const (fun n σ _ => countStep_piT (σ none) n)
  have h1 := JTyped.app hc hg
  have h1' := JTyped.sub
    (S' := fun σ => SType.piF true .zero (numLeT (σ none)) (fun _ => leafT)) h1
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) _ (hσ (some none)))
    (fun x => Gr.le_refl _)
  have hy0 := JTyped.var (tot := true) (U := yUse) countCtxT none (Gr.le_refl _)
  have hy := JTyped.sub (S' := fun σ => numLeT (σ none)) hy0
    (fun n σ hσ r hr h => by cases hr; exact ⟨h, Nat.le_refl _⟩) (fun x => Gr.le_refl _)
  have h2 := JTyped.app (lo := .zero) (hi := .one) (A := ⟨.base, fun σ => numLeT (σ none)⟩)
    (kB := .base) (B := fun _ _ => leafT) h1' hy
  have h3 := JTyped.sub (S' := fun _ => leafT) h2
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) (σ none) ⟨hσ none, Nat.le_refl _⟩)
    (fun x => Gr.le_refl _)
  exact .sub (JTyped.fixI size h3 (Gr.le_refl _)) (fun _ _ _ _ _ h => h) (fun x => nomatch x)

/-- **The same program by the Löb rule**, in the partial reading. -/
theorem count_judged_partial :
    JTyped false emptyJ countJ
      (JTy.pi false .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT))
      (fun _ => .zero) := by
  have hg := JTyped.var (tot := false) (U := gUse) countCtxP (some none) (Gr.le_refl _)
  have hc : JTyped false countCtxP (.const countStep)
      (JTy.pi false .zero .one (countCtxP (some none)) (.arr .zero .one .base .base)
        (fun _ _ => SType.piP .zero numT (fun _ => leafT))) (fun _ => .zero) :=
    .const (fun n _ _ => countStep_piP n)
  have h1 := JTyped.app hc hg
  have h1' := JTyped.sub
    (S' := fun _ => SType.piF false .zero numT (fun _ => leafT)) h1
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) _ (hσ (some none)))
    (fun x => Gr.le_refl _)
  have hy := JTyped.var (tot := false) (U := yUse) countCtxP none (Gr.le_refl _)
  have h2 := JTyped.app (lo := .zero) (hi := .one) (A := ⟨.base, fun _ => numT⟩)
    (kB := .base) (B := fun _ _ => leafT) h1' hy
  have h3 := JTyped.sub (S' := fun _ => leafT.later) h2
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact leafT.later_of hB
      · exact leafT.later_of (hall n (Nat.le_refl n) (σ none) (hσ none)))
    (fun x => Gr.le_refl _)
  exact .sub (JTyped.fixL h3 (Gr.le_refl _)) (fun _ _ _ _ _ h => h) (fun x => nomatch x)

/-- **What the two derivations give.** By the Löb rule, every answer the
count-down gives on a numeral is `△`; by the induction rule, it gives one on
every numeral, on disp's evaluator. -/
theorem count_judged :
    (∀ f, EvK ρ0 countJ f → ∀ k r, EvalD f (num k) r → r = leaf)
      ∧ ∃ f, EvK ρ0 countJ f ∧ ∀ k, EvalD f (num k) leaf := by
  refine ⟨fun f hf k r hr => count_judged_partial.partial_correct hf (num k) r ⟨k, rfl⟩ hr, ?_⟩
  obtain ⟨f, hf, h⟩ := count_judged_total.total_correct
  refine ⟨f, hf, fun k => ?_⟩
  obtain ⟨r, hr, e⟩ := h (num k) ⟨k, rfl⟩
  rwa [e] at hr

/-- The cost constant of the judged count-down. -/
def countC : Nat :=
  overhead (absA countE) + overhead countBody + overhead countE + 2 + fixOverhead

theorem countC_eq : countC = 73 := by decide

/-- The context of the count-down's body for the induction rule with costs:
the recursive call answers numerals of smaller size `s` within `countC · s`
steps. -/
def countCtxC : Option (Option Empty) → JTy (Option (Option Empty)) :=
  fixCtx emptyJ (.arr .zero .one .base .base)
    (fun _ y => SType.piC .zero (numT.below size y) (fun _ => leafT) (fun a => countC * size a))
    ⟨.base, fun _ => numT⟩

/-- What `countStep` does, with costs: it builds its function within
`overhead countBody` steps, and that function answers a numeral `a` up to
`c` within one step more than the call it makes on the predecessor. -/
theorem countStep_piC (c : Tree) (n : Nat) :
    (SType.piC .zero
      (SType.piC .zero (numT.below size c) (fun _ => leafT) (fun a => countC * size a))
      (fun _ => SType.piC .zero (numLeT c) (fun _ => leafT) (fun a => 1 + countC * (size a - 1)))
      (fun _ => overhead countBody)).P n countStep := by
  refine ⟨fun h => absurd rfl h, fun j _ X hX => ?_⟩
  obtain ⟨m1, e1, l1⟩ := countStep_eval X
  refine ⟨countFn X, m1, e1, l1, fun h => absurd rfl h, fun j' hj' a ha => ?_⟩
  obtain ⟨⟨k, rfl⟩, hs⟩ := ha
  cases k with
  | zero => exact ⟨leaf, 1, .tleaf _ _ _, by dsimp only; omega, rfl⟩
  | succ k =>
    have hlt : size (num k) < size c := by
      have := size_num k
      have := size_num (k + 1)
      omega
    obtain ⟨r, m, hm, l, hB⟩ := hX.2 j' (by omega) (num k) ⟨⟨k, rfl⟩, hlt⟩
    refine ⟨r, m + 1, .tstem hm, ?_, hB⟩
    dsimp only at l ⊢
    rw [size_num] at l ⊢
    rw [countC_eq] at l ⊢
    omega

/-- **The count-down, derived with its cost.** The induction rule with the
cost function `a ↦ countC · size a`: the body's cost, computed by the rules,
plus one unfolding fits the recurrence. -/
theorem count_judged_costed :
    JTypedC emptyJ countJ
      (JTy.piC .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT)
        (fun _ a => countC * size a))
      (fun _ => .zero) (fun _ => fixBuild) := by
  have hg := JTypedC.var (U := gUse) countCtxC (some none) (Gr.le_refl _)
  have hc : JTypedC countCtxC (.const countStep)
      (JTy.piC .zero .one (countCtxC (some none)) (.arr .zero .one .base .base)
        (fun σ _ => SType.piC .zero (numLeT (σ none)) (fun _ => leafT)
          (fun a => 1 + countC * (size a - 1)))
        (fun _ _ => overhead countBody)) (fun _ => .zero) (fun _ => 0) :=
    .const (fun n σ _ => countStep_piC (σ none) n)
  have h1 := JTypedC.app (K3 := fun _ => overhead countBody) hc hg
    (fun _ _ _ _ _ _ => Nat.le_refl _)
  have h1' := JTypedC.sub
    (S' := fun σ => SType.piC .zero (numLeT (σ none)) (fun _ => leafT)
      (fun a => 1 + countC * (size a - 1))) h1
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) _ (hσ (some none)))
    (fun x => Gr.le_refl _) (fun _ _ _ => Nat.le_refl _)
  have hy0 := JTypedC.var (U := yUse) countCtxC none (Gr.le_refl _)
  have hy := JTypedC.sub (S' := fun σ => numLeT (σ none)) hy0
    (fun n σ hσ r hr h => by cases hr; exact ⟨h, Nat.le_refl _⟩) (fun x => Gr.le_refl _)
    (fun _ _ _ => Nat.le_refl _)
  have h2 := JTypedC.app (lo := .zero) (hi := .one) (A := ⟨.base, fun σ => numLeT (σ none)⟩)
    (kB := .base) (B := fun _ _ => leafT) (c := fun _ a => 1 + countC * (size a - 1))
    (K3 := fun σ => 1 + countC * (size (σ none) - 1)) h1' hy
    (fun n σ _ a ha _ => by cases ha; exact Nat.le_refl _)
  have h3 := JTypedC.sub (S' := fun _ => leafT) h2
    (fun n σ hσ r _ h => by
      rcases h with ⟨a, _, hB⟩ | ⟨_, hall⟩
      · exact hB
      · exact hall n (Nat.le_refl n) (σ none) ⟨hσ none, Nat.le_refl _⟩)
    (fun x => Gr.le_refl _) (fun _ _ _ => Nat.le_refl _)
  refine .sub (JTypedC.fixI size (fun _ a => countC * size a) h3 (Gr.le_refl _) ?_)
    (fun _ _ _ _ _ h => h) (fun x => nomatch x) (fun _ _ _ => Nat.le_refl _)
  intro n ρ X a _ ha
  obtain ⟨k, rfl⟩ := ha
  have hC : overhead (absA countE) + overhead countBody + overhead countE + 2 + fixOverhead
      = countC := rfl
  show overhead countBody + 0 + (1 + countC * (size (num k) - 1)) + overhead (absA countE)
      + overhead countE + fixOverhead ≤ countC * size (num k)
  rw [size_num, countC_eq] at *
  omega

/-- **The cost recurrence, for the judged count-down.** The value of `countJ`
answers `△` on the numeral `k` within `countC · (k + 1)` steps of disp's
count. This is read off the derivation `count_judged_costed` by
`JTypedC.total_cost`. -/
theorem count_judged_cost (k : Nat) :
    EvK ρ0 countJ (fixOf (stepA ρ0 countE))
      ∧ ∃ m, EvalDisp (fixOf (stepA ρ0 countE)) (num k) leaf m ∧ m ≤ countC * (k + 1) := by
  refine ⟨fixA_evK ρ0 countE, ?_⟩
  obtain ⟨f, m, hm, _, hf⟩ := JTypedC.total_cost (C := fun a => ∃ k, a = num k)
    (D := fun _ r => r = leaf) count_judged_costed
  cases fixA_val hm
  obtain ⟨r, m', h, l, hr⟩ := hf (num k) ⟨k, rfl⟩
  subst hr
  exact ⟨m', h, by rwa [size_num] at l⟩

/-! ## Examples: the count-down by triage, in all three judgements

The count-down of `Tree.count_total` is triage: `countFn X = △ (△ △ X) (△ △ (△ △))`.
Written with the triage former, its body needs no constant with a semantic
function type: the stem branch is the recursive variable itself. In the
partial reading the recursive variable has the later type of the Löb rule
and is still accepted as a branch, because the triage step pays for the
guard. -/

/-- The fork branch: `△ △ (△ △)`, which answers `△` to any two arguments. -/
def kkLeaf : Tree := fork leaf (fork leaf leaf)

/-- `triage △ g (λ_ _. △) y`: the body of the count-down written with the
triage former. -/
def countTE : Expr (Option (Option Empty)) :=
  triageE (.const leaf) (.var (some none)) (.const kkLeaf) (.var none)

/-- The count-down by triage, `fix g y. triage △ g (λ_ _. △) y`. -/
def countTJ : Expr Empty := fixA countTE

theorem num_ne_fork (k : Nat) (u v : Tree) : num k ≠ fork u v := by
  cases k <;> simp [num]

/-- The scrutinee's type in the body: the numeral that is the value of `y`. -/
def numAt : JTy (Option (Option Empty)) :=
  ⟨.base, fun σ => SType.ofPred fun a => a = σ none ∧ ∃ k, a = num k⟩

/-- Under a stem of the scrutinee lies a smaller numeral. -/
theorem numAt_stem {σ : Option (Option Empty) → Tree} {j : Nat} {u : Tree}
    (h : ((numAt.S σ).ofStem).P j u) : (numT.below size (σ none)).P j u := by
  obtain ⟨e, k, hk⟩ := h
  cases k with
  | zero => cases hk
  | succ k =>
    simp only [num, stem.injEq] at hk
    subst hk
    refine ⟨⟨k, rfl⟩, ?_⟩
    rw [← e]
    simp only [size]
    omega

/-- There is no fork under a numeral. -/
theorem numAt_fork {σ : Option (Option Empty) → Tree} {j : Nat} {u : Tree}
    (h : ((numAt.S σ).forkL).P j u) : False := by
  obtain ⟨v, _, k, hk⟩ := h
  exact num_ne_fork k u v hk.symm

/-- The scrutinee `y` has the type `numAt`. -/
theorem countT_scrut {tot : Bool} {Γ : Option (Option Empty) → JTy (Option (Option Empty))}
    (hΓ : Γ none = ⟨.base, fun _ => numT⟩) :
    JTyped tot Γ (.var none) numAt yUse := by
  have h := JTyped.var (tot := tot) (U := yUse) Γ none (Gr.le_refl _)
  rw [hΓ] at h
  exact .sub h (fun n σ _ r hr hn => by cases hr; exact ⟨rfl, hn⟩) (fun _ => Gr.le_refl _)

/-- **The count-down by triage, by the induction rule.** -/
theorem countT_judged_total :
    JTyped true emptyJ countTJ
      (JTy.pi true .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT))
      (fun _ => .zero) := by
  have hw : JTyped true countCtxT (.const leaf) (JTy.leafBr true .base (fun _ _ => leafT))
      (fun _ => .zero) := .const (fun _ _ _ => rfl)
  have hx0 := JTyped.var (tot := true) (U := gUse) countCtxT (some none) (Gr.le_refl _)
  have hx : JTyped true countCtxT (.var (some none))
      (JTy.stemBr true .zero .one numAt .base (fun _ _ => leafT)) gUse :=
    .sub hx0 (fun n σ _ r _ h => ⟨h.1, fun j hj u hu => h.2 j hj u (numAt_stem hu)⟩)
      (fun _ => Gr.le_refl _)
  have hy : JTyped true countCtxT (.const kkLeaf)
      (JTy.forkBr true .zero .one .zero .one numAt .base (fun _ _ => leafT)) (fun _ => .zero) :=
    .const (fun _ _ _ => ⟨fun h => absurd rfl h, fun _ _ u hu => (numAt_fork hu).elim⟩)
  have hs := countT_scrut (tot := true) (Γ := countCtxT) rfl
  have ht := JTyped.triage hw hx hy hs
  refine .sub (JTyped.fixI size (.sub ht (S' := fun _ => leafT)
    (fun _ _ _ _ _ ⟨_, _, hB⟩ => hB) (fun _ => Gr.le_refl _)) (Gr.le_refl _))
    (fun _ _ _ _ _ h => h) (fun x => nomatch x)

/-- **The count-down by triage, by the Löb rule.** The recursive variable has
the later type `▷ Π n : ℕ. {△}` and is the stem branch of the triage
directly; no application of a later function is needed. -/
theorem countT_judged_partial :
    JTyped false emptyJ countTJ
      (JTy.pi false .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT))
      (fun _ => .zero) := by
  have hw : JTyped false countCtxP (.const leaf) (JTy.leafBr false .base (fun _ _ => leafT))
      (fun _ => .zero) := .const (fun _ _ _ => leafT.later_of rfl)
  have hx0 := JTyped.var (tot := false) (U := gUse) countCtxP (some none) (Gr.le_refl _)
  have hx : JTyped false countCtxP (.var (some none))
      (JTy.stemBr false .zero .one numAt .base (fun _ _ => leafT)) gUse :=
    .sub hx0 (fun n σ _ r _ h i hi => by
      obtain ⟨h1, h2, h3⟩ := h i hi
      exact ⟨h1, fun w hw j hj u hu => h2 w hw j hj u (numAt_stem hu).1,
        fun j hj u hu r m hm hmj => h3 j hj u (numAt_stem hu).1 r m hm hmj⟩)
      (fun _ => Gr.le_refl _)
  have hy : JTyped false countCtxP (.const kkLeaf)
      (JTy.forkBr false .zero .one .zero .one numAt .base (fun _ _ => leafT)) (fun _ => .zero) :=
    .const (fun _ _ _ _ _ => ⟨fun h => absurd rfl h, fun _ _ _ _ u hu => (numAt_fork hu).elim,
      fun _ _ u hu => (numAt_fork hu).elim⟩)
  have hs := countT_scrut (tot := false) (Γ := countCtxP) rfl
  have ht := JTyped.triage hw hx hy hs
  refine .sub (JTyped.fixL (.sub ht (S' := fun _ => leafT.later)
    (fun _ _ _ _ _ ⟨_, _, hB⟩ => leafT.later_of hB) (fun _ => Gr.le_refl _)) (Gr.le_refl _))
    (fun _ _ _ _ _ h => h) (fun x => nomatch x)

/-- The cost constant of the count-down by triage. -/
def countTC : Nat := overhead (absA countTE) + overhead countTE + 1 + fixOverhead

theorem countTC_eq : countTC = 84 := by decide

/-- The context of the body with costs: recursive calls on numerals of size
`s` within `countTC · s` steps. -/
def countTCtxC : Option (Option Empty) → JTy (Option (Option Empty)) :=
  fixCtx emptyJ (.arr .zero .one .base .base)
    (fun _ y => SType.piC .zero (numT.below size y) (fun _ => leafT) (fun a => countTC * size a))
    ⟨.base, fun _ => numT⟩

/-- **The count-down by triage, with its cost.** Every premise is a rule of the
judgement; the constants are `△` and `△ △ (△ △)`, and the cost side conditions
are arithmetic on the scrutinee. -/
theorem countT_judged_costed :
    JTypedC emptyJ countTJ
      (JTy.piC .zero .one ⟨.base, fun _ => numT⟩ .base (fun _ _ => leafT)
        (fun _ a => countTC * size a))
      (fun _ => .zero) (fun _ => fixBuild) := by
  have hw : JTypedC countTCtxC (.const leaf) ⟨.base, fun _ => leafT⟩ (fun _ => .zero)
      (fun _ => 0) := .const (fun _ _ _ => rfl)
  have hx0 := JTypedC.var (U := gUse) countTCtxC (some none) (Gr.le_refl _)
  have hx : JTypedC countTCtxC (.var (some none)) ⟨.arr .zero .one .base .base,
      fun σ => SType.piC .zero (numAt.S σ).ofStem (fun _ => leafT) (fun u => countTC * size u)⟩
      gUse (fun _ => 0) :=
    .sub hx0 (fun n σ _ r _ h => ⟨h.1, fun j hj u hu => h.2 j hj u (numAt_stem hu)⟩)
      (fun _ => Gr.le_refl _) (fun _ _ _ => Nat.le_refl _)
  have hy : JTypedC countTCtxC (.const kkLeaf) ⟨.arr .zero .one .base (.arr .zero .one .base .base),
      fun σ => SType.piC .zero (numAt.S σ).forkL
        (fun u => SType.piC .zero ((numAt.S σ).forkR u) (fun _ => leafT) (fun _ => 0))
        (fun _ => 0)⟩ (fun _ => .zero) (fun _ => 0) :=
    .const (fun _ _ _ => ⟨fun h => absurd rfl h, fun _ _ u hu => (numAt_fork hu).elim⟩)
  have hs0 := JTypedC.var (U := yUse) countTCtxC none (Gr.le_refl _)
  have hs : JTypedC countTCtxC (.var none) numAt yUse (fun _ => 0) :=
    .sub hs0 (fun n σ _ r hr hn => by cases hr; exact ⟨rfl, hn⟩) (fun _ => Gr.le_refl _)
      (fun _ _ _ => Nat.le_refl _)
  have ht := JTypedC.triage (A := numAt) (B := fun _ _ => leafT)
    (cx := fun _ u => countTC * size u) (cy := fun _ _ => 0) (cz := fun _ _ _ => 0)
    (Kc := fun σ => 1 + countTC * (size (σ none) - 1)) hw hx hy hs
    (fun n σ _ a ha hA => by
      cases ha
      obtain ⟨_, k, hk⟩ := hA
      rw [hk]
      cases k with
      | zero => simp only [num, triCost, size]; omega
      | succ k =>
        simp only [num, triCost, size, Nat.add_sub_cancel]
        omega)
  refine .sub (JTypedC.fixI size (fun _ a => countTC * size a) (.sub ht (S' := fun _ => leafT)
    (fun _ _ _ _ _ ⟨_, _, hB⟩ => hB) (fun _ => Gr.le_refl _) (fun _ _ _ => Nat.le_refl _))
    (Gr.le_refl _) ?_) (fun _ _ _ _ _ h => h) (fun x => nomatch x) (fun _ _ _ => Nat.le_refl _)
  intro n ρ X a _ ha
  obtain ⟨k, rfl⟩ := ha
  have hC : overhead (absA countTE) + overhead countTE + 1 + fixOverhead = countTC := rfl
  show 0 + 0 + 0 + 0 + (1 + countTC * (size (num k) - 1)) + overhead (absA countTE)
      + overhead countTE + fixOverhead ≤ countTC * size (num k)
  rw [size_num, countTC_eq] at *
  omega

/-- **What the three derivations give.** By the Löb rule, every answer the
count-down by triage gives on a numeral is `△`; by the induction rule with
costs, it answers `△` on the numeral `k` within `countTC · (k + 1)` steps of
disp's count, and building it costs at most `fixBuild` steps. -/
theorem countT_judged :
    (∀ f, EvK ρ0 countTJ f → ∀ k r, EvalD f (num k) r → r = leaf)
      ∧ ∃ f m, EvKD ρ0 countTJ f m ∧ m ≤ fixBuild
        ∧ ∀ k, ∃ m', EvalDisp f (num k) leaf m' ∧ m' ≤ countTC * (k + 1) := by
  refine ⟨fun f hf k r hr => countT_judged_partial.partial_correct hf (num k) r ⟨k, rfl⟩ hr, ?_⟩
  obtain ⟨f, m, hm, l, hf⟩ := JTypedC.total_cost (C := fun a => ∃ k, a = num k)
    (D := fun _ r => r = leaf) countT_judged_costed
  refine ⟨f, m, hm, l, fun k => ?_⟩
  obtain ⟨r, m', h, l', hr⟩ := hf (num k) ⟨k, rfl⟩
  subst hr
  exact ⟨m', h, by rwa [size_num] at l'⟩

/-- The count-down by triage, run on `3` by the counting evaluator
`runDisp`: it answers `△` in `152` steps of disp's count. -/
theorem countT_run : runDisp 200 (fixOf (stepA ρ0 countTE)) (num 3) = some (leaf, 152) := by
  decide

/-- **The cost of a derivation has content.** Every derivation with costs of
the count-down by triage, at any cost function `c`, has `c 3 ≥ 152`, the
count of the actual run (`countT_run`); so there is none at `c = 0`, and the
recurrence premise of the induction rule cannot be dropped. -/
theorem countT_cost_needed {lo hi : Gr} {kA kB : ITy} {c : Tree → Nat} {U : Empty → Gr}
    {K : (Empty → Tree) → Nat}
    (h : JTypedC emptyJ countTJ
      (JTy.piC lo hi ⟨kA, fun _ => numT⟩ kB (fun _ _ => leafT) (fun _ => c)) U K) :
    152 ≤ c (num 3) := by
  obtain ⟨f, m, hm, _, hf⟩ := JTypedC.total_cost (C := fun a => ∃ k, a = num k)
    (D := fun _ r => r = leaf) h
  cases fixA_val hm
  obtain ⟨r, m', h', l, _⟩ := hf (num 3) ⟨3, rfl⟩
  have := (h'.det (runDisp_sound 200 _ _ _ _ countT_run)).2
  omega

/-! ## Dependent contexts and coherence

The types of the judgement depend on the whole environment, and the
recursive variable of `fixCtx` even depends on the argument bound after it.
`Tree.Further` gives the conditions under which dependent contexts of PERs
are well behaved: a coherent context relation (`CtxR.Coherent`) and types
coherent over it (`DTy.Coh`). The judgement is unary, so its context
relation is the diagonal: an environment that inhabits the context, related
to itself (`JCtx`), and its types are PERs of equality on their inhabitants
(`JTy.per`). Over the diagonal coherence holds for every type, extension of
contexts is `CtxR.snoc` (`JCtx_extJ`), and every total derivation is a
coherent relational typing as in `Tree.DSemC`, with disp's evaluator in
place of `Ev` (`DSemK`, `JTyped.coherent`). A coarser relation, relating any two
environments that inhabit the context, makes a derivable dependent type
incoherent and its extension asymmetric (`coarse_incoherent`): the diagonal
is what makes coherence automatic. -/

/-- A type of the judgement as a PER-valued dependent type: two trees are
related when they are equal and inhabit the type at every index. -/
def JTy.per {V : Type} (T : JTy V) : DTy V := fun ρ =>
  { rel := fun a b => a = b ∧ ∀ n, (T.S ρ).P n a
    symm := fun ⟨e, h⟩ => ⟨e.symm, e ▸ h⟩
    trans := fun ⟨e, h⟩ ⟨e', _⟩ => ⟨e.trans e', h⟩ }

/-- The context relation of a context of the judgement: an environment that
inhabits the context at every index, related to itself. -/
def JCtx {V : Type} (Γ : V → JTy V) : CtxR V := fun ρ ρ' => ρ = ρ' ∧ ∀ n, JOk Γ n ρ

/-- The context relation is coherent. -/
theorem JCtx.coherent {V : Type} (Γ : V → JTy V) : (JCtx Γ).Coherent where
  symm := fun ⟨e, h⟩ => ⟨e.symm, e ▸ h⟩
  trans := fun ⟨e, h⟩ ⟨e', _⟩ => ⟨e.trans e', h⟩

/-- Every type of the judgement is coherent over every context. -/
theorem JTy.per_coh {V : Type} (Γ : V → JTy V) (T : JTy V) : DTy.Coh (JCtx Γ) T.per := by
  rintro ρ ρ' ⟨rfl, _⟩ a b
  exact Iff.rfl

/-- **Extending a context of the judgement is `CtxR.snoc`.** -/
theorem JCtx_extJ {V : Type} (Γ : V → JTy V) (A : JTy V) (σ σ' : Option V → Tree) :
    JCtx (extJ Γ A) σ σ' ↔ (JCtx Γ).snoc A.per σ σ' := by
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, fun n x => h n (some x)⟩, rfl, fun n => h n none⟩
  · rintro ⟨⟨e1, h1⟩, e2, h2⟩
    refine ⟨funext fun y => ?_, fun n y => ?_⟩
    · cases y with
      | none => exact e2
      | some x => exact congrFun e1 x
    · cases y with
      | none => exact h2 n
      | some x => exact h1 n x

/-- `Tree.DSemC` for disp's evaluator: the type is coherent over the context,
and related environments give related results under `EvK`. -/
def DSemK {V : Type} (Γ : CtxR V) (e : Expr V) (T : DTy V) : Prop :=
  DTy.Coh Γ T ∧ ∀ ρ ρ' : V → Tree, Γ ρ ρ' → ∃ r r', EvK ρ e r ∧ EvK ρ' e r' ∧ (T ρ).rel r r'

/-- **Every total derivation is a coherent relational typing over the
diagonal.** -/
theorem JTyped.coherent {V : Type} {Γ : V → JTy V} {e : Expr V} {T : JTy V} {U : V → Gr}
    (h : JTyped true Γ e T U) : DSemK (JCtx Γ) e T.per := by
  refine ⟨T.per_coh Γ, ?_⟩
  rintro ρ ρ' ⟨rfl, hρ⟩
  obtain ⟨r, hr, _⟩ := h.soundT 0 ρ (hρ 0)
  refine ⟨r, r, hr, hr, rfl, fun n => ?_⟩
  obtain ⟨r', hr', hT⟩ := h.soundT n ρ (hρ n)
  cases hr.det hr'
  exact hT

/-- The coarse relation: any two environments that inhabit the context. -/
def JCtxAll {V : Type} (Γ : V → JTy V) : CtxR V := fun ρ ρ' =>
  (∀ n, JOk Γ n ρ) ∧ ∀ n, JOk Γ n ρ'

/-- The coarse PER of a type: any two inhabitants. -/
def JTy.perAll {V : Type} (T : JTy V) : DTy V := fun ρ =>
  { rel := fun a b => (∀ n, (T.S ρ).P n a) ∧ ∀ n, (T.S ρ).P n b
    symm := fun ⟨h, h'⟩ => ⟨h', h⟩
    trans := fun ⟨h, _⟩ ⟨_, h'⟩ => ⟨h, h'⟩ }

/-- One variable, a numeral. -/
def numCtx1 : Unit → JTy Unit := fun _ => ⟨.base, fun _ => SType.ofPred fun a => ∃ k, a = num k⟩

/-- A type depending on the earlier variable: the singleton of its value. -/
def singJ : JTy Unit := ⟨.base, fun ρ => SType.ofPred fun a => a = ρ ()⟩

/-- **Over the coarse relation a derivable type is incoherent and extension
is asymmetric.** In the context `x : ℕ, y : {x}`, the variable `y` has the
derivable type `{x}`; over `JCtxAll` this type is not coherent, and
`(JCtxAll Γ).snoc` relates `(x, y) = (0, 0)` to `(1, 0)` but not back, while
over the diagonal the same type is coherent (`JTy.per_coh`). -/
theorem coarse_incoherent :
    JTyped true (extJ numCtx1 singJ) (.var none) singJ.wk yUse
      ∧ ¬ DTy.Coh (JCtxAll (extJ numCtx1 singJ)) singJ.wk.perAll
      ∧ (JCtxAll numCtx1).snoc singJ.perAll (ext (fun _ => num 0) (num 0)) (ext (fun _ => num 1) (num 0))
      ∧ ¬ (JCtxAll numCtx1).snoc singJ.perAll (ext (fun _ => num 1) (num 0))
          (ext (fun _ => num 0) (num 0))
      ∧ DTy.Coh (JCtx (extJ numCtx1 singJ)) singJ.wk.per := by
  have ok : ∀ k : Nat, ∀ n, JOk (extJ numCtx1 singJ) n (ext (fun _ => num k) (num k)) :=
    fun k n y => match y with
      | none => rfl
      | some () => ⟨k, rfl⟩
  refine ⟨.var _ none (by decide), fun h => ?_,
    ⟨⟨fun n _ => ⟨0, rfl⟩, fun n _ => ⟨1, rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun h => ?_,
    singJ.wk.per_coh _⟩
  · have := (h (ext (fun _ => num 0) (num 0)) (ext (fun _ => num 1) (num 1)) ⟨ok 0, ok 1⟩
      (num 0) (num 0)).mp ⟨fun _ => rfl, fun _ => rfl⟩
    have e : num 0 = num 1 := this.1 0
    exact absurd e (by decide)
  · have e : num 0 = num 1 := h.2.1 0
    exact absurd e (by decide)

end Tree
end TreeCalculus
