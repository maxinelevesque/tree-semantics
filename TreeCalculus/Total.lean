/-
# Total recursion: the induction licence for `fix`, with a cost bound

The Löb rule of `Tree.Guarded` and `Tree.slob_disp` gives partial correctness:
the recursive call may be on any argument, so `fix g y. g y` is typed at
every type. disp's spec defers the total version (`wf_fix` / `Total`,
`research/sequent.typ`; `lib/prelude.disp`: "the honest FUNCTION-space type
for fix still needs the totality story"). This module proves it on disp's
evaluator, in disp's units.

The licence: if `f`, given any `X` that is correct on every argument smaller
than `a` (in a measure `μ`), produces a function that is correct on `a`, then
the fixed point is correct, and terminates, on every argument. With costs:
if those calls fit a recurrence `T`, so does the fixed point, at a constant
`fixOverhead` per unfolding.

* `Expr.abs_evKD`, `Expr.lam_disp_le`   building a closure is free in disp's units, and
                                     running one costs at most its body plus `overhead`
* `fixT_fold_disp`                   **folding, with cost**: the fixed point runs `f` on itself
                                     and calls the result, at most `fixOverhead` steps more
* `fix_total_cost`                   **the induction licence with a cost recurrence**
* `fix_total`                        the induction licence: termination and correctness
* `fix_structural`                   recursion on proper subtrees terminates
* `count_total`                      an example: counting a numeral down terminates in
                                     linear time on disp's evaluator
-/
import TreeCalculus.Disp

namespace TreeCalculus
namespace Tree
open Expr

namespace Expr
variable {V : Type}

theorem leaf_ne_K (w : Tree) : leaf ≠ fork leaf w := fun h => by cases h
theorem stem_ne_K (u w : Tree) : stem u ≠ fork leaf w := fun h => by cases h

/-- **Building a closure is free in disp's units**: the abstraction macro only
applies leaves and stems. -/
theorem abs_evKD (ρ : V → Tree) : ∀ e : Expr (Option V), EvKD ρ (abs e) (lam ρ e) 0
  | var none => .const _
  | var (some x) => .app (.const _) (stem_ne_K _) (.var x) (EvalDisp.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) (leaf_ne_K)
        (.app (.const _) (leaf_ne_K) (abs_evKD ρ p) (EvalDisp.leaf _))
        (EvalDisp.leaf _))
      (stem_ne_K _) (abs_evKD ρ q) (EvalDisp.stem _ _)

/-- **Running a closure costs at most its body plus `overhead`.** -/
theorem lam_disp_le {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {m : Nat},
    EvKD (ext ρ v) e r m → ∃ n, EvalDisp (lam ρ e) v r n ∧ n ≤ m + overhead e
  | var none, v, r, m, h => by
    obtain ⟨e1, e2⟩ := h.var_inv
    subst e1 e2
    exact ⟨_, EvalDisp.sk (EvalDisp.stem leaf _), by simp [kc, isKLit, overhead]⟩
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
      obtain ⟨n1, e1, l1⟩ := lam_disp_le h1
      have := kc_le (lam ρ p) n1
      exact ⟨_, EvalDisp.sk (y := lam ρ q) e1, by simp only [overhead]; omega⟩
    | app h1 hne h2 h3 =>
      obtain ⟨n1, e1, l1⟩ := lam_disp_le h1
      obtain ⟨n2, e2, l2⟩ := lam_disp_le h2
      have := kc_le (lam ρ p) n1
      have := kc_le (lam ρ q) n2
      exact ⟨_, EvalDisp.s e1 hne e2 h3, by simp only [overhead]; omega⟩

end Expr

/-- The cost of one unfolding of the fixed point, beyond the calls of `f` and
of its result. -/
def fixOverhead : Nat := overhead selfApp + overhead omegaBody

theorem fixOverhead_eq : fixOverhead = 33 := by decide

/-- **Folding, with cost.** If `f` applied to the fixed point gives `fx` in
`m₁` steps and `fx` applied to `a` gives `r` in `m₂`, the fixed point applied
to `a` gives `r` in at most `m₁ + m₂ + fixOverhead` steps of disp's
evaluator. -/
theorem fixT_fold_disp {f fx a r : Tree} {m1 m2 : Nat} (h1 : EvalDisp f (fixOf f) fx m1)
    (h2 : EvalDisp fx a r m2) : ∃ n, EvalDisp (fixOf f) a r n ∧ n ≤ m1 + m2 + fixOverhead := by
  -- `ω` applied to `ω` runs `f` on the fixed point
  have hA : ∃ mA, EvKD (ext (ext ρ0 f) (omegaOf f)) omegaBody fx mA ∧ mA ≤ m1 := by
    by_cases hK : ∃ w, f = fork leaf w
    · obtain ⟨w, rfl⟩ := hK
      cases h1
      exact ⟨0, .appK (.var (some none)), by omega⟩
    · have hne : ∀ w, f ≠ fork leaf w := fun w e => hK ⟨w, e⟩
      exact ⟨_, .app (.var (some none)) hne (abs_evKD _ selfApp) h1, by omega⟩
  obtain ⟨mA, eA, lA⟩ := hA
  obtain ⟨nω, eω, lω⟩ := lam_disp_le (ρ := ext ρ0 f) (v := omegaOf f) eA
  -- the body of the fixed point: `ω ω` and then the call on `a`
  have hC : ∃ mC, EvKD (ext (ext (ext ρ0 f) (omegaOf f)) a) selfApp r mC ∧ mC ≤ nω + m2 := by
    have inner : EvKD (ext (ext (ext ρ0 f) (omegaOf f)) a)
        (.app (.var (some none)) (.var (some none))) fx (0 + 0 + nω) :=
      .app (.var (some none)) (omegaOf_not_K f) (.var (some none)) eω
    by_cases hK : ∃ w, fx = fork leaf w
    · obtain ⟨w, rfl⟩ := hK
      cases h2
      exact ⟨_, .appK inner, by omega⟩
    · have hne : ∀ w, fx ≠ fork leaf w := fun w e => hK ⟨w, e⟩
      exact ⟨_, .app inner hne (.var none) h2, by omega⟩
  obtain ⟨mC, eC, lC⟩ := hC
  obtain ⟨n, en, ln⟩ := lam_disp_le (ρ := ext (ext ρ0 f) (omegaOf f)) (v := a) eC
  exact ⟨n, en, by unfold fixOverhead; omega⟩

/-- **The induction licence, with a cost recurrence.** Suppose that whenever
`X` answers every argument smaller than `a` correctly within `T` of its
measure, `f` turns `X` into a function that answers `a` correctly, with the
two calls fitting in `T (μ a)` less one unfolding. Then the fixed point
answers every argument correctly, within `T` of its measure, on disp's
evaluator. -/
theorem fix_total_cost {A : Tree → Prop} {B : Tree → Tree → Prop} {μ : Tree → Nat}
    {T : Nat → Nat} {f : Tree}
    (hf : ∀ X a, A a →
      (∀ a', A a' → μ a' < μ a → ∃ r m, EvalDisp X a' r m ∧ B a' r ∧ m ≤ T (μ a')) →
      ∃ fx r m1 m2, EvalDisp f X fx m1 ∧ EvalDisp fx a r m2 ∧ B a r
        ∧ m1 + m2 + fixOverhead ≤ T (μ a)) :
    ∀ a, A a → ∃ r m, EvalDisp (fixOf f) a r m ∧ B a r ∧ m ≤ T (μ a) := by
  have key : ∀ k a, μ a < k → A a → ∃ r m, EvalDisp (fixOf f) a r m ∧ B a r ∧ m ≤ T (μ a) := by
    intro k
    induction k with
    | zero => intro a h; omega
    | succ k ih =>
      intro a hk ha
      obtain ⟨fx, r, m1, m2, e1, e2, hb, hm⟩ :=
        hf (fixOf f) a ha (fun a' ha' hlt => ih a' (by omega) ha')
      obtain ⟨n, en, ln⟩ := fixT_fold_disp e1 e2
      exact ⟨r, n, en, hb, by omega⟩
  exact fun a ha => key (μ a + 1) a (Nat.lt_succ_self _) ha

/-- **The induction licence.** If `f` turns any `X` that is correct on the
arguments smaller than `a` into a function correct on `a`, the fixed point is
correct on every argument, and every call terminates. -/
theorem fix_total {A : Tree → Prop} {B : Tree → Tree → Prop} {μ : Tree → Nat} {f : Tree}
    (hf : ∀ X a, A a → (∀ a', A a' → μ a' < μ a → ∃ r, EvalD X a' r ∧ B a' r) →
      ∃ fx r, EvalD f X fx ∧ EvalD fx a r ∧ B a r) :
    ∀ a, A a → ∃ r, EvalD (fixOf f) a r ∧ B a r := by
  have key : ∀ k a, μ a < k → A a → ∃ r, EvalD (fixOf f) a r ∧ B a r := by
    intro k
    induction k with
    | zero => intro a h; omega
    | succ k ih =>
      intro a hk ha
      obtain ⟨fx, r, e1, e2, hb⟩ := hf (fixOf f) a ha (fun a' ha' hlt => ih a' (by omega) ha')
      obtain ⟨m1, d1⟩ := e1.disp
      obtain ⟨m2, d2⟩ := e2.disp
      obtain ⟨n, en, _⟩ := fixT_fold_disp d1 d2
      exact ⟨r, en.evalD, hb⟩
  exact fun a ha => key (μ a + 1) a (Nat.lt_succ_self _) ha

/-- **Recursion on proper subtrees terminates.** The licence with the size of
the argument as the measure. -/
theorem fix_structural {A : Tree → Prop} {B : Tree → Tree → Prop} {f : Tree}
    (hf : ∀ X a, A a → (∀ a', A a' → size a' < size a → ∃ r, EvalD X a' r ∧ B a' r) →
      ∃ fx r, EvalD f X fx ∧ EvalD fx a r ∧ B a r) :
    ∀ a, A a → ∃ r, EvalD (fixOf f) a r ∧ B a r :=
  fix_total hf

/-! ## An example: counting a numeral down, in linear time -/

/-- `X ↦ △ (△ △ X) (△ △ (△ △ △))`, as an expression in `X`. -/
def countBody : Expr (Option Empty) :=
  .app (.app (.const leaf) (.app (.app (.const leaf) (.const leaf)) (.var none)))
    (.const (fork leaf (fork leaf leaf)))

/-- The step: given `X`, a function that answers `△` at zero and calls `X` on
the predecessor of a numeral. -/
def countStep : Tree := lam ρ0 countBody

/-- What the step builds: triage that answers `△` on a leaf, `X u` on a stem
`△ u`, and `△` on a fork. -/
def countFn (X : Tree) : Tree := fork (fork leaf X) (fork leaf (fork leaf leaf))

theorem countStep_eval (X : Tree) :
    ∃ m, EvalDisp countStep X (countFn X) m ∧ m ≤ overhead countBody := by
  have h : EvKD (ext ρ0 X) countBody (countFn X) 0 :=
    .app (.app (.const _) leaf_ne_K
        (.app (.app (.const _) leaf_ne_K (.const _) (EvalDisp.leaf _)) (stem_ne_K _)
          (.var none) (EvalDisp.stem _ _))
        (EvalDisp.leaf _))
      (stem_ne_K _) (.const _) (EvalDisp.stem _ _)
  obtain ⟨n, hn, ln⟩ := lam_disp_le h
  exact ⟨n, hn, by omega⟩

theorem size_num : ∀ n, size (num n) = n + 1
  | 0 => rfl
  | n + 1 => by simp [num, size, size_num n]

/-- **Counting a numeral down terminates, in linear time.** The fixed point of
`countStep` answers `△` on every numeral `n` within `(overhead countBody + 34)
· (n + 1)` steps of disp's evaluator. -/
theorem count_total (n : Nat) :
    ∃ m, EvalDisp (fixOf countStep) (num n) leaf m
      ∧ m ≤ (overhead countBody + 34) * (n + 1) := by
  have h := fix_total_cost (A := fun a => ∃ n, a = num n) (B := fun _ r => r = leaf) (μ := size)
    (T := fun s => (overhead countBody + 34) * s) (f := countStep) ?_ (num n) ⟨n, rfl⟩
  · obtain ⟨r, m, hm, hr, hb⟩ := h
    subst hr
    exact ⟨m, hm, by rwa [size_num] at hb⟩
  · rintro X a ⟨k, rfl⟩ ih
    obtain ⟨m1, e1, l1⟩ := countStep_eval X
    have hov := fixOverhead_eq
    cases k with
    | zero =>
      refine ⟨countFn X, leaf, m1, 1, e1, EvalDisp.tleaf _ _ _, rfl, ?_⟩
      simp only [size_num]
      omega
    | succ k =>
      obtain ⟨r, m, hm, hr, hb⟩ := ih (num k) ⟨k, rfl⟩ (by simp [size_num])
      subst hr
      refine ⟨countFn X, leaf, m1, m + 1, e1, EvalDisp.tstem hm, rfl, ?_⟩
      simp only [size_num] at hb ⊢
      rw [Nat.mul_succ]
      omega

end Tree
end TreeCalculus
