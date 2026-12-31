/-
# Relational Löb: when two recursive programs agree

disp's optimizer rewrites programs and needs a licence for each rewrite
(`research/OPTIMIZER.typ`: licensing, improvement induction). For a
recursive program the licence must survive the recursion: if the optimizer
proves that the new body behaves like the old one whenever the recursive
calls do, the new fixed point should behave like the old one. This module
proves that on disp's evaluator, in disp's units, with a step-indexed
relation between trees.

The relation is an approximation: `f ≲ g` at a function type when, whenever
`f` returns on an argument within the budget, `g` returns on any related
argument with a related result. Approximation both ways is agreement.

* `SRel`, `SRel.arr`             step-indexed relations, and functions between them
* `rlob`                        **relational Löb**: if `f` and `f'` turn related functions into
                                related functions, their fixed points are related
* `arr_ofRel_iff`               what that means: every result of the first on an argument is
                                matched by the second on any related argument
* `rlob_agree`                  approximation both ways makes two fixed points agree
* `count_variants_agree`, `count_variants_differ`   an example: two different recursive
                                programs that agree on every numeral and not on a fork
-/
import TreeCalculus.Reference

namespace TreeCalculus
namespace Tree
open Expr

/-- A step-indexed relation between trees, closed downwards. -/
structure SRel where
  R : Nat → Tree → Tree → Prop
  mono : ∀ {n a b}, R (n + 1) a b → R n a b

theorem SRel.mono_le (A : SRel) {m n : Nat} {a b : Tree} (h : m ≤ n) (hab : A.R n a b) :
    A.R m a b := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact hab
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact ih (by omega) (A.mono hab)
    · rw [Nat.le_antisymm h hge]; exact hab

/-- A relation that does not depend on the index. -/
def SRel.ofRel (Q : Tree → Tree → Prop) : SRel where
  R := fun _ a b => Q a b
  mono := id

/-- **Functions, as approximation.** At index `n`, whenever `f` returns on `a`
within a budget `j ≤ n` of disp's steps, `g` returns on every `b` related to
`a`, and the results are related at the budget left over. -/
def SRel.arr (A B : SRel) : SRel where
  R := fun n f g => ∀ j, j ≤ n → ∀ a b, A.R j a b → ∀ r m, EvalDisp f a r m → m ≤ j →
    ∃ r', EvalD g b r' ∧ B.R (j - m) r r'
  mono := fun h j hj => h j (by omega)

/-- The fixed point applied to anything takes at least one step. -/
theorem fixOf_pos {f a r : Tree} {m : Nat} (h : EvalDisp (fixOf f) a r m) : 1 ≤ m :=
  EvalDisp.s_pos
    (x := lam (ext (ext ρ0 f) (omegaOf f)) (.app (.var (some none)) (.var (some none))))
    (y := lam (ext (ext ρ0 f) (omegaOf f)) (.var none)) h

/-- The fixed point applied to `a`, from `f` on the fixed point and the result on `a`. -/
theorem fixT_fold_evalD {f fx a r : Tree} (h1 : EvalD f (fixOf f) fx) (h2 : EvalD fx a r) :
    EvalD (fixOf f) a r := by
  obtain ⟨m1, d1⟩ := h1.disp
  obtain ⟨m2, d2⟩ := h2.disp
  obtain ⟨n, hn, _⟩ := fixT_fold_disp d1 d2
  exact hn.evalD

/-- **Relational Löb, up to an index.** -/
theorem rlob_le {A B : SRel} {f f' : Tree} {N : Nat}
    (hf : ∀ n, n ≤ N → ∀ X X', (A.arr B).R n X X' →
      ∃ fx fx', EvalD f X fx ∧ EvalD f' X' fx' ∧ (A.arr B).R n fx fx') :
    ∀ n, n ≤ N → (A.arr B).R n (fixOf f) (fixOf f') := by
  intro n
  induction n with
  | zero =>
    intro _ j hj a b _ r m hev hmj
    have := fixOf_pos hev
    omega
  | succ n ih =>
    intro hn
    obtain ⟨fx, fx', hfx, hfx', hrel⟩ := hf n (by omega) _ _ (ih (by omega))
    intro j hj a b hab r m hev hmj
    obtain ⟨fx'', m', hfx'', hev', hm'⟩ := fixT_unfold_disp hev
    cases hfx.det hfx''
    obtain ⟨r', hr', hrr⟩ :=
      hrel (j - 1) (by omega) a b (A.mono_le (by omega) hab) r m' hev' (by omega)
    exact ⟨r', fixT_fold_evalD hfx' hr', B.mono_le (by omega) hrr⟩

/-- **Relational Löb.** If `f` and `f'` turn related functions into related
functions, at every index, their fixed points are related at every index. -/
theorem rlob {A B : SRel} {f f' : Tree}
    (hf : ∀ n X X', (A.arr B).R n X X' →
      ∃ fx fx', EvalD f X fx ∧ EvalD f' X' fx' ∧ (A.arr B).R n fx fx') :
    ∀ n, (A.arr B).R n (fixOf f) (fixOf f') :=
  fun N => rlob_le (N := N) (fun n _ X X' h => hf n X X' h) N (Nat.le_refl N)

/-- **What the relation means.** Between index-free relations, approximation
at every index is: every result of `f` on an argument is matched by a result
of `g` on any related argument. -/
theorem arr_ofRel_iff {P Q : Tree → Tree → Prop} {f g : Tree} :
    (∀ n, ((SRel.ofRel P).arr (SRel.ofRel Q)).R n f g)
      ↔ ∀ a b, P a b → ∀ r, EvalD f a r → ∃ r', EvalD g b r' ∧ Q r r' := by
  constructor
  · intro h a b hab r hev
    obtain ⟨m, hm⟩ := hev.disp
    exact h m m (Nat.le_refl m) a b hab r m hm (Nat.le_refl m)
  · intro h n j _ a b hab r m hm _
    exact h a b hab r hm.evalD

/-- **Approximation both ways is agreement.** If each step function's fixed
point approximates the other's under the identity relation on arguments of a
type `D`, the two fixed points have the same results on `D`. -/
theorem rlob_agree {D : Tree → Prop} {f f' : Tree}
    (h1 : ∀ n X X', ((SRel.ofRel fun a b => a = b ∧ D a).arr (SRel.ofRel Eq)).R n X X' →
      ∃ fx fx', EvalD f X fx ∧ EvalD f' X' fx' ∧
        ((SRel.ofRel fun a b => a = b ∧ D a).arr (SRel.ofRel Eq)).R n fx fx')
    (h2 : ∀ n X X', ((SRel.ofRel fun a b => a = b ∧ D a).arr (SRel.ofRel Eq)).R n X X' →
      ∃ fx fx', EvalD f' X fx ∧ EvalD f X' fx' ∧
        ((SRel.ofRel fun a b => a = b ∧ D a).arr (SRel.ofRel Eq)).R n fx fx') :
    ∀ a, D a → ∀ r, EvalD (fixOf f) a r ↔ EvalD (fixOf f') a r := by
  have a1 := arr_ofRel_iff.mp (rlob h1)
  have a2 := arr_ofRel_iff.mp (rlob h2)
  intro a ha r
  constructor
  · intro h
    obtain ⟨r', h', e⟩ := a1 a a ⟨rfl, ha⟩ r h
    subst e; exact h'
  · intro h
    obtain ⟨r', h', e⟩ := a2 a a ⟨rfl, ha⟩ r h
    subst e; exact h'

/-! ## An example: two count-downs that agree on numerals -/

/-- A variant of `countStep` that answers `△ △` instead of `△` on a fork. -/
def countBody' : Expr (Option Empty) :=
  .app (.app (.const leaf) (.app (.app (.const leaf) (.const leaf)) (.var none)))
    (.const (fork leaf (fork leaf (stem leaf))))

def countStep' : Tree := lam ρ0 countBody'

def countFn' (X : Tree) : Tree := fork (fork leaf X) (fork leaf (fork leaf (stem leaf)))

theorem countStep'_eval (X : Tree) : EvalD countStep' X (countFn' X) := by
  have h : EvKD (ext ρ0 X) countBody' (countFn' X) 0 :=
    .app (.app (.const _) leaf_ne_K
        (.app (.app (.const _) leaf_ne_K (.const _) (EvalDisp.leaf _)) (stem_ne_K _)
          (.var none) (EvalDisp.stem _ _))
        (EvalDisp.leaf _))
      (stem_ne_K _) (.const _) (EvalDisp.stem _ _)
  obtain ⟨n, hn, _⟩ := lam_disp_le h
  exact hn.evalD

theorem countStep_evalD (X : Tree) : EvalD countStep X (countFn X) := by
  obtain ⟨m, hm, _⟩ := countStep_eval X
  exact hm.evalD

/-- Numerals, related to themselves. -/
def NumEq : SRel := SRel.ofRel fun a b => a = b ∧ ∃ k, a = num k

/-- The two count-down steps preserve approximation on numerals, in either
order. -/
theorem countFn_rel {mk mk' : Tree → Tree}
    (hmk : ∀ X, mk X = countFn' X ∨ mk X = countFn X)
    (hmk' : ∀ X, mk' X = countFn' X ∨ mk' X = countFn X)
    {n : Nat} {X X' : Tree} (h : (NumEq.arr (SRel.ofRel Eq)).R n X X') :
    (NumEq.arr (SRel.ofRel Eq)).R n (mk X) (mk' X') := by
  intro j hj a b hab r m hev hmj
  obtain ⟨rfl, k, rfl⟩ := hab
  have hX : ∀ Y, ∃ w, mk Y = fork (fork leaf Y) w :=
    fun Y => (hmk Y).elim (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)
  have hX' : ∀ Y, ∃ w, mk' Y = fork (fork leaf Y) w :=
    fun Y => (hmk' Y).elim (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)
  obtain ⟨w, ew⟩ := hX X
  obtain ⟨w', ew'⟩ := hX' X'
  rw [ew] at hev
  rw [ew']
  cases k with
  | zero =>
    cases hev
    exact ⟨leaf, .tleaf _ _ _, rfl⟩
  | succ k =>
    cases hev with
    | tstem h1 =>
      obtain ⟨r', hr', e⟩ := h j hj (num k) (num k) ⟨rfl, k, rfl⟩ r _ h1 (by omega)
      exact ⟨r', .tstem hr', e⟩

/-- **The two count-downs agree on every numeral**, by relational Löb. -/
theorem count_variants_agree (k : Nat) (r : Tree) :
    EvalD (fixOf countStep) (num k) r ↔ EvalD (fixOf countStep') (num k) r := by
  refine rlob_agree (D := fun a => ∃ k, a = num k) ?_ ?_ (num k) ⟨k, rfl⟩ r
  · intro n X X' h
    refine ⟨_, _, countStep_evalD X, countStep'_eval X', ?_⟩
    exact countFn_rel (fun _ => .inr rfl) (fun _ => .inl rfl) h
  · intro n X X' h
    refine ⟨_, _, countStep'_eval X, countStep_evalD X', ?_⟩
    exact countFn_rel (fun _ => .inl rfl) (fun _ => .inr rfl) h

/-- **…but they are different programs**: on a fork they answer differently. -/
theorem count_variants_differ :
    runDisp 200 (fixOf countStep) (fork leaf leaf) ≠ none ∧
    (runDisp 200 (fixOf countStep) (fork leaf leaf)).map Prod.fst
      ≠ (runDisp 200 (fixOf countStep') (fork leaf leaf)).map Prod.fst := by
  decide

end Tree
end TreeCalculus
