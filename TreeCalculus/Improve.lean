/-
# Improvement induction: a rewrite of a recursive body that is also no slower

Relational Löb (`Tree.rlob`) licenses replacing a recursive body by one that
agrees with it. disp's optimizer also needs to know that the replacement is
no slower (`research/OPTIMIZER.typ`: the improvement preorder and improvement
induction, after Moran and Sands). This module proves improvement induction
on disp's evaluator, in disp's units.

The step that makes it work is an exact cost for one unfolding of the fixed
point: `m₁ + m₂ + 14`, where `m₁` is the cost of `f` on the fixed point and
`m₂` the cost of the call it unfolds to. The constant is found by a sealed
run: the part of the fixed point that rebuilds itself never inspects `f`, so
one symbolic run (`Tree.runH`) gives its cost, `10`, for every `f`.

* `fixBuilder`, `builder_cost`     the self-rebuilding part costs 10 steps whatever `f` is,
                                   found by one sealed run
* `fix_cost_fold`, `fix_cost_exact`   **one unfolding costs exactly `m₁ + m₂ + 14`**, when `f`
                                   and the function it returns are not constant functions
* `SRel.arrI`                       improvement: the second function answers related
                                   arguments with related results, in no more steps
* `ilob`                            **improvement induction**
* `arrI_ofRel_iff`                  what it means
* `count_improves`                  an example: the count-down of `Tree.Total` improves on a
                                   slower variant on every numeral, and is strictly faster on 3
-/
import TreeCalculus.Sealing

namespace TreeCalculus
namespace Tree
open Expr HTree

theorem EvalDisp.cast {a b r : Tree} {n m : Nat} (h : EvalDisp a b r n) (e : n = m) :
    EvalDisp a b r m := e ▸ h

/-! ## The exact cost of one unfolding -/

/-- The part of the fixed point that rebuilds it from `ω`. It does not
mention `f`. -/
def fixBuilder : Tree := lam (ext ρ0 leaf) (abs selfApp)

theorem builder_eq (f : Tree) : lam (ext ρ0 f) (abs selfApp) = fixBuilder := rfl

theorem omegaOf_eq (f : Tree) : omegaOf f = fork (stem (fork leaf f)) fixBuilder := rfl

/-- The fixed point, with `ω` as a hole. -/
def fixSkel : HTree Unit :=
  .fork (.stem (.fork (.stem (.fork .leaf (.hole ()))) (.fork .leaf (.hole ())))) (ofTree idS)

theorem fill_fixSkel (f : Tree) : HTree.fill (fun _ => omegaOf f) fixSkel = fixOf f := by
  simp only [fixSkel, HTree.fill, fill_ofTree]; rfl

/-- **The builder costs 10 steps, for every `f`**: one sealed run, found by
computation, stands for all. -/
theorem builder_cost (f : Tree) : EvalDisp fixBuilder (omegaOf f) (fixOf f) 10 := by
  have h : runH 300 (ofTree fixBuilder : HTree Unit) (.hole ()) = some (fixSkel, 10) := by decide
  have := runH_fill h (fun _ => omegaOf f)
  rwa [fill_ofTree, fill_fixSkel] at this

theorem fixBuilder_notKLit : isKLit fixBuilder = false := by decide

theorem kc_K (t : Tree) (n : Nat) : kc (fork leaf t) n = 0 := rfl

theorem kc_fixBuilder (n : Nat) : kc fixBuilder n = n := by
  unfold kc; rw [fixBuilder_notKLit]; rfl

theorem idS_disp (v : Tree) : EvalDisp idS v v 1 := EvalDisp.sk (EvalDisp.stem leaf v)

/-- **Folding, with the exact cost.** -/
theorem fix_cost_fold {f fx v r : Tree} {m1 m2 : Nat} (hf : ∀ w, f ≠ fork leaf w)
    (hx : ∀ w, fx ≠ fork leaf w) (h1 : EvalDisp f (fixOf f) fx m1) (h2 : EvalDisp fx v r m2) :
    EvalDisp (fixOf f) v r (m1 + m2 + 14) := by
  have hωω : EvalDisp (omegaOf f) (omegaOf f) fx (m1 + 11) := by
    show EvalDisp (fork (stem (fork leaf f)) fixBuilder) (omegaOf f) fx (m1 + 11)
    exact (EvalDisp.s (EvalDisp.k f (omegaOf f)) hf (builder_cost f) h1).cast
      (by rw [kc_K, kc_fixBuilder]; omega)
  have hP : EvalDisp (fork (stem (fork leaf (omegaOf f))) (fork leaf (omegaOf f))) v fx (m1 + 12) :=
    (EvalDisp.s (EvalDisp.k _ v) (omegaOf_not_K f) (EvalDisp.k _ v) hωω).cast
      (by simp [kc, isKLit] <;> omega)
  exact (EvalDisp.s hP hx (idS_disp v) h2).cast (by simp [kc, isKLit, idS] <;> omega)

/-- **One unfolding costs exactly `m₁ + m₂ + 14`.** If a call of the fixed
point costs `m`, and neither `f` nor what it returns on the fixed point is a
constant function, then `f` on the fixed point costs some `m₁`, the call it
unfolds to costs some `m₂`, and `m = m₁ + m₂ + 14`. -/
theorem fix_cost_exact {f v r : Tree} {m : Nat} (hf : ∀ w, f ≠ fork leaf w)
    (hx : ∀ fx, EvalD f (fixOf f) fx → ∀ w, fx ≠ fork leaf w)
    (h : EvalDisp (fixOf f) v r m) :
    ∃ fx m1 m2, EvalDisp f (fixOf f) fx m1 ∧ EvalDisp fx v r m2 ∧ m = m1 + m2 + 14 := by
  obtain ⟨fx, m2, hfx, h2, _⟩ := fixT_unfold_disp h
  obtain ⟨m1, h1⟩ := hfx.disp
  have hfold := fix_cost_fold hf (hx fx hfx) h1 h2
  exact ⟨fx, m1, m2, h1, h2, (h.det hfold).2⟩

/-! ## Improvement induction -/

/-- **Improvement.** At index `n`, whenever `f` answers `a` within a budget
`j ≤ n`, `g` answers every related `b` in no more steps, with a related
result. -/
def SRel.arrI (A B : SRel) : SRel where
  R := fun n f g => ∀ j, j ≤ n → ∀ a b, A.R j a b → ∀ r m, EvalDisp f a r m → m ≤ j →
    ∃ r' m', EvalDisp g b r' m' ∧ m' ≤ m ∧ B.R (j - m) r r'
  mono := fun h j hj => h j (by omega)

/-- **Improvement induction, up to an index.** -/
theorem ilob_le {A B : SRel} {f f' : Tree} {N : Nat}
    (hK : ∀ w, f ≠ fork leaf w) (hK' : ∀ w, f' ≠ fork leaf w)
    (hf : ∀ n, n ≤ N → ∀ X X', (A.arrI B).R n X X' →
      ∃ fx fx' m1 m1', EvalDisp f X fx m1 ∧ EvalDisp f' X' fx' m1' ∧ m1' ≤ m1 ∧
        (∀ w, fx ≠ fork leaf w) ∧ (∀ w, fx' ≠ fork leaf w) ∧ (A.arrI B).R n fx fx') :
    ∀ n, n ≤ N → (A.arrI B).R n (fixOf f) (fixOf f') := by
  intro n
  induction n with
  | zero =>
    intro _ j hj a b _ r m hev hmj
    have := fixOf_pos hev
    omega
  | succ n ih =>
    intro hn
    obtain ⟨fx, fx', m1, m1', h1, h1', hm1, hx, hx', hrel⟩ := hf n (by omega) _ _ (ih (by omega))
    intro j hj a b hab r m hev hmj
    obtain ⟨fx'', m2, hfx'', h2, hm2⟩ := fixT_unfold_disp hev
    cases h1.evalD.det hfx''
    have hm : m = m1 + m2 + 14 := (hev.det (fix_cost_fold hK hx h1 h2)).2
    obtain ⟨r', m2', h2', hm2', hrr⟩ :=
      hrel (j - 1) (by omega) a b (A.mono_le (by omega) hab) r m2 h2 (by omega)
    exact ⟨r', _, fix_cost_fold hK' hx' h1' h2', by omega, B.mono_le (by omega) hrr⟩

/-- **Improvement induction.** If, at every index, the step function `f'` turns
an improvement `X'` of `X` into an improvement of `f X`, at no greater cost
than `f` on `X`, then the fixed point of `f'` improves on the fixed point of
`f`. Neither step function, nor what they return, may be a constant function. -/
theorem ilob {A B : SRel} {f f' : Tree}
    (hK : ∀ w, f ≠ fork leaf w) (hK' : ∀ w, f' ≠ fork leaf w)
    (hf : ∀ n X X', (A.arrI B).R n X X' →
      ∃ fx fx' m1 m1', EvalDisp f X fx m1 ∧ EvalDisp f' X' fx' m1' ∧ m1' ≤ m1 ∧
        (∀ w, fx ≠ fork leaf w) ∧ (∀ w, fx' ≠ fork leaf w) ∧ (A.arrI B).R n fx fx') :
    ∀ n, (A.arrI B).R n (fixOf f) (fixOf f') :=
  fun N => ilob_le (N := N) hK hK' (fun n _ X X' h => hf n X X' h) N (Nat.le_refl N)

/-- **What improvement means.** Between index-free relations: every answer of
`f` on an argument is matched by an answer of `g` on any related argument, in
no more of disp's steps. -/
theorem arrI_ofRel_iff {P Q : Tree → Tree → Prop} {f g : Tree} :
    (∀ n, ((SRel.ofRel P).arrI (SRel.ofRel Q)).R n f g)
      ↔ ∀ a b, P a b → ∀ r m, EvalDisp f a r m → ∃ r' m', EvalDisp g b r' m' ∧ m' ≤ m ∧ Q r r' := by
  constructor
  · intro h a b hab r m hm
    exact h m m (Nat.le_refl m) a b hab r m hm (Nat.le_refl m)
  · intro h n j _ a b hab r m hm _
    exact h a b hab r m hm

/-! ## An example: a faster count-down -/

/-- `X ↦ S (K X) I`, written as an expression: the same function as `X`, two
steps slower per call. -/
def slowArg : Expr (Option Empty) :=
  .app (.app (.const leaf) (.app (.const leaf) (.app (.app (.const leaf) (.const leaf)) (.var none))))
    (.const idS)

/-- A count-down that calls `S (K X) I` where `Tree.countStep` calls `X`. -/
def slowBody : Expr (Option Empty) :=
  .app (.app (.const leaf) (.app (.app (.const leaf) (.const leaf)) slowArg))
    (.const (fork leaf (fork leaf leaf)))

def slowStep : Tree := lam ρ0 slowBody

def slowFn (X : Tree) : Tree :=
  fork (fork leaf (fork (stem (fork leaf X)) idS)) (fork leaf (fork leaf leaf))

def countSkel : HTree Unit := .fork (.fork .leaf (.hole ())) (ofTree (fork leaf (fork leaf leaf)))
def slowSkel : HTree Unit :=
  .fork (.fork .leaf (.fork (.stem (.fork .leaf (.hole ()))) (ofTree idS)))
    (ofTree (fork leaf (fork leaf leaf)))

/-- The two step functions cost 5 and 10 steps, whatever they are applied to:
two sealed runs. -/
theorem countStep_cost (X : Tree) : EvalDisp countStep X (countFn X) 5 := by
  have h : runH 300 (ofTree countStep : HTree Unit) (.hole ()) = some (countSkel, 5) := by decide
  have := runH_fill h (fun _ => X)
  simpa [fill_ofTree, countSkel, HTree.fill, countFn] using this

theorem slowStep_cost (X : Tree) : EvalDisp slowStep X (slowFn X) 10 := by
  have h : runH 300 (ofTree slowStep : HTree Unit) (.hole ()) = some (slowSkel, 10) := by decide
  have := runH_fill h (fun _ => X)
  simpa [fill_ofTree, slowSkel, HTree.fill, slowFn] using this

def NumEqI : SRel := SRel.ofRel fun a b => a = b ∧ ∃ k, a = num k

theorem slow_count_rel {n : Nat} {X X' : Tree} (h : (NumEqI.arrI (SRel.ofRel Eq)).R n X X') :
    (NumEqI.arrI (SRel.ofRel Eq)).R n (slowFn X) (countFn X') := by
  intro j hj a b hab r m hev hmj
  obtain ⟨rfl, k, rfl⟩ := hab
  cases k with
  | zero =>
    cases hev
    exact ⟨leaf, 1, .tleaf _ _ _, by omega, rfl⟩
  | succ k =>
    cases hev with
    | @tstem _ _ _ _ _ nS h1 =>
      -- the slow call `S (K X) I` on the predecessor costs at least what `X` does
      have hX : ∃ mX, EvalDisp X (num k) r mX ∧ mX ≤ nS := by
        cases h1 with
        | sk h0 =>
          cases h0
          exact ⟨1, .k _ _, by simp [kc, isKLit]⟩
        | s h0 _ h2 h3 =>
          cases h0
          cases h2 with
          | sk h4 => cases h4; exact ⟨_, h3, by simp [kc, isKLit, idS] <;> omega⟩
          | s h4 hne _ _ => cases h4; exact absurd rfl (hne _)
      obtain ⟨mX, hXr, hmX⟩ := hX
      obtain ⟨r', m', hr', hm', e⟩ := h j hj (num k) (num k) ⟨rfl, k, rfl⟩ r mX hXr (by omega)
      exact ⟨r', m' + 1, .tstem hr', by omega, e⟩

theorem countStep_notK : ∀ w, countStep ≠ fork leaf w := fun _ h => by cases h
theorem slowStep_notK : ∀ w, slowStep ≠ fork leaf w := fun _ h => by cases h

/-- **The count-down improves on its slower variant on every numeral**: same
answers, never more steps. -/
theorem count_improves (k : Nat) (r : Tree) (m : Nat) (h : EvalDisp (fixOf slowStep) (num k) r m) :
    ∃ m', EvalDisp (fixOf countStep) (num k) r m' ∧ m' ≤ m := by
  have hall := ilob (A := NumEqI) (B := SRel.ofRel Eq) slowStep_notK countStep_notK
    (fun n X X' hrel => ⟨slowFn X, countFn X', 10, 5, slowStep_cost X, countStep_cost X', by omega,
      (fun _ e => by cases e), (fun _ e => by cases e), slow_count_rel hrel⟩)
  obtain ⟨r', m', h', hm', e⟩ := arrI_ofRel_iff.mp hall (num k) (num k) ⟨rfl, k, rfl⟩ r m h
  subst e
  exact ⟨m', h', hm'⟩

/-- …and strictly faster on 3: 80 steps against 106. -/
theorem count_strictly_faster :
    runDisp 400 (fixOf countStep) (num 3) = some (leaf, 80) ∧
    runDisp 400 (fixOf slowStep) (num 3) = some (leaf, 106) := by
  decide

end Tree
end TreeCalculus
