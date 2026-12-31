/-
# Eager evaluation with the K-discard: the evaluator disp runs

`Tree.Eval` evaluates both arguments of the S rule before combining them.
disp's eager evaluators do not: in `△ (△ x) y z` they evaluate `x z` first and,
if the result has the shape of a K-closure `△ △ w`, answer `w` without ever
evaluating `y z` (`src/core/tree.ts`, "K-discard"; `lib/machine.disp`). This
module defines that relation, `EvalD`, and relates it to the development.

* `EvalD.det`                    it is a partial function
* `Eval.evalD`                   it extends strict eager evaluation
* `EvalD.red`, `EvalD.den`       it is simulated by reduction, so it is correct for the lazy meaning
* `evalD_strictly_more_defined`  it terminates on the witness of `eager_incomplete`
* `evalD_incomplete`             it is still strictly less defined than reduction
* `EvalDC.det`, `evalD_iff_apD`  its cost is exact, and fuel equal to the cost suffices
* `EvalDS.size_le`               each use of S at most doubles the result
* `HasType.terminatesD`, `typed_denD`   the typed fragment is unaffected
* `entails_evalD_iff`            it has the same realizability tripos (in `Eager2`)
-/
import TreeCalculus.Category

namespace TreeCalculus
namespace Tree
open Tm Expr

/-- Eager evaluation with the K-discard. The two S clauses are exclusive:
`sk` fires when `x z` is a K-closure, `s` when it is not. -/
inductive EvalD : Tree → Tree → Tree → Prop where
  | leaf (z) : EvalD leaf z (stem z)
  | stem (u z) : EvalD (stem u) z (fork u z)
  | k (y z) : EvalD (fork leaf y) z y
  | sk {x y z w} : EvalD x z (fork leaf w) → EvalD (fork (stem x) y) z w
  | s {x y z xz yz r} : EvalD x z xz → (∀ w, xz ≠ fork leaf w) →
      EvalD y z yz → EvalD xz yz r → EvalD (fork (stem x) y) z r
  | tleaf (w x y) : EvalD (fork (fork w x) y) leaf w
  | tstem {w x y u r} : EvalD x u r → EvalD (fork (fork w x) y) (stem u) r
  | tfork {w x y u v yu r} :
      EvalD y u yu → EvalD yu v r → EvalD (fork (fork w x) y) (fork u v) r

/-- **Determinism.** -/
theorem EvalD.det {a b c c' : Tree} (h : EvalD a b c) (h' : EvalD a b c') : c = c' := by
  induction h generalizing c' with
  | leaf z => cases h'; rfl
  | stem u z => cases h'; rfl
  | k y z => cases h'; rfl
  | sk _ ih =>
    cases h' with
    | sk h1 => exact fork.inj (ih h1) |>.2
    | s h1 hne _ _ => exact absurd (ih h1).symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1) (hne _)
    | s h1 _ h2 h3 =>
      have e1 := ih1 h1
      have e2 := ih2 h2
      subst e1 e2
      exact ih3 h3
  | tleaf w x y => cases h'; rfl
  | tstem _ ih => cases h' with | tstem h1 => exact ih h1
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      have e1 := ih1 h1
      subst e1
      exact ih2 h2

/-- **Strict eager evaluation is included.** Whatever `Eval` computes, `EvalD`
computes, with the same result. -/
theorem Eval.evalD {a b r : Tree} (h : Eval a b r) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @s x y z xz yz r _ _ h3 ih1 ih2 ih3 =>
    by_cases hK : ∃ w, xz = fork Tree.leaf w
    · obtain ⟨w, rfl⟩ := hK
      cases h3
      exact .sk ih1
    · exact .s ih1 (fun w hw => hK ⟨w, hw⟩) ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **Simulation by reduction.** The discard is itself a reduction step. -/
theorem EvalD.red {α : Type u} {a b c : Tree} (h : EvalD a b c) :
    Tm.Red (toTm a ∙ toTm b : Tm α) (toTm c) := by
  induction h with
  | leaf z => exact .refl _
  | stem u z => exact .refl _
  | k y z => exact .single (.k _ (Tm.Par.refl _))
  | sk _ ih =>
    exact ((Tm.Red.single (.s (Tm.Par.refl _) (Tm.Par.refl _) (Tm.Par.refl _))).trans
      (Tm.Red.app ih (.refl _))).trans (Tm.Red.single (.k _ (Tm.Par.refl _)))
  | s _ _ _ _ ih1 ih2 ih3 =>
    exact (Tm.Red.single (.s (Tm.Par.refl _) (Tm.Par.refl _) (Tm.Par.refl _))).trans
      ((Tm.Red.app ih1 ih2).trans ih3)
  | tleaf w x y => exact .single (.tl _ _ (Tm.Par.refl _))
  | tstem _ ih => exact (Tm.Red.single (.ts _ _ (Tm.Par.refl _) (Tm.Par.refl _))).trans ih
  | tfork _ _ ih1 ih2 =>
    exact (Tm.Red.single (.tf _ _ (Tm.Par.refl _) (Tm.Par.refl _) (Tm.Par.refl _))).trans
      ((Tm.Red.app ih1 (.refl _)).trans ih2)

/-- **Correctness for the lazy meaning.** -/
theorem EvalD.den {α : Type u} {a b r : Tree} (h : EvalD a b r) :
    Tm.den (toTm a ∙ toTm b : Tm α) = Tm.den (toTm r : Tm α) :=
  Tm.den_red h.red

/-- Two programs with the same lazy meaning that both have `EvalD` values have
the same value. -/
theorem evalD_same_meaning {a b a' b' r r' : Tree} (h : EvalD a b r) (h' : EvalD a' b' r')
    (hden : Tm.den (toTm a ∙ toTm b : Tm Empty) = Tm.den (toTm a' ∙ toTm b' : Tm Empty)) :
    r = r' := by
  have e1 := h.den (α := Empty)
  have e2 := h'.den (α := Empty)
  exact Tm.den_toTm_injective (e1.symm.trans (hden.trans e2))

/-- **The discard terminates where strict evaluation does not.** The
application `△ (△ (K (K △))) x △`, with `x` divergent, has no `Eval` value
and the `EvalD` value `△`. -/
theorem evalD_strictly_more_defined :
    ∃ f v : Tree, (¬ ∃ r, Eval f v r) ∧ EvalD f v leaf := by
  obtain ⟨x, hx⟩ := exists_divergent
  refine ⟨fork (stem (fork leaf (fork leaf leaf))) x, leaf, ?_, ?_⟩
  · rintro ⟨r, h⟩
    cases h with
    | s _ h2 _ => exact hx _ _ h2
  · exact .sk (.k _ _)

/-- `S I I`: applied to itself it loops under every eager strategy. -/
def omegaT : Tree := fork (stem idT) idT

theorem idT_evalD (z : Tree) : EvalD idT z z := .sk (.stem _ _)

theorem omegaT_div_aux : ∀ {a b r : Tree}, EvalD a b r → a = omegaT → b = omegaT → False := by
  intro a b r h
  induction h with
  | leaf z => intro h; cases h
  | stem u z => intro h; cases h
  | k y z => intro h; cases h
  | sk h1 _ =>
    intro ha hb
    cases ha; cases hb
    have := EvalD.det h1 (idT_evalD _)
    cases this
  | s h1 hne h2 _ _ _ ih3 =>
    intro ha hb
    cases ha; cases hb
    have e1 := EvalD.det h1 (idT_evalD _)
    have e2 := EvalD.det h2 (idT_evalD _)
    exact ih3 e1 e2
  | tleaf w x y => intro h; cases h
  | tstem _ _ => intro h; cases h
  | tfork _ _ _ _ => intro h; cases h

theorem omegaT_div (r : Tree) : ¬ EvalD omegaT omegaT r :=
  fun h => omegaT_div_aux h rfl rfl

/-- `S (K △) (K △)`: a constant function that is not a K-closure. -/
def constT : Tree := fork (stem (fork leaf leaf)) (fork leaf leaf)

/-- **The discard is still incomplete for reduction.** `△ (△ (K c)) Ω Ω`, with
`c` the constant function above, reduces to `△ △` and has no `EvalD` value:
`K c Ω` is `c`, which is not a K-closure, so `Ω Ω` is evaluated. -/
theorem evalD_incomplete :
    ∃ f v : Tree, Tm.Red (toTm f ∙ toTm v : Tm Empty) (toTm (stem leaf)) ∧ ¬ ∃ r, EvalD f v r := by
  refine ⟨fork (stem (fork leaf constT)) omegaT, omegaT, ?_, ?_⟩
  · have s1 : Tm.Par (toTm (fork (stem (fork leaf constT)) omegaT) ∙ toTm omegaT : Tm Empty)
        ((toTm (fork leaf constT) ∙ toTm omegaT) ∙ (toTm omegaT ∙ toTm omegaT)) :=
      Tm.Par.s (Tm.Par.refl _) (Tm.Par.refl _) (Tm.Par.refl _)
    have s2 : Tm.Par ((toTm (fork leaf constT) ∙ toTm omegaT) ∙ (toTm omegaT ∙ toTm omegaT) : Tm Empty)
        (toTm constT ∙ (toTm omegaT ∙ toTm omegaT)) :=
      Tm.Par.app (Tm.Par.k _ (Tm.Par.refl _)) (Tm.Par.refl _)
    have s3 : Tm.Par (toTm constT ∙ (toTm omegaT ∙ toTm omegaT) : Tm Empty)
        ((Tm.L ∙ Tm.L ∙ Tm.L ∙ (toTm omegaT ∙ toTm omegaT))
          ∙ (Tm.L ∙ Tm.L ∙ Tm.L ∙ (toTm omegaT ∙ toTm omegaT))) :=
      Tm.Par.s (Tm.Par.refl _) (Tm.Par.refl _) (Tm.Par.refl _)
    have s4 : Tm.Par ((Tm.L ∙ Tm.L ∙ Tm.L ∙ (toTm omegaT ∙ toTm omegaT))
          ∙ (Tm.L ∙ Tm.L ∙ Tm.L ∙ (toTm omegaT ∙ toTm omegaT)) : Tm Empty)
        (Tm.L ∙ Tm.L) :=
      Tm.Par.app (Tm.Par.k _ Tm.Par.leaf) (Tm.Par.k _ Tm.Par.leaf)
    exact (((Tm.Red.single s1).trans (Tm.Red.single s2)).trans (Tm.Red.single s3)).trans
      (Tm.Red.single s4)
  · rintro ⟨r, h⟩
    cases h with
    | sk h1 => cases h1
    | s h1 _ h2 _ =>
      cases h1
      exact omegaT_div _ h2

/-- **The trees under the discard are a partial combinatory algebra**, with the
same `K` and `S`. -/
theorem pcaD :
    (∀ a b, ∃ ka, EvalD kT a ka ∧ EvalD ka b a)
    ∧ (∀ a b, ∃ sa sab, EvalD sT a sa ∧ EvalD sa b sab
        ∧ ∀ c ac bc r, EvalD a c ac → EvalD b c bc → EvalD ac bc r → EvalD sab c r) := by
  refine ⟨?_, ?_⟩
  · intro a b
    exact ⟨fork Tree.leaf a, EvalD.stem _ _, EvalD.k _ _⟩
  · intro a b
    refine ⟨stem (stem a), fork (stem a) b, ?_, EvalD.stem _ _, ?_⟩
    · exact EvalD.s (EvalD.k _ _) (fun w h => by cases h) (EvalD.leaf _) (EvalD.leaf _)
    · intro c ac bc r h1 h2 h3
      by_cases hK : ∃ w, ac = fork Tree.leaf w
      · obtain ⟨w, rfl⟩ := hK
        cases h3
        exact EvalD.sk h1
      · exact EvalD.s h1 (fun w hw => hK ⟨w, hw⟩) h2 h3

/-! ## Cost -/

/-- Evaluation with the K-discard and an exact step count: one for each rule
that fires, including the discarded S step. -/
inductive EvalDC : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalDC leaf z (stem z) 1
  | stem (u z) : EvalDC (stem u) z (fork u z) 1
  | k (y z) : EvalDC (fork leaf y) z y 1
  | sk {x y z w n} : EvalDC x z (fork leaf w) n → EvalDC (fork (stem x) y) z w (n + 1)
  | s {x y z xz yz r n1 n2 n3} : EvalDC x z xz n1 → (∀ w, xz ≠ fork leaf w) →
      EvalDC y z yz n2 → EvalDC xz yz r n3 → EvalDC (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | tleaf (w x y) : EvalDC (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : EvalDC x u r n → EvalDC (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} :
      EvalDC y u yu n1 → EvalDC yu v r n2 → EvalDC (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)

theorem EvalDC.evalD {a b r : Tree} {n : Nat} (h : EvalDC a b r n) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ ih => exact .sk ih
  | s _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalD.cost {a b r : Tree} (h : EvalD a b r) : ∃ n, EvalDC a b r n := by
  induction h with
  | leaf z => exact ⟨1, .leaf z⟩
  | stem u z => exact ⟨1, .stem u z⟩
  | k y z => exact ⟨1, .k y z⟩
  | sk _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .sk h⟩
  | s _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    exact ⟨_, .s h1 hne h2 h3⟩
  | tleaf w x y => exact ⟨1, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **Cost is deterministic** for the evaluator with the discard. -/
theorem EvalDC.det {a b r r' : Tree} {n m : Nat} (h : EvalDC a b r n) (h' : EvalDC a b r' m) :
    r = r' ∧ n = m := by
  induction h generalizing r' m with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, e'⟩ := ih h1
      cases e; cases e'
      exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e2 e1' e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, e'⟩ := ih h1
      subst e e'
      exact ⟨rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      subst e1 e1'
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e2 e2'
      exact ⟨rfl, rfl⟩

/-- Is the tree a K-closure `△ △ w`? -/
def isK : Tree → Option Tree
  | fork leaf w => some w
  | _ => none

theorem isK_some {t w : Tree} : isK t = some w ↔ t = fork leaf w := by
  constructor
  · intro h
    match t, h with
    | fork leaf w', h => simp [isK] at h; subst h; rfl
  · rintro rfl; rfl

theorem isK_none {t : Tree} : isK t = none ↔ ∀ w, t ≠ fork leaf w := by
  constructor
  · intro h w hw; subst hw; simp [isK] at h
  · intro h
    match t, h with
    | leaf, _ => rfl
    | stem _, _ => rfl
    | fork leaf w, h => exact absurd rfl (h w)
    | fork (stem _) _, _ => rfl
    | fork (fork _ _) _, _ => rfl

/-- A fuel-bounded evaluator with the K-discard. -/
def apD : Nat → Tree → Tree → Option Tree
  | 0, _, _ => none
  | _ + 1, leaf, z => some (stem z)
  | _ + 1, stem u, z => some (fork u z)
  | _ + 1, fork leaf y, _ => some y
  | n + 1, fork (stem x) y, z =>
    match apD n x z with
    | none => none
    | some xz =>
      match isK xz with
      | some w => some w
      | none =>
        match apD n y z with
        | none => none
        | some yz => apD n xz yz
  | _ + 1, fork (fork w _) _, leaf => some w
  | n + 1, fork (fork _ x) _, stem u => apD n x u
  | n + 1, fork (fork _ _) y, fork u v =>
    match apD n y u with
    | some yu => apD n yu v
    | none => none

theorem apD_sound : ∀ (n : Nat) (a b r : Tree), apD n a b = some r → EvalD a b r := by
  intro n
  induction n with
  | zero => intro a b r h; simp [apD] at h
  | succ n ih =>
    intro a b r h
    match a, b with
    | leaf, z => simp [apD] at h; subst h; exact .leaf z
    | stem u, z => simp [apD] at h; subst h; exact .stem u z
    | fork leaf y, z => simp [apD] at h; subst h; exact .k y z
    | fork (stem x) y, z =>
      simp only [apD] at h
      cases hx : apD n x z with
      | none => simp [hx] at h
      | some xz =>
        simp only [hx] at h
        cases hk : isK xz with
        | some w =>
          simp [hk] at h
          subst h
          exact .sk (isK_some.mp hk ▸ ih _ _ _ hx)
        | none =>
          simp only [hk] at h
          cases hy : apD n y z with
          | none => simp [hy] at h
          | some yz =>
            simp only [hy] at h
            exact .s (ih _ _ _ hx) (isK_none.mp hk) (ih _ _ _ hy) (ih _ _ _ h)
    | fork (fork w x) y, leaf => simp [apD] at h; subst h; exact .tleaf w x y
    | fork (fork w x) y, stem u =>
      simp only [apD] at h
      exact .tstem (ih _ _ _ h)
    | fork (fork w x) y, fork u v =>
      simp only [apD] at h
      cases hy : apD n y u with
      | none => simp [hy] at h
      | some yu =>
        simp only [hy] at h
        exact .tfork (ih _ _ _ hy) (ih _ _ _ h)

theorem apD_mono : ∀ (n : Nat) (a b r : Tree), apD n a b = some r → apD (n + 1) a b = some r := by
  intro n
  induction n with
  | zero => intro a b r h; simp [apD] at h
  | succ n ih =>
    intro a b r h
    match a, b with
    | leaf, z => simpa [apD] using h
    | stem u, z => simpa [apD] using h
    | fork leaf y, z => simpa [apD] using h
    | fork (stem x) y, z =>
      simp only [apD] at h ⊢
      cases hx : apD n x z with
      | none => simp [hx] at h
      | some xz =>
        simp only [hx] at h
        rw [ih _ _ _ hx]
        cases hk : isK xz with
        | some w => simpa [hk] using h
        | none =>
          simp only [hk] at h ⊢
          cases hy : apD n y z with
          | none => simp [hy] at h
          | some yz =>
            simp only [hy] at h
            rw [ih _ _ _ hy]
            exact ih _ _ _ h
    | fork (fork w x) y, leaf => simpa [apD] using h
    | fork (fork w x) y, stem u =>
      simp only [apD] at h ⊢
      exact ih _ _ _ h
    | fork (fork w x) y, fork u v =>
      simp only [apD] at h ⊢
      cases hy : apD n y u with
      | none => simp [hy] at h
      | some yu =>
        simp only [hy] at h
        rw [ih _ _ _ hy]
        exact ih _ _ _ h

theorem apD_mono_le {n m : Nat} (hnm : n ≤ m) {a b r : Tree} (h : apD n a b = some r) :
    apD m a b = some r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact apD_mono _ _ _ _ ih

/-- **Fuel equal to the cost suffices.** -/
theorem EvalDC.apD {a b r : Tree} {n : Nat} (h : EvalDC a b r n) : apD n a b = some r := by
  induction h with
  | leaf z => rfl
  | stem u z => rfl
  | k y z => rfl
  | @sk x y z w n _ ih =>
    simp only [Tree.apD, ih]
    rfl
  | @s x y z xz yz r n1 n2 n3 _ hne _ _ ih1 ih2 ih3 =>
    have e1 := apD_mono_le (show n1 ≤ n1 + n2 + n3 by omega) ih1
    have e2 := apD_mono_le (show n2 ≤ n1 + n2 + n3 by omega) ih2
    have e3 := apD_mono_le (show n3 ≤ n1 + n2 + n3 by omega) ih3
    have hk : isK xz = none := isK_none.mpr hne
    simp [Tree.apD, e1, e2, e3, hk]
  | tleaf w x y => rfl
  | tstem _ ih => simpa [Tree.apD] using ih
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    have e1 := apD_mono_le (show n1 ≤ n1 + n2 by omega) ih1
    have e2 := apD_mono_le (show n2 ≤ n1 + n2 by omega) ih2
    simp [Tree.apD, e1, e2]

/-- **The fuel evaluator with the discard is correct and complete.** -/
theorem evalD_iff_apD {a b r : Tree} : EvalD a b r ↔ ∃ n, apD n a b = some r := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    exact ⟨n, hn.apD⟩
  · rintro ⟨n, hn⟩
    exact apD_sound n a b r hn

/-! ## Copies -/

/-- Evaluation with the discard and a count of uses of the S rule. The
discarded S step still counts: it duplicated `z` into `x z`. -/
inductive EvalDS : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalDS leaf z (stem z) 0
  | stem (u z) : EvalDS (stem u) z (fork u z) 0
  | k (y z) : EvalDS (fork leaf y) z y 0
  | sk {x y z w n} : EvalDS x z (fork leaf w) n → EvalDS (fork (stem x) y) z w (n + 1)
  | s {x y z xz yz r n1 n2 n3} : EvalDS x z xz n1 → (∀ w, xz ≠ fork leaf w) →
      EvalDS y z yz n2 → EvalDS xz yz r n3 → EvalDS (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | tleaf (w x y) : EvalDS (fork (fork w x) y) leaf w 0
  | tstem {w x y u r n} : EvalDS x u r n → EvalDS (fork (fork w x) y) (stem u) r n
  | tfork {w x y u v yu r n1 n2} :
      EvalDS y u yu n1 → EvalDS yu v r n2 → EvalDS (fork (fork w x) y) (fork u v) r (n1 + n2)

theorem EvalD.copies {a b r : Tree} (h : EvalD a b r) : ∃ n, EvalDS a b r n := by
  induction h with
  | leaf z => exact ⟨0, .leaf z⟩
  | stem u z => exact ⟨0, .stem u z⟩
  | k y z => exact ⟨0, .k y z⟩
  | sk _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .sk h⟩
  | s _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    exact ⟨_, .s h1 hne h2 h3⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **Each use of S at most doubles the result**, with the discard too. -/
theorem EvalDS.size_le {a b r : Tree} {k : Nat} (h : EvalDS a b r k) :
    size r ≤ (size a + size b) * 2 ^ k := by
  induction h with
  | leaf z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | stem u z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | k y z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | @sk x y z w n _ ih =>
    have h1 : size w ≤ (size x + size z) * 2 ^ n := by
      simp only [size] at ih; omega
    have h2 : (size x + size z) * 2 ^ n
        ≤ (size (Tree.fork (Tree.stem x) y) + size z) * 2 ^ (n + 1) := by
      simp only [size, Nat.pow_succ]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans h1 h2
  | @s x y z xz yz r n1 n2 n3 _ _ _ _ ih1 ih2 ih3 =>
    have h := grow_s (S := size (Tree.fork (Tree.stem x) y) + size z) (Nat.one_le_two_pow (n := n1))
      (Nat.one_le_two_pow (n := n2)) ih1 ih2 ih3 (by simp only [size]; omega)
    rw [show 2 ^ (n1 + n2 + n3 + 1) = 2 ^ n1 * 2 ^ n2 * 2 ^ n3 * 2 by
      rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]]
    exact h
  | tleaf w x y => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | tstem _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by simp only [size]; omega))
  | tfork _ _ ih1 ih2 =>
    rw [Nat.pow_add]
    exact grow_fork Nat.one_le_two_pow ih1 ih2 (by simp only [size]; omega)

/-! ## The typed fragment is unaffected -/

/-- Closed typed programs have `EvalD` values: the strict value. -/
theorem HasType.terminatesD {e : Expr Empty} {A : Ty} (h : HasType Γ0 e A) :
    ∃ r, Ev ρ0 e r ∧ A.den.rel r r := h.terminates

/-- The `EvalD` value of a closed typed application is its lazy meaning. -/
theorem typed_denD {e : Expr Empty} {A : Ty} (h : HasType Γ0 e A) :
    ∃ r, Ev ρ0 e r ∧ Tm.den (Expr.tm ρ0 e) = Tm.den (toTm r : Tm Empty) := typed_den h

/-- One direction of the tripos comparison: every strict realizer is a
realizer for the evaluator with the discard. The converse is `entails_evalD_iff`. -/
theorem entails_evalD_of_eval {X : Type} {φ ψ : RPred X} (h : Entails Eval φ ψ) :
    Entails EvalD φ ψ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := he x a ha
  exact ⟨b, hb.evalD, hψ⟩

/-! ## The same tripos

disp's evaluator is a first-order program over trees, so a tree interprets it,
and realizability over `EvalD` is realizability over `Eval`. -/

theorem RunS.leaf_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {r : Tree}
    (h : RunS Q env .leaf r) : r = Tree.leaf := by
  cases h; rfl

/-- The S rule with the discard: environment `[x, q, p, z, a]`, with `x z`
computed once and inspected. -/
def appSD : FO :=
  .case (.call 0 (.fork (.var 0) (.var 3)))
    (.call 0 (.fork .leaf (.call 0 (.fork (.var 1) (.var 3)))))
    (.call 0 (.fork (.stem (.var 0)) (.call 0 (.fork (.var 2) (.var 4)))))
    (.case (.var 1) (.var 0)
      (.call 0 (.fork (.fork (.var 2) (.var 1)) (.call 0 (.fork (.var 4) (.var 6)))))
      (.call 0 (.fork (.fork (.var 3) (.var 2)) (.call 0 (.fork (.var 5) (.var 7))))))

/-- The fork case of application with the discard: environment `[q, p, z, a]`. -/
def appL3D : FO := .case (.var 1) (.var 0) appSD appL4

/-- Application once the pair is opened: environment `[z, a]`. -/
def appL2D : FO := .case (.var 1) (.stem (.var 0)) (.fork (.var 0) (.var 1)) appL3D

/-- **disp's application as a first-order program.** -/
def appDBody : FO := .case (.var 0) .leaf .leaf appL2D

theorem appD_run {P : List FO} (h0 : P[0]? = some appDBody) {a b r : Tree}
    (h : EvalD a b r) : Run P [fork a b] appDBody r := by
  induction h with
  | leaf z =>
    exact Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) (Run.stem (Run.var rfl)))
  | stem u z =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseStem (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
  | k y z =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseLeaf (Run.var rfl) (Run.var rfl)))
  | sk _ ih =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl)
        (Run.caseFork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih)
          (Run.caseLeaf (Run.var rfl) (Run.var rfl)))))
  | @s x y z xz yz r _ hne _ _ ih1 ih2 ih3 =>
    refine Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl) (Run.caseStem (Run.var rfl) ?_))
    cases xz with
    | leaf =>
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1)
        (Run.call (Run.fork Run.leaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih2))
          h0 ih3)
    | stem u =>
      exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1)
        (Run.call (Run.fork (Run.stem (Run.var rfl))
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih2)) h0 ih3)
    | fork l w =>
      refine Run.caseFork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1) ?_
      cases l with
      | leaf => exact absurd rfl (hne w)
      | stem m =>
        exact Run.caseStem (Run.var rfl)
          (Run.call (Run.fork (Run.fork (Run.var rfl) (Run.var rfl))
            (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih2)) h0 ih3)
      | fork m n =>
        exact Run.caseFork (Run.var rfl)
          (Run.call (Run.fork (Run.fork (Run.var rfl) (Run.var rfl))
            (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih2)) h0 ih3)
  | tleaf w x y =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseLeaf (Run.var rfl) (Run.var rfl))))
  | tstem _ ih =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseStem (Run.var rfl)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih))))
  | tfork _ _ ih1 ih2 =>
    exact Run.caseFork (Run.var rfl)
      (Run.caseFork (Run.var rfl) (Run.caseFork (Run.var rfl)
        (Run.caseFork (Run.var rfl)
          (Run.call
            (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) h0 ih1) (Run.var rfl))
            h0 ih2))))

/-- A call of function `0` on a pair of two variables, under the specification. -/
theorem RunS.call_pair_inv {Q : Nat → Tree → Tree → Prop} {env : List Tree} {i j : Nat}
    {r : Tree} (h : RunS Q env (.call 0 (.fork (.var i) (.var j))) r) :
    ∃ u v, env[i]? = some u ∧ env[j]? = some v ∧ Q 0 (Tree.fork u v) r := by
  obtain ⟨p, hp, hq⟩ := RunS.call_inv h
  obtain ⟨t1, t2, rfl, h1, h2⟩ := RunS.fork_inv hp
  exact ⟨t1, t2, h1.var_inv, h2.var_inv, hq⟩

theorem appSD_spec {Q : Nat → Tree → Tree → Prop}
    (hQ : ∀ p r, Q 0 p r → ∀ a b, p = fork a b → EvalD a b r)
    {x q p z r : Tree} {rest : List Tree} (h : RunS Q (x :: q :: p :: z :: rest) appSD r) :
    EvalD (fork (stem x) q) z r := by
  rcases RunS.case_inv h with ⟨hs, h0⟩ | ⟨u, hs, h1⟩ | ⟨l, w, hs, h2⟩
  · obtain ⟨u1, v1, e1, e2, hq1⟩ := RunS.call_pair_inv hs
    simp at e1 e2; subst e1 e2
    obtain ⟨pb, hpb, hqb⟩ := RunS.call_inv h0
    obtain ⟨t1, t2, rfl, ht1, ht2⟩ := RunS.fork_inv hpb
    have e := ht1.leaf_inv; subst e
    obtain ⟨u2, v2, e3, e4, hq2⟩ := RunS.call_pair_inv ht2
    simp at e3 e4; subst e3 e4
    exact .s (hQ _ _ hq1 _ _ rfl) (fun w h => by cases h) (hQ _ _ hq2 _ _ rfl) (hQ _ _ hqb _ _ rfl)
  · obtain ⟨u1, v1, e1, e2, hq1⟩ := RunS.call_pair_inv hs
    simp at e1 e2; subst e1 e2
    obtain ⟨pb, hpb, hqb⟩ := RunS.call_inv h1
    obtain ⟨t1, t2, rfl, ht1, ht2⟩ := RunS.fork_inv hpb
    obtain ⟨m, rfl, hm⟩ := RunS.stem_inv ht1
    have e := hm.var_inv; simp at e; subst e
    obtain ⟨u2, v2, e3, e4, hq2⟩ := RunS.call_pair_inv ht2
    simp at e3 e4; subst e3 e4
    exact .s (hQ _ _ hq1 _ _ rfl) (fun w h => by cases h) (hQ _ _ hq2 _ _ rfl) (hQ _ _ hqb _ _ rfl)
  · obtain ⟨u1, v1, e1, e2, hq1⟩ := RunS.call_pair_inv hs
    simp at e1 e2; subst e1 e2
    rcases RunS.case_var_inv h2 with ⟨hv, h0⟩ | ⟨m, hv, h1⟩ | ⟨m, n, hv, h1⟩
    · simp at hv; subst hv
      have e := h0.var_inv; simp at e; subst e
      exact .sk (hQ _ _ hq1 _ _ rfl)
    · simp at hv; subst hv
      obtain ⟨pb, hpb, hqb⟩ := RunS.call_inv h1
      obtain ⟨t1, t2, rfl, ht1, ht2⟩ := RunS.fork_inv hpb
      obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv ht1
      have e1 := hs1.var_inv; have e2 := hs2.var_inv
      simp at e1 e2; subst e1 e2
      obtain ⟨u2, v2, e3, e4, hq2⟩ := RunS.call_pair_inv ht2
      simp at e3 e4; subst e3 e4
      exact .s (hQ _ _ hq1 _ _ rfl) (fun w h => by cases h) (hQ _ _ hq2 _ _ rfl) (hQ _ _ hqb _ _ rfl)
    · simp at hv; subst hv
      obtain ⟨pb, hpb, hqb⟩ := RunS.call_inv h1
      obtain ⟨t1, t2, rfl, ht1, ht2⟩ := RunS.fork_inv hpb
      obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv ht1
      have e1 := hs1.var_inv; have e2 := hs2.var_inv
      simp at e1 e2; subst e1 e2
      obtain ⟨u2, v2, e3, e4, hq2⟩ := RunS.call_pair_inv ht2
      simp at e3 e4; subst e3 e4
      exact .s (hQ _ _ hq1 _ _ rfl) (fun w h => by cases h) (hQ _ _ hq2 _ _ rfl) (hQ _ _ hqb _ _ rfl)

theorem appDBody_spec {Q : Nat → Tree → Tree → Prop}
    (hQ : ∀ p r, Q 0 p r → ∀ a b, p = fork a b → EvalD a b r)
    {a b r : Tree} (h : RunS Q [fork a b] appDBody r) : EvalD a b r := by
  rcases RunS.case_var_inv h with ⟨hv, _⟩ | ⟨u, hv, _⟩ | ⟨u, v, hv, h2⟩
  · simp at hv
  · simp at hv
  · simp at hv
    obtain ⟨rfl, rfl⟩ := hv
    rcases RunS.case_var_inv h2 with ⟨hv, h0⟩ | ⟨u, hv, h1⟩ | ⟨q, y, hv, h3⟩
    · simp at hv
      subst hv
      obtain ⟨t, rfl, ht⟩ := RunS.stem_inv h0
      have e := ht.var_inv
      simp at e
      subst e
      exact EvalD.leaf _
    · simp at hv
      subst hv
      obtain ⟨t1, t2, rfl, ha, hb⟩ := RunS.fork_inv h1
      have e1 := ha.var_inv
      have e2 := hb.var_inv
      simp at e1 e2
      subst e1 e2
      exact EvalD.stem _ _
    · simp at hv
      subst hv
      rcases RunS.case_var_inv h3 with ⟨hv, h0⟩ | ⟨x, hv, h1⟩ | ⟨w, x, hv, h4⟩
      · simp at hv
        subst hv
        have e := h0.var_inv
        simp at e
        subst e
        exact EvalD.k _ _
      · simp at hv
        subst hv
        exact appSD_spec hQ h1
      · simp at hv
        subst hv
        rcases RunS.case_var_inv h4 with ⟨hv, h0⟩ | ⟨u, hv, h1⟩ | ⟨u, v, hv, h2⟩
        · simp at hv
          subst hv
          have e := h0.var_inv
          simp at e
          subst e
          exact EvalD.tleaf _ _ _
        · simp at hv
          subst hv
          obtain ⟨p, hp, hq⟩ := RunS.call_inv h1
          obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv hp
          have e1 := hs1.var_inv
          have e2 := hs2.var_inv
          simp at e1 e2
          subst e1 e2
          exact EvalD.tstem (hQ _ _ hq _ _ rfl)
        · simp at hv
          subst hv
          obtain ⟨p, hp, hq⟩ := RunS.call_inv h2
          obtain ⟨t1, t2, rfl, hc1, hc2⟩ := RunS.fork_inv hp
          obtain ⟨p1, hp1, hq1⟩ := RunS.call_inv hc1
          obtain ⟨s1, s2, rfl, hs1, hs2⟩ := RunS.fork_inv hp1
          have e1 := hs1.var_inv
          have e2 := hs2.var_inv
          have e3 := hc2.var_inv
          simp at e1 e2 e3
          subst e1 e2 e3
          exact EvalD.tfork (hQ _ _ hq1 _ _ rfl) (hQ _ _ hq _ _ rfl)

/-- **disp's application is exactly the first-order program `appDBody`.** -/
theorem appD_definable {P : List FO} (h0 : P[0]? = some appDBody) {a b r : Tree} :
    Run P [fork a b] appDBody r ↔ EvalD a b r := by
  constructor
  · intro h
    let Q : Nat → Tree → Tree → Prop := fun f p r => f = 0 → ∀ a b, p = fork a b → EvalD a b r
    have hQ : ∀ f body a r, P[f]? = some body → RunS Q [a] body r → Q f a r := by
      intro f body a r hP hrun hf a' b' hp
      subst hf hp
      rw [h0] at hP
      cases hP
      exact appDBody_spec (fun p r hq a b hp => hq rfl a b hp) hrun
    exact appDBody_spec (fun p r hq a b hp => hq rfl a b hp) (Run.toSpec hQ h)
  · exact appD_run h0

theorem progD_wf (e : Tree) : WFP [appDBody, .call 0 (.fork (quoteFO e) (.var 0))] := by
  intro f body h
  match f, h with
  | 0, h =>
    cases h
    simp [WFE, appDBody, appL2D, appL3D, appSD, appL4]
  | 1, h =>
    cases h
    exact ⟨Nat.succ_pos 1, quoteFO_wf _ e 1, Nat.succ_pos 0⟩
  | f + 2, h => simp at h

theorem progD_run_iff (e v r : Tree) :
    Run [appDBody, .call 0 (.fork (quoteFO e) (.var 0))] [v]
      (.call 0 (.fork (quoteFO e) (.var 0))) r ↔ EvalD e v r := by
  constructor
  · intro h
    cases h with
    | call harg hP hbody =>
      cases hP
      cases harg with
      | fork h1 h2 =>
        have e1 := quoteFO_inv h1
        cases h2 with
        | var hv =>
          cases hv
          subst e1
          exact (appD_definable rfl).mp hbody
  · intro h
    exact Run.call (Run.fork (quoteFO_run _ _ e) (Run.var rfl)) rfl (appD_run rfl h)

/-- **A tree interprets disp's evaluator.** For every tree `e` there is a tree
that, under strict evaluation, computes exactly what `e` computes under
evaluation with the discard: the two graphs are equal. -/
theorem evalD_interpreter (e : Tree) : ∃ C : Tree, ∀ a b, EvalD e a b ↔ Eval C a b := by
  obtain ⟨C, hC⟩ := (exact_correspondence (EvalD e)).mpr
    ⟨_, _, progD_wf e, rfl, fun v r => (progD_run_iff e v r).symm⟩
  exact ⟨C, hC⟩

theorem entails_eval_of_evalD {X : Type} {φ ψ : RPred X} (h : Entails EvalD φ ψ) :
    Entails Eval φ ψ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨C, hC⟩ := evalD_interpreter e
  refine ⟨C, fun x a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := he x a ha
  exact ⟨b, (hC a b).mp hb, hψ⟩

/-- **Same tripos.** Entailment realized by disp's evaluator is entailment
realized by strict eager evaluation, on every set. The realizability topos is
therefore unchanged by the discard. -/
theorem entails_evalD_iff {X : Type} (φ ψ : RPred X) :
    Entails EvalD φ ψ ↔ Entails Eval φ ψ :=
  ⟨entails_eval_of_evalD, entails_evalD_of_eval⟩

end Tree
end TreeCalculus
