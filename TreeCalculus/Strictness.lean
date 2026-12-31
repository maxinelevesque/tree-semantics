/-
# Strictness: when running both branches of S at once is safe

`Tree.Parallel` runs the two premises `x z` and `y z` of the S rule side by
side. disp's evaluators do not evaluate `y z` at all when `x z` is a
K-closure `△ △ w` (`Tree.EvalD`), so on disp, starting `y z` before `x z` has
finished is speculation: if `x z` turns out to be a K-closure the work on
`y z` was wasted, and if `y z` diverges a scheduler that waits for it hangs on
a program that `EvalD` finishes. disp's design (`RUST_IC_NET_DESIGN.md` §7)
proposes to speculate exactly where strictness says the work is needed. This
module proves that this is safe, and that it is needed.

A certificate `c x y z` marks an S node `△ (△ x) y`, met with argument `z`,
at which the scheduler starts `y z` together with `x z`; everywhere else it
waits for `x z` first. The argument is part of the certificate so that a
certificate can rely on what is known about it, for instance its type
(`Tree.Relevance`).

* `EvalSp c`                  evaluation under that schedule, with work and span
* `EvalSp.evalD`              it computes what disp computes
* `CertOK`                    a certificate is correct when `x z` is never a K-closure at
                              a marked node
* `evalSp_of_evalDC`, `EvalSp.evalDC`   **with a correct certificate, speculation adds no
                              divergence and no work**: the schedule finishes exactly
                              when `EvalD` does, with exactly disp's cost
* `EvalSp.span_le_work`       span never exceeds work
* `EvalSp.span_antitone`      a larger correct certificate never lengthens the span
* `speculation_can_diverge`   speculating everywhere hangs on a program disp finishes
* `certOK_of_range`, `returnsData`   a certificate from the shape of results: a function
                              whose results are never forks (numbers, booleans) is safe
                              to speculate past
-/
import TreeCalculus.Lowering

namespace TreeCalculus
namespace Tree

/-- Evaluation under a speculation schedule `c`, with work and span. At a
marked S node both premises start together (`sPar`, `skSpec`); the
speculated `y z` must finish even when `x z` turns out to be a K-closure and
its result is thrown away. At an unmarked node `y z` starts only after `x z`
has finished and is not a K-closure (`s`, `sk`). -/
inductive EvalSp (c : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → Nat → Nat → Prop where
  | leaf (z) : EvalSp c leaf z (stem z) 1 1
  | stem (u z) : EvalSp c (stem u) z (fork u z) 1 1
  | k (y z) : EvalSp c (fork leaf y) z y 1 1
  | sk {x y z w n s} : ¬ c x y z → EvalSp c x z (fork leaf w) n s →
      EvalSp c (fork (stem x) y) z w (n + 1) (s + 1)
  | skSpec {x y z w yz n s n2 s2} : c x y z → EvalSp c x z (fork leaf w) n s →
      EvalSp c y z yz n2 s2 → EvalSp c (fork (stem x) y) z w (n + n2 + 1) (max s s2 + 1)
  | s {x y z xz yz r n1 n2 n3 s1 s2 s3} : ¬ c x y z → EvalSp c x z xz n1 s1 →
      (∀ w, xz ≠ fork leaf w) → EvalSp c y z yz n2 s2 → EvalSp c xz yz r n3 s3 →
      EvalSp c (fork (stem x) y) z r (n1 + n2 + n3 + 1) (s1 + s2 + s3 + 1)
  | sPar {x y z xz yz r n1 n2 n3 s1 s2 s3} : c x y z → EvalSp c x z xz n1 s1 →
      (∀ w, xz ≠ fork leaf w) → EvalSp c y z yz n2 s2 → EvalSp c xz yz r n3 s3 →
      EvalSp c (fork (stem x) y) z r (n1 + n2 + n3 + 1) (max s1 s2 + s3 + 1)
  | tleaf (w x y) : EvalSp c (fork (fork w x) y) leaf w 1 1
  | tstem {w x y u r n s} : EvalSp c x u r n s → EvalSp c (fork (fork w x) y) (stem u) r (n + 1) (s + 1)
  | tfork {w x y u v yu r n1 n2 s1 s2} :
      EvalSp c y u yu n1 s1 → EvalSp c yu v r n2 s2 →
      EvalSp c (fork (fork w x) y) (fork u v) r (n1 + n2 + 1) (s1 + s2 + 1)

variable {c : Tree → Tree → Tree → Prop}

/-- **The schedule computes what disp computes.** -/
theorem EvalSp.evalD {a b r : Tree} {n s : Nat} (h : EvalSp c a b r n s) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ _ ih => exact .sk ih
  | skSpec _ _ _ ih _ => exact .sk ih
  | s _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | sPar _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- Span never exceeds work. -/
theorem EvalSp.span_le_work {a b r : Tree} {n s : Nat} (h : EvalSp c a b r n s) : s ≤ n := by
  induction h <;> omega

/-- A certificate is correct when, at every marked node, `x z` is never a
K-closure: the speculated `y z` is always needed. -/
def CertOK (c : Tree → Tree → Tree → Prop) : Prop :=
  ∀ x y z w, c x y z → ¬ EvalD x z (fork leaf w)

/-- **With a correct certificate, speculation adds no divergence.** Whenever
disp's evaluator finishes, the schedule finishes, with the same work. -/
theorem evalSp_of_evalDC (hc : CertOK c) {a b r : Tree} {n : Nat} (h : EvalDC a b r n) :
    ∃ s, EvalSp c a b r n s := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | @sk x y z w n h1 ih =>
    obtain ⟨s, h⟩ := ih
    by_cases hxy : c x y z
    · exact absurd h1.evalD (hc x y z w hxy)
    · exact ⟨_, .sk hxy h⟩
  | @s x y z xz yz r n1 n2 n3 _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨s1, h1⟩ := ih1
    obtain ⟨s2, h2⟩ := ih2
    obtain ⟨s3, h3⟩ := ih3
    by_cases hxy : c x y z
    · exact ⟨_, .sPar hxy h1 hne h2 h3⟩
    · exact ⟨_, .s hxy h1 hne h2 h3⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨_, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨s1, h1⟩ := ih1
    obtain ⟨s2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **With a correct certificate, speculation wastes no work**: the work of
the schedule is exactly disp's cost `EvalDC`. -/
theorem EvalSp.evalDC (hc : CertOK c) {a b r : Tree} {n s : Nat} (h : EvalSp c a b r n s) :
    EvalDC a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ _ ih => exact .sk ih
  | @skSpec x y z w _ _ _ _ _ hxy h1 _ _ _ => exact absurd h1.evalD (hc x y z w hxy)
  | s _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | sPar _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **A larger correct certificate never lengthens the span.** Two schedules
of the same evaluation, the second speculating wherever the first does and
correctly, agree on the result and the work, and the second's span is no
longer. -/
theorem EvalSp.span_antitone {c' : Tree → Tree → Tree → Prop} (hsub : ∀ x y z, c x y z → c' x y z)
    (hc' : CertOK c') {a b r r' : Tree} {n n' s s' : Nat} (h : EvalSp c a b r n s)
    (h' : EvalSp c' a b r' n' s') : r = r' ∧ n = n' ∧ s' ≤ s := by
  induction h generalizing r' n' s' with
  | leaf z => cases h'; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | stem u z => cases h'; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | k y z => cases h'; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | @sk x y z w n s hxy _ ih =>
    cases h' with
    | sk _ h1 =>
      obtain ⟨e, e', l⟩ := ih h1
      cases e
      exact ⟨rfl, by omega, by omega⟩
    | skSpec hxy' h1 _ => exact absurd h1.evalD (hc' x y z _ hxy')
    | s _ h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
    | sPar _ h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | @skSpec x y z w _ _ _ _ _ hxy h1 _ _ _ => exact absurd h1.evalD (hc' x y z w (hsub x y z hxy))
  | @s x y z xz yz r n1 n2 n3 s1 s2 s3 hxy _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk _ h1 => exact absurd (ih1 h1).1 (hne _)
    | skSpec _ h1 _ => exact absurd (ih1 h1).1 (hne _)
    | s _ h1 _ h2 h3 =>
      obtain ⟨e1, f1, l1⟩ := ih1 h1
      obtain ⟨e2, f2, l2⟩ := ih2 h2
      subst e1 e2
      obtain ⟨e3, f3, l3⟩ := ih3 h3
      exact ⟨e3, by omega, by omega⟩
    | sPar _ h1 _ h2 h3 =>
      obtain ⟨e1, f1, l1⟩ := ih1 h1
      obtain ⟨e2, f2, l2⟩ := ih2 h2
      subst e1 e2
      obtain ⟨e3, f3, l3⟩ := ih3 h3
      exact ⟨e3, by omega, by omega⟩
  | @sPar x y z xz yz r n1 n2 n3 s1 s2 s3 hxy _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk hxy' _ => exact absurd (hsub x y z hxy) hxy'
    | skSpec _ h1 _ => exact absurd (ih1 h1).1 (hne _)
    | s hxy' _ _ _ _ => exact absurd (hsub x y z hxy) hxy'
    | sPar _ h1 _ h2 h3 =>
      obtain ⟨e1, f1, l1⟩ := ih1 h1
      obtain ⟨e2, f2, l2⟩ := ih2 h2
      subst e1 e2
      obtain ⟨e3, f3, l3⟩ := ih3 h3
      exact ⟨e3, by omega, by omega⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, f, l⟩ := ih h1
      exact ⟨e, by omega, by omega⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1, l1⟩ := ih1 h1
      subst e1
      obtain ⟨e2, f2, l2⟩ := ih2 h2
      exact ⟨e2, by omega, by omega⟩

/-- Speculating everywhere is strict evaluation. -/
theorem EvalSp.eval_all {a b r : Tree} {n s : Nat} (h : EvalSp (fun _ _ _ => True) a b r n s) :
    Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk hxy _ _ => exact absurd trivial hxy
  | skSpec _ _ _ ih1 ih2 => exact .s ih1 ih2 (.k _ _)
  | s hxy _ _ _ _ => exact absurd trivial hxy
  | sPar _ _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **Speculation without strictness can diverge.** Starting both branches
of every S node hangs on a program that disp's evaluator finishes, because a
discarded branch diverges. -/
theorem speculation_can_diverge :
    ∃ f v r, EvalD f v r ∧ ¬ ∃ r' n s, EvalSp (fun _ _ _ => True) f v r' n s := by
  obtain ⟨f, v, hnot, hd⟩ := evalD_strictly_more_defined
  exact ⟨f, v, leaf, hd, fun ⟨r', n, s, h⟩ => hnot ⟨r', h.eval_all⟩⟩

/-! ## Certificates from the shape of results -/

/-- A certificate from a property of results that no K-closure has. -/
def rangeCert (P : Tree → Prop) : Tree → Tree → Tree → Prop := fun x _ _ => ∀ z r, EvalD x z r → P r

theorem certOK_of_range {P : Tree → Prop} (hP : ∀ w, ¬ P (fork leaf w)) :
    CertOK (rangeCert P) :=
  fun _ _ z w hxy h => hP w (hxy z _ h)

/-- Data: trees that are not forks. Numbers and booleans are data. -/
def IsData (t : Tree) : Prop := ∀ u v, t ≠ fork u v

theorem num_isData (n : Nat) : IsData (num n) := by
  cases n <;> intro u v h <;> cases h

theorem tt_isData : IsData tt := fun u v h => by cases h
theorem ff_isData : IsData ff := fun u v h => by cases h

/-- **Speculating past a function that returns data is safe.** -/
def returnsData : Tree → Tree → Tree → Prop := rangeCert IsData

theorem returnsData_ok : CertOK returnsData :=
  certOK_of_range fun w h => h leaf w rfl

end Tree
end TreeCalculus
