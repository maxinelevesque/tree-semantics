/-
# Unconditional eager adequacy, normalization, and divergence

**`adequate`** and **`term_adequate`** recover strict evaluation from any
finishing output of the original eager compilation. **`finishes_iff_eval`**
and **`term_finishes_iff_eval`** require only final normality. Strong
normalization is equivalent to existence of a strict value, and absence of
such a value gives an actual infinite interaction run. **`adequate_red`** and
**`term_adequate_red`** also give reduction in the original term calculus.
Both fuel-progress obligations are discharged by the imported partial and
completed simulations, including all three S recursive applications.

Not proved here. Lazy adequacy, standardization, and an exact interaction-cost
formula are separate questions. Divergence here means absence of a strict
`Eval` or `EvalTm` value; infinite-run selection uses classical choice.
-/
import TreeCalculus.IxTreeAdequateTerms
import TreeCalculus.Meaning

namespace TreeCalculus.Ix.TC.Adequate

/-- A bare finishing tree net supplies a strict application value. -/
theorem eval_exists {f x : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (hn : Normal eagerTable G) :
    ∃ v, Tree.Eval f x v := eval_exists_of_fuelProgress treeFuelProgress hs hn

/-- Every finishing tree output is justified by strict evaluation. -/
theorem adequate {f x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (ho : Output G v) : Tree.Eval f x v :=
  adequate_of_fuelProgress treeFuelProgress hs ho

/-- Final normality recovers the output region, exact support, and zero loops. -/
theorem normal_output {f x : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (hn : Normal eagerTable G) :
    ∃ v, Tree.Eval f x v ∧ Output G v :=
  normal_output_of_fuelProgress treeFuelProgress hs hn

/-- A compiled application finishes exactly when strict evaluation has a value. -/
theorem finishes_iff_eval (f x : Tree) :
    (∃ n G, Steps eagerTable (compile f x) n G ∧ Normal eagerTable G) ↔
      ∃ v, Tree.Eval f x v := by
  constructor
  · rintro ⟨_, _, hs, hn⟩
    exact eval_exists hs hn
  · rintro ⟨_, he⟩
    obtain ⟨n, G, hs, hn, _, _⟩ := eager_sound he
    exact ⟨n, G, hs, hn⟩

/-- Finishing with a specified value is equivalent to strict evaluation. -/
theorem finishes_with_iff_eval (f x v : Tree) :
    (∃ n G, Steps eagerTable (compile f x) n G ∧ Output G v) ↔ Tree.Eval f x v := by
  constructor
  · rintro ⟨_, _, hs, ho⟩
    exact adequate hs ho
  · intro he
    obtain ⟨n, G, hs, _, ho, _⟩ := eager_sound he
    exact ⟨n, G, hs, ho⟩

/-- Strong normalization and strict application termination coincide. -/
theorem stronglyNormalizing_iff_eval (f x : Tree) :
    StronglyNormalizing (compile f x) ↔ ∃ v, Tree.Eval f x v :=
  stronglyNormalizing_iff_eval_of_fuelProgress treeFuelProgress f x

/-- A nonevaluating application admits an infinite interaction run. -/
theorem divergent_infinite {f x : Tree} (he : ¬ ∃ v, Tree.Eval f x v) :
    ∃ s : Nat → Net treeSig, s 0 = compile f x ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) :=
  divergent_infinite_of_fuelProgress treeFuelProgress he

/-- Every finishing closed-term output is justified by strict evaluation. -/
theorem term_adequate {m : Tm} {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (ho : Output G v) : EvalTm m v :=
  term_adequate_of_fuelProgress termFuelProgress hs ho

/-- Bare closed-term normality recovers the exact output and strict value. -/
theorem term_normal_output {m : Tm} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (hn : Normal eagerTable G) :
    ∃ v, EvalTm m v ∧ Output G v :=
  term_normal_output_of_fuelProgress termFuelProgress hs hn

/-- Finishing and strict closed-term termination coincide. -/
theorem term_finishes_iff_eval (m : Tm) :
    (∃ n G, Steps eagerTable (compileTm m) n G ∧ Normal eagerTable G) ↔
      ∃ v, EvalTm m v := by
  constructor
  · rintro ⟨_, _, hs, hn⟩
    exact term_eval_exists hs hn
  · rintro ⟨_, he⟩
    obtain ⟨n, G, hs, hn, _, _⟩ := eagerTm_sound he
    exact ⟨n, G, hs, hn⟩

/-- Finishing with a specified closed-term value agrees with strict evaluation. -/
theorem term_finishes_with_iff_eval (m : Tm) (v : Tree) :
    (∃ n G, Steps eagerTable (compileTm m) n G ∧ Output G v) ↔ EvalTm m v := by
  constructor
  · rintro ⟨_, _, hs, ho⟩
    exact term_adequate hs ho
  · intro he
    obtain ⟨n, G, hs, _, ho, _⟩ := eagerTm_sound he
    exact ⟨n, G, hs, ho⟩

/-- Strong normalization and strict closed-term termination coincide. -/
theorem term_stronglyNormalizing_iff_eval (m : Tm) :
    StronglyNormalizing (compileTm m) ↔ ∃ v, EvalTm m v :=
  term_stronglyNormalizing_iff_eval_of_fuelProgress termFuelProgress m

/-- A nonevaluating closed term admits an infinite interaction run. -/
theorem term_divergent_infinite {m : Tm} (he : ¬ ∃ v, EvalTm m v) :
    ∃ s : Nat → Net treeSig, s 0 = compileTm m ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) :=
  term_divergent_infinite_of_fuelProgress termFuelProgress he

/-- Finishing tree compilation gives reduction in the original term calculus. -/
theorem adequate_red {α : Type} {f x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (ho : Output G v) :
    TreeCalculus.Tm.Red
      (.A (Tree.toTm f) (Tree.toTm x) : TreeCalculus.Tm α) (Tree.toTm v) :=
  (adequate hs ho).red

/-- Embed W2's closed syntax in the original open term calculus. -/
def originalTerm {α : Type} : Tm → TreeCalculus.Tm α
  | .value t => Tree.toTm t
  | .app m n => .A (originalTerm m) (originalTerm n)

/-- Strict closed evaluation gives reduction after forgetting circuit syntax. -/
theorem evalTm_red {α : Type} {m : Tm} {v : Tree} (he : EvalTm m v) :
    TreeCalculus.Tm.Red (originalTerm m : TreeCalculus.Tm α) (Tree.toTm v) := by
  induction he with
  | value t => exact .refl _
  | app _ _ h ihf ihx => exact (TreeCalculus.Tm.Red.app ihf ihx).trans h.red

/-- Finishing closed compilation gives reduction in the original term calculus. -/
theorem term_adequate_red {α : Type} {m : Tm} {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (ho : Output G v) :
    TreeCalculus.Tm.Red (originalTerm m : TreeCalculus.Tm α) (Tree.toTm v) :=
  evalTm_red (term_adequate hs ho)

end TreeCalculus.Ix.TC.Adequate
