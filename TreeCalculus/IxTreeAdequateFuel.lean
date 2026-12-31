/-
# Eager adequacy reduced to fuel exhaustion producing net prefixes

**`TreeFuelProgress`** states the partial simulation interface: if the existing
`Tree.ap k f x` exhausts fuel, `compile f x` has a prefix of length `k`.
**`adequate_of_fuelProgress`** proves the full application converse under
that obligation. **`stronglyNormalizing_iff_eval_of_fuelProgress`** and
**`divergent_infinite_of_fuelProgress`** give normalization and divergence.
`termFuel`, **`TermFuelProgress`**, and the corresponding `term_*` theorems
give the same reduction for W2's closed application syntax.

Not proved here. This reduction module itself does not discharge its two
fuel-progress interfaces. `IxTreeAdequateTree.treeFuelProgress` and
`IxTreeAdequateTerms.termFuelProgress` supply those proofs, and the entry module
`IxTreeAdequate` exports the resulting unconditional theorems.
-/
import TreeCalculus.IxTreeAdequateCore

namespace TreeCalculus.Ix.TC.Adequate

/-- Partial simulation interface for the evaluator already defined in Algebra.
Fuel counts recursive depth, and the required prefix counts interactions. -/
def TreeFuelProgress : Prop :=
  ∀ (f x : Tree) (k : Nat), Tree.ap k f x = none →
    ∃ C, Steps eagerTable (compile f x) k C

/-- One more unit of evaluator fuel than a finishing length cannot fail. -/
theorem eval_exists_of_fuelProgress (hp : TreeFuelProgress)
    {f x : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (hn : Normal eagerTable G) :
    ∃ v, Tree.Eval f x v := by
  cases he : Tree.ap (n + 1) f x with
  | none =>
    obtain ⟨C, hc⟩ := hp f x (n + 1) he
    have hb := (eager_bound (compile_wf f x) hs hn hc).1
    omega
  | some v => exact ⟨v, Tree.ap_sound _ _ _ _ he⟩

/-- Conditional full adequacy, with the value of the supplied finishing output. -/
theorem adequate_of_fuelProgress (hp : TreeFuelProgress)
    {f x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (ho : Output G v) :
    Tree.Eval f x v := by
  obtain ⟨w, he⟩ := eval_exists_of_fuelProgress hp hs (output_normal ho)
  exact (output_agrees he hs ho).symm ▸ he

/-- Even bare normality suffices under partial simulation; output is recovered. -/
theorem normal_output_of_fuelProgress (hp : TreeFuelProgress)
    {f x : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile f x) n G) (hn : Normal eagerTable G) :
    ∃ v, Tree.Eval f x v ∧ Output G v := by
  obtain ⟨v, he⟩ := eval_exists_of_fuelProgress hp hs hn
  obtain ⟨_, _, hr, hnormal, ho, _⟩ := eager_sound he
  have heq := (eager_unique (compile_wf f x) hr hnormal hs hn).2
  exact ⟨v, he, heq.symm ▸ ho⟩

/-- The requested normalization equivalence, conditional only on fuel progress. -/
theorem stronglyNormalizing_iff_eval_of_fuelProgress (hp : TreeFuelProgress)
    (f x : Tree) :
    StronglyNormalizing (compile f x) ↔ ∃ v, Tree.Eval f x v := by
  constructor
  · intro h
    obtain ⟨_, _, hs, hn⟩ := stronglyNormalizing_finishes h
    exact eval_exists_of_fuelProgress hp hs hn
  · rintro ⟨_, he⟩
    exact eval_stronglyNormalizing he

/-- A nonevaluating application has an actual infinite run, conditionally. -/
theorem divergent_infinite_of_fuelProgress (hp : TreeFuelProgress)
    {f x : Tree} (he : ¬ ∃ v, Tree.Eval f x v) :
    ∃ s : Nat → Net treeSig, s 0 = compile f x ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) := by
  apply infinite_of_not_finishing
  rintro ⟨_, _, hs, hn⟩
  exact he (eval_exists_of_fuelProgress hp hs hn)

/-- Depth fuel for strict closed terms; application also charges a fuel unit
before invoking the existing tree evaluator on the two computed values. -/
def termFuel : Nat → Tm → Option Tree
  | 0, _ => none
  | _ + 1, .value t => some t
  | k + 1, .app m n =>
    match termFuel k m, termFuel k n with
    | some f, some x => Tree.ap k f x
    | _, _ => none

/-- Successful term fuel is justified by the original strict semantics. -/
theorem termFuel_sound (k : Nat) (m : Tm) (v : Tree)
    (h : termFuel k m = some v) : EvalTm m v := by
  induction k generalizing m v with
  | zero => cases h
  | succ k ih =>
    cases m with
    | value t =>
      have he : t = v := Option.some.inj h
      exact he ▸ EvalTm.value t
    | app m n =>
      cases hf : termFuel k m with
      | none => simp [termFuel, hf] at h
      | some f =>
        cases hx : termFuel k n with
        | none => simp [termFuel, hf, hx] at h
        | some x =>
          have ha : Tree.ap k f x = some v := by
            simpa only [termFuel, hf, hx] using h
          exact EvalTm.app (ih m f hf) (ih n x hx) (Tree.ap_sound k f x v ha)

/-- Partial simulation interface for closed circuits, including unfinished
subterms and applications whose tree evaluation has exhausted its fuel. -/
def TermFuelProgress : Prop :=
  ∀ (m : Tm) (k : Nat), termFuel k m = none →
    ∃ C, Steps eagerTable (compileTm m) k C

/-- Closed-term evaluation exists when a normal run bounds all fuel prefixes. -/
theorem term_eval_exists_of_fuelProgress (hp : TermFuelProgress)
    {m : Tm} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (hn : Normal eagerTable G) :
    ∃ v, EvalTm m v := by
  cases he : termFuel (n + 1) m with
  | none =>
    obtain ⟨C, hc⟩ := hp m (n + 1) he
    have hb := (eager_bound (compileTm_wf m) hs hn hc).1
    omega
  | some v => exact ⟨v, termFuel_sound _ _ _ he⟩

/-- Conditional full closed-term adequacy with the supplied output value. -/
theorem term_adequate_of_fuelProgress (hp : TermFuelProgress)
    {m : Tm} {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (ho : Output G v) : EvalTm m v := by
  obtain ⟨w, he⟩ := term_eval_exists_of_fuelProgress hp hs (output_normal ho)
  exact (term_output_agrees he hs ho).symm ▸ he

/-- A normal compiled term is a strict output, under term fuel progress. -/
theorem term_normal_output_of_fuelProgress (hp : TermFuelProgress)
    {m : Tm} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (hn : Normal eagerTable G) :
    ∃ v, EvalTm m v ∧ Output G v := by
  obtain ⟨v, he⟩ := term_eval_exists_of_fuelProgress hp hs hn
  obtain ⟨_, _, hr, hnormal, ho, _⟩ := eagerTm_sound he
  have heq := (eager_unique (compileTm_wf m) hr hnormal hs hn).2
  exact ⟨v, he, heq.symm ▸ ho⟩

/-- Conditional normalization equivalence for the original closed-term syntax. -/
theorem term_stronglyNormalizing_iff_eval_of_fuelProgress (hp : TermFuelProgress)
    (m : Tm) : StronglyNormalizing (compileTm m) ↔ ∃ v, EvalTm m v := by
  constructor
  · intro h
    obtain ⟨_, _, hs, hn⟩ := stronglyNormalizing_finishes h
    exact term_eval_exists_of_fuelProgress hp hs hn
  · rintro ⟨_, he⟩
    exact evalTm_stronglyNormalizing he

/-- Conditional divergence produces an infinite run of the compiled term. -/
theorem term_divergent_infinite_of_fuelProgress (hp : TermFuelProgress)
    {m : Tm} (he : ¬ ∃ v, EvalTm m v) :
    ∃ s : Nat → Net treeSig, s 0 = compileTm m ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) := by
  apply infinite_of_not_finishing
  rintro ⟨_, _, hs, hn⟩
  exact he (term_eval_exists_of_fuelProgress hp hs hn)

end TreeCalculus.Ix.TC.Adequate
