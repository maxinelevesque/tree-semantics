/-
# Strict big-step semantics for the LTC net soundness target

**`StrictEval`** evaluates both sides of an application before constructing
a stem/fork or dispatching a root rule, then evaluates the contracted result.
**`StrictEval.nf`** proves that every answer is a recursively normal value;
**`StrictEval.red`** embeds this strict evaluation into contextual LTC
rewriting. **`StrictEval.unique`** follows from W1's normal-form uniqueness.
This states a precise source semantics for later net soundness work.

The nine source rules are LTC V5 [disp], `disp-ic.md` §3.1, disp commit
`26e2509` (Python prototypes only). This strict relation is our presentation.

Not proved here. A `StrictEval` derivation is not yet translated to a run of
`compile`. That requires a region substitution/frame theorem, value-region
copy and erase runs with boundaries, and a readback invariant. No claim that
strict evaluation terminates whenever unrestricted `Ltc.Red` normalizes is
made.
-/
import TreeCalculus.LtcNetLedger
import TreeCalculus.LtcConfluence

namespace TreeCalculus.Ltc.Interaction

/-- Strict evaluation: evaluate operator and argument before dispatch. -/
inductive StrictEval : Tm → Tm → Prop where
  | node : StrictEval .L .L
  | stem {f x vx} : StrictEval f .L → StrictEval x vx →
      StrictEval (.A f x) (.A .L vx)
  | fork {f x a vx} : StrictEval f (.A .L a) → StrictEval x vx →
      StrictEval (.A f x) (.A (.A .L a) vx)
  | contract {f x a b vx rhs v r c d} :
      StrictEval f (.A (.A .L a) b) → StrictEval x vx →
      Root (.A (.A (.A .L a) b) vx) rhs r c d → StrictEval rhs v →
      StrictEval (.A f x) v

/-- A strict result is a recursively normal value. -/
theorem StrictEval.nf {t v : Tm} (h : StrictEval t v) : Nf v := by
  induction h with
  | node => exact .leaf
  | stem hf hx ihf ihx => exact .stem ihx
  | fork hf hx ihf ihx =>
    cases ihf with
    | stem ha => exact .fork ha ihx
  | contract hf hx hr hv ihf ihx ihv => exact ihv

/-- Every strict evaluation is a valid contextual LTC reduction. -/
theorem StrictEval.red {t v : Tm} (h : StrictEval t v) : Red t v := by
  induction h with
  | node => exact .refl _
  | stem hf hx ihf ihx => exact ihf.app ihx
  | fork hf hx ihf ihx => exact ihf.app ihx
  | contract hf hx hr hv ihf ihx ihv =>
    exact (ihf.app ihx).trans ((Red.single (.root hr)).trans ihv)

/-- Determinacy of strict answers, via confluence of the source rewriting. -/
theorem StrictEval.unique {t v w : Tm} (h : StrictEval t v) (g : StrictEval t w) : v = w :=
  normal_unique h.red g.red ((normal_iff_nf v).mpr h.nf) ((normal_iff_nf w).mpr g.nf)

end TreeCalculus.Ltc.Interaction
