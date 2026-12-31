/-
# Unconditional adequacy for finite triage programs and their closed terms

**`Program`** is an explicit syntax of constructor, constant, and nested
triage programs. A triage fork arm discards the first child using K, then
executes a smaller program on the second child. Arbitrary trees may occur as
data. **`Program.adequate`** recovers strict evaluation from any finishing
output, and **`Program.normal_output`** needs only final normality.
**`Expr`** nests these programs on closed data; **`Expr.adequate`** proves
the same converse for `compileTm`. `Program.finishes_iff_eval`,
`Program.stronglyNormalizing_iff_eval`, and the corresponding `Expr` theorems
give unconditional equivalences on this fragment. `Program.adequate_red` and
`Expr.adequate_red` also recover reduction in the original term calculus.

Not proved here. This fragment never executes the S rule and does not cover
arbitrary S-free trees, arbitrary computed function positions, or recursive
programs. General eager adequacy is supplied independently by
`IxTreeAdequateGeneral`; this module retains the structural fragment interpreter.
-/
import TreeCalculus.IxTreeAdequateGeneral

namespace TreeCalculus.Ix.TC.Adequate

/-- Finite syntax, independent of evaluation certificates. `branch w p r`
returns `w` on leaf, runs `p` on a stem child, and runs `r` on a fork's
second child. Its first fork child is discarded through a K application. -/
inductive Program where
  | makeStem : Program
  | makeFork : Tree → Program
  | constant : Tree → Program
  | branch : Tree → Program → Program → Program
  deriving DecidableEq, Repr

/-- Compile the fragment's program syntax to ordinary tree-calculus values. -/
def Program.tree : Program → Tree
  | .makeStem => .leaf
  | .makeFork u => .stem u
  | .constant y => .fork .leaf y
  | .branch w p r => .fork (.fork w p.tree) (.fork .leaf r.tree)

/-- A structural interpreter, terminating on the finite program syntax. -/
def Program.run : Program → Tree → Tree
  | .makeStem, z => .stem z
  | .makeFork u, z => .fork u z
  | .constant y, _ => y
  | .branch w _ _, .leaf => w
  | .branch _ p _, .stem u => p.run u
  | .branch _ _ r, .fork _ v => r.run v

/-- The structural interpreter agrees with the existing strict evaluator. -/
theorem Program.eval (p : Program) (z : Tree) : Tree.Eval p.tree z (p.run z) := by
  induction p generalizing z with
  | makeStem => exact Tree.Eval.leaf z
  | makeFork u => exact Tree.Eval.stem u z
  | constant y => exact Tree.Eval.k y z
  | branch w p r ihp ihr =>
    cases z with
    | leaf => exact Tree.Eval.tleaf w p.tree (.fork .leaf r.tree)
    | stem u => exact Tree.Eval.tstem (ihp u)
    | fork u v => exact Tree.Eval.tfork (Tree.Eval.k r.tree u) (ihr v)

/-- Every output reached by a fragment program is its structural result. -/
theorem Program.output_eq (p : Program) {x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile p.tree x) n G) (ho : Output G v) :
    v = p.run x := output_agrees (p.eval x) hs ho

/-- Unconditional eager adequacy for constructor/K/nested-triage programs. -/
theorem Program.adequate (p : Program) {x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile p.tree x) n G) (ho : Output G v) :
    Tree.Eval p.tree x v := (p.output_eq hs ho).symm ▸ p.eval x

/-- Bare final normality recovers exact output support and the strict value. -/
theorem Program.normal_output (p : Program) {x : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile p.tree x) n G) (hn : Normal eagerTable G) :
    Output G (p.run x) := by
  obtain ⟨_, _, hr, hnormal, ho, _⟩ := eager_sound (p.eval x)
  have heq := (eager_unique (compile_wf p.tree x) hr hnormal hs hn).2
  exact heq.symm ▸ ho

/-- On this syntax, finishing with a particular value and strict evaluation
are equivalent; both directions refer to the original compilation and Eval. -/
theorem Program.finishes_iff_eval (p : Program) (x v : Tree) :
    (∃ n G, Steps eagerTable (compile p.tree x) n G ∧ Output G v) ↔
      Tree.Eval p.tree x v := by
  constructor
  · rintro ⟨_, _, hs, ho⟩
    exact p.adequate hs ho
  · intro he
    obtain ⟨n, G, hs, _, ho, _⟩ := eager_sound he
    exact ⟨n, G, hs, ho⟩

/-- Strong normalization and existence of a strict value agree on the fragment. -/
theorem Program.stronglyNormalizing_iff_eval (p : Program) (x : Tree) :
    StronglyNormalizing (compile p.tree x) ↔ ∃ v, Tree.Eval p.tree x v :=
  ⟨fun _ => ⟨p.run x, p.eval x⟩, fun ⟨_, he⟩ => eval_stronglyNormalizing he⟩

/-- The stronger reduction conclusion from the design note, on the fragment. -/
theorem Program.adequate_red {α : Type} (p : Program)
    {x v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compile p.tree x) n G) (ho : Output G v) :
    TreeCalculus.Tm.Red
      (.A (Tree.toTm p.tree) (Tree.toTm x) : TreeCalculus.Tm α) (Tree.toTm v) :=
  (p.adequate hs ho).red

/-- Closed fragment terms have fixed program heads and recursively computed
arguments. This admits arbitrary nesting, with no semantic premise. -/
inductive Expr where
  | value : Tree → Expr
  | app : Program → Expr → Expr
  deriving DecidableEq, Repr

/-- Forget the fragment syntax into W2's closed application terms. -/
def Expr.term : Expr → Tm
  | .value t => .value t
  | .app p e => .app (.value p.tree) e.term

/-- Structural evaluation of closed fragment terms. -/
def Expr.run : Expr → Tree
  | .value t => t
  | .app p e => p.run e.run

/-- Closed fragment evaluation is a derivation in the original `EvalTm`. -/
theorem Expr.eval (e : Expr) : EvalTm e.term e.run := by
  induction e with
  | value t => exact EvalTm.value t
  | app p e ih => exact EvalTm.app (EvalTm.value p.tree) ih (p.eval e.run)

/-- A closed fragment output equals its structural result. -/
theorem Expr.output_eq (e : Expr) {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm e.term) n G) (ho : Output G v) :
    v = e.run := term_output_agrees e.eval hs ho

/-- Unconditional closed-term adequacy for the explicit fragment. -/
theorem Expr.adequate (e : Expr) {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm e.term) n G) (ho : Output G v) :
    EvalTm e.term v := (e.output_eq hs ho).symm ▸ e.eval

/-- Final normality alone identifies an exact closed fragment output. -/
theorem Expr.normal_output (e : Expr) {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm e.term) n G) (hn : Normal eagerTable G) :
    Output G e.run := by
  obtain ⟨_, _, hr, hnormal, ho, _⟩ := eagerTm_sound e.eval
  have heq := (eager_unique (compileTm_wf e.term) hr hnormal hs hn).2
  exact heq.symm ▸ ho

/-- Finishing with a specified value agrees with strict closed evaluation. -/
theorem Expr.finishes_iff_eval (e : Expr) (v : Tree) :
    (∃ n G, Steps eagerTable (compileTm e.term) n G ∧ Output G v) ↔
      EvalTm e.term v := by
  constructor
  · rintro ⟨_, _, hs, ho⟩
    exact e.adequate hs ho
  · intro he
    obtain ⟨n, G, hs, _, ho, _⟩ := eagerTm_sound he
    exact ⟨n, G, hs, ho⟩

/-- Strong normalization and strict evaluation agree for closed fragment terms. -/
theorem Expr.stronglyNormalizing_iff_eval (e : Expr) :
    StronglyNormalizing (compileTm e.term) ↔ ∃ v, EvalTm e.term v :=
  ⟨fun _ => ⟨e.run, e.eval⟩, fun ⟨_, he⟩ => evalTm_stronglyNormalizing he⟩

/-- A finishing closed fragment net gives the original reduction conclusion. -/
theorem Expr.adequate_red {α : Type} (e : Expr)
    {v : Tree} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm e.term) n G) (ho : Output G v) :
    TreeCalculus.Tm.Red (originalTerm e.term : TreeCalculus.Tm α) (Tree.toTm v) :=
  evalTm_red (e.adequate hs ho)

/-- A finite shape test, returning distinct leaf/stem/fork tags. -/
def shapeTag : Program :=
  .branch .leaf (.constant (.stem .leaf)) (.constant (.fork .leaf .leaf))

/-- A nested triage example with a genuine recursive fork-arm application. -/
theorem branch_fork_example (w u v : Tree) :
    Tree.Eval (Program.tree (.branch w .makeStem .makeStem)) (.fork u v) (.stem v) :=
  Program.eval (.branch w .makeStem .makeStem) (.fork u v)

end TreeCalculus.Ix.TC.Adequate
