/-
N2 diagnostic probe (follow-up to dep-diagnostic1): where does `Classical.choice`
enter `TreeCalculus.Gat.r15APRIsNum_run`? Source-only diagnostic preparation; not
a mathematical layer; not imported by the root. Imports ONLY the frozen,
compiled `TreeCalculus.GatAffinePushRecord` (which defines `r15APRIsNum_run`,
`garCVL/garCVS/garCVF/garCCF` via `GatArenaProg`, `r15APRLe` and the macro
`r15apr_bound`). Nothing here asserts or predicts an axiom result.

Observed so far (dep-diagnostic1): `r15APRIsNum_run` prints
[propext, Classical.choice, Quot.sound]; its printed project dependencies
`garCVF`, `r15APRLe` print [propext]; the choice-free comparator
`r15APRCmp_run` (term-mode pattern matching, same `r15apr_bound` macro, same
`garCVL/garCVS/garCVF`) prints [propext, Quot.sound].

The original proof (`GatAffinePushRecord.lean:586`):
  `induction t with | leaf => … (by r15apr_bound) | fork _ _ _ _ => … (by r15apr_bound)
   | stem u ih => obtain … := ih; … (by r15apr_bound)`
where `r15apr_bound` = `first | (simp only [Tree.size, r15APRList, r15APRCode,
Nat.add_mul, Nat.one_mul] at * <;> omega) | omega`. `Tree` has no custom
`induction_eliminator`, so `induction` uses the kernel recursor `Tree.rec`.

Hypotheses to separate (none is assumed true):
H1 an unprinted dependency: `garCVL`, `garCVS` (direct), `garCCF` (other
   candidate), the constants `r15APRIsNumT`, `r15APRIsNumF`, or `Tree.rec`;
H2 the `induction` tactic itself on `Tree`;
H3 the macro's `simp … at *`/`omega` acting with induction hypotheses in
   context (the `fork` case has two existential ihs in context; `Cmp_run` has none);
H4 something specific to the exact statement/proof shape.

Printed and why:
* `r15APRIsNum_run` (original, reprinted here for an in-file baseline).
* `garCVL`, `garCVS`, `garCCF`, `Tree.rec`, `r15APRIsNumT`, `r15APRIsNumF` (H1:
  any of them carrying choice would be an ingress candidate by itself).
* `r15APIX_ind_plain`: trivial goal by `induction` and `rfl` only (H2: induction
  with no simp/omega).
* `r15APIX_ind_bound`: `1 ≤ 1000 * size t` by `induction` and `r15apr_bound`, ihs
  in context (H2+H3).
* `r15APIX_rec_bound`: the same goal by the explicit term `Tree.rec` with the same
  macro, ihs in context (separates the TACTIC `induction` from H3).
* `r15APIX_match_bound`: the same goal by term-mode `match`, no ihs (H3 removed).
* `r15APIX_isNum_twin`: the EXACT statement of `r15APRIsNum_run` (same program
  `r15APRIsNumF`, hypotheses `Q`, `H`, result, bound `1000 * Tree.size t`), proved
  by equation-compiler structural recursion as in `r15APRCmp_run`, without
  referring to the original theorem (H4 vs H2/H3: no tactic induction, no ihs in
  the `fork` case).
Reading the result: a control differing from its pair in one factor only
distinguishes that factor for THIS shape; agreement of several controls is
needed before naming a cause. A correlation is not a cause.
-/
import TreeCalculus.GatAffinePushRecord

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-- H2 control: induction only. -/
theorem r15APIX_ind_plain (t : Tree) : r15APRIsNumT t = r15APRIsNumT t := by
  induction t with
  | leaf => rfl
  | stem _ _ => rfl
  | fork _ _ _ _ => rfl

/-- H2+H3 control: induction and the same macro, induction hypotheses in context. -/
theorem r15APIX_ind_bound (t : Tree) : 1 ≤ 1000 * Tree.size t := by
  induction t with
  | leaf => r15apr_bound
  | stem _ _ => r15apr_bound
  | fork _ _ _ _ => r15apr_bound

/-- Explicit-recursor control: same goal and macro, hypotheses in context, no tactic `induction`. -/
theorem r15APIX_rec_bound (t : Tree) : 1 ≤ 1000 * Tree.size t :=
  Tree.rec (motive := fun t => 1 ≤ 1000 * Tree.size t)
    (by r15apr_bound) (fun _ _ => by r15apr_bound) (fun _ _ _ _ => by r15apr_bound) t

/-- No-induction control: same goal and macro by term-mode `match`, no hypotheses in context. -/
theorem r15APIX_match_bound : ∀ t : Tree, 1 ≤ 1000 * Tree.size t
  | .leaf => by r15apr_bound
  | .stem _ => by r15apr_bound
  | .fork _ _ => by r15apr_bound

/-- Exact-statement twin of `r15APRIsNum_run` by structural recursion (no tactic
`induction`), written like `r15APRCmp_run`; it does not refer to the original. -/
theorem r15APIX_isNum_twin (Q : List Tree.FO) (H : r15APRHyp Q) : ∀ t : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [t] r15APRIsNumF (gtBool (r15APRIsNumT t)) k N ∧
      N ≤ 1000 * Tree.size t
  | .leaf => r15APRLe (garCVL rfl (.stem .leaf)) (by r15apr_bound)
  | .fork _ _ => r15APRLe (garCVF rfl .leaf) (by r15apr_bound)
  | .stem u => by
    obtain ⟨k, N, hr, hN⟩ := r15APIX_isNum_twin Q H u
    exact r15APRLe (garCVS rfl (.call (.var rfl) H.isNum hr)) (by r15apr_bound)

end Gat
end TreeCalculus

#print axioms TreeCalculus.Gat.r15APRIsNum_run
#print axioms TreeCalculus.Gat.garCVL
#print axioms TreeCalculus.Gat.garCVS
#print axioms TreeCalculus.Gat.garCCF
#print axioms TreeCalculus.Tree.rec
#print axioms TreeCalculus.Gat.r15APRIsNumT
#print axioms TreeCalculus.Gat.r15APRIsNumF
#print axioms TreeCalculus.Gat.r15APIX_ind_plain
#print axioms TreeCalculus.Gat.r15APIX_ind_bound
#print axioms TreeCalculus.Gat.r15APIX_rec_bound
#print axioms TreeCalculus.Gat.r15APIX_match_bound
#print axioms TreeCalculus.Gat.r15APIX_isNum_twin
