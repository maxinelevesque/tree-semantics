/-
The rule count of ONE execution of `r15APUpdater` (F37) on a serialized
instance, an edge index, an allowance `F ≥ r15APPolicy` and a SUPPLIED
assignment table `x` (an explicit input; nothing here generates it). The run
is the same update derivation as `GatAffinePushUpdateCost` followed by the
same realization derivation as `GatAffinePushCost.r15APCRealize_run`, joined
by the actual F37 wrapper (bounded by its constructor weights). The policy
debit is a separate allowance charge: it lowers the numeral passed to the
realizer and contributes runtime only through executed unary subtraction and
literal construction already inside the update bound. By determinism every
execution has this output and count.
-/
import TreeCalculus.GatAffinePushUpdateCost

namespace TreeCalculus
namespace Gat

def r15APUpdaterB (n m k : Nat) : Nat :=
  r15APUpdateB k + ((m + 1) * r15APTestStep n + 3000 * (3 * n + 1) + 5000) + 5000

theorem r15APUpdater_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m)
    (F : Nat) (hF : r15APPolicy ≤ F) (x : r15AffineAssignment n) :
    ∃ N, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x)))
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy))) (N + 18) ∧ N ≤ r15APUpdaterB n m e.val := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APUCUpdate_run r15APUpdQ r15APUpdQ_V rfl rfl G b e F hF
  obtain ⟨k2, N2, h2, hN2⟩ := r15APCRealize_run r15APUpdQ r15APUpdQ_V rfl G
    (r15AffineToggleEdge b e) x (F - r15APPolicy)
  have hB : r15APUpdaterB n m e.val =
      r15APUpdateB e.val + ((m + 1) * r15APTestStep n + 3000 * (3 * n + 1) + 5000) + 5000 := rfl
  have hrun : Tree.gcRunC r15APUpdProg
      [.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x))] r15APComposeF
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy))) _ _ :=
    garCVF rfl (garCCF h1 rfl (.var rfl)
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl h2))
  exact ⟨_, gcEntry_sim (show r15APUpdProg[37]? = some r15APComposeF from rfl) hrun, by omega⟩

theorem r15APUpdater_steps {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m)
    (F : Nat) (hF : r15APPolicy ≤ F) (x : r15AffineAssignment n) (r : Tree) (steps : Nat)
    (h : Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x))) r steps) :
    r = r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy)) ∧ steps ≤ r15APUpdaterB n m e.val + 18 := by
  obtain ⟨N, hN, hle⟩ := r15APUpdater_bound G b e F hF x
  obtain ⟨hr, hs⟩ := Tree.EvalC.det h hN
  exact ⟨hr, by omega⟩

end Gat
end TreeCalculus
