/-
# Nonconstant-goal execution and falsification examples

**`r14Runtime_twoHop`** exhibits actual searches and inherited-result calls
at n=0,1,2, with the full symbolic serialization equations, for either of
two distinct accepted actions. **`r14Runtime_reject`** gives an actual
refusal/default run for an unsafe proposal. **`r14Runtime_mismatch`** rejects
a valid certificate paired with any different exact goal/endpoint.
**`r14Runtime_repeat_run`** executes the same closed child call twice.

Not proved here. The examples establish finite operational witnesses; they
make no practical claim that exhaustive searches at these budgets are fast.
Reference-like forks are malformed in the previous-slot-only grammar.
-/
import TreeCalculus.GatRuntimeTilingChain

namespace TreeCalculus
namespace Gat

/-- Accept leaf and stem actions, reject every fork action. -/
def r14RuntimeGoal : Tree :=
  .fork (.fork Tree.tt (.fork .leaf Tree.tt)) (.fork .leaf (.fork .leaf Tree.ff))

theorem r14RuntimeGoal_leaf : Tree.Eval r14RuntimeGoal .leaf Tree.tt :=
  Tree.Eval.tleaf _ _ _

theorem r14RuntimeGoal_stem (u : Tree) : Tree.Eval r14RuntimeGoal (.stem u) Tree.tt :=
  Tree.Eval.tstem (Tree.Eval.k _ _)

theorem r14RuntimeGoal_fork (a b : Tree) : Tree.Eval r14RuntimeGoal (.fork a b) Tree.ff :=
  Tree.Eval.tfork (Tree.Eval.k _ _) (Tree.Eval.k _ _)

theorem r14RuntimeGoal_rejects (a b : Tree) :
    ¬ Tree.Eval r14RuntimeGoal (.fork a b) Tree.tt := by
  intro h
  have he := Tree.Eval.det h (r14RuntimeGoal_fork a b)
  cases he

/-- Inhabited, nonconstant safety with two different safe results. -/
theorem r14RuntimeGoal_nonconstant :
    .leaf ≠ Tree.stem .leaf ∧ Tree.Eval r14RuntimeGoal .leaf Tree.tt ∧
      Tree.Eval r14RuntimeGoal (.stem .leaf) Tree.tt ∧
      ¬ Tree.Eval r14RuntimeGoal (.fork .leaf .leaf) Tree.tt := by
  refine ⟨?_,r14RuntimeGoal_leaf,r14RuntimeGoal_stem _,r14RuntimeGoal_rejects _ _⟩
  intro h
  cases h

/-- Actual two-hop search/adoption, for each safe action `a`. -/
theorem r14Runtime_twoHop (a : Tree) (ha : Tree.Eval r14RuntimeGoal a Tree.tt) :
    ∃ p, r14TilingSeedB r14RuntimeGoal (.fork .leaf a) .leaf p = true ∧
      (∀ i, i≤2 →
        Tree.Eval
          (r14RuntimeEndpoint r14RuntimeGoal .leaf
            (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) (.fork .leaf a) .leaf i).1
          (r14RuntimeEndpoint r14RuntimeGoal .leaf
            (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) (.fork .leaf a) .leaf i).2 a ∧
        Tree.Eval r14TilingSearchT
          (r14TilingQuery r14RuntimeGoal .leaf
            (r14RuntimeGrade (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) i)
            (.fork
              (r14RuntimeEndpoint r14RuntimeGoal .leaf
                (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) (.fork .leaf a) .leaf i).1
              (r14RuntimeEndpoint r14RuntimeGoal .leaf
                (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) (.fork .leaf a) .leaf i).2)) Tree.tt) ∧
      (r14TilingCert (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) 0).size =
        (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p).size ∧
      (r14TilingCert (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) 1).size =
        (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p).size+1 ∧
      (r14TilingCert (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) 2).size =
        (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p).size+2 := by
  obtain ⟨p,hp⟩ := r14TilingSeed_exists (Tree.Eval.k a .leaf) ha
  refine ⟨p,hp,fun i _ => ⟨r14RuntimeChain_run hp (Tree.Eval.k a .leaf) i,
    r14RuntimeChain_search hp i⟩,?_,r14TilingCert_size _ 1,r14TilingCert_size _ 2⟩
  simpa only [Nat.add_zero] using r14TilingCert_size (r14TilingSeed r14RuntimeGoal (.fork .leaf a) .leaf p) 0

/-- Both distinct safe results have actual two-hop runtime chains. -/
theorem r14Runtime_twoResults :
    (∃ p, r14TilingSeedB r14RuntimeGoal (.fork .leaf .leaf) .leaf p=true ∧
      Tree.Eval
        (r14RuntimeEndpoint r14RuntimeGoal .leaf
          (r14TilingSeed r14RuntimeGoal (.fork .leaf .leaf) .leaf p) (.fork .leaf .leaf) .leaf 2).1
        (r14RuntimeEndpoint r14RuntimeGoal .leaf
          (r14TilingSeed r14RuntimeGoal (.fork .leaf .leaf) .leaf p) (.fork .leaf .leaf) .leaf 2).2 .leaf) ∧
    (∃ p, r14TilingSeedB r14RuntimeGoal (.fork .leaf (.stem .leaf)) .leaf p=true ∧
      Tree.Eval
        (r14RuntimeEndpoint r14RuntimeGoal .leaf
          (r14TilingSeed r14RuntimeGoal (.fork .leaf (.stem .leaf)) .leaf p) (.fork .leaf (.stem .leaf)) .leaf 2).1
        (r14RuntimeEndpoint r14RuntimeGoal .leaf
          (r14TilingSeed r14RuntimeGoal (.fork .leaf (.stem .leaf)) .leaf p) (.fork .leaf (.stem .leaf)) .leaf 2).2 (.stem .leaf)) := by
  constructor
  · obtain ⟨p,hp,hrest⟩ := r14Runtime_twoHop .leaf r14RuntimeGoal_leaf
    exact ⟨p,hp,(hrest.1 2 (Nat.le_refl _)).1⟩
  · obtain ⟨p,hp,hrest⟩ := r14Runtime_twoHop (.stem .leaf) (r14RuntimeGoal_stem _)
    exact ⟨p,hp,(hrest.1 2 (Nat.le_refl _)).1⟩

/-- A rejected action causes actual search failure and safe-default execution. -/
theorem r14Runtime_reject (kN a b : Tree) :
    Tree.Eval r14TilingSearchT
      (r14TilingQuery r14RuntimeGoal .leaf kN (.fork (.fork .leaf (.fork a b)) .leaf)) Tree.ff ∧
    Tree.Eval (r14TilingAg r14RuntimeGoal .leaf kN)
      (.fork (.fork .leaf (.fork a b)) .leaf) .leaf := by
  have hn : ¬ r14TilingPrv r14TilingSearchT r14RuntimeGoal .leaf (gpwVal kN)
      (.fork .leaf (.fork a b)) .leaf := by
    intro hp
    obtain ⟨r,hr,hg⟩ := r14TilingPrv_sound hp
    have he := Tree.Eval.det hr (Tree.Eval.k (.fork a b) .leaf)
    subst he
    exact r14RuntimeGoal_rejects a b hg
  exact ⟨(r14TilingSearchT_ff _ _ _ _ _).2 hn,r14TilingAg_ref hn⟩

/-- A certificate never certifies a different endpoint merely because it is safe. -/
theorem r14Runtime_mismatch {S d t jN G B x target kN : Tree}
    (hc : r14TilingChk S d t = r14TilingState jN G B x)
    (hn : .fork G (.fork B x) ≠ target) :
    Tree.Eval r14TilingCheckT (.fork S (.fork d (.fork kN (.fork target t)))) Tree.ff := by
  have hb : r14TilingAccB S d kN target t=false := by
    simp [r14TilingAccB,hc,r14TilingState,hn]
  simpa only [hb,gtBool,Tree.ff] using r14TilingCheck_eval S d kN target t

/-- Explicit reference-like frames are rejected; no forward/cyclic form is accepted. -/
theorem r14Runtime_badReference (S d : Tree) (i : Nat) :
    r14TilingChk S d (.fork .leaf (Tree.num i)) = .leaf := by
  cases i <;> rfl

theorem r14Runtime_badFrame (S d a : Tree) :
    r14TilingChk S d (.stem (.fork a .leaf)) = .leaf := rfl

/-- This wrapper evaluates the identical child call twice before making a pair. -/
def r14RuntimeRepeat (B x : Tree) : Tree :=
  Tree.Expr.lam gfbE0
    (gpvMkF (.app (.const B) (.const x)) (.app (.const B) (.const x)))

/-- Counted witness includes both independent executions of the child. -/
theorem r14Runtime_repeat_run {B x r : Tree} {m : Nat} (h : Tree.EvalC B x r m) (z : Tree) :
    Tree.EvalC (r14RuntimeRepeat B x) z (.fork r r) (2*m+11) := by
  have he : Tree.Expr.EvC (Tree.Expr.ext gfbE0 z)
      (gpvMkF (.app (.const B) (.const x)) (.app (.const B) (.const x)))
      (.fork r r) (2*m+2) := by
    exact gpvEvC_cast (gpvMkF_ev
      (Tree.Expr.EvC.app (Tree.Expr.EvC.const B) (Tree.Expr.EvC.const x) h)
      (Tree.Expr.EvC.app (Tree.Expr.EvC.const B) (Tree.Expr.EvC.const x) h)) (by omega)
  have hh := Tree.Expr.lam_cost he
  exact hh.cast (by simp only [gpvMkF,Tree.Expr.overhead])

/-- An explicit old run certificate, rather than a chosen existential seed. -/
def r14RuntimeProof (a : Tree) (goalCost : Nat) : Tree :=
  gpwPRun (Tree.num (goalCost+3)) (gfbComp r14RuntimeGoal (.fork .leaf a)) .leaf

theorem r14RuntimeProof_checked {a : Tree} {goalCost : Nat}
    (hg : Tree.EvalC r14RuntimeGoal a Tree.tt goalCost) :
    r14TilingSeedB r14RuntimeGoal (.fork .leaf a) .leaf (r14RuntimeProof a goalCost)=true := by
  have he : Tree.EvalC (gfbComp r14RuntimeGoal (.fork .leaf a)) .leaf Tree.tt (goalCost+3) :=
    (Tree.EvalC.s (Tree.EvalC.k r14RuntimeGoal .leaf) (Tree.EvalC.k a .leaf) hg).cast (by omega)
  have ha : Tree.ap (gpwFuel (Tree.num (goalCost+3)))
      (gfbComp r14RuntimeGoal (.fork .leaf a)) .leaf = some Tree.tt := by
    rw [gpwFuel_num]
    exact he.ap
  have hc := GpwChkR.run (Ax := gpbAx) (ctx := Tree.leaf) ha
  apply gpwAccB_iff.2
  refine ⟨_,hc,?_⟩
  rw [gpwSizeB_val]
  unfold r14RuntimeProof
  rw [← gpwR_size hc rfl]
  exact Nat.le_refl _

/-- A named fully closed seed returning leaf under the nonconstant goal. -/
def r14RuntimeLeafSeed : Tree :=
  r14TilingSeed r14RuntimeGoal (.fork .leaf .leaf) .leaf (r14RuntimeProof .leaf 1)

theorem r14RuntimeLeafSeed_checked :
    r14TilingSeedB r14RuntimeGoal (.fork .leaf .leaf) .leaf (r14RuntimeProof .leaf 1)=true :=
  r14RuntimeProof_checked (Tree.EvalC.tleaf _ _ _)

/-- Actual calls at every n, including n=0,1,2, using literal named code. -/
theorem r14RuntimeLeafClosed (n : Nat) :
    Tree.Eval (r14RuntimeEndpoint r14RuntimeGoal .leaf r14RuntimeLeafSeed (.fork .leaf .leaf) .leaf n).1
      (r14RuntimeEndpoint r14RuntimeGoal .leaf r14RuntimeLeafSeed (.fork .leaf .leaf) .leaf n).2 .leaf :=
  r14RuntimeChain_run r14RuntimeLeafSeed_checked (Tree.Eval.k .leaf .leaf) n

theorem r14RuntimeLeafSearch (n : Nat) :
    Tree.Eval r14TilingSearchT
      (r14TilingQuery r14RuntimeGoal .leaf (r14RuntimeGrade r14RuntimeLeafSeed n)
        (.fork (r14RuntimeEndpoint r14RuntimeGoal .leaf r14RuntimeLeafSeed (.fork .leaf .leaf) .leaf n).1
          (r14RuntimeEndpoint r14RuntimeGoal .leaf r14RuntimeLeafSeed (.fork .leaf .leaf) .leaf n).2)) Tree.tt :=
  r14RuntimeChain_search r14RuntimeLeafSeed_checked n

end Gat
end TreeCalculus
