/-
# FairBot as a tree, and its defining fact proved inside the sized system

`GatProvLobXProg` made the bounded proof search of the sized provability
system of `GatProvLobXSys` a tree, `gpwSearchT`, exactly:
`Eval gpwSearchT (△ Ax (△ kN s)) tt ↔ gpwPrv Ax (gpwVal kN) s`. Here FairBot is
built from it as a closed tree, and the system proves its defining fact,
cheaply, by reading its code rather than running it.

**The axiom scheme.** The checker `gpwChk` is unchanged; the system is
`GatProvLobXSys` with its axiom-scheme parameter fixed to one tree,
`gfbAx`. Its outputs (any output of `gfbAx` on any input, run with the fuel
written in the proof, is an axiom) are two rules:

* (R1, search reflection) on `△ (△ kN φ)`: `□_kN φ ⇒ (gpwSearchT (△ gfbAx (△ kN φ)) ⇓ tt)`;
* (R2, the S step of evaluation) on `△ (△ x y) (△ z (△ xz (△ yz r)))`:
  `x z ⇓ xz ⇒ y z ⇓ yz ⇒ xz yz ⇓ r ⇒ (△ (△ x) y) z ⇓ r`;

and `⊥ ⇒ ⊥` on `△`. R1 mentions `gfbAx` itself: the tree is a fixed point
`gfbSelf W = △ (△ W) (△ △ W)`, which applied to `Y` runs `W Y W`, so `W` gets
its own code and rebuilds `gfbAx` from it. Both rules are sound
(`gfbAx_true : GpwAxTrue gfbAx`): R1 by `gpwSearchT_tt`, since the box is read
as the system's own bounded provability, R2 by the S clause of `Tree.Eval`. So
`gpwSound` applies: everything the system proves is true. R2 is the S clause
of evaluation with its three sub-runs as hypotheses: a run whose calls are
sealed, their answers assumed; with R1 one of those answers, the search's,
is read off a box.

**FairBot** (`gfbF k`) is `△ (△ (△ △ gpwSearchT)) Q`, an S node: applied to an
opponent `Y` it runs `Q Y`, which builds the query
`△ gfbAx (△ ⌜k⌝ ⌜Y (gfbF k) ⇓ tt⌝)` (with `Q` again a fixed point `gfbSelf V`, so
that `V` rebuilds `gfbF k` from its own code), and hands it to `gpwSearchT`.
Cooperate is `tt` and Defect is `ff`, so FairBot answers what the search
answers. Exactly (`gfbF_coop_iff`, `gfbF_defect_iff`, `gfbF_total`):

  `Eval (gfbF k) Y tt ↔ gpwPrv gfbAx k (gpwEv Y (gfbF k) tt)`, and `ff` otherwise.

**The defining fact, inside the system** (`gfbDef`): for every `k` and every
opponent `Y`,

  `gpwPrv gfbAx (16 |gfbF k| + 12 |Y| + 3600) (□ₖ (Y (gfbF k) ⇓ tt) ⇒ (gfbF k) Y ⇓ tt)`.

The proof does not run FairBot: it runs `△ △ gpwSearchT` and `Q` on `Y` (one
step, and 220 steps, `gfbNQ_le`), takes the search's answer from the box by
R1, and puts the three sub-runs together by R2. The two axiom instances are
checked with fuel 421 and 2719, the exact step counts of those runs of
`gfbAx` (`gfbAx_R1_ap`, `gfbAx_R2_ap`). So the cost is linear in the sizes of
FairBot and of the opponent, and does not depend on the running time of the
search (which is doubly exponential in `k`). For scale, evaluated outside the
proofs: `gpwSearchT` has 226,865 nodes, `gfbAx` 462,402, and
`|gfbF k| = 1,606,019 + 2 |⌜k⌝|`.

* `gfbFst`, `gfbSnd`, `gfbFst_run`, `gfbSnd_run`   the pair projections of `Programs`, on
                                    every tree, with their costs
* `gfbSelf`, `gfbSelf_run`, `gfbComp`, `gfbComp_inv`   the fixed point `S W (K W)` and the
                                    composition `S (K h) g`
* `gfbAbs_cost`, `gfbStemE_ev`, …, `gfbQE_ev`   building sentences from variables, with costs
* `gfbR1`, `gfbR2`, `gfbAxOut`, **`gfbAx_eval`**   **what `gfbAxOf S` outputs, on every input**
* `gfbAx_run_stem`, `gfbAx_run_fork`, **`gfbAx_R1_ap`**, **`gfbAx_R2_ap`**   its runs, with fuel
* **`gfbAx_true`**, `gfbConsistent`   **`GpwAxTrue gfbAx`**: the two new rules are sound, and the
                                    system with them proves no `⊥`
* `gfbQ_run`, `gfbNQ_le`, `gfbF_eval_iff`, **`gfbF_coop_iff`**, **`gfbF_defect_iff`**, `gfbF_total`
                                    **FairBot's behaviour, exactly**
* `gfbFOf_size`, `gfbQ_size_ge`, `gfbFc`, **`gfbF_size`**   `|gfbF k| = gfbFc + 2 |⌜k⌝|`
* **`gfbDef`**                      **the defining fact, provable at cost
                                    `16 |gfbF k| + 12 |Y| + 3600`**

Not proved here. (`GatSealEval*` gives plain tree calculus a sealed
evaluation, of which R2 is an instance in a variant system.) The new rules are
not instances of the generic rule `seal`
(that rule concludes boxes, and these conclude evaluation claims); they are
outputs of the axiom-scheme tree, added to the system as its parameter `Ax`,
and their soundness is a Lean theorem about `Tree.Eval` and `gpwSearchT`.
The sealed evaluation of `SealingFn`, `SealingK` and the split modules is for
disp's evaluator `EvalD`, with the K-discard, not for `Tree.Eval`, which the
evaluation claims of this system read; it is not used, and R2 is the one
clause of sealed evaluation that FairBot needs (the S step, with its calls as
hypotheses). The search's answer is not split: FairBot returns it, and only
the branch `tt` is reasoned about inside the system; the branch `ff` is the
metatheorem `gfbF_defect_iff`. The cost bound `16 |gfbF k| + 12 |Y| + 3600` is not
tight (the proof's coefficients are 13 and 11). The node counts quoted above
are evaluated, not proved. The games are in `GatFairBotGames`.
-/
import TreeCalculus.GatProvLobXProg

namespace TreeCalculus
namespace Gat

/-! ## Pairs, self-application and composition -/

/-- What `Tree.fstT` answers, on every tree. -/
def gfbFst : Tree → Tree
  | .leaf => .leaf
  | .stem u => .stem u
  | .fork a _ => a

/-- What `Tree.sndT` answers, on every tree. -/
def gfbSnd : Tree → Tree
  | .leaf => .leaf
  | .stem u => .stem u
  | .fork _ b => b

/-- The cost of `Tree.fstT`. -/
def gfbFstC : Tree → Nat
  | .leaf => 1
  | .stem _ => 2
  | .fork _ _ => 3

/-- The cost of `Tree.sndT`. -/
def gfbSndC : Tree → Nat
  | .leaf => 1
  | .stem _ => 2
  | .fork _ _ => 6

theorem gfbFst_run : ∀ t : Tree, Tree.EvalC Tree.fstT t (gfbFst t) (gfbFstC t)
  | .leaf => Tree.EvalC.tleaf _ _ _
  | .stem u => Tree.EvalC.tstem (Tree.EvalC.leaf u)
  | .fork a b => by
    have h : Tree.EvalC Tree.fstT (.fork a b) a (1 + 1 + 1) :=
      Tree.EvalC.tfork (Tree.EvalC.stem _ _) (Tree.EvalC.k _ _)
    exact h

theorem gfbSnd_run : ∀ t : Tree, Tree.EvalC Tree.sndT t (gfbSnd t) (gfbSndC t)
  | .leaf => Tree.EvalC.tleaf _ _ _
  | .stem u => Tree.EvalC.tstem (Tree.EvalC.leaf u)
  | .fork a b => by
    have h : Tree.EvalC Tree.sndT (.fork a b) b (1 + (1 + 1 + 1 + 1) + 1) :=
      Tree.EvalC.tfork (Tree.EvalC.k _ _)
        (Tree.EvalC.s (Tree.EvalC.stem _ _) (Tree.EvalC.leaf _) (Tree.EvalC.k _ _))
    exact h

/-- **The fixed point** `S W (K W)`: applied to `Y` it runs `W Y W`, so `W`
receives its own code. -/
def gfbSelf (W : Tree) : Tree := .fork (.stem W) (.fork .leaf W)

theorem gfbSelf_run {W Y c r : Tree} {n1 n2 : Nat} (h1 : Tree.EvalC W Y c n1)
    (h2 : Tree.EvalC c W r n2) : Tree.EvalC (gfbSelf W) Y r (n1 + n2 + 2) :=
  Tree.EvalC.cast (Tree.EvalC.s h1 (Tree.EvalC.k W Y) h2) (by omega)

/-- **Composition** `S (K h) g`: applied to `a` it runs `h (g a)`. -/
def gfbComp (h g : Tree) : Tree := .fork (.stem (.fork .leaf h)) g

theorem gfbComp_eval {h g a r v : Tree} (h1 : Tree.Eval g a r) (h2 : Tree.Eval h r v) :
    Tree.Eval (gfbComp h g) a v :=
  Tree.Eval.s (Tree.Eval.k h a) h1 h2

theorem gfbComp_inv {h g a v : Tree} (H : Tree.Eval (gfbComp h g) a v) :
    ∃ r, Tree.Eval g a r ∧ Tree.Eval h r v := by
  unfold gfbComp at H
  cases H with
  | s h1 h2 h3 =>
    cases h1
    exact ⟨_, h2, h3⟩

/-! ## Building sentences from variables, with costs -/

section
variable {V : Type}

/-- The closure of an abstraction is built at the cost `gfbAbsCost`. -/
def gfbAbsCost : Tree.Expr (Option V) → Nat
  | .var none => 0
  | .var (some _) => 1
  | .const _ => 0
  | .app p q => gfbAbsCost p + gfbAbsCost q + 3

theorem gfbAbs_cost (ρ : V → Tree) : ∀ e : Tree.Expr (Option V),
    Tree.Expr.EvC ρ (Tree.Expr.abs e) (Tree.Expr.lam ρ e) (gfbAbsCost e)
  | .var none => Tree.Expr.EvC.const _
  | .var (some x) => gpvEvC_cast
      (Tree.Expr.EvC.app (Tree.Expr.EvC.const _) (Tree.Expr.EvC.var x) (Tree.EvalC.stem _ _))
      (by simp [gfbAbsCost])
  | .const _ => Tree.Expr.EvC.const _
  | .app p q => gpvEvC_cast
      (Tree.Expr.EvC.app
        (Tree.Expr.EvC.app (Tree.Expr.EvC.const _)
          (Tree.Expr.EvC.app (Tree.Expr.EvC.const _) (gfbAbs_cost ρ p) (Tree.EvalC.leaf _))
          (Tree.EvalC.leaf _))
        (gfbAbs_cost ρ q) (Tree.EvalC.stem _ _))
      (by simp only [gfbAbsCost]; omega)

/-- `△ p`. -/
def gfbStemE (p : Tree.Expr V) : Tree.Expr V := .app (.const .leaf) p
/-- The first projection of `p`. -/
def gfbFstE (p : Tree.Expr V) : Tree.Expr V := .app (.const Tree.fstT) p
/-- The second projection of `p`. -/
def gfbSndE (p : Tree.Expr V) : Tree.Expr V := .app (.const Tree.sndT) p
/-- The implication `p ⇒ q`. -/
def gfbImpE (p q : Tree.Expr V) : Tree.Expr V := gpvMkF (.const .leaf) (gpvMkF p q)
/-- The evaluation claim `f x ⇓ v`. -/
def gfbEvE (f x v : Tree.Expr V) : Tree.Expr V :=
  gpvMkF (.const (.stem .leaf)) (gpvMkF f (gpvMkF x v))
/-- The quoted box `□_kN φ`. -/
def gfbQE (kN φ : Tree.Expr V) : Tree.Expr V :=
  gpvMkF (.const (.stem (.stem .leaf))) (gpvMkF kN (gpvMkF (gpvMkF (.const .leaf) φ) (.const .leaf)))
/-- `gfbSelf w`. -/
def gfbSelfE (w : Tree.Expr V) : Tree.Expr V := gpvMkF (gfbStemE w) (gpvMkF (.const .leaf) w)
/-- The S node `△ (△ x) y`. -/
def gfbSNodeE (x y : Tree.Expr V) : Tree.Expr V := gpvMkF (gfbStemE x) y

variable {ρ : V → Tree}

theorem gfbStemE_ev {p : Tree.Expr V} {a : Tree} {n : Nat} (h : Tree.Expr.EvC ρ p a n) :
    Tree.Expr.EvC ρ (gfbStemE p) (.stem a) (n + 1) :=
  gpvEvC_cast (Tree.Expr.EvC.app (Tree.Expr.EvC.const _) h (Tree.EvalC.leaf a)) (by omega)

theorem gfbFstE_ev {p : Tree.Expr V} {t : Tree} {n : Nat} (h : Tree.Expr.EvC ρ p t n) :
    Tree.Expr.EvC ρ (gfbFstE p) (gfbFst t) (n + gfbFstC t) :=
  gpvEvC_cast (Tree.Expr.EvC.app (Tree.Expr.EvC.const _) h (gfbFst_run t)) (by omega)

theorem gfbSndE_ev {p : Tree.Expr V} {t : Tree} {n : Nat} (h : Tree.Expr.EvC ρ p t n) :
    Tree.Expr.EvC ρ (gfbSndE p) (gfbSnd t) (n + gfbSndC t) :=
  gpvEvC_cast (Tree.Expr.EvC.app (Tree.Expr.EvC.const _) h (gfbSnd_run t)) (by omega)

theorem gfbImpE_ev {p q : Tree.Expr V} {a b : Tree} {n1 n2 : Nat}
    (h1 : Tree.Expr.EvC ρ p a n1) (h2 : Tree.Expr.EvC ρ q b n2) :
    Tree.Expr.EvC ρ (gfbImpE p q) (gpwImp a b) (n1 + n2 + 4) :=
  gpvEvC_cast (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev h1 h2)) (by omega)

theorem gfbEvE_ev {f x v : Tree.Expr V} {a b c : Tree} {n1 n2 n3 : Nat}
    (h1 : Tree.Expr.EvC ρ f a n1) (h2 : Tree.Expr.EvC ρ x b n2) (h3 : Tree.Expr.EvC ρ v c n3) :
    Tree.Expr.EvC ρ (gfbEvE f x v) (gpwEv a b c) (n1 + n2 + n3 + 6) :=
  gpvEvC_cast (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev h1 (gpvMkF_ev h2 h3))) (by omega)

theorem gfbQE_ev {kN φ : Tree.Expr V} {a b : Tree} {n1 n2 : Nat}
    (h1 : Tree.Expr.EvC ρ kN a n1) (h2 : Tree.Expr.EvC ρ φ b n2) :
    Tree.Expr.EvC ρ (gfbQE kN φ) (gpwQ a b) (n1 + n2 + 8) :=
  gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev h1 (gpvMkF_ev (gpvMkF_ev (Tree.Expr.EvC.const _) h2) (Tree.Expr.EvC.const _))))
    (by omega)

theorem gfbSelfE_ev {w : Tree.Expr V} {W : Tree} {n : Nat} (h : Tree.Expr.EvC ρ w W n) :
    Tree.Expr.EvC ρ (gfbSelfE w) (gfbSelf W) (2 * n + 5) :=
  gpvEvC_cast (gpvMkF_ev (gfbStemE_ev h) (gpvMkF_ev (Tree.Expr.EvC.const _) h)) (by omega)

theorem gfbSNodeE_ev {x y : Tree.Expr V} {a b : Tree} {n1 n2 : Nat}
    (h1 : Tree.Expr.EvC ρ x a n1) (h2 : Tree.Expr.EvC ρ y b n2) :
    Tree.Expr.EvC ρ (gfbSNodeE x y) (.fork (.stem a) b) (n1 + n2 + 3) :=
  gpvEvC_cast (gpvMkF_ev (gfbStemE_ev h1) h2) (by omega)

end

/-! ## The axiom scheme: search reflection and the S step -/

/-- The empty environment. -/
def gfbE0 : Empty → Tree := fun e => e.elim

/-- (R1) `□_kN φ ⇒ (S (△ A (△ kN φ)) ⇓ tt)`. -/
def gfbR1 (S A kN φ : Tree) : Tree :=
  gpwImp (gpwQ kN φ) (gpwEv S (.fork A (.fork kN φ)) Tree.tt)

/-- (R2) `x z ⇓ xz ⇒ y z ⇓ yz ⇒ xz yz ⇓ r ⇒ (△ (△ x) y) z ⇓ r`. -/
def gfbR2 (x y z xz yz r : Tree) : Tree :=
  gpwImp (gpwEv x z xz)
    (gpwImp (gpwEv y z yz) (gpwImp (gpwEv xz yz r) (gpwEv (.fork (.stem x) y) z r)))

/-- R1's body, in `u` (the input) and `w` (the self). -/
def gfbB1 (S : Tree) : Tree.Expr (Option (Option Empty)) :=
  gfbImpE (gfbQE (gfbFstE (.var (some none))) (gfbSndE (.var (some none))))
    (gfbEvE (.const S)
      (gpvMkF (gfbSelfE (.var none))
        (gpvMkF (gfbFstE (.var (some none))) (gfbSndE (.var (some none)))))
      (.const Tree.tt))

/-- R2's body, in `u`, `v` (the input `△ u v`) and `w` (the self, unused). -/
def gfbB2 : Tree.Expr (Option (Option (Option Empty))) :=
  gfbImpE
    (gfbEvE (gfbFstE (.var (some (some none)))) (gfbFstE (.var (some none)))
      (gfbFstE (gfbSndE (.var (some none)))))
    (gfbImpE
      (gfbEvE (gfbSndE (.var (some (some none)))) (gfbFstE (.var (some none)))
        (gfbFstE (gfbSndE (gfbSndE (.var (some none))))))
      (gfbImpE
        (gfbEvE (gfbFstE (gfbSndE (.var (some none))))
          (gfbFstE (gfbSndE (gfbSndE (.var (some none)))))
          (gfbSndE (gfbSndE (gfbSndE (.var (some none))))))
        (gfbEvE (gfbSNodeE (gfbFstE (.var (some (some none)))) (gfbSndE (.var (some (some none)))))
          (gfbFstE (.var (some none)))
          (gfbSndE (gfbSndE (gfbSndE (.var (some none))))))))

/-- The branch for `△`: `⊥ ⇒ ⊥`. -/
def gfbAxL : Tree := .fork .leaf (gpwImp .leaf .leaf)
/-- The branch for `△ u`: `λu. λw.` R1. -/
def gfbAxS (S : Tree) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gfbB1 S))
/-- The branch for `△ u v`: `λu. λv. λw.` R2. -/
def gfbAxF : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (Tree.Expr.abs gfbB2))
/-- Triage on the input, each branch waiting for the self. -/
def gfbW (S : Tree) : Tree := .fork (.fork gfbAxL (gfbAxS S)) gfbAxF
/-- **The axiom-scheme tree**, for a search tree `S`. -/
def gfbAxOf (S : Tree) : Tree := gfbSelf (gfbW S)

/-- What `gfbAxOf S` answers, on every input. -/
def gfbAxOut (S : Tree) : Tree → Tree
  | .leaf => gpwImp .leaf .leaf
  | .stem u => gfbR1 S (gfbAxOf S) (gfbFst u) (gfbSnd u)
  | .fork u v => gfbR2 (gfbFst u) (gfbSnd u) (gfbFst v) (gfbFst (gfbSnd v))
      (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v)))

theorem gfbB1_ev (S u W : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) W) (gfbB1 S)
      (gfbR1 S (gfbSelf W) (gfbFst u) (gfbSnd u)) (2 * gfbFstC u + 2 * gfbSndC u + 27) := by
  have hu : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) W) (.var (some none)) u 0 :=
    Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) W) (.var none) W 0 :=
    Tree.Expr.EvC.var _
  exact gpvEvC_cast
    (gfbImpE_ev (gfbQE_ev (gfbFstE_ev hu) (gfbSndE_ev hu))
      (gfbEvE_ev (Tree.Expr.EvC.const _)
        (gpvMkF_ev (gfbSelfE_ev hw) (gpvMkF_ev (gfbFstE_ev hu) (gfbSndE_ev hu)))
        (Tree.Expr.EvC.const _)))
    (by omega)

/-- The cost of R2's body. -/
def gfbB2Cost (u v : Tree) : Nat :=
  2 * gfbFstC u + 2 * gfbSndC u + 3 * gfbFstC v + 6 * gfbSndC v + 2 * gfbFstC (gfbSnd v)
    + 4 * gfbSndC (gfbSnd v) + 2 * gfbFstC (gfbSnd (gfbSnd v)) + 2 * gfbSndC (gfbSnd (gfbSnd v)) + 39

theorem gfbB2_ev (u v W : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) W) gfbB2
      (gfbR2 (gfbFst u) (gfbSnd u) (gfbFst v) (gfbFst (gfbSnd v))
        (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v))))
      (gfbB2Cost u v) := by
  have hu : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) W)
      (.var (some (some none))) u 0 := Tree.Expr.EvC.var _
  have hv : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) W)
      (.var (some none)) v 0 := Tree.Expr.EvC.var _
  unfold gfbB2Cost
  exact gpvEvC_cast
    (gfbImpE_ev
      (gfbEvE_ev (gfbFstE_ev hu) (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev hv)))
      (gfbImpE_ev
        (gfbEvE_ev (gfbSndE_ev hu) (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev (gfbSndE_ev hv))))
        (gfbImpE_ev
          (gfbEvE_ev (gfbFstE_ev (gfbSndE_ev hv)) (gfbFstE_ev (gfbSndE_ev (gfbSndE_ev hv)))
            (gfbSndE_ev (gfbSndE_ev (gfbSndE_ev hv))))
          (gfbEvE_ev (gfbSNodeE_ev (gfbFstE_ev hu) (gfbSndE_ev hu)) (gfbFstE_ev hv)
            (gfbSndE_ev (gfbSndE_ev (gfbSndE_ev hv)))))))
    (by omega)

theorem gfbAx_run_leaf (S : Tree) :
    Tree.EvalC (gfbAxOf S) .leaf (gfbAxOut S .leaf) 4 := by
  have h1 : Tree.EvalC (gfbW S) .leaf gfbAxL 1 := Tree.EvalC.tleaf _ _ _
  have h2 : Tree.EvalC gfbAxL (gfbW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
  exact gfbSelf_run h1 h2

/-- The run of R1, with its exact cost. -/
theorem gfbAx_run_stem (S u : Tree) :
    Tree.EvalC (gfbAxOf S) (.stem u) (gfbAxOut S (.stem u))
      (gfbAbsCost (gfbB1 S) + Tree.Expr.overhead (Tree.Expr.abs (gfbB1 S)) + 1
        + (2 * gfbFstC u + 2 * gfbSndC u + 27 + Tree.Expr.overhead (gfbB1 S)) + 2) := by
  have h1 : Tree.EvalC (gfbAxS S) u (Tree.Expr.lam (Tree.Expr.ext gfbE0 u) (gfbB1 S))
      (gfbAbsCost (gfbB1 S) + Tree.Expr.overhead (Tree.Expr.abs (gfbB1 S))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 u) (gfbB1 S))
  have h2 : Tree.EvalC (gfbW S) (.stem u) (Tree.Expr.lam (Tree.Expr.ext gfbE0 u) (gfbB1 S))
      (gfbAbsCost (gfbB1 S) + Tree.Expr.overhead (Tree.Expr.abs (gfbB1 S)) + 1) :=
    Tree.EvalC.tstem h1
  have h3 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 u) (gfbB1 S)) (gfbW S)
      (gfbR1 S (gfbSelf (gfbW S)) (gfbFst u) (gfbSnd u))
      (2 * gfbFstC u + 2 * gfbSndC u + 27 + Tree.Expr.overhead (gfbB1 S)) :=
    Tree.Expr.lam_cost (gfbB1_ev S u (gfbW S))
  exact gfbSelf_run h2 h3

/-- The run of R2, with its exact cost. -/
theorem gfbAx_run_fork (S u v : Tree) :
    Tree.EvalC (gfbAxOf S) (.fork u v) (gfbAxOut S (.fork u v))
      (gfbAbsCost (Tree.Expr.abs gfbB2) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gfbB2))
        + (gfbAbsCost gfbB2 + Tree.Expr.overhead (Tree.Expr.abs gfbB2)) + 1
        + (gfbB2Cost u v + Tree.Expr.overhead gfbB2) + 2) := by
  have h1 : Tree.EvalC gfbAxF u (Tree.Expr.lam (Tree.Expr.ext gfbE0 u) (Tree.Expr.abs gfbB2))
      (gfbAbsCost (Tree.Expr.abs gfbB2) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gfbB2))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 u) (Tree.Expr.abs gfbB2))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 u) (Tree.Expr.abs gfbB2)) v
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) gfbB2)
      (gfbAbsCost gfbB2 + Tree.Expr.overhead (Tree.Expr.abs gfbB2)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) gfbB2)
  have h3 : Tree.EvalC (gfbW S) (.fork u v)
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) gfbB2)
      (gfbAbsCost (Tree.Expr.abs gfbB2) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gfbB2))
        + (gfbAbsCost gfbB2 + Tree.Expr.overhead (Tree.Expr.abs gfbB2)) + 1) :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 u) v) gfbB2) (gfbW S)
      (gfbAxOut S (.fork u v)) (gfbB2Cost u v + Tree.Expr.overhead gfbB2) :=
    Tree.Expr.lam_cost (gfbB2_ev u v (gfbW S))
  exact gfbSelf_run h3 h4

/-- **What the axiom-scheme tree answers, on every input.** -/
theorem gfbAx_eval (S Y : Tree) : Tree.Eval (gfbAxOf S) Y (gfbAxOut S Y) := by
  cases Y with
  | leaf => exact (gfbAx_run_leaf S).eval
  | stem u => exact (gfbAx_run_stem S u).eval
  | fork u v => exact (gfbAx_run_fork S u v).eval

/-! ## The axiom scheme of the system, and its soundness -/

/-- **The axiom scheme**, searching with `gpwSearchT`. -/
def gfbAx : Tree := gfbAxOf gpwSearchT

/-- **R1 is sound**: a box is true when the search tree answers `tt`. -/
theorem gfbR1_true (A kN φ : Tree) : gpwTrue A (gfbR1 gpwSearchT A kN φ) := by
  show gpwTrue A (gpwQ kN φ) → gpwTrue A (gpwEv gpwSearchT (.fork A (.fork kN φ)) Tree.tt)
  intro h
  show ∃ n, Tree.ap n gpwSearchT (.fork A (.fork kN φ)) = some Tree.tt
  exact Tree.eval_iff_ap.1 (gpwSearchT_tt.2 (gpwQ_true.1 h))

/-- **R2 is sound**: the S clause of evaluation. -/
theorem gfbR2_true (A x y z xz yz r : Tree) : gpwTrue A (gfbR2 x y z xz yz r) := by
  show gpwTrue A (gpwEv x z xz) → gpwTrue A (gpwEv y z yz) → gpwTrue A (gpwEv xz yz r) →
    gpwTrue A (gpwEv (.fork (.stem x) y) z r)
  intro h1 h2 h3
  have h1' : ∃ n, Tree.ap n x z = some xz := h1
  have h2' : ∃ n, Tree.ap n y z = some yz := h2
  have h3' : ∃ n, Tree.ap n xz yz = some r := h3
  obtain ⟨n1, e1⟩ := h1'
  obtain ⟨n2, e2⟩ := h2'
  obtain ⟨n3, e3⟩ := h3'
  show ∃ n, Tree.ap n (.fork (.stem x) y) z = some r
  exact Tree.eval_iff_ap.1 (Tree.Eval.s (Tree.ap_sound _ _ _ _ e1) (Tree.ap_sound _ _ _ _ e2)
    (Tree.ap_sound _ _ _ _ e3))

/-- **The two new rules are sound**: every output of `gfbAx` is true. -/
theorem gfbAx_true : GpwAxTrue gfbAx := by
  intro n Y s h
  have e := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (gfbAx_eval gpwSearchT Y)
  subst e
  cases Y with
  | leaf => exact fun x => x
  | stem u => exact gfbR1_true gfbAx (gfbFst u) (gfbSnd u)
  | fork u v =>
    exact gfbR2_true gfbAx (gfbFst u) (gfbSnd u) (gfbFst v) (gfbFst (gfbSnd v))
      (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v)))

/-- **Consistency**: with the two new rules the system still proves no `⊥`. -/
theorem gfbConsistent (n : Nat) : ¬ gpwPrv gfbAx n .leaf :=
  fun h => gpwSound_prv gfbAx_true h

/-- R1, run with fuel 421 (its exact step count, `gfbAx_run_stem` at a fork). -/
theorem gfbAx_R1_ap (kN φ : Tree) :
    Tree.ap 421 gfbAx (.stem (.fork kN φ)) = some (gfbR1 gpwSearchT gfbAx kN φ) := by
  have h := gfbAx_run_stem gpwSearchT (.fork kN φ)
  refine Tree.ap_mono_le ?_ h.ap
  simp only [gfbB1, gfbImpE, gfbQE, gfbEvE, gfbFstE, gfbSndE, gfbSelfE, gfbStemE, gpvMkF,
    gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead, gfbFstC, gfbSndC] <;> omega

/-- R2, run with fuel 2719 (its exact step count, `gfbAx_run_fork` at this input). -/
theorem gfbAx_R2_ap (x y z xz yz r : Tree) :
    Tree.ap 2719 gfbAx (.fork (.fork x y) (.fork z (.fork xz (.fork yz r))))
      = some (gfbR2 x y z xz yz r) := by
  have h := gfbAx_run_fork gpwSearchT (.fork x y) (.fork z (.fork xz (.fork yz r)))
  refine Tree.ap_mono_le ?_ h.ap
  simp only [gfbB2, gfbB2Cost, gfbImpE, gfbEvE, gfbFstE, gfbSndE, gfbSNodeE, gfbStemE, gpvMkF,
    gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead, gfbFstC, gfbSndC, gfbSnd] <;> omega

/-! ## FairBot -/

/-- FairBot's query builder's body, in `y` (the opponent) and `w` (the self):
`△ A (△ ⌜k⌝ ⌜y F ⇓ tt⌝)`, with `F = △ (△ (△ △ S)) (gfbSelf w)` rebuilt from `w`. -/
def gfbBF (S A : Tree) (k : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k))
    (gfbEvE (.var (some none)) (gpvMkF (.const (.stem (.fork .leaf S))) (gfbSelfE (.var none)))
      (.const Tree.tt)))

/-- `λy. λw.` the query. -/
def gfbV (S A : Tree) (k : Nat) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gfbBF S A k))
/-- The query builder, a fixed point. -/
def gfbQ (S A : Tree) (k : Nat) : Tree := gfbSelf (gfbV S A k)
/-- FairBot, for a search tree `S` and an axiom scheme `A`: the search after the query. -/
def gfbFOf (S A : Tree) (k : Nat) : Tree := gfbComp S (gfbQ S A k)
/-- The search's input: the scheme, the budget and the sentence. -/
def gfbQuery (A : Tree) (k : Nat) (φ : Tree) : Tree := .fork A (.fork (gpwN k) φ)

/-- **FairBot with budget `k`.** -/
def gfbF (k : Nat) : Tree := gfbFOf gpwSearchT gfbAx k

theorem gfbBF_ev (S A : Tree) (k : Nat) (Y W : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) W) (gfbBF S A k)
      (gfbQuery A k (gpwEv Y (gfbComp S (gfbSelf W)) Tree.tt)) 17 := by
  have hy : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) W) (.var (some none)) Y 0 :=
    Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) W) (.var none) W 0 :=
    Tree.Expr.EvC.var _
  exact gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gfbEvE_ev hy (gpvMkF_ev (Tree.Expr.EvC.const _) (gfbSelfE_ev hw)) (Tree.Expr.EvC.const _))))
    (by omega)

/-- The cost of the query builder. -/
def gfbNQ (S A : Tree) (k : Nat) : Nat :=
  gfbAbsCost (gfbBF S A k) + Tree.Expr.overhead (Tree.Expr.abs (gfbBF S A k))
    + (17 + Tree.Expr.overhead (gfbBF S A k)) + 2

/-- The query builder builds FairBot's query, naming FairBot. -/
theorem gfbQ_run (S A : Tree) (k : Nat) (Y : Tree) :
    Tree.EvalC (gfbQ S A k) Y (gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt)) (gfbNQ S A k) := by
  have h1 : Tree.EvalC (gfbV S A k) Y (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gfbBF S A k))
      (gfbAbsCost (gfbBF S A k) + Tree.Expr.overhead (Tree.Expr.abs (gfbBF S A k))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 Y) (gfbBF S A k))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gfbBF S A k)) (gfbV S A k)
      (gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt)) (17 + Tree.Expr.overhead (gfbBF S A k)) :=
    Tree.Expr.lam_cost (gfbBF_ev S A k Y (gfbV S A k))
  exact gfbSelf_run h1 h2

theorem gfbNQ_le (S A : Tree) (k : Nat) : gfbNQ S A k ≤ 220 := by
  simp only [gfbNQ, gfbBF, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost, Tree.Expr.abs,
    Tree.Expr.overhead] <;> omega

/-- FairBot answers what the search answers on its query. -/
theorem gfbF_eval_iff (k : Nat) (Y r : Tree) :
    Tree.Eval (gfbF k) Y r ↔ Tree.Eval gpwSearchT (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) r := by
  have hQ := (gfbQ_run gpwSearchT gfbAx k Y).eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

/-- **FairBot cooperates exactly when the opponent's cooperation is provable
within its budget.** -/
theorem gfbF_coop_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gfbF k) Y Tree.tt ↔ gpwPrv gfbAx k (gpwEv Y (gfbF k) Tree.tt) := by
  rw [gfbF_eval_iff]
  have h := gpwSearchT_tt (Ax := gfbAx) (kN := gpwN k) (s := gpwEv Y (gfbF k) Tree.tt)
  rw [gpwVal_N] at h
  exact h

/-- **And defects otherwise.** -/
theorem gfbF_defect_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gfbF k) Y Tree.ff ↔ ¬ gpwPrv gfbAx k (gpwEv Y (gfbF k) Tree.tt) := by
  rw [gfbF_eval_iff]
  have h := gpwSearchT_ff (Ax := gfbAx) (kN := gpwN k) (s := gpwEv Y (gfbF k) Tree.tt)
  rw [gpwVal_N] at h
  exact h

/-- FairBot always answers. -/
theorem gfbF_total (k : Nat) (Y : Tree) :
    Tree.Eval (gfbF k) Y Tree.tt ∨ Tree.Eval (gfbF k) Y Tree.ff := by
  by_cases h : gpwPrv gfbAx k (gpwEv Y (gfbF k) Tree.tt)
  · exact Or.inl ((gfbF_coop_iff k Y).2 h)
  · exact Or.inr ((gfbF_defect_iff k Y).2 h)

/-! ## Sizes -/

theorem gfbFOf_size (S A : Tree) (k : Nat) :
    (gfbFOf S A k).size = S.size + (gfbQ S A k).size + 4 := by
  simp only [gfbFOf, gfbComp, Tree.size]; omega

theorem gfbQ_size_ge (S A : Tree) (k : Nat) :
    2 * (A.size + (gpwN k).size + S.size) ≤ (gfbQ S A k).size := by
  simp only [gfbQ, gfbSelf, gfbV, gfbBF, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, Tree.size, Tree.tt] <;> omega

/-- The size of FairBot without its numeral: `|gfbF k| = gfbFc + 2 |⌜k⌝|`. -/
def gfbFc : Nat := (gfbF 0).size - 2 * (gpwN 0).size

/-- **FairBot's size** grows only through its numeral, which it writes twice. -/
theorem gfbF_size (k : Nat) : (gfbF k).size = gfbFc + 2 * (gpwN k).size := by
  unfold gfbFc
  simp only [gfbF, gfbFOf, gfbComp, gfbQ, gfbSelf, gfbV, gfbBF, gfbEvE, gfbSelfE, gfbStemE, gpvMkF,
    Tree.Expr.abs, Tree.Expr.lam, Tree.size, Tree.tt] <;> omega

/-! ## The defining fact, inside the system -/

/-- The constant of the defining fact's cost. -/
def gfbC0 : Nat := 3600

/-- **FairBot's defining fact, provable inside the system, cheaply**:
`□ₖ (Y (gfbF k) ⇓ tt) ⇒ (gfbF k) Y ⇓ tt` at cost `16 |gfbF k| + 12 |Y| + 3600`.
The proof runs `△ △ gpwSearchT` and the query builder on `Y`, takes the
search's answer from the box (R1) and assembles the S step (R2); it never runs
the search. -/
theorem gfbDef (k : Nat) (Y : Tree) :
    gpwPrv gfbAx (16 * (gfbF k).size + 12 * Y.size + gfbC0)
      (gpwImp (gpwBx k (gpwEv Y (gfbF k) Tree.tt)) (gpwEv (gfbF k) Y Tree.tt)) := by
  -- R1: the box gives the search's answer
  have PR1 : gpwPrv gfbAx (421 + (Tree.stem (.fork (gpwN k) (gpwEv Y (gfbF k) Tree.tt))).size + 12)
      (gpwImp (gpwBx k (gpwEv Y (gfbF k) Tree.tt))
        (gpwEv gpwSearchT (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) Tree.tt)) :=
    gpwPrv_ax (gfbAx_R1_ap (gpwN k) (gpwEv Y (gfbF k) Tree.tt))
  -- the two known sub-runs
  have PE1 : gpwPrv gfbAx (1 + (Tree.fork .leaf gpwSearchT).size + Y.size + 8)
      (gpwEv (.fork .leaf gpwSearchT) Y gpwSearchT) :=
    gpwPrv_run (Tree.EvalC.k gpwSearchT Y)
  have PE2 : gpwPrv gfbAx (gfbNQ gpwSearchT gfbAx k + (gfbQ gpwSearchT gfbAx k).size + Y.size + 8)
      (gpwEv (gfbQ gpwSearchT gfbAx k) Y (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt))) :=
    gpwPrv_run (gfbQ_run gpwSearchT gfbAx k Y)
  -- R2: the S step of FairBot's run
  have PR2 : gpwPrv gfbAx (2719 + (Tree.fork (.fork (.fork .leaf gpwSearchT) (gfbQ gpwSearchT gfbAx k))
        (.fork Y (.fork gpwSearchT (.fork (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt))
          Tree.tt)))).size + 12)
      (gpwImp (gpwEv (.fork .leaf gpwSearchT) Y gpwSearchT)
        (gpwImp (gpwEv (gfbQ gpwSearchT gfbAx k) Y (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)))
          (gpwImp (gpwEv gpwSearchT (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) Tree.tt)
            (gpwEv (gfbF k) Y Tree.tt)))) :=
    gpwPrv_ax (gfbAx_R2_ap (.fork .leaf gpwSearchT) (gfbQ gpwSearchT gfbAx k) Y gpwSearchT
      (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) Tree.tt)
  have M1 := gpwPrv_mp PR2 PE1
  have M2 := gpwPrv_mp M1 PE2
  have P5 := gpwSyl (gpwProp gfbAx) PR1 M2
  simp only [gpwProp] at P5
  have hF := gfbFOf_size gpwSearchT gfbAx k
  have hQ := gfbQ_size_ge gpwSearchT gfbAx k
  have hN := gfbNQ_le gpwSearchT gfbAx k
  have hF' : (gfbF k).size = gpwSearchT.size + (gfbQ gpwSearchT gfbAx k).size + 4 := hF
  refine gpwPrv_mono ?_ P5
  simp only [gfbC0, gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

end Gat
end TreeCalculus
