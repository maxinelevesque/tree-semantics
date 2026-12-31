/-
# The base system for PrudentBot: search reflection both ways, determinism, and FairBot over it

`GatFairBot` fixed the axiom-scheme parameter of the sized system of
`GatProvLobXSys` to a tree `gfbAx` with two rules, search reflection (R1) and
the S step of evaluation (R2). PrudentBot (`GatPrudentBot`) has to reason
about searches that answer `ff`, so here the parameter is a new tree, `gpbAx`,
with two more rules. The checker `gpwChk` is unchanged; the system `S₁` is
`gpwPrv gpbAx`. Its axioms (any output of `gpbAx` on any input) are:

* (R1, search reflection) on `△ (△ (△ kN φ))`: `□_kN φ ⇒ (gpwSearchT (△ gpbAx (△ kN φ)) ⇓ tt)`;
* (R2, the S step) on `△ (△ x y) (△ z (△ xz (△ yz r)))`:
  `x z ⇓ xz ⇒ y z ⇓ yz ⇒ xz yz ⇓ r ⇒ (△ (△ x) y) z ⇓ r`;
* (R3, converse search reflection) on `△ (△ kN φ)`:
  `(□_kN φ ⇒ ⊥) ⇒ (gpwSearchT (△ gpbAx (△ kN φ)) ⇓ ff)`;
* (R4, determinism) on `△ △ (△ f (△ x ψ))`: `f x ⇓ tt ⇒ f x ⇓ ff ⇒ ψ`;

and `⊥ ⇒ ⊥` on the other inputs. R1 and R3 mention `gpbAx` itself, through the
fixed point `gfbSelf` of `GatFairBot`.

**Soundness** (`gpbAx_true : GpwAxTrue gpbAx`). Each rule is true under
`gpwTrue gpbAx`, which reads a box as the system's own bounded provability:
R1 because the search tree finds every proof (`gpwSearchT_tt`), R3 because it
answers `ff` when there is none (`gpwSearchT_ff`), R2 by the S clause of
`Tree.Eval`, R4 because evaluation is deterministic and `tt ≠ ff`. None of
these uses the soundness of the system, so there is no circularity, and
`gpwSound` gives: everything `S₁` proves is true; `S₁` proves no `⊥`
(`gpbConsistent`). R3 is harmless: its premise `□ₖ φ ⇒ ⊥` is an
unprovability claim, which `S₁` cannot establish cheaply (bounded second
incompleteness, see `GatPrudentBotSys`).

**Runs, with fuel.** On each input shape the scheme's run is bounded:
1000 steps for R1, 40000 for R2, 20000 for R3 and R4 (`gpbRun1`, …,
`gpbRun4`), so each axiom instance has a proof of cost the input's size plus
that constant (`gpbAx_R1`, …, `gpbAx_R4`).

**Propositional and evaluation toolkit** (any scheme, costs in sizes):
weakening `gpbW_prv`, contextual modus ponens `gpbCMP`, syllogism `gpbSyl`,
suffixing `gpbSuf`, permutation `gpbPerm`, identity `gpbId`; and for `gpbAx`
the S step under a hypothesis (`gpbSH`: from `H ⇒ x z ⇓ xz`, `H ⇒ y z ⇓ yz`,
`H ⇒ xz yz ⇓ r`, conclude `H ⇒ (△ (△ x) y) z ⇓ r`) and with two hypotheses
(`gpbSH2`, giving `H₁ ⇒ H₂ ⇒ …`).

**FairBot over `S₁`** (`gpbFB j = gfbFOf gpwSearchT gpbAx j`, the construction of
`GatFairBot` with this scheme). Exactly (`gpbFB_coop_iff`, `gpbFB_defect_iff`):
`Eval (gpbFB j) Y tt ↔ gpwPrv gpbAx j (Y (gpbFB j) ⇓ tt)`, and `ff` otherwise. Its
defining facts are theorems of `S₁`, proved without running the search:

* `gpbFB_defC`: `□_j (Y F ⇓ tt) ⇒ F Y ⇓ tt` at cost `300 |F| + 300 |Y| + 200000`;
* `gpbFB_defD`: `(□_j (Y F ⇓ tt) ⇒ ⊥) ⇒ F Y ⇓ ff` at the same cost (by R3).

**Unexploitability, for every opponent** (`gpbF_unexploitable`, for the round-10
FairBot `gfbF k`; `gpbFB_unexploitable`, for `gpbFB j`): for every tree `Y` and every
budget, if FairBot cooperates with `Y` then `Y` cooperates with FairBot. FairBot
cooperates only on a proof that `Y` cooperates, and the system is sound. In
particular `Y` never gets cooperation while defecting (`gpbF_never_exploited`),
and FairBots of any two budgets never exploit each other (`gpbF_unexploitable_FF`).

* `gpbR3`, `gpbR4`, `gpbAxOf`, `gpbAx`, `gpbOut`, **`gpbAx_eval`**   the scheme and its outputs
* `gpbRun1` … `gpbRun4`, `gpbAx_R1` … `gpbAx_R4`   runs with fuel, axiom instances with costs
* `gpbR3_true`, `gpbR4_true`, **`gpbAx_true`**, `gpbConsistent`   soundness
* `gpbW_prv`, `gpbCMP`, `gpbSyl`, `gpbSuf`, `gpbPerm`, `gpbId`, `gpbRunH`, **`gpbSH`**, `gpbSH2`
* `gpbFB`, **`gpbFB_coop_iff`**, `gpbFB_defect_iff`, `gpbFB_total`, `gpbFB_size`
* **`gpbFB_defC`**, **`gpbFB_defD`**   FairBot's defining facts in `S₁`
* **`gpbF_unexploitable`**, `gpbF_never_exploited`, `gpbF_unexploitable_FF`,
  **`gpbFB_unexploitable`**   unexploitability for every opponent and every budget

Not proved here. The fuel constants are upper bounds checked by `omega`, not
exact step counts. `gpbAx` is a different scheme from the round-10 `gfbAx`, so
`gpbFB` and `gfbF` are different FairBots over different systems; nothing is
proved about games between bots of the two systems (the round-10 system has no
rule about `gpbAx`'s searches). The size of `gpbAx` is not computed. R4's
conclusion is arbitrary but its premises are the two specific answers `tt`
and `ff`; general determinism (`f x ⇓ v ⇒ f x ⇓ w ⇒ ψ` for `v ≠ w`) is not a
rule, since the scheme tree would have to decide tree inequality.
-/
import TreeCalculus.GatFairBotGames

namespace TreeCalculus
namespace Gat

/-! ## The two new rules and the scheme tree -/

/-- (R3) `(□_kN φ ⇒ ⊥) ⇒ (S (△ A (△ kN φ)) ⇓ ff)`. -/
def gpbR3 (S A kN φ : Tree) : Tree :=
  gpwImp (gpwImp (gpwQ kN φ) .leaf) (gpwEv S (.fork A (.fork kN φ)) Tree.ff)

/-- (R4) `f x ⇓ tt ⇒ f x ⇓ ff ⇒ ψ`. -/
def gpbR4 (f x ψ : Tree) : Tree :=
  gpwImp (gpwEv f x Tree.tt) (gpwImp (gpwEv f x Tree.ff) ψ)

/-- R2's output on `△ (△ x y) v`. -/
def gpbR2Out (x y v : Tree) : Tree :=
  gfbR2 x y (gfbFst v) (gfbFst (gfbSnd v)) (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v)))

theorem gpbFstC_le (t : Tree) : gfbFstC t ≤ 3 := by cases t <;> simp [gfbFstC]
theorem gpbSndC_le (t : Tree) : gfbSndC t ≤ 6 := by cases t <;> simp [gfbSndC]

/-- R3's body, in `p`, `q` (the input `△ (△ p q)`) and `w` (the self). -/
def gpbB3 (S : Tree) : Tree.Expr (Option (Option (Option Empty))) :=
  gfbImpE (gfbImpE (gfbQE (.var (some (some none))) (.var (some none))) (.const .leaf))
    (gfbEvE (.const S)
      (gpvMkF (gfbSelfE (.var none)) (gpvMkF (.var (some (some none))) (.var (some none))))
      (.const Tree.ff))

/-- R4's body, in `v` (the input `△ △ v`) and `w` (the self, unused). -/
def gpbB4 : Tree.Expr (Option (Option Empty)) :=
  gfbImpE (gfbEvE (gfbFstE (.var (some none))) (gfbFstE (gfbSndE (.var (some none)))) (.const Tree.tt))
    (gfbImpE
      (gfbEvE (gfbFstE (.var (some none))) (gfbFstE (gfbSndE (.var (some none)))) (.const Tree.ff))
      (gfbSndE (gfbSndE (.var (some none)))))

/-- R2's body, in `x`, `y`, `v` (the input `△ (△ x y) v`); it answers `K` of
the rule, which then discards the self. -/
def gpbB2 : Tree.Expr (Option (Option (Option Empty))) :=
  gpvMkF (.const .leaf)
   (gfbImpE
    (gfbEvE (.var (some (some none))) (gfbFstE (.var none)) (gfbFstE (gfbSndE (.var none))))
    (gfbImpE
      (gfbEvE (.var (some none)) (gfbFstE (.var none)) (gfbFstE (gfbSndE (gfbSndE (.var none)))))
      (gfbImpE
        (gfbEvE (gfbFstE (gfbSndE (.var none))) (gfbFstE (gfbSndE (gfbSndE (.var none))))
          (gfbSndE (gfbSndE (gfbSndE (.var none)))))
        (gfbEvE (gfbSNodeE (.var (some (some none))) (.var (some none))) (gfbFstE (.var none))
          (gfbSndE (gfbSndE (gfbSndE (.var none))))))))

/-- `λp. λq. λw.` R3. -/
def gpbB3T (S : Tree) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (Tree.Expr.abs (gpbB3 S)))
/-- `λv. λw.` R4. -/
def gpbB4T : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs gpbB4)
/-- `λx. λy. λv.` `K` R2. -/
def gpbB2T : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (Tree.Expr.abs gpbB2))
/-- The unused branch: `⊥ ⇒ ⊥` after three arguments. -/
def gpbJunk : Tree := .fork .leaf (.fork .leaf gfbAxL)
/-- Triage on the stem's payload: `△` (unused), `△ p` (R1), `△ p q` (R3). -/
def gpbS1 (S : Tree) : Tree := .fork (.fork gfbAxL (gfbAxS S)) (gpbB3T S)
/-- Triage on the fork's left part: `△` (R4), `△ t` (unused), `△ x y` (R2). -/
def gpbFT : Tree := .fork (.fork gpbB4T gpbJunk) gpbB2T
/-- Triage on the input, each branch waiting for the self. -/
def gpbW (S : Tree) : Tree := .fork (.fork gfbAxL (gpbS1 S)) gpbFT
/-- The axiom-scheme tree, for a search tree `S`. -/
def gpbAxOf (S : Tree) : Tree := gfbSelf (gpbW S)

/-- **The axiom scheme of the base system `S₁`**, searching with `gpwSearchT`. -/
def gpbAx : Tree := gpbAxOf gpwSearchT

/-- What `gpbAxOf S` answers, on every input. -/
def gpbOut (S : Tree) : Tree → Tree
  | .leaf => gpwImp .leaf .leaf
  | .stem .leaf => gpwImp .leaf .leaf
  | .stem (.stem p) => gfbR1 S (gpbAxOf S) (gfbFst p) (gfbSnd p)
  | .stem (.fork p q) => gpbR3 S (gpbAxOf S) p q
  | .fork .leaf v => gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))
  | .fork (.stem _) _ => gpwImp .leaf .leaf
  | .fork (.fork x y) v => gpbR2Out x y v

/-! ## The bodies and the runs -/

theorem gpbB3_ev (S p q W : Tree) : ∃ n, n ≤ 100 ∧
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) W) (gpbB3 S)
      (gpbR3 S (gfbSelf W) p q) n := by
  have hp : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) W)
      (.var (some (some none))) p 0 := Tree.Expr.EvC.var _
  have hq : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) W)
      (.var (some none)) q 0 := Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) W)
      (.var none) W 0 := Tree.Expr.EvC.var _
  have h := gfbImpE_ev (gfbImpE_ev (gfbQE_ev hp hq) (Tree.Expr.EvC.const .leaf))
    (gfbEvE_ev (Tree.Expr.EvC.const S) (gpvMkF_ev (gfbSelfE_ev hw) (gpvMkF_ev hp hq))
      (Tree.Expr.EvC.const Tree.ff))
  exact ⟨_, by omega, h⟩

theorem gpbB4_ev (v W : Tree) : ∃ n, n ≤ 200 ∧
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 v) W) gpbB4
      (gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))) n := by
  have hv : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 v) W) (.var (some none)) v 0 :=
    Tree.Expr.EvC.var _
  have h := gfbImpE_ev
    (gfbEvE_ev (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev hv)) (Tree.Expr.EvC.const Tree.tt))
    (gfbImpE_ev (gfbEvE_ev (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev hv)) (Tree.Expr.EvC.const Tree.ff))
      (gfbSndE_ev (gfbSndE_ev hv)))
  have a1 := gpbFstC_le v
  have a2 := gpbSndC_le v
  have a3 := gpbFstC_le (gfbSnd v)
  have a4 := gpbSndC_le (gfbSnd v)
  exact ⟨_, by omega, h⟩

theorem gpbB2_ev (x y v : Tree) : ∃ n, n ≤ 400 ∧
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) v) gpbB2
      (.fork .leaf (gpbR2Out x y v)) n := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) v)
      (.var (some (some none))) x 0 := Tree.Expr.EvC.var _
  have hy : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) v)
      (.var (some none)) y 0 := Tree.Expr.EvC.var _
  have hv : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) v)
      (.var none) v 0 := Tree.Expr.EvC.var _
  have h := gpvMkF_ev (Tree.Expr.EvC.const .leaf)
    (gfbImpE_ev
      (gfbEvE_ev hx (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev hv)))
      (gfbImpE_ev
        (gfbEvE_ev hy (gfbFstE_ev hv) (gfbFstE_ev (gfbSndE_ev (gfbSndE_ev hv))))
        (gfbImpE_ev
          (gfbEvE_ev (gfbFstE_ev (gfbSndE_ev hv)) (gfbFstE_ev (gfbSndE_ev (gfbSndE_ev hv)))
            (gfbSndE_ev (gfbSndE_ev (gfbSndE_ev hv))))
          (gfbEvE_ev (gfbSNodeE_ev hx hy) (gfbFstE_ev hv)
            (gfbSndE_ev (gfbSndE_ev (gfbSndE_ev hv)))))))
  have a1 := gpbFstC_le v
  have a2 := gpbSndC_le v
  have a3 := gpbFstC_le (gfbSnd v)
  have a4 := gpbSndC_le (gfbSnd v)
  have a5 := gpbFstC_le (gfbSnd (gfbSnd v))
  have a6 := gpbSndC_le (gfbSnd (gfbSnd v))
  exact ⟨_, by omega, h⟩

/-- The run of R1, within 1000 steps. -/
theorem gpbRun1 (S p : Tree) : ∃ n, n ≤ 1000 ∧
    Tree.EvalC (gpbAxOf S) (.stem (.stem p)) (gfbR1 S (gpbAxOf S) (gfbFst p) (gfbSnd p)) n := by
  have h1 : Tree.EvalC (gfbAxS S) p (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S))
      (gfbAbsCost (gfbB1 S) + Tree.Expr.overhead (Tree.Expr.abs (gfbB1 S))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 p) (gfbB1 S))
  have h2 : Tree.EvalC (gpbS1 S) (.stem p) (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) _ :=
    Tree.EvalC.tstem h1
  have h3 : Tree.EvalC (gpbW S) (.stem (.stem p))
      (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) _ :=
    Tree.EvalC.tstem h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) (gpbW S)
      (gfbR1 S (gfbSelf (gpbW S)) (gfbFst p) (gfbSnd p))
      (2 * gfbFstC p + 2 * gfbSndC p + 27 + Tree.Expr.overhead (gfbB1 S)) :=
    Tree.Expr.lam_cost (gfbB1_ev S p (gpbW S))
  have h5 := gfbSelf_run h3 h4
  refine ⟨_, ?_, h5⟩
  have := gpbFstC_le p
  have := gpbSndC_le p
  simp only [gfbB1, gfbImpE, gfbQE, gfbEvE, gfbFstE, gfbSndE, gfbSelfE, gfbStemE, gpvMkF,
    gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- The run of R3, within 20000 steps. -/
theorem gpbRun3 (S p q : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC (gpbAxOf S) (.stem (.fork p q)) (gpbR3 S (gpbAxOf S) p q) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB3_ev S p q (gpbW S)
  have h1 : Tree.EvalC (gpbB3T S) p
      (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (Tree.Expr.abs (gpbB3 S)))
      (gfbAbsCost (Tree.Expr.abs (gpbB3 S))
        + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs (gpbB3 S)))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 p) (Tree.Expr.abs (gpbB3 S)))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (Tree.Expr.abs (gpbB3 S))) q
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S))
      (gfbAbsCost (gpbB3 S) + Tree.Expr.overhead (Tree.Expr.abs (gpbB3 S))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S))
  have h3 : Tree.EvalC (gpbS1 S) (.fork p q)
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S)) _ :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (gpbW S) (.stem (.fork p q))
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S)) _ :=
    Tree.EvalC.tstem h3
  have h5 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S)) (gpbW S)
      (gpbR3 S (gfbSelf (gpbW S)) p q) (nb + Tree.Expr.overhead (gpbB3 S)) :=
    Tree.Expr.lam_cost hb
  have h6 := gfbSelf_run h4 h5
  refine ⟨_, ?_, h6⟩
  simp only [gpbB3, gfbImpE, gfbQE, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- The run of R4, within 20000 steps. -/
theorem gpbRun4 (S v : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC (gpbAxOf S) (.fork .leaf v)
      (gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB4_ev v (gpbW S)
  have h1 : Tree.EvalC gpbFT .leaf gpbB4T 1 := Tree.EvalC.tleaf _ _ _
  have h2 : Tree.EvalC gpbB4T v (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4)
      (gfbAbsCost gpbB4 + Tree.Expr.overhead (Tree.Expr.abs gpbB4)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 v) gpbB4)
  have h3 : Tree.EvalC (gpbW S) (.fork .leaf v) (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4) _ :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4) (gpbW S)
      (gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))) (nb + Tree.Expr.overhead gpbB4) :=
    Tree.Expr.lam_cost hb
  have h5 := gfbSelf_run h3 h4
  refine ⟨_, ?_, h5⟩
  simp only [gpbB4, gfbImpE, gfbEvE, gfbFstE, gfbSndE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- The run of R2, within 40000 steps. -/
theorem gpbRun2 (S x y v : Tree) : ∃ n, n ≤ 40000 ∧
    Tree.EvalC (gpbAxOf S) (.fork (.fork x y) v) (gpbR2Out x y v) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB2_ev x y v
  have h1 : Tree.EvalC gpbB2T x (Tree.Expr.lam (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2))
      (gfbAbsCost (Tree.Expr.abs gpbB2) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gpbB2))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2)) y
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2)
      (gfbAbsCost gpbB2 + Tree.Expr.overhead (Tree.Expr.abs gpbB2)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2)
  have h3 : Tree.EvalC gpbFT (.fork x y)
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2) _ :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2) v
      (.fork .leaf (gpbR2Out x y v)) (nb + Tree.Expr.overhead gpbB2) :=
    Tree.Expr.lam_cost hb
  have h5 : Tree.EvalC (gpbW S) (.fork (.fork x y) v) (.fork .leaf (gpbR2Out x y v)) _ :=
    Tree.EvalC.tfork h3 h4
  have h6 : Tree.EvalC (.fork .leaf (gpbR2Out x y v)) (gpbW S) (gpbR2Out x y v) 1 :=
    Tree.EvalC.k _ _
  have h7 := gfbSelf_run h5 h6
  refine ⟨_, ?_, h7⟩
  simp only [gpbB2, gfbImpE, gfbEvE, gfbFstE, gfbSndE, gfbSNodeE, gfbStemE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- **What the scheme tree answers, on every input.** -/
theorem gpbAx_eval (S Y : Tree) : Tree.Eval (gpbAxOf S) Y (gpbOut S Y) := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩
  · have h1 : Tree.EvalC (gpbW S) .leaf gfbAxL 1 := Tree.EvalC.tleaf _ _ _
    have h2 : Tree.EvalC gfbAxL (gpbW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
    exact (gfbSelf_run h1 h2).eval
  · have h0 : Tree.EvalC (gpbS1 S) .leaf gfbAxL 1 := Tree.EvalC.tleaf _ _ _
    have h1 : Tree.EvalC (gpbW S) (.stem .leaf) gfbAxL 2 := Tree.EvalC.tstem h0
    have h2 : Tree.EvalC gfbAxL (gpbW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
    exact (gfbSelf_run h1 h2).eval
  · obtain ⟨_, _, h⟩ := gpbRun1 S p
    exact h.eval
  · obtain ⟨_, _, h⟩ := gpbRun3 S p q
    exact h.eval
  · obtain ⟨_, _, h⟩ := gpbRun4 S v
    exact h.eval
  · have h1 : Tree.EvalC gpbJunk t (.fork .leaf gfbAxL) 1 := Tree.EvalC.k _ _
    have h2 : Tree.EvalC gpbFT (.stem t) (.fork .leaf gfbAxL) 2 := Tree.EvalC.tstem h1
    have h3 : Tree.EvalC (.fork .leaf gfbAxL) v gfbAxL 1 := Tree.EvalC.k _ _
    have h4 : Tree.EvalC (gpbW S) (.fork (.stem t) v) gfbAxL _ := Tree.EvalC.tfork h2 h3
    have h5 : Tree.EvalC gfbAxL (gpbW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
    exact (gfbSelf_run h4 h5).eval
  · obtain ⟨_, _, h⟩ := gpbRun2 S x y v
    exact h.eval

/-! ## Soundness -/

/-- **R3 is sound**: if there is no proof within the grade, the search answers `ff`. -/
theorem gpbR3_true (A kN φ : Tree) : gpwTrue A (gpbR3 gpwSearchT A kN φ) := by
  show (gpwTrue A (gpwQ kN φ) → gpwTrue A .leaf) →
    gpwTrue A (gpwEv gpwSearchT (.fork A (.fork kN φ)) Tree.ff)
  intro h
  have hn : ¬ gpwPrv A (gpwVal kN) φ := fun hp => h (gpwQ_true.2 hp)
  show ∃ n, Tree.ap n gpwSearchT (.fork A (.fork kN φ)) = some Tree.ff
  exact Tree.eval_iff_ap.1 (gpwSearchT_ff.2 hn)

/-- **R4 is sound**: a run does not answer both `tt` and `ff`. -/
theorem gpbR4_true (A f x ψ : Tree) : gpwTrue A (gpbR4 f x ψ) := by
  show (∃ n, Tree.ap n f x = some Tree.tt) → (∃ n, Tree.ap n f x = some Tree.ff) → gpwTrue A ψ
  rintro ⟨n, hn⟩ ⟨m, hm⟩
  have e := gpvAp_det hn hm
  simp [Tree.tt, Tree.ff] at e

/-- **The four rules are sound**: every output of `gpbAx` is true. -/
theorem gpbAx_true : GpwAxTrue gpbAx := by
  intro n Y s h
  have e := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (gpbAx_eval gpwSearchT Y)
  subst e
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩
  · exact fun x => x
  · exact fun x => x
  · exact gfbR1_true gpbAx (gfbFst p) (gfbSnd p)
  · exact gpbR3_true gpbAx p q
  · exact gpbR4_true gpbAx _ _ _
  · exact fun x => x
  · exact gfbR2_true gpbAx x y _ _ _ _

/-- **Consistency of `S₁`**: no `⊥`. -/
theorem gpbConsistent (n : Nat) : ¬ gpwPrv gpbAx n .leaf :=
  fun h => gpwSound_prv gpbAx_true h

/-! ## The axiom instances, with costs -/

theorem gpbAx_R1 (kN φ : Tree) :
    gpwPrv gpbAx (kN.size + φ.size + 1015) (gfbR1 gpwSearchT gpbAx kN φ) := by
  obtain ⟨n, hn, h⟩ := gpbRun1 gpwSearchT (.fork kN φ)
  have h' := gpwPrv_ax (Ax := gpbAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gpbAx_R3 (kN φ : Tree) :
    gpwPrv gpbAx (kN.size + φ.size + 20014) (gpbR3 gpwSearchT gpbAx kN φ) := by
  obtain ⟨n, hn, h⟩ := gpbRun3 gpwSearchT kN φ
  have h' := gpwPrv_ax (Ax := gpbAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gpbAx_R4 (f x ψ : Tree) :
    gpwPrv gpbAx (f.size + x.size + ψ.size + 20016) (gpbR4 f x ψ) := by
  obtain ⟨n, hn, h⟩ := gpbRun4 gpwSearchT (.fork f (.fork x ψ))
  have h' := gpwPrv_ax (Ax := gpbAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gpbAx_R2 (x y z xz yz r : Tree) :
    gpwPrv gpbAx (x.size + y.size + z.size + xz.size + yz.size + r.size + 40017)
      (gfbR2 x y z xz yz r) := by
  obtain ⟨n, hn, h⟩ := gpbRun2 gpwSearchT x y (.fork z (.fork xz (.fork yz r)))
  have h' := gpwPrv_ax (Ax := gpbAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

/-! ## A propositional toolkit, with costs -/

/-- Weakening: `X` gives `H ⇒ X`. -/
theorem gpbW_prv {Ax : Tree} {a : Nat} {X : Tree} (H : Tree) (h : gpwPrv Ax a X) :
    gpwPrv Ax (a + X.size + H.size + 8) (gpwImp H X) :=
  gpwPrv_mono (by omega) (gpwPrv_mp (gpwPrv_K Ax X H) h)

/-- Modus ponens under a hypothesis. -/
theorem gpbCMP {Ax : Tree} {a b : Nat} {H A R : Tree} (h1 : gpwPrv Ax a (gpwImp H (gpwImp A R)))
    (h2 : gpwPrv Ax b (gpwImp H A)) :
    gpwPrv Ax (a + b + H.size + A.size + R.size + 15) (gpwImp H R) := by
  have h := gpwSMP (gpwProp Ax) h1 h2
  simp only [gpwProp] at h
  exact gpwPrv_mono (by omega) h

/-- Hypothetical syllogism. -/
theorem gpbSyl {Ax : Tree} {a b : Nat} {φ ψ χ : Tree} (h1 : gpwPrv Ax a (gpwImp φ ψ))
    (h2 : gpwPrv Ax b (gpwImp ψ χ)) :
    gpwPrv Ax (a + b + 2 * φ.size + 2 * ψ.size + 2 * χ.size + 26) (gpwImp φ χ) := by
  have h := gpwSyl (gpwProp Ax) h1 h2
  simp only [gpwProp] at h
  exact gpwPrv_mono (by omega) h

/-- Suffixing: from `X ⇒ Y`, `(Y ⇒ Z) ⇒ (X ⇒ Z)`. -/
theorem gpbSuf {Ax : Tree} {a : Nat} {X Y : Tree} (Z : Tree) (h : gpwPrv Ax a (gpwImp X Y)) :
    gpwPrv Ax (a + 13 * X.size + 13 * Y.size + 13 * Z.size + 480)
      (gpwImp (gpwImp Y Z) (gpwImp X Z)) := by
  have h' := gpwSuf (gpwProp Ax) Z h
  simp only [gpwProp] at h'
  exact gpwPrv_mono (by omega) h'

/-- Permutation: from `A ⇒ (B ⇒ C)` and `B`, `A ⇒ C`. -/
theorem gpbPerm {Ax : Tree} {a b : Nat} {A B C : Tree} (h1 : gpwPrv Ax a (gpwImp A (gpwImp B C)))
    (h2 : gpwPrv Ax b B) :
    gpwPrv Ax (a + b + 2 * A.size + 2 * B.size + C.size + 23) (gpwImp A C) :=
  gpwPrv_mono (by omega) (gpbCMP h1 (gpbW_prv A h2))

/-- Identity: `X ⇒ X`. -/
theorem gpbId (Ax X : Tree) : gpwPrv Ax (10 * X.size + 30) (gpwImp X X) := by
  have h := gpbCMP (gpwPrv_K Ax X (gpwImp X X)) (gpwPrv_K Ax X X)
  exact gpwPrv_mono (by simp only [gpwImp, Tree.size]; omega) h

/-- A run, under a hypothesis. -/
theorem gpbRunH {f x v : Tree} {n : Nat} (H : Tree) (h : Tree.EvalC f x v n) :
    gpwPrv gpbAx (n + 2 * f.size + 2 * x.size + v.size + H.size + 21) (gpwImp H (gpwEv f x v)) := by
  have h1 := gpbW_prv H (gpwPrv_run (Ax := gpbAx) h)
  refine gpwPrv_mono ?_ h1
  simp only [gpwEv, Tree.size]
  omega

/-- **The S step under a hypothesis.** -/
theorem gpbSH {H x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gpwPrv gpbAx a (gpwImp H (gpwEv x z xz)))
    (h2 : gpwPrv gpbAx b (gpwImp H (gpwEv y z yz)))
    (h3 : gpwPrv gpbAx c (gpwImp H (gpwEv xz yz r))) :
    gpwPrv gpbAx (a + b + c + 4 * H.size
        + 12 * (x.size + y.size + z.size + xz.size + yz.size + r.size) + 41000)
      (gpwImp H (gpwEv (.fork (.stem x) y) z r)) := by
  have w := gpbW_prv H (gpbAx_R2 x y z xz yz r)
  have c1 := gpbCMP w h1
  have c2 := gpbCMP c1 h2
  have c3 := gpbCMP c2 h3
  refine gpwPrv_mono ?_ c3
  simp only [gfbR2, gpwImp, gpwEv, Tree.size]
  omega

/-- **The S step with two hypotheses**: the first premise under `H₁`, the
second proved, the third under `H₂`. -/
theorem gpbSH2 {H1 H2 x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gpwPrv gpbAx a (gpwImp H1 (gpwEv x z xz)))
    (h2 : gpwPrv gpbAx b (gpwEv y z yz))
    (h3 : gpwPrv gpbAx c (gpwImp H2 (gpwEv xz yz r))) :
    gpwPrv gpbAx (a + b + c + 30 * (H1.size + H2.size)
        + 60 * (x.size + y.size + z.size + xz.size + yz.size + r.size) + 42000)
      (gpwImp H1 (gpwImp H2 (gpwEv (.fork (.stem x) y) z r))) := by
  have w := gpbW_prv H1 (gpbAx_R2 x y z xz yz r)
  have c1 := gpbCMP w h1
  have c2 := gpbCMP c1 (gpbW_prv H1 h2)
  have s := gpbSuf (gpwEv (.fork (.stem x) y) z r) h3
  have t := gpbSyl c2 s
  refine gpwPrv_mono ?_ t
  simp only [gfbR2, gpwImp, gpwEv, Tree.size]
  omega

/-! ## FairBot over the base system -/

/-- **FairBot over `S₁`**, with budget `j`. -/
def gpbFB (j : Nat) : Tree := gfbFOf gpwSearchT gpbAx j

theorem gpbFB_eval_iff (j : Nat) (Y r : Tree) :
    Tree.Eval (gpbFB j) Y r ↔
      Tree.Eval gpwSearchT (gfbQuery gpbAx j (gpwEv Y (gpbFB j) Tree.tt)) r := by
  have hQ := (gfbQ_run gpwSearchT gpbAx j Y).eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

/-- **FairBot over `S₁` cooperates exactly when the opponent's cooperation is
provable in `S₁` within its budget.** -/
theorem gpbFB_coop_iff (j : Nat) (Y : Tree) :
    Tree.Eval (gpbFB j) Y Tree.tt ↔ gpwPrv gpbAx j (gpwEv Y (gpbFB j) Tree.tt) := by
  rw [gpbFB_eval_iff]
  have h := gpwSearchT_tt (Ax := gpbAx) (kN := gpwN j) (s := gpwEv Y (gpbFB j) Tree.tt)
  rw [gpwVal_N] at h
  exact h

theorem gpbFB_defect_iff (j : Nat) (Y : Tree) :
    Tree.Eval (gpbFB j) Y Tree.ff ↔ ¬ gpwPrv gpbAx j (gpwEv Y (gpbFB j) Tree.tt) := by
  rw [gpbFB_eval_iff]
  have h := gpwSearchT_ff (Ax := gpbAx) (kN := gpwN j) (s := gpwEv Y (gpbFB j) Tree.tt)
  rw [gpwVal_N] at h
  exact h

theorem gpbFB_total (j : Nat) (Y : Tree) :
    Tree.Eval (gpbFB j) Y Tree.tt ∨ Tree.Eval (gpbFB j) Y Tree.ff := by
  by_cases h : gpwPrv gpbAx j (gpwEv Y (gpbFB j) Tree.tt)
  · exact Or.inl ((gpbFB_coop_iff j Y).2 h)
  · exact Or.inr ((gpbFB_defect_iff j Y).2 h)

/-- The size of `gpbFB` without its numeral. -/
def gpbFBc : Nat := (gpbFB 0).size - 2 * (gpwN 0).size

theorem gpbFB_size (j : Nat) : (gpbFB j).size = gpbFBc + 2 * (gpwN j).size := by
  unfold gpbFBc
  simp only [gpbFB, gfbFOf, gfbComp, gfbQ, gfbSelf, gfbV, gfbBF, gfbEvE, gfbSelfE, gfbStemE, gpvMkF,
    Tree.Expr.abs, Tree.Expr.lam, Tree.size, Tree.tt] <;> omega

/-- The size facts `omega` needs about `gpbFB j`. -/
theorem gpbFB_parts (j : Nat) :
    (gpbFB j).size = gpwSearchT.size + (gfbQ gpwSearchT gpbAx j).size + 4 ∧
    2 * (gpbAx.size + (gpwN j).size + gpwSearchT.size) ≤ (gfbQ gpwSearchT gpbAx j).size :=
  ⟨gfbFOf_size gpwSearchT gpbAx j, gfbQ_size_ge gpwSearchT gpbAx j⟩

/-- **FairBot's cooperation clause, a theorem of `S₁`**:
`□_j (Y F ⇓ tt) ⇒ F Y ⇓ tt`, by R1 and R2, without running the search. -/
theorem gpbFB_defC (j : Nat) (Y : Tree) :
    gpwPrv gpbAx (300 * (gpbFB j).size + 300 * Y.size + 200000)
      (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) (gpwEv (gpbFB j) Y Tree.tt)) := by
  have e1 := gpbRunH (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) (Tree.EvalC.k gpwSearchT Y)
  have e2 : gpwPrv gpbAx _ (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt))
      (gpwEv (gfbQ gpwSearchT gpbAx j) Y (gfbQuery gpbAx j (gpwEv Y (gpbFB j) Tree.tt)))) :=
    gpbRunH _ (gfbQ_run gpwSearchT gpbAx j Y)
  have e3 : gpwPrv gpbAx _ (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv Y (gpbFB j) Tree.tt)) Tree.tt)) :=
    gpbAx_R1 (gpwN j) (gpwEv Y (gpbFB j) Tree.tt)
  have h := gpbSH e1 e2 e3
  have hN := gfbNQ_le gpwSearchT gpbAx j
  obtain ⟨hF, hQ⟩ := gpbFB_parts j
  have hFF : (gfbFOf gpwSearchT gpbAx j).size = (gpbFB j).size := rfl
  refine gpwPrv_mono ?_ h
  simp only [gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

/-- **FairBot's defection clause, a theorem of `S₁`**:
`(□_j (Y F ⇓ tt) ⇒ ⊥) ⇒ F Y ⇓ ff`, by R3 and R2. -/
theorem gpbFB_defD (j : Nat) (Y : Tree) :
    gpwPrv gpbAx (300 * (gpbFB j).size + 300 * Y.size + 200000)
      (gpwImp (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) .leaf) (gpwEv (gpbFB j) Y Tree.ff)) := by
  have e1 := gpbRunH (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) .leaf) (Tree.EvalC.k gpwSearchT Y)
  have e2 : gpwPrv gpbAx _ (gpwImp (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) .leaf)
      (gpwEv (gfbQ gpwSearchT gpbAx j) Y (gfbQuery gpbAx j (gpwEv Y (gpbFB j) Tree.tt)))) :=
    gpbRunH _ (gfbQ_run gpwSearchT gpbAx j Y)
  have e3 : gpwPrv gpbAx _ (gpwImp (gpwImp (gpwBx j (gpwEv Y (gpbFB j) Tree.tt)) .leaf)
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv Y (gpbFB j) Tree.tt)) Tree.ff)) :=
    gpbAx_R3 (gpwN j) (gpwEv Y (gpbFB j) Tree.tt)
  have h := gpbSH e1 e2 e3
  have hN := gfbNQ_le gpwSearchT gpbAx j
  obtain ⟨hF, hQ⟩ := gpbFB_parts j
  have hFF : (gfbFOf gpwSearchT gpbAx j).size = (gpbFB j).size := rfl
  refine gpwPrv_mono ?_ h
  simp only [gfbQuery, gpwBx, gpwQ, gpwBox, gpwImp, gpwEv, Tree.size, Tree.tt, Tree.ff]
  omega

/-! ## Unexploitability, for every opponent -/

/-- **The round-10 FairBot is unexploitable, for every opponent and every
budget**: if `gfbF k` cooperates with `Y`, then `Y` cooperates with `gfbF k`. -/
theorem gpbF_unexploitable (k : Nat) (Y : Tree) (h : Tree.Eval (gfbF k) Y Tree.tt) :
    Tree.Eval Y (gfbF k) Tree.tt := by
  have hp := (gfbF_coop_iff k Y).1 h
  have ht : ∃ m, Tree.ap m Y (gfbF k) = some Tree.tt := gpwSound_prv gfbAx_true hp
  exact Tree.eval_iff_ap.2 ht

/-- An opponent that gets the round-10 FairBot's cooperation answers `tt` and
nothing else: it never defects (or answers anything else) while FairBot cooperates. -/
theorem gpbF_never_exploited (k : Nat) (Y r : Tree) (h : Tree.Eval (gfbF k) Y Tree.tt)
    (hr : Tree.Eval Y (gfbF k) r) : r = Tree.tt :=
  Tree.Eval.det hr (gpbF_unexploitable k Y h)

/-- In particular FairBots with any two budgets never exploit each other. -/
theorem gpbF_unexploitable_FF (k l : Nat) (h : Tree.Eval (gfbF k) (gfbF l) Tree.tt) :
    Tree.Eval (gfbF l) (gfbF k) Tree.tt :=
  gpbF_unexploitable k (gfbF l) h

/-- **FairBot over `S₁` is unexploitable, for every opponent and every budget.** -/
theorem gpbFB_unexploitable (j : Nat) (Y : Tree) (h : Tree.Eval (gpbFB j) Y Tree.tt) :
    Tree.Eval Y (gpbFB j) Tree.tt := by
  have hp := (gpbFB_coop_iff j Y).1 h
  have ht : ∃ m, Tree.ap m Y (gpbFB j) = some Tree.tt := gpwSound_prv gpbAx_true hp
  exact Tree.eval_iff_ap.2 ht

end Gat
end TreeCalculus
