/-
# A sound extension with priced self-reflection: bounded consistency at linear cost

Pudlák (1986) showed that a sufficiently strong theory proves its own
finitistic consistency `Con_T(n)` with proofs of size polynomial in `n`. Here
is the analogue for the tree-checker systems of `GatProvLobXSys`, with one
new rule, and with matching upper and lower bounds.

**The system `S₁⁺ = gpwPrv gbkAx`.** The checker `gpwChk` is unchanged; only the
axiom-scheme tree changes. `gbkAx` emits the four rules of the base scheme
`gpbAx` (R1–R4 of `GatPrudentBotAx`), now about *itself* (R1 and R3 mention its
own searches), and a fifth rule on inputs `△ (△ kN) (△ φ w)`:

  (R5, priced reflection)   `gbkGT (△ kN w) ⇓ tt ⇒ □_kN φ ⇒ φ`,

where `gbkGT` is the guard of `GatBoundConGuard`, which answers `tt` only if
`val kN ≤ |w|`. The box is the system's own bounded provability (`gpwTrue gbkAx`
reads it so). The witness `w` is part of the axiom's input, so every proof
that uses an instance of R5 at grade `k` with a true guard pays more than
`k`: **reflection over proofs of cost at most `k` costs more than `k`.**

**Soundness** (`gbkSound_lt`, `gbkSound`, `gbkConsistent`), by strong induction on
the cost of proofs, not from a truth hypothesis on the scheme (R5's outputs
are not true without the system's soundness): every proof of cost `c`
proves a true sentence, because an R5 instance in it costs `c' ≤ c` with
`c' > |w| ≥ val kN`, so the proofs its box quantifies over are cheaper than
`c`, and true by induction. R1–R4 are true outright, as for `gpbAx`.

**Short proofs of bounded consistency and reflection** (`gbkRefl`, `gbkCon_prv`):
for every sentence `φ` and grade `k`,

  `S₁⁺ ⊢ □ₖ φ ⇒ φ`   at cost `|φ| + 8510 k + 2 B k + gbkGT.size + 22301`,

by the R5 instance with the witness `gbkWit ⌜k⌝` (`|w| ≤ 4k + 1`) and a run of
the guard (`≤ 8400 k + 2118` steps); with `φ = ⊥`, `Con_K` (the sentence
`gpbCon K = □_K ⊥ ⇒ ⊥`, read in `S₁⁺`) costs `8510 K + 2 B K + gbkGT.size + 22302`.
Here `gbkGT.size = 16742` (`gbkGT_size`, by the kernel).

**Optimal up to a constant factor** (`gbkCon_lower`, `gbkCon_theta`): by bounded
Löb (`gpwTreeLob`, which holds for every scheme), `S₁⁺` has no proof of `Con_K` of
cost `m` with `2m + 1800 B K + 3193700 ≤ K`, so `Con_K` costs at least about
`K / 2`. And the price of the rule cannot be lowered much: in any consistent
system of this shape (any scheme tree), `Con_K` has no proof below that bound
(`gbkAnyCon_lower`), so a reflection rule priced at less than half its grade
(minus `O(log k)`) would make the system inconsistent. The bounds differ by
the constant factor `≈ 17020`.

**Not cheating.** R5 does not postulate `Con_K`: it is one uniform rule (one
branch of one scheme tree), for all sentences and all grades; it is sound by
a theorem (strong induction on cost), not by fiat; the system is still the
tree checker `gpwChk` with a scheme that is a tree (so `gpwSearchT`, `gpwCT` and
bounded Löb apply to it unchanged); and its proofs of `Con_K` are as long as
Löb forces, up to a constant.

* `gbkR5`, `gbkB5`, `gbkB5T`, `gbkFT`, `gbkW`, `gbkAxOf`, **`gbkAx`**, `gbkOut`   the scheme
* `gbkB5_ev`, `gbkRun1` … `gbkRun5`, **`gbkAx_eval`**   its runs, on every input
* `gbkOut_true`, **`gbkSound_lt`**, **`gbkSound`**, **`gbkConsistent`**   soundness by strong induction
* `gbkAx_R1` … `gbkAx_R5`, `gbkGuard_prv`   the axiom instances, with costs
* **`gbkRefl`**, **`gbkCon_prv`**, **`gbkCon_lower`**, **`gbkCon_theta`**, `gbkRefl_lower`,
  **`gbkAnyCon_lower`**   the cost of self-trust, both ways

**Related work and measures.** Pudlák (1986, Thm 5.4–5.5; Handbook of Proof
Theory ch. VIII §6, 1998) proves short self-consistency proofs for finitely
axiomatized sequential theories, using partial truth definitions `Sat_n` of
growing quantifier complexity; Friedman (1979) and Pudlák (1986 Thm 3.1, 1987)
give lower bounds `n^ε` and `n / log² n`. Pudlák's Problem 2 conjectures that
no consistent finite theory containing `Q` has polynomial proofs of its own `Con(n)` with
formulas of bounded complexity. `S₁⁺` does not bear on that conjecture: it
contains no arithmetic, and R5 is a reflection schema indexed by the grade,
`Sat_n` in disguise, made primitive and paid for, not derived. The usual
quantifier-free pattern, a stronger system proving a weaker one's reflection
uniformly (Cook 1975, PV and Extended Frege), is not what is done here either:
`S₁⁺` reflects its own box. Related: Willard (2001, self-verifying systems),
Critch (2019, bounded Löb), Duclaux et al. (bot floors reduced to bounded
consistency). Measures: cost is the size of the proof tree; grades are binary
numerals of size `B k = O(log k)`; "linear in `K`" is in the value of `K`, as in
Pudlák's `n` (whose numerals are dyadic).

Not proved here. This is not Pudlák's theorem: Pudlák derives the short
proofs inside a fixed theory from partial truth definitions; here reflection
is a primitive rule, priced at its grade, and what is proved is that the
price makes it sound and that no price `m` with
`2m + 1800 B K + 3193700 ≤ K` (roughly, below half the grade) can. `S₁⁺` is not
a superset of `S₁`: its R1 and R3 are about its own searches, and `S₁`'s R1
(`□ₖ φ ⇒` the `S₁`-search finds a proof) is false when read with `S₁⁺`'s box, so
`S₁`-proofs do not transfer verbatim (see `GatBoundConBot`). The constants are
those the proofs give, not optimal.
-/
import TreeCalculus.GatBoundConGuard
import TreeCalculus.GatPrudentBotSys

namespace TreeCalculus
namespace Gat

/-- The size of the guard tree, by the kernel. -/
theorem gbkGT_size : gbkGT.size = 16742 := by decide +kernel

/-! ## The scheme -/

/-- (R5, priced reflection) `gbkGT (△ kN w) ⇓ tt ⇒ □_kN φ ⇒ φ`. -/
def gbkR5 (kN φ w : Tree) : Tree :=
  gpwImp (gpwEv gbkGT (.fork kN w) Tree.tt) (gpwImp (gpwQ kN φ) φ)

/-- R5's body, in `t` (the grade), `v` (`△ φ w`) and the self (unused). -/
def gbkB5 : Tree.Expr (Option (Option (Option Empty))) :=
  gfbImpE
    (gfbEvE (.const gbkGT) (gpvMkF (.var (some (some none))) (gfbSndE (.var (some none))))
      (.const Tree.tt))
    (gfbImpE (gfbQE (.var (some (some none))) (gfbFstE (.var (some none))))
      (gfbFstE (.var (some none))))

/-- `λt. λv. λw.` R5. -/
def gbkB5T : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (Tree.Expr.abs gbkB5))
/-- Triage on the fork's left part: `△` (R4), `△ t` (R5), `△ x y` (R2). -/
def gbkFT : Tree := .fork (.fork gpbB4T gbkB5T) gpbB2T
/-- Triage on the input, each branch waiting for the self. -/
def gbkW (S : Tree) : Tree := .fork (.fork gfbAxL (gpbS1 S)) gbkFT
/-- The axiom-scheme tree, for a search tree `S`. -/
def gbkAxOf (S : Tree) : Tree := gfbSelf (gbkW S)

/-- **The axiom scheme of `S₁⁺`**: R1–R4 about itself, and priced reflection R5. -/
def gbkAx : Tree := gbkAxOf gpwSearchT

/-- What `gbkAxOf S` answers, on every input. -/
def gbkOut (S : Tree) : Tree → Tree
  | .leaf => gpwImp .leaf .leaf
  | .stem .leaf => gpwImp .leaf .leaf
  | .stem (.stem p) => gfbR1 S (gbkAxOf S) (gfbFst p) (gfbSnd p)
  | .stem (.fork p q) => gpbR3 S (gbkAxOf S) p q
  | .fork .leaf v => gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))
  | .fork (.stem t) v => gbkR5 t (gfbFst v) (gfbSnd v)
  | .fork (.fork x y) v => gpbR2Out x y v

/-! ## The runs -/

theorem gbkB5_ev (t v W : Tree) : ∃ n, n ≤ 100 ∧
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) W) gbkB5
      (gbkR5 t (gfbFst v) (gfbSnd v)) n := by
  have ht : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) W)
      (.var (some (some none))) t 0 := Tree.Expr.EvC.var _
  have hv : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) W)
      (.var (some none)) v 0 := Tree.Expr.EvC.var _
  have h := gfbImpE_ev
    (gfbEvE_ev (Tree.Expr.EvC.const gbkGT) (gpvMkF_ev ht (gfbSndE_ev hv))
      (Tree.Expr.EvC.const Tree.tt))
    (gfbImpE_ev (gfbQE_ev ht (gfbFstE_ev hv)) (gfbFstE_ev hv))
  have a1 := gpbFstC_le v
  have a2 := gpbSndC_le v
  exact ⟨_, by omega, h⟩

theorem gbkRun1 (S p : Tree) : ∃ n, n ≤ 1000 ∧
    Tree.EvalC (gbkAxOf S) (.stem (.stem p)) (gfbR1 S (gbkAxOf S) (gfbFst p) (gfbSnd p)) n := by
  have h1 : Tree.EvalC (gfbAxS S) p (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S))
      (gfbAbsCost (gfbB1 S) + Tree.Expr.overhead (Tree.Expr.abs (gfbB1 S))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 p) (gfbB1 S))
  have h2 : Tree.EvalC (gpbS1 S) (.stem p) (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) _ :=
    Tree.EvalC.tstem h1
  have h3 : Tree.EvalC (gbkW S) (.stem (.stem p))
      (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) _ :=
    Tree.EvalC.tstem h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 p) (gfbB1 S)) (gbkW S)
      (gfbR1 S (gfbSelf (gbkW S)) (gfbFst p) (gfbSnd p))
      (2 * gfbFstC p + 2 * gfbSndC p + 27 + Tree.Expr.overhead (gfbB1 S)) :=
    Tree.Expr.lam_cost (gfbB1_ev S p (gbkW S))
  have h5 := gfbSelf_run h3 h4
  refine ⟨_, ?_, h5⟩
  have := gpbFstC_le p
  have := gpbSndC_le p
  simp only [gfbB1, gfbImpE, gfbQE, gfbEvE, gfbFstE, gfbSndE, gfbSelfE, gfbStemE, gpvMkF,
    gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead]
  omega

theorem gbkRun3 (S p q : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC (gbkAxOf S) (.stem (.fork p q)) (gpbR3 S (gbkAxOf S) p q) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB3_ev S p q (gbkW S)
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
  have h4 : Tree.EvalC (gbkW S) (.stem (.fork p q))
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S)) _ :=
    Tree.EvalC.tstem h3
  have h5 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 p) q) (gpbB3 S)) (gbkW S)
      (gpbR3 S (gfbSelf (gbkW S)) p q) (nb + Tree.Expr.overhead (gpbB3 S)) :=
    Tree.Expr.lam_cost hb
  have h6 := gfbSelf_run h4 h5
  refine ⟨_, ?_, h6⟩
  simp only [gpbB3, gfbImpE, gfbQE, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

theorem gbkRun4 (S v : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC (gbkAxOf S) (.fork .leaf v)
      (gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB4_ev v (gbkW S)
  have h1 : Tree.EvalC gbkFT .leaf gpbB4T 1 := Tree.EvalC.tleaf _ _ _
  have h2 : Tree.EvalC gpbB4T v (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4)
      (gfbAbsCost gpbB4 + Tree.Expr.overhead (Tree.Expr.abs gpbB4)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 v) gpbB4)
  have h3 : Tree.EvalC (gbkW S) (.fork .leaf v) (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4) _ :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 v) gpbB4) (gbkW S)
      (gpbR4 (gfbFst v) (gfbFst (gfbSnd v)) (gfbSnd (gfbSnd v))) (nb + Tree.Expr.overhead gpbB4) :=
    Tree.Expr.lam_cost hb
  have h5 := gfbSelf_run h3 h4
  refine ⟨_, ?_, h5⟩
  simp only [gpbB4, gfbImpE, gfbEvE, gfbFstE, gfbSndE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

theorem gbkRun2 (S x y v : Tree) : ∃ n, n ≤ 40000 ∧
    Tree.EvalC (gbkAxOf S) (.fork (.fork x y) v) (gpbR2Out x y v) n := by
  obtain ⟨nb, hnb, hb⟩ := gpbB2_ev x y v
  have h1 : Tree.EvalC gpbB2T x (Tree.Expr.lam (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2))
      (gfbAbsCost (Tree.Expr.abs gpbB2) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gpbB2))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 x) (Tree.Expr.abs gpbB2)) y
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2)
      (gfbAbsCost gpbB2 + Tree.Expr.overhead (Tree.Expr.abs gpbB2)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2)
  have h3 : Tree.EvalC gbkFT (.fork x y)
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2) _ :=
    Tree.EvalC.tfork h1 h2
  have h4 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 x) y) gpbB2) v
      (.fork .leaf (gpbR2Out x y v)) (nb + Tree.Expr.overhead gpbB2) :=
    Tree.Expr.lam_cost hb
  have h5 : Tree.EvalC (gbkW S) (.fork (.fork x y) v) (.fork .leaf (gpbR2Out x y v)) _ :=
    Tree.EvalC.tfork h3 h4
  have h6 : Tree.EvalC (.fork .leaf (gpbR2Out x y v)) (gbkW S) (gpbR2Out x y v) 1 :=
    Tree.EvalC.k _ _
  have h7 := gfbSelf_run h5 h6
  refine ⟨_, ?_, h7⟩
  simp only [gpbB2, gfbImpE, gfbEvE, gfbFstE, gfbSndE, gfbSNodeE, gfbStemE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- The run of R5, within 20000 steps. -/
theorem gbkRun5 (S t v : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC (gbkAxOf S) (.fork (.stem t) v) (gbkR5 t (gfbFst v) (gfbSnd v)) n := by
  obtain ⟨nb, hnb, hb⟩ := gbkB5_ev t v (gbkW S)
  have h1 : Tree.EvalC gbkB5T t (Tree.Expr.lam (Tree.Expr.ext gfbE0 t) (Tree.Expr.abs gbkB5))
      (gfbAbsCost (Tree.Expr.abs gbkB5) + Tree.Expr.overhead (Tree.Expr.abs (Tree.Expr.abs gbkB5))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 t) (Tree.Expr.abs gbkB5))
  have h2 : Tree.EvalC gbkFT (.stem t) (Tree.Expr.lam (Tree.Expr.ext gfbE0 t) (Tree.Expr.abs gbkB5)) _ :=
    Tree.EvalC.tstem h1
  have h3 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 t) (Tree.Expr.abs gbkB5)) v
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) gbkB5)
      (gfbAbsCost gbkB5 + Tree.Expr.overhead (Tree.Expr.abs gbkB5)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) gbkB5)
  have h4 : Tree.EvalC (gbkW S) (.fork (.stem t) v)
      (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) gbkB5) _ :=
    Tree.EvalC.tfork h2 h3
  have h5 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) gbkB5) (gbkW S)
      (gbkR5 t (gfbFst v) (gfbSnd v)) (nb + Tree.Expr.overhead gbkB5) :=
    Tree.Expr.lam_cost hb
  have h6 := gfbSelf_run h4 h5
  refine ⟨_, ?_, h6⟩
  simp only [gbkB5, gfbImpE, gfbQE, gfbEvE, gfbFstE, gfbSndE, gpvMkF, gfbAbsCost,
    Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- **What the scheme tree answers, on every input.** -/
theorem gbkAx_eval (S Y : Tree) : Tree.Eval (gbkAxOf S) Y (gbkOut S Y) := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩
  · have h1 : Tree.EvalC (gbkW S) .leaf gfbAxL 1 := Tree.EvalC.tleaf _ _ _
    have h2 : Tree.EvalC gfbAxL (gbkW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
    exact (gfbSelf_run h1 h2).eval
  · have h0 : Tree.EvalC (gpbS1 S) .leaf gfbAxL 1 := Tree.EvalC.tleaf _ _ _
    have h1 : Tree.EvalC (gbkW S) (.stem .leaf) gfbAxL 2 := Tree.EvalC.tstem h0
    have h2 : Tree.EvalC gfbAxL (gbkW S) (gpwImp .leaf .leaf) 1 := Tree.EvalC.k _ _
    exact (gfbSelf_run h1 h2).eval
  · obtain ⟨_, _, h⟩ := gbkRun1 S p
    exact h.eval
  · obtain ⟨_, _, h⟩ := gbkRun3 S p q
    exact h.eval
  · obtain ⟨_, _, h⟩ := gbkRun4 S v
    exact h.eval
  · obtain ⟨_, _, h⟩ := gbkRun5 S t v
    exact h.eval
  · obtain ⟨_, _, h⟩ := gbkRun2 S x y v
    exact h.eval

/-! ## Soundness, by strong induction on cost -/

theorem gbkSnd_size (v : Tree) : (gfbSnd v).size ≤ v.size := by
  cases v <;> simp only [gfbSnd, Tree.size] <;> omega

/-- **Every output of the scheme is true, given soundness below the size of
its input.** R1–R4 need nothing; R5 needs every sentence provable within
`|Y|` to be true, since its true guard makes the grade at most `|w| < |Y|`. -/
theorem gbkOut_true (Y : Tree) (hY : ∀ φ, gpwPrv gbkAx Y.size φ → gpwTrue gbkAx φ) :
    gpwTrue gbkAx (gbkOut gpwSearchT Y) := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩
  · exact fun x => x
  · exact fun x => x
  · exact gfbR1_true gbkAx (gfbFst p) (gfbSnd p)
  · exact gpbR3_true gbkAx p q
  · exact gpbR4_true gbkAx _ _ _
  · show gpwTrue gbkAx (gpwEv gbkGT (.fork t (gfbSnd v)) Tree.tt) →
      gpwTrue gbkAx (gpwQ t (gfbFst v)) → gpwTrue gbkAx (gfbFst v)
    intro hg hb
    have hg' : ∃ n, Tree.ap n gbkGT (.fork t (gfbSnd v)) = some Tree.tt := hg
    obtain ⟨n, hn⟩ := hg'
    have hle := gbkGT_tt (Tree.ap_sound _ _ _ _ hn)
    have hp := gpwQ_true.1 hb
    apply hY
    refine gpwPrv_mono ?_ hp
    have := gbkSnd_size v
    simp only [Tree.size]
    omega
  · exact gfbR2_true gbkAx x y _ _ _ _

/-- **Soundness below a cost**: every proof of cost at most `N` proves a true
sentence, by strong induction on `N`. -/
theorem gbkSound_lt (N : Nat) : ∀ {t s : Tree} {c : Nat},
    GpwChkR gbkAx .leaf t s c → c ≤ N → gpwTrue gbkAx s := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    have key : ∀ {ctx t s : Tree} {c : Nat}, GpwChkR gbkAx ctx t s c → ctx = .leaf → c ≤ N →
        gpwTrue gbkAx s := by
      intro ctx t s c h
      induction h with
      | k => intro _ _; exact fun a _ => a
      | s => intro _ _; exact fun h1 h2 h3 => h1 h3 (h2 h3)
      | mp _ _ ih1 ih2 => intro e hc; exact (ih1 e (by omega)) (ih2 e (by omega))
      | run hv => intro _ _; exact ⟨_, hv⟩
      | nec hp hle _ =>
        intro e _
        subst e
        exact gpwQ_true.2 ⟨_, _, hp, hle⟩
      | bc h1 h2 =>
        intro _ _
        rintro ⟨n', c', h3, h4⟩
        have e := gpvAp_det h3 h1
        subst e
        exact ⟨_, _, h2, h4⟩
      | tmpl hT hle _ =>
        intro _ _
        exact gpwChain_true _ _ (fun hc => gpwQ_true.2 (gpwPrv_mono hle (gpwFill hT hc)))
      | hyp he => intro e; subst e; simp [gpwNth] at he
      | @ax ctx n Y s hs =>
        intro _ hc
        have e := Tree.Eval.det (Tree.ap_sound _ _ _ _ hs) (gbkAx_eval gpwSearchT Y)
        subst e
        apply gbkOut_true Y
        rintro φ ⟨t', c', h', hc'⟩
        exact ih Y.size (by omega) h' hc'
    intro t s c h hc
    exact key h rfl hc

/-- **`S₁⁺` is sound.** -/
theorem gbkSound {n : Nat} {s : Tree} : gpwPrv gbkAx n s → gpwTrue gbkAx s
  | ⟨_, c, h, _⟩ => gbkSound_lt c h (Nat.le_refl c)

/-- **`S₁⁺` is consistent.** -/
theorem gbkConsistent (n : Nat) : ¬ gpwPrv gbkAx n .leaf :=
  fun h => gbkSound h

/-! ## The axiom instances, with costs -/

theorem gbkAx_R1 (kN φ : Tree) :
    gpwPrv gbkAx (kN.size + φ.size + 1015) (gfbR1 gpwSearchT gbkAx kN φ) := by
  obtain ⟨n, hn, h⟩ := gbkRun1 gpwSearchT (.fork kN φ)
  have h' := gpwPrv_ax (Ax := gbkAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gbkAx_R3 (kN φ : Tree) :
    gpwPrv gbkAx (kN.size + φ.size + 20014) (gpbR3 gpwSearchT gbkAx kN φ) := by
  obtain ⟨n, hn, h⟩ := gbkRun3 gpwSearchT kN φ
  have h' := gpwPrv_ax (Ax := gbkAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gbkAx_R4 (f x ψ : Tree) :
    gpwPrv gbkAx (f.size + x.size + ψ.size + 20016) (gpbR4 f x ψ) := by
  obtain ⟨n, hn, h⟩ := gbkRun4 gpwSearchT (.fork f (.fork x ψ))
  have h' := gpwPrv_ax (Ax := gbkAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gbkAx_R2 (x y z xz yz r : Tree) :
    gpwPrv gbkAx (x.size + y.size + z.size + xz.size + yz.size + r.size + 40017)
      (gfbR2 x y z xz yz r) := by
  obtain ⟨n, hn, h⟩ := gbkRun2 gpwSearchT x y (.fork z (.fork xz (.fork yz r)))
  have h' := gpwPrv_ax (Ax := gbkAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

theorem gbkAx_R5 (kN φ w : Tree) :
    gpwPrv gbkAx (kN.size + φ.size + w.size + 20020) (gbkR5 kN φ w) := by
  obtain ⟨n, hn, h⟩ := gbkRun5 gpwSearchT kN (.fork φ w)
  have h' := gpwPrv_ax (Ax := gbkAx) h.ap
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h'

/-- The guard for the numeral of `k`, proved by running it. -/
theorem gbkGuard_prv (k : Nat) :
    gpwPrv gbkAx (8405 * k + gbkGT.size + gpwB k + 2130)
      (gpwEv gbkGT (.fork (gpwN k) (gbkWit (gpwN k))) Tree.tt) := by
  obtain ⟨n, hn, h⟩ := gbkGuard_run k
  have h1 := gpwPrv_run (Ax := gbkAx) h
  have b1 := gbkWit_N k
  have b2 := gpwN_size k
  refine gpwPrv_mono ?_ h1
  simp only [Tree.size]
  omega

/-! ## Self-trust at linear cost -/

/-- **Bounded local reflection, for every sentence, at cost linear in the grade.** -/
theorem gbkRefl (k : Nat) (φ : Tree) :
    gpwPrv gbkAx (φ.size + 8510 * k + 2 * gpwB k + gbkGT.size + 22301) (gpwImp (gpwBx k φ) φ) := by
  have h1 := gbkAx_R5 (gpwN k) φ (gbkWit (gpwN k))
  have h2 := gbkGuard_prv k
  have h3 := gpwPrv_mp h1 h2
  have b1 := gbkWit_N k
  have b2 := gpwN_size k
  exact gpwPrv_mono (by omega) h3

/-- **`S₁⁺` proves its own bounded consistency `Con_K = □_K ⊥ ⇒ ⊥` at cost linear in `K`.** -/
theorem gbkCon_prv (K : Nat) :
    gpwPrv gbkAx (8510 * K + 2 * gpwB K + gbkGT.size + 22302) (gpbCon K) := by
  have h := gbkRefl K .leaf
  exact gpwPrv_mono (by simp only [Tree.size]; omega) h

/-- **The lower bound (bounded Löb)**: no proof of `Con_K` of cost `m` with
`2m + 1800 B K + 3193700 ≤ K`. -/
theorem gbkCon_lower {K m : Nat} (hk : 2 * m + 1800 * gpwB K + 3193700 ≤ K) :
    ¬ gpwPrv gbkAx m (gpbCon K) :=
  fun h => gbkConsistent _ (gpwTreeLob h (by simp only [Tree.size]; omega))

/-- **The cost of `Con_K` in `S₁⁺` is linear in `K`, both ways**: it has a proof
of cost `8510 K + 2 B K + 39044`, and every proof of cost `m` has
`K < 2m + 1800 B K + 3193700`. -/
theorem gbkCon_theta (K : Nat) :
    gpwPrv gbkAx (8510 * K + 2 * gpwB K + 39044) (gpbCon K) ∧
    ∀ m, gpwPrv gbkAx m (gpbCon K) → K < 2 * m + 1800 * gpwB K + 3193700 := by
  refine ⟨?_, fun m h => ?_⟩
  · have h := gbkCon_prv K
    rw [gbkGT_size] at h
    exact gpwPrv_mono (by omega) h
  · apply Nat.lt_of_not_le
    intro hk
    exact gbkCon_lower hk h

/-- **Reflection for a false sentence costs at least about half its grade.** -/
theorem gbkRefl_lower {K m : Nat} {φ : Tree} (hφ : ¬ gpwTrue gbkAx φ)
    (hk : 2 * m + 1700 * φ.size + 1800 * gpwB K + 3192000 ≤ K) :
    ¬ gpwPrv gbkAx m (gpwImp (gpwBx K φ) φ) :=
  fun h => hφ (gbkSound (gpwTreeLob h hk))

/-- **No consistent scheme does better than half the grade**: for every scheme
tree `Ax` whose system proves no `⊥`, `Con_K` has no proof of cost `m` with
`2m + 1800 B K + 3193700 ≤ K`. So a reflection rule priced at less than half
its grade (minus `O(log k)`) makes any system of this shape inconsistent. -/
theorem gbkAnyCon_lower {Ax : Tree} (hc : ∀ n, ¬ gpwPrv Ax n .leaf) {K m : Nat}
    (hk : 2 * m + 1800 * gpwB K + 3193700 ≤ K) : ¬ gpwPrv Ax m (gpbCon K) :=
  fun h => hc _ (gpwTreeLob h (by simp only [Tree.size]; omega))

end Gat
end TreeCalculus
