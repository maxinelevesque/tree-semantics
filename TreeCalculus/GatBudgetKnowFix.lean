/-
# The Löbian shortcut: a fixed point of "everyone knows it" at a finite budget

Barwise ("Three views of common knowledge", 1988) separates the iterate view
of common knowledge (`E φ ∧ E E φ ∧ …`) from the fixed-point view (a fact `ψ`
with `ψ ↔ E (φ ∧ ψ)`, after Lewis and Harman). In the frames of
`GatBudgetKnow` the fixed point gives the iterates (`gbwIt_of_selfEv`). Here,
in the computational instance of `GatBudgetKnowComp`, the two come apart: a
sentence that says "every agent knows me within budget `a`" is provable at a
finite, explicit budget below `a`, while the iterates at budget `a` are false.

**The sentence.** `gbwHenD a` is the tree `λx. ⌜box a (x x)⌝`, and the Henkin
sentence is `H_a = box a D D`: it says that the sentence computed by `D D` has
a proof within `a`, and `D D` computes `H_a` itself, in exactly 25 steps
(`gbwHen_run`). So, for every axiom scheme (`gbwHen_true`, `gbwHen_box`),

  `H_a  ↔  ⊢_a H_a  ↔  □_a H_a`,

and inside the system both directions are proved by box congruence at cost
`gbwHenC0 a = |⌜a⌝| + |H_a| + 2|D| + 44` (`gbwHen_fwd`, `gbwHen_bwd`). For a
profile `ρ` of agents whose least budget is `a`, `H_a` is true iff everyone
knows it (`gbwHen_says_E`). This is a fixed point of "everyone knows", not the
greatest one: in the terms of Artemov's justified common knowledge (2006) it is
an arbitrary fixed point, and nothing here validates the induction axiom.

**Löb makes it provable** (`gbwHen_prv_of`, `gbwShortcut`). Bounded Löb for the
sized system (`gpwTreeLob`) turns `⊢ □_a H_a ⇒ H_a` into a proof of `H_a`
itself: for every `a ≥ gbwHenThr = 2 · 3406780 + 64 · 6912²`, `H_a` has a proof
of cost `gbwHenCost a = 4512 · gpwB a + 2054380 ≤ a`. So `H_a` is true for every
axiom scheme, sound or not (`gbwHen_holds`), and every agent with budget at
least `gbwHenCost a` knows it (`gbwHen_E`).

**The two views come apart** (`gbwBarwise_apart`). For a scheme bounded by `A`
(`GbwAxBd`), at the same budget `a`: `H_a` is known, true, equivalent to
`□_a H_a` inside the system in both directions; and yet common knowledge of
`H_a` along the iterate, `□_a H_a`, `□_a □_a H_a`, …, fails, from depth
`a + A + 2` on (`gbwHen_not_CK`, from `gbwCKc_false`). The fixed point is one
sentence of size `O(log a)`; the iterates grow with depth, and a budget pays
only for finitely many of them. In a frame, knowledge is of truth sets, so the
equivalence `H_a ↔ □_a H_a` would carry knowledge across every level
(`gbwRE`); here knowledge is of sentences and does not (`gbwNotRE`).

This makes precise, for a checker over trees, the remark of Critch, Dennis and
Russell (2022, the "cooperative affidavit") that Löbian cooperation creates
common knowledge: what it creates is a provable fixed point at a finite budget,
not the iterates. FairBot's cooperation is such a fixed point
(`GatBudgetKnowBot`).

* `gbwHenBody`, `gbwHenD`, `gbwHen`, `gbwHen_body`, **`gbwHen_run`**, `gbwHenD_size`, `gbwHen_size`
* **`gbwHen_true`**               **`gpwTrue Ax H_a ↔ gpwPrv Ax a H_a`**, for every `Ax`; `gbwHen_box`
* `gbwHenC0`, **`gbwHen_fwd`**, **`gbwHen_bwd`**   `⊢ H_a ⇒ □_a H_a` and `⊢ □_a H_a ⇒ H_a`
* `gbwHenThr`, `gbwHen_thr`, `gbwHenCost`, **`gbwHen_prv_of`**
* **`gbwShortcut`**               **`gbwHenThr ≤ a → ⊢_{gbwHenCost a} H_a ∧ gbwHenCost a ≤ a ∧ …`**
* `gbwHen_holds`, `gbwHen_E`, **`gbwHen_says_E`**   every agent knows `H_a`; `H_a` iff everyone
                                  (least budget `a`) knows it
* `gbwHen_iter_fails`, `gbwHen_not_CK`, **`gbwBarwise_apart`**   the fixed point holds, the iterates fail

Not proved here. The sentence is about itself only: Barwise's fixed point
`ψ ↔ E (φ ∧ ψ)` with a separate base fact `φ` needs a conjunction, which the
language lacks; FairBot's cooperation (`GatBudgetKnowBot`) plays the role of a
fixed point with content. The agents share one proof system and differ only in
budgets, so "everyone knows" is knowledge at the least budget; agents with
different systems need rules relating each other's provability. Round 13
`GatBudgetKnowCross*` supplies sound indexed priced reflection and private
evidence exchange in a separate certificate calculus, but not a heterogeneous
Henkin construction or FairBot. The thresholds here are far above any budget
at which a search could run. Nothing is said for small `a`. Whether `H_a` is
"the" fixed point (unique up to provable equivalence, as in GL) is not studied.
-/
import TreeCalculus.GatBudgetKnowComp

namespace TreeCalculus
namespace Gat

/-! ## The sentence -/

/-- The body `⌜box a (x x)⌝`, in the variable `x`. -/
def gbwHenBody (a : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF (.const (.stem (.stem .leaf))) (gpvMkF (.const (gpwN a)) (gpvMkF (.var none) (.var none)))

/-- `D = λx. ⌜box a (x x)⌝`. -/
def gbwHenD (a : Nat) : Tree := Tree.Expr.lam (fun e : Empty => e.elim) (gbwHenBody a)

/-- **The Henkin sentence** `H_a = box a D D`: "what `D D` computes has a proof
within `a`", and `D D` computes `H_a`. -/
def gbwHen (a : Nat) : Tree := gpwBox (gpwN a) (gbwHenD a) (gbwHenD a)

theorem gbwHen_body (a : Nat) (v : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v) (gbwHenBody a)
      (gpwBox (gpwN a) v v) 6 := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v)
      (Tree.Expr.var none) v 0 := Tree.Expr.EvC.var none
  exact gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev hx hx)))
    (by omega)

/-- **`D D` computes `H_a` in exactly 25 steps.** -/
theorem gbwHen_run (a : Nat) : Tree.EvalC (gbwHenD a) (gbwHenD a) (gbwHen a) 25 :=
  Tree.EvalC.cast (Tree.Expr.lam_cost (gbwHen_body a (gbwHenD a)))
    (by simp [gbwHenBody, gpvMkF, Tree.Expr.overhead])

theorem gbwHenD_size (a : Nat) : (gbwHenD a).size ≤ (gpwN a).size + 60 := by
  simp only [gbwHenD, gbwHenBody, gpvMkF, Tree.Expr.lam, Tree.size]
  omega

theorem gbwHen_size (a : Nat) : (gbwHen a).size = (gpwN a).size + 2 * (gbwHenD a).size + 6 := by
  simp only [gbwHen, gpwBox, Tree.size]
  omega

/-- **`H_a` says that it is known within `a`**, for every axiom scheme. -/
theorem gbwHen_true (Ax : Tree) (a : Nat) : gpwTrue Ax (gbwHen a) ↔ gpwPrv Ax a (gbwHen a) := by
  constructor
  · rintro ⟨n, c, h1, h2⟩
    have e := gpvAp_det h1 (gbwHen_run a).ap
    subst e
    rw [gpwVal_N] at h2
    exact h2
  · intro h
    exact ⟨_, _, (gbwHen_run a).ap, by rw [gpwVal_N]; exact h⟩

/-- `□_a H_a` and `H_a` are true together. -/
theorem gbwHen_box (Ax : Tree) (a : Nat) :
    gpwTrue Ax (gpwBx a (gbwHen a)) ↔ gpwTrue Ax (gbwHen a) := by
  rw [gbwHen_true]
  show gpwTrue Ax (gpwQ (gpwN a) (gbwHen a)) ↔ _
  rw [gpwQ_true, gpwVal_N]

/-! ## The fixed point inside the system -/

/-- The cost of either direction of the fixed point. -/
def gbwHenC0 (a : Nat) : Nat := (gpwN a).size + (gbwHen a).size + 2 * (gbwHenD a).size + 44

/-- `⊢ H_a ⇒ □_a H_a`, by box congruence. -/
theorem gbwHen_fwd (Ax : Tree) (a : Nat) :
    gpwPrv Ax (gbwHenC0 a) (gpwImp (gbwHen a) (gpwBx a (gbwHen a))) := by
  have h := gpwPrv_bc (Ax := Ax) (kN := gpwN a) (gbwHen_run a).ap (gpvAp_K1 (gbwHen a) Tree.leaf)
  refine gpwPrv_mono ?_ h
  unfold gbwHenC0
  simp only [Tree.size]
  omega

/-- `⊢ □_a H_a ⇒ H_a`, by box congruence. -/
theorem gbwHen_bwd (Ax : Tree) (a : Nat) :
    gpwPrv Ax (gbwHenC0 a) (gpwImp (gpwBx a (gbwHen a)) (gbwHen a)) := by
  have h := gpwPrv_bc (Ax := Ax) (kN := gpwN a) (gpvAp_K1 (gbwHen a) Tree.leaf) (gbwHen_run a).ap
  refine gpwPrv_mono ?_ h
  unfold gbwHenC0
  simp only [Tree.size]
  omega

/-! ## Löb makes it provable -/

/-- **`H_a` is provable** once `6912 · gpwB a + 3406780 ≤ a`. -/
theorem gbwHen_prv_of (Ax : Tree) (a : Nat) (ha : 6912 * gpwB a + 3406780 ≤ a) :
    gpwPrv Ax (4512 * gpwB a + 2054380) (gbwHen a) := by
  have s1 := gbwHenD_size a
  have s2 := gbwHen_size a
  have s3 := gpwN_size a
  have h := gpwTreeLob (gbwHen_bwd Ax a) (by unfold gbwHenC0; omega)
  exact gpwPrv_mono (by unfold gbwHenC0; omega) h

/-- `64 Q²`, kept behind a name. -/
def gbwSq (Q : Nat) : Nat := 64 * Q * Q

/-- The threshold of the shortcut. -/
def gbwHenThr : Nat := 2 * 3406780 + gbwSq 6912

theorem gbwHen_thr {a : Nat} (ha : gbwHenThr ≤ a) : 6912 * gpwB a + 3406780 ≤ a := by
  unfold gbwHenThr at ha
  have hsq : gbwSq 6912 ≤ a := by omega
  have h := gpwLogThr (Q := 6912) (gpwB_sq a) (by unfold gbwSq at hsq; exact hsq)
  omega

/-- The cost of the proof of `H_a`. -/
def gbwHenCost (a : Nat) : Nat := 4512 * gpwB a + 2054380

/-- **The Löbian shortcut.** Above the threshold, `H_a` has a proof of cost
`gbwHenCost a ≤ a`; it says that it is known within `a`; and both directions of
`H_a ↔ □_a H_a` are proved inside the system. -/
theorem gbwShortcut (Ax : Tree) {a : Nat} (ha : gbwHenThr ≤ a) :
    gpwPrv Ax (gbwHenCost a) (gbwHen a) ∧ gbwHenCost a ≤ a ∧
      (gpwTrue Ax (gbwHen a) ↔ gpwPrv Ax a (gbwHen a)) ∧
      (gpwTrue Ax (gpwBx a (gbwHen a)) ↔ gpwTrue Ax (gbwHen a)) ∧
      gpwPrv Ax (gbwHenC0 a) (gpwImp (gbwHen a) (gpwBx a (gbwHen a))) ∧
      gpwPrv Ax (gbwHenC0 a) (gpwImp (gpwBx a (gbwHen a)) (gbwHen a)) := by
  have h := gbwHen_thr ha
  exact ⟨gbwHen_prv_of Ax a h, by unfold gbwHenCost; omega, gbwHen_true Ax a,
    gbwHen_box Ax a, gbwHen_fwd Ax a, gbwHen_bwd Ax a⟩

/-- `H_a` is true, whatever the axiom scheme. -/
theorem gbwHen_holds (Ax : Tree) {a : Nat} (ha : gbwHenThr ≤ a) : gpwTrue Ax (gbwHen a) := by
  obtain ⟨h1, h2, -⟩ := gbwShortcut Ax ha
  exact (gbwHen_true Ax a).2 (gpwPrv_mono h2 h1)

/-- **Every agent with budget at least `gbwHenCost a` knows `H_a`.** -/
theorem gbwHen_E (Ax : Tree) {a : Nat} (ha : gbwHenThr ≤ a) {I : Type} (ρ : I → Nat)
    (hρ : ∀ i, gbwHenCost a ≤ ρ i) : gbwEK Ax ρ (gbwHen a) :=
  fun i => gpwPrv_mono (hρ i) (gbwShortcut Ax ha).1

/-- **`H_a` is true iff everyone knows it**, for a profile whose least budget
is `a`. -/
theorem gbwHen_says_E (Ax : Tree) (a : Nat) {I : Type} (ρ : I → Nat) (i₀ : I) (h0 : ρ i₀ = a)
    (hρ : ∀ i, a ≤ ρ i) : gpwTrue Ax (gbwHen a) ↔ gbwEK Ax ρ (gbwHen a) := by
  rw [gbwHen_true, gbwEK_min Ax ρ i₀ (fun i => by rw [h0]; exact hρ i), h0]

/-! ## The iterates fail -/

/-- `□_a^{n+1} H_a` is false once `2a + 2 + A < 8n`. -/
theorem gbwHen_iter_fails {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) (a : Nat) {n : Nat}
    (hn : 2 * a + 2 + A < 8 * n) : ¬ gpwTrue Ax (gbwNest (List.replicate (n + 1) a) (gbwHen a)) :=
  gbwRep_not_true hA a (gbwHen a) hn

/-- Common knowledge of `H_a` along the iterate fails for every profile
bounded by `a`. -/
theorem gbwHen_not_CK {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) (a : Nat) {I : Type}
    (ρ : I → Nat) (i₀ : I) (hρ : ∀ i, ρ i ≤ a) : ¬ gbwCKc Ax ρ (gbwHen a) :=
  gbwCKc_false hA ρ i₀ hρ _

/-- **Barwise's two views come apart under budgets.** At budget `a`, `H_a` is
known, true, and provably equivalent to `□_a H_a`; common knowledge of it along
the iterate at budget `a` is false. -/
theorem gbwBarwise_apart {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {a : Nat}
    (ha : gbwHenThr ≤ a) :
    gpwPrv Ax a (gbwHen a) ∧ gpwTrue Ax (gbwHen a) ∧
      (gpwTrue Ax (gbwHen a) ↔ gpwTrue Ax (gpwBx a (gbwHen a))) ∧
      gpwPrv Ax (gbwHenC0 a) (gpwImp (gbwHen a) (gpwBx a (gbwHen a))) ∧
      gpwPrv Ax (gbwHenC0 a) (gpwImp (gpwBx a (gbwHen a)) (gbwHen a)) ∧
      ¬ gbwCKc Ax (fun _ : Unit => a) (gbwHen a) := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := gbwShortcut Ax ha
  exact ⟨gpwPrv_mono h2 h1, gbwHen_holds Ax ha, h4.symm, h5, h6,
    gbwHen_not_CK hA a (fun _ : Unit => a) () (fun _ => Nat.le_refl _)⟩

end Gat
end TreeCalculus
