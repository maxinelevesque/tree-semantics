/-
# A lower bound on the checker's cost in the size of the derivation

`GatCost` bounds every accepting run of the checker tree `gxCheckT` below by
the height of the derivation, through locality: a run of cost `m` reads its
input only to depth `2m`. Here the bound is in the number of nodes instead,
by a different route: the exact simulation of `GatCostSim`. The tree costs
exactly 18 plus the weight of the first-order run of `gtChkF`
(`gcCheckT_sim`), so it suffices to show that the first-order run is heavy.
And it is, on accepted derivations, because `check` is a conjunction over the
nodes: when the answer is "yes", every conjunct was evaluated, so the
first-order checker called itself on every node of the derivation, and each
such call (the dispatch on the rule's tag and the handler's first pattern
matches) weighs at least 2,500 tree steps.

**Runs with a lower bound.** `gzRunGe P env e r n` is a run of the
first-order expression `e` whose weight, counted as in `gcRunC`, is at least
`n` (a weakening rule lowers `n`). It gives a `gcRunC` of weight at least `n`
(`gzRunGe.toRunC`), and every `gcRunC` gives one (`gzRunGe.ofRunC`), so the
helpers of `GatCostFO` (`gcEq_cost` and the rest) serve here with weight 0.
The tactic `gz_step` builds such runs as `gc_step` builds upper-bounded ones;
on an accepted derivation a conjunction `b₁ && b₂` is run with `b₁ = true`
(`gz_and`), so both halves are counted.

**The checker.** For each rule, on a goal it accepts, the handler weighs at
least 1,300 plus the runs on the subderivations (`gzTeleNil_lb`, …,
`gzArgsEqCons_lb`); with the dispatch of `gtChkF`, every node weighs at least
2,500 (`gzChk_lb`). So, with `gxDerivSize d` the number of nodes of `d`:

  `EvalC gxCheckT (gtEnc P J d) tt m → 2500 · gxDerivSize d + 18 ≤ m`   (`gzCheckT_size`)

for every presentation, judgement and derivation. Within a budget `k` only
derivations of at most `(k - 18) / 2500` nodes are accepted (`gzProv_size`).

**An exponential family.** In monoids, a derivation of the context of `n`
copies of `M` must, for each `i < n`, derive the sort `M` in the context of
the first `i` copies, and that contains a derivation of that context. Every
accepted derivation has at least `4 · 2ⁿ − 3` nodes (`gzMonCtx_nodes`), and
one exists (`gzMonCtx_accepted`, from `gcMonCtx` and `check_complete`). So
accepting the context of `n` copies costs at least `2500 (4 · 2ⁿ − 3) + 18`
tree steps (`gzMonCtx_cost`), and within budget `k` it is provable only if
`2500 (4 · 2ⁿ − 3) + 18 ≤ k` (`gzMonCtx_budget`): the length of the context a
budget can certify grows only logarithmically in the budget, where
`gcMonCtx_cost` gave linearly.

* **`gzRunGe`**, `gzRunGe.toRunC`, `gzRunGe.ofRunC`, `gzRunGe.ofLe`, `gz_and`, `gzCall`,
  `gz_step`, `gz_run`
* `gzIH`, `gzTeleNil_lb`, …, `gzArgsEqCons_lb`   one per rule, accepting goals only
* **`gzChk_lb`**                   **`check P J d = true → gzRunGe gtProg [gtEnc P J d] gtChkF
                                  (gtBool (check P J d)) (2500 * gxDerivSize d)`**
* **`gzCheckT_size`**              **`EvalC gxCheckT (gtEnc P J d) tt m →
                                  2500 * gxDerivSize d + 18 ≤ m`**
* `gzProv_size`
* `gzMonSort`, `gzMonTele`, **`gzMonCtx_nodes`**   **`check Mon.pres (.ctx (replicate n M)) d = true →
                                  4 * 2 ^ n ≤ gxDerivSize d + 3`**
* `gzMonCtx_accepted`, **`gzMonCtx_cost`**   **`EvalC gxCheckT (gtEnc Mon.pres (.ctx (replicate n M)) d) tt m →
                                  2500 * (4 * 2 ^ n - 3) + 18 ≤ m`**, and such a run exists
* `gzMonCtx_budget`

Not proved here. The bound is for accepting runs only: a rejected derivation
can be rejected after a few steps, whatever its size. It counts nodes of the
derivation, not the size of its code: the data recorded at nodes (sorts,
terms, substitutions) and the sizes of the goals are read only as far as the
handlers happen to read them, and that is not bounded below here (the helpers
are counted with weight 0). The constant 2,500 is a convenient one, not the
best; on the examples of `GatCostSizeDemo` the measured costs are 3,659 to
10,330 tree steps per node, and the bound is within a factor 1.5 to 4.2 of
the exact cost. That the node bound for the monoid context is attained (the
derivations `gzCtxD n` of `GatCostSizeDemo` have exactly `4 · 2ⁿ − 3` nodes
for the sampled values `n = 1, 2, 4, 6, 8`) is checked by `#eval`, not proved; only the lower bound is a
theorem. Upper bounds in the size of the input are in `GatCostSizePoly`.
-/
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Tree

/-- **A first-order run of weight at least `n`**: the rules of `gcRunC`, with
its weights, and a weakening rule that lowers the weight. -/
inductive gzRunGe (P : List FO) : List Tree → FO → Tree → Nat → Prop where
  | var {env i t} : env[i]? = some t → gzRunGe P env (.var i) t (14 * i + 17)
  | leaf {env} : gzRunGe P env .leaf Tree.leaf 1
  | stem {env e t n} : gzRunGe P env e t n → gzRunGe P env (.stem e) (Tree.stem t) (n + 9)
  | fork {env e1 e2 t1 t2 n1 n2} : gzRunGe P env e1 t1 n1 → gzRunGe P env e2 t2 n2 →
      gzRunGe P env (.fork e1 e2) (Tree.fork t1 t2) (n1 + n2 + 17)
  | caseLeaf {env e e0 e1 e2 r n n'} : gzRunGe P env e Tree.leaf n →
      gzRunGe P env e0 r n' → gzRunGe P env (.case e e0 e1 e2) r (n + n' + 26)
  | caseStem {env e e0 e1 e2 u r n n'} : gzRunGe P env e (Tree.stem u) n →
      gzRunGe P (u :: env) e1 r n' → gzRunGe P env (.case e e0 e1 e2) r (n + n' + 130)
  | caseFork {env e e0 e1 e2 u v r n n'} : gzRunGe P env e (Tree.fork u v) n →
      gzRunGe P (v :: u :: env) e2 r n' →
      gzRunGe P env (.case e e0 e1 e2) r (n + n' + 425)
  | call {env f e a body r n n'} : gzRunGe P env e a n → P[f]? = some body →
      gzRunGe P [a] body r n' → gzRunGe P env (.call f e) r (n + n' + f + 163)
  | weaken {env e r n n'} : gzRunGe P env e r n → n' ≤ n → gzRunGe P env e r n'

/-- A run of weight at least `w` is a weighted run of weight at least `w`. -/
theorem gzRunGe.toRunC {P : List FO} {env : List Tree} {e : FO} {r : Tree} {w : Nat}
    (h : gzRunGe P env e r w) : ∃ k n, gcRunC P env e r k n ∧ w ≤ n := by
  induction h with
  | var hv => exact ⟨_, _, .var hv, Nat.le_refl _⟩
  | leaf => exact ⟨_, _, .leaf, Nat.le_refl _⟩
  | stem _ ih =>
    obtain ⟨k, n, h, hw⟩ := ih
    exact ⟨_, _, .stem h, by omega⟩
  | fork _ _ ih1 ih2 =>
    obtain ⟨k1, n1, h1, hw1⟩ := ih1
    obtain ⟨k2, n2, h2, hw2⟩ := ih2
    exact ⟨_, _, .fork h1 h2, by omega⟩
  | caseLeaf _ _ ih ih0 =>
    obtain ⟨k1, n1, h1, hw1⟩ := ih
    obtain ⟨k2, n2, h2, hw2⟩ := ih0
    exact ⟨_, _, .caseLeaf h1 h2, by omega⟩
  | caseStem _ _ ih ih1 =>
    obtain ⟨k1, n1, h1, hw1⟩ := ih
    obtain ⟨k2, n2, h2, hw2⟩ := ih1
    exact ⟨_, _, .caseStem h1 h2, by omega⟩
  | caseFork _ _ ih ih2 =>
    obtain ⟨k1, n1, h1, hw1⟩ := ih
    obtain ⟨k2, n2, h2, hw2⟩ := ih2
    exact ⟨_, _, .caseFork h1 h2, by omega⟩
  | call _ hP _ ih ihb =>
    obtain ⟨k1, n1, h1, hw1⟩ := ih
    obtain ⟨k2, n2, h2, hw2⟩ := ihb
    exact ⟨_, _, .call h1 hP h2, by omega⟩
  | weaken _ hw ih =>
    obtain ⟨k, n, h, hn⟩ := ih
    exact ⟨k, n, h, by omega⟩

/-- A weighted run is a run of at least its weight. -/
theorem gzRunGe.ofRunC {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gcRunC P env e r k n) : gzRunGe P env e r n := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih hP ihb

/-- A run with an upper bound is, in particular, a run of weight at least 0. -/
theorem gzRunGe.ofLe {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k : Nat}
    (h : gcRunLe P env e r k) : gzRunGe P env e r 0 := by
  obtain ⟨k', n, hc, _⟩ := h.toRunC
  exact .weaken (.ofRunC hc) (Nat.zero_le _)

end Tree

namespace Gat
open Examples

/-! ## Building runs with a lower bound -/

/-- A conjunction whose first half is true runs both halves. -/
theorem gz_and {Q : List Tree.FO} {env : List Tree} {e1 e2 : Tree.FO} {b1 b2 : Bool} {n1 n2 : Nat}
    (h1 : Tree.gzRunGe Q env e1 (gtBool b1) n1)
    (h2 : Tree.gzRunGe Q (.leaf :: env) e2 (gtBool b2) n2) (hb : b1 = true) :
    Tree.gzRunGe Q env (.case e1 .leaf e2 .leaf) (gtBool (b1 && b2)) (n1 + n2 + 130) := by
  subst hb
  exact .caseStem h1 h2

/-- A call, with its premises in the order the tactic below solves them. -/
theorem gzCall {Q : List Tree.FO} {env : List Tree} {f : Nat} {e body : Tree.FO} {a r : Tree}
    {n n' : Nat} (hP : Q[f]? = some body) (hb : Tree.gzRunGe Q [a] body r n')
    (he : Tree.gzRunGe Q env e a n) : Tree.gzRunGe Q env (.call f e) r (n + n' + f + 163) :=
  .call he hP hb

/-- One step of a run with a lower bound, as `gc_step` of `GatCostFO`; the
side condition `b₁ = true` of a conjunction is closed from the hypotheses. -/
syntax "gz_step" : tactic
macro_rules
  | `(tactic| gz_step) => `(tactic| first
    | exact Tree.gzRunGe.var rfl
    | exact Tree.gzRunGe.leaf
    | (apply Tree.gzRunGe.caseLeaf; exact Tree.gzRunGe.var rfl)
    | (apply Tree.gzRunGe.caseStem; exact Tree.gzRunGe.var rfl)
    | (apply Tree.gzRunGe.caseFork; exact Tree.gzRunGe.var rfl)
    | apply Tree.gzRunGe.stem
    | apply Tree.gzRunGe.fork
    | (apply Tree.gzRunGe.caseLeaf; apply gzCall; exact rfl; assumption)
    | (apply Tree.gzRunGe.caseStem; apply gzCall; exact rfl; assumption)
    | (apply Tree.gzRunGe.caseFork; apply gzCall; exact rfl; assumption)
    | apply gz_and
    | (apply gzCall; exact rfl; assumption)
    | (show _ = true; simp_all))

/-- Build a run, then check its weight. -/
syntax "gz_run" : tactic
macro_rules
  | `(tactic| gz_run) => `(tactic| exact Tree.gzRunGe.weaken (by repeat gz_step)
      (by first | omega | (simp only [gxDerivSize]; omega)))

/-! ## The rules, on accepted goals -/

/-- What the checker weighs on a derivation it accepts. -/
def gzIH (P : Pres) (d : Deriv) : Prop :=
  ∀ J, check P J d = true →
    Tree.gzRunGe gtProg [gtEnc P J d] gtChkF (gtBool (check P J d)) (2500 * gxDerivSize d)

theorem gzTeleNil_lb (P : Pres) (J : Judgement) (hc : check P J .teleNil = true) :
    Tree.gzRunGe gtProg [gtArg P J .leaf] gtTeleNilF (gtBool (check P J .teleNil)) 1300 := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [check]; gz_run
    | cons _ _ => simp [check] at hc
  | _ => simp [check] at hc

theorem gzTeleCons_lb (P : Pres) (dA dΔ : Deriv) (ihA : gzIH P dA) (ihΔ : gzIH P dΔ)
    (J : Judgement) (hc : check P J (.teleCons dA dΔ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtDeriv dA) (gtDeriv dΔ))] gtTeleConsF
      (gtBool (check P J (.teleCons dA dΔ))) (2500 * (gxDerivSize dA + gxDerivSize dΔ) + 1300) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp [check] at hc
    | cons A Δ =>
      simp only [check, Bool.and_eq_true] at hc
      have h1 := ihA (.sort Γ A) hc.1
      have h2 := ihΔ (.tele (Γ ++ [A]) Δ) hc.2
      have h3 := Tree.gzRunGe.ofLe (gcApp_cost gtSrt Γ [A])
      simp only [check]
      gz_run
  | _ => simp [check] at hc

theorem gzSortSym_lb (P : Pres) (dσ : Deriv) (ih : gzIH P dσ) (J : Judgement)
    (hc : check P J (.sortSym dσ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dσ)] gtSortSymF (gtBool (check P J (.sortSym dσ)))
      (2500 * gxDerivSize dσ + 1300) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, σ⟩ := A
    cases hS : P[S]? with
    | none => simp [check, hS] at hc
    | some D =>
      have hn := Tree.gzRunGe.ofLe (gcNthP_cost P S _ hS)
      cases D with
      | sort Δ =>
        simp only [check, hS] at hc
        have h := ih (.args Γ σ σ Δ) hc
        simp only [check, hS]
        gz_run
      | _ => simp [check, hS] at hc
  | _ => simp [check] at hc

theorem gzVar_lb (P : Pres) (dΓ : Deriv) (ih : gzIH P dΓ) (J : Judgement)
    (hc : check P J (.var dΓ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dΓ)] gtVarF (gtBool (check P J (.var dΓ)))
      (2500 * gxDerivSize dΓ + 1300) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      cases hi : Γ[i]? with
      | none => simp [check, hi] at hc
      | some B =>
        simp only [check, hi, Bool.and_eq_true] at hc
        have h := ih (.ctx Γ) hc.2
        have hn := Tree.gzRunGe.ofLe (gcNthC_cost Γ i _ hi)
        have he := Tree.gzRunGe.ofLe (gcEqSrt_cost B A)
        simp only [check, hi]
        gz_run
    | op f σ => simp [check] at hc
  | _ => simp [check] at hc

theorem gzOp_lb (P : Pres) (dσ : Deriv) (ih : gzIH P dσ) (J : Judgement)
    (hc : check P J (.op dσ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dσ)] gtOpF (gtBool (check P J (.op dσ)))
      (2500 * gxDerivSize dσ + 1300) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f σ =>
      cases hf : P[f]? with
      | none => simp [check, hf] at hc
      | some D =>
        have hn := Tree.gzRunGe.ofLe (gcNthP_cost P f _ hf)
        cases D with
        | op Δ B =>
          simp only [check, hf, Bool.and_eq_true] at hc
          have h1 := Tree.gzRunGe.ofLe (gcEqSrt_cost (B.subst σ) A)
          have h2 := Tree.gzRunGe.ofLe (gcSubstS_cost σ B)
          have h3 := ih (.args Γ σ σ Δ) hc.2
          simp only [check, hf]
          gz_run
        | _ => simp [check, hf] at hc
    | var i => simp [check] at hc
  | _ => simp [check] at hc

theorem gzConv_lb (P : Pres) (A : Srt) (dt dAB : Deriv) (iht : gzIH P dt) (ihAB : gzIH P dAB)
    (J : Judgement) (hc : check P J (.conv A dt dAB) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] gtConvF
      (gtBool (check P J (.conv A dt dAB))) (2500 * (gxDerivSize dt + gxDerivSize dAB) + 1300) := by
  cases J with
  | tm Γ t B =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := iht (.tm Γ t A) hc.1
    have h2 := ihAB (.sortEq Γ A B) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzRefl_lb (P : Pres) (dt : Deriv) (ih : gzIH P dt) (J : Judgement)
    (hc : check P J (.refl dt) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dt)] gtReflF (gtBool (check P J (.refl dt)))
      (2500 * gxDerivSize dt + 1300) := by
  cases J with
  | tmEq Γ t u A =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := Tree.gzRunGe.ofLe (gcEqTm_cost t u)
    have h2 := ih (.tm Γ t A) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzSymm_lb (P : Pres) (d : Deriv) (ih : gzIH P d) (J : Judgement)
    (hc : check P J (.symm d) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv d)] gtSymmF (gtBool (check P J (.symm d)))
      (2500 * gxDerivSize d + 1300) := by
  cases J with
  | tmEq Γ t u A =>
    simp only [check] at hc
    have h := ih (.tmEq Γ u t A) hc
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzTrans_lb (P : Pres) (u : Tm) (d1 d2 : Deriv) (ih1 : gzIH P d1) (ih2 : gzIH P d2)
    (J : Judgement) (hc : check P J (.trans u d1 d2) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtTm u) (.fork (gtDeriv d1) (gtDeriv d2)))] gtTransF
      (gtBool (check P J (.trans u d1 d2))) (2500 * (gxDerivSize d1 + gxDerivSize d2) + 1300) := by
  cases J with
  | tmEq Γ t v A =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := ih1 (.tmEq Γ t u A) hc.1
    have h2 := ih2 (.tmEq Γ u v A) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzConvEq_lb (P : Pres) (A : Srt) (d dAB : Deriv) (ih : gzIH P d) (ihAB : gzIH P dAB)
    (J : Judgement) (hc : check P J (.convEq A d dAB) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv d) (gtDeriv dAB)))] gtConvEqF
      (gtBool (check P J (.convEq A d dAB))) (2500 * (gxDerivSize d + gxDerivSize dAB) + 1300) := by
  cases J with
  | tmEq Γ t u B =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := ih (.tmEq Γ t u A) hc.1
    have h2 := ihAB (.sortEq Γ A B) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzOpCong_lb (P : Pres) (d : Deriv) (ih : gzIH P d) (J : Judgement)
    (hc : check P J (.opCong d) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv d)] gtOpCongF (gtBool (check P J (.opCong d)))
      (2500 * gxDerivSize d + 1300) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f σ =>
      cases u with
      | op g τ =>
        have he := Tree.gzRunGe.ofLe (gcEqNat_cost f g)
        cases hf : P[f]? with
        | none => simp [check, hf] at hc
        | some D =>
          have hn := Tree.gzRunGe.ofLe (gcNthP_cost P f _ hf)
          cases D with
          | op Δ B =>
            simp only [check, hf, Bool.and_eq_true] at hc
            have h1 := Tree.gzRunGe.ofLe (gcEqSrt_cost (B.subst σ) A)
            have h2 := Tree.gzRunGe.ofLe (gcSubstS_cost σ B)
            have h3 := ih (.argsEq Γ σ σ τ Δ) (by simp_all)
            simp only [check, hf]
            gz_run
          | _ => simp [check, hf] at hc
      | var j => simp [check] at hc
    | var i => cases u <;> simp [check] at hc
  | _ => simp [check] at hc

theorem gzAx_lb (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : gzIH P dσ)
    (J : Judgement) (hc : check P J (.ax k σ dσ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtAxF
      (gtBool (check P J (.ax k σ dσ))) (2500 * gxDerivSize dσ + 1300) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none => simp [check, hk] at hc
    | some D =>
      have hn := Tree.gzRunGe.ofLe (gcNthP_cost P k _ hk)
      cases D with
      | ax Δ l r B =>
        simp only [check, hk, Bool.and_eq_true] at hc
        have h1 := Tree.gzRunGe.ofLe (gcEqTm_cost (l.subst σ) t)
        have h2 := Tree.gzRunGe.ofLe (gcEqTm_cost (r.subst σ) u)
        have h3 := Tree.gzRunGe.ofLe (gcEqSrt_cost (B.subst σ) A)
        have h4 := Tree.gzRunGe.ofLe (gcSubst_cost σ l)
        have h5 := Tree.gzRunGe.ofLe (gcSubst_cost σ r)
        have h6 := Tree.gzRunGe.ofLe (gcSubstS_cost σ B)
        have h7 := ih (.args Γ σ σ Δ) (by simp_all)
        simp only [check, hk]
        gz_run
      | _ => simp [check, hk] at hc
  | _ => simp [check] at hc

theorem gzSortRefl_lb (P : Pres) (d : Deriv) (ih : gzIH P d) (J : Judgement)
    (hc : check P J (.sortRefl d) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv d)] gtSortReflF (gtBool (check P J (.sortRefl d)))
      (2500 * gxDerivSize d + 1300) := by
  cases J with
  | sortEq Γ A B =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := Tree.gzRunGe.ofLe (gcEqSrt_cost A B)
    have h2 := ih (.sort Γ A) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzSortSymm_lb (P : Pres) (d : Deriv) (ih : gzIH P d) (J : Judgement)
    (hc : check P J (.sortSymm d) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv d)] gtSortSymmF (gtBool (check P J (.sortSymm d)))
      (2500 * gxDerivSize d + 1300) := by
  cases J with
  | sortEq Γ A B =>
    simp only [check] at hc
    have h := ih (.sortEq Γ B A) hc
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzSortTrans_lb (P : Pres) (B : Srt) (d1 d2 : Deriv) (ih1 : gzIH P d1) (ih2 : gzIH P d2)
    (J : Judgement) (hc : check P J (.sortTrans B d1 d2) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtSrt B) (.fork (gtDeriv d1) (gtDeriv d2)))] gtSortTransF
      (gtBool (check P J (.sortTrans B d1 d2))) (2500 * (gxDerivSize d1 + gxDerivSize d2) + 1300) := by
  cases J with
  | sortEq Γ A C =>
    simp only [check, Bool.and_eq_true] at hc
    have h1 := ih1 (.sortEq Γ A B) hc.1
    have h2 := ih2 (.sortEq Γ B C) hc.2
    simp only [check]
    gz_run
  | _ => simp [check] at hc

theorem gzSortCong_lb (P : Pres) (d : Deriv) (ih : gzIH P d) (J : Judgement)
    (hc : check P J (.sortCong d) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv d)] gtSortCongF (gtBool (check P J (.sortCong d)))
      (2500 * gxDerivSize d + 1300) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    have he := Tree.gzRunGe.ofLe (gcEqNat_cost S S')
    cases hS : P[S]? with
    | none => simp [check, hS] at hc
    | some D =>
      have hn := Tree.gzRunGe.ofLe (gcNthP_cost P S _ hS)
      cases D with
      | sort Δ =>
        simp only [check, hS, Bool.and_eq_true] at hc
        have h := ih (.argsEq Γ σ σ τ Δ) (by simp_all)
        simp only [check, hS]
        gz_run
      | _ => simp [check, hS] at hc
  | _ => simp [check] at hc

theorem gzSortAx_lb (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : gzIH P dσ)
    (J : Judgement) (hc : check P J (.sortAx k σ dσ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtSortAxF
      (gtBool (check P J (.sortAx k σ dσ))) (2500 * gxDerivSize dσ + 1300) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none => simp [check, hk] at hc
    | some D =>
      have hn := Tree.gzRunGe.ofLe (gcNthP_cost P k _ hk)
      cases D with
      | sortAx Δ A' B' =>
        simp only [check, hk, Bool.and_eq_true] at hc
        have h1 := Tree.gzRunGe.ofLe (gcEqSrt_cost (A'.subst σ) A)
        have h2 := Tree.gzRunGe.ofLe (gcEqSrt_cost (B'.subst σ) B)
        have h3 := Tree.gzRunGe.ofLe (gcSubstS_cost σ A')
        have h4 := Tree.gzRunGe.ofLe (gcSubstS_cost σ B')
        have h5 := ih (.args Γ σ σ Δ) (by simp_all)
        simp only [check, hk]
        gz_run
      | _ => simp [check, hk] at hc
  | _ => simp [check] at hc

theorem gzArgsNil_lb (P : Pres) (dΓ : Deriv) (ih : gzIH P dΓ) (J : Judgement)
    (hc : check P J (.argsNil dΓ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dΓ)] gtArgsNilF (gtBool (check P J (.argsNil dΓ)))
      (2500 * gxDerivSize dΓ + 1300) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | cons _ _ => simp [check] at hc
    | nil =>
      cases Δ with
      | cons _ _ => simp [check] at hc
      | nil =>
        simp only [check] at hc
        have h := ih (.ctx Γ) hc
        simp only [check]
        gz_run
  | _ => simp [check] at hc

theorem gzArgsCons_lb (P : Pres) (d ds : Deriv) (ih1 : gzIH P d) (ih2 : gzIH P ds)
    (J : Judgement) (hc : check P J (.argsCons d ds) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsConsF
      (gtBool (check P J (.argsCons d ds))) (2500 * (gxDerivSize d + gxDerivSize ds) + 1300) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp [check] at hc
    | cons t ts =>
      cases Δ with
      | nil => simp [check] at hc
      | cons A Δ =>
        simp only [check, Bool.and_eq_true] at hc
        have h1 := ih1 (.tm Γ t (A.subst σ)) hc.1
        have h2 := ih2 (.args Γ σ ts Δ) hc.2
        have h3 := Tree.gzRunGe.ofLe (gcSubstS_cost σ A)
        simp only [check]
        gz_run
  | _ => simp [check] at hc

theorem gzArgsEqNil_lb (P : Pres) (dΓ : Deriv) (ih : gzIH P dΓ) (J : Judgement)
    (hc : check P J (.argsEqNil dΓ) = true) :
    Tree.gzRunGe gtProg [gtArg P J (gtDeriv dΓ)] gtArgsEqNilF
      (gtBool (check P J (.argsEqNil dΓ))) (2500 * gxDerivSize dΓ + 1300) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | cons _ _ => simp [check] at hc
    | nil =>
      cases ts with
      | cons _ _ => simp [check] at hc
      | nil =>
        cases Δ with
        | cons _ _ => simp [check] at hc
        | nil =>
          simp only [check] at hc
          have h := ih (.ctx Γ) hc
          simp only [check]
          gz_run
  | _ => simp [check] at hc

theorem gzArgsEqCons_lb (P : Pres) (d ds : Deriv) (ih1 : gzIH P d) (ih2 : gzIH P ds)
    (J : Judgement) (hc : check P J (.argsEqCons d ds) = true) :
    Tree.gzRunGe gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsEqConsF
      (gtBool (check P J (.argsEqCons d ds))) (2500 * (gxDerivSize d + gxDerivSize ds) + 1300) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => simp [check] at hc
    | cons s ss =>
      cases ts with
      | nil => simp [check] at hc
      | cons t ts =>
        cases Δ with
        | nil => simp [check] at hc
        | cons A Δ =>
          simp only [check, Bool.and_eq_true] at hc
          have h1 := ih1 (.tmEq Γ s t (A.subst σ)) hc.1
          have h2 := ih2 (.argsEq Γ σ ss ts Δ) hc.2
          have h3 := Tree.gzRunGe.ofLe (gcSubstS_cost σ A)
          simp only [check]
          gz_run
  | _ => simp [check] at hc

/-! ## The checker -/

/-- **On an accepted derivation, the first-order checker weighs at least
2,500 per node.** -/
theorem gzChk_lb (P : Pres) (d : Deriv) : gzIH P d := by
  induction d with
  | teleNil => intro J hc; have h := gzTeleNil_lb P J hc; gz_run
  | teleCons dA dΔ ihA ihΔ => intro J hc; have h := gzTeleCons_lb P dA dΔ ihA ihΔ J hc; gz_run
  | sortSym d ih => intro J hc; have h := gzSortSym_lb P d ih J hc; gz_run
  | var d ih => intro J hc; have h := gzVar_lb P d ih J hc; gz_run
  | op d ih => intro J hc; have h := gzOp_lb P d ih J hc; gz_run
  | conv A d1 d2 ih1 ih2 => intro J hc; have h := gzConv_lb P A d1 d2 ih1 ih2 J hc; gz_run
  | refl d ih => intro J hc; have h := gzRefl_lb P d ih J hc; gz_run
  | symm d ih => intro J hc; have h := gzSymm_lb P d ih J hc; gz_run
  | trans u d1 d2 ih1 ih2 => intro J hc; have h := gzTrans_lb P u d1 d2 ih1 ih2 J hc; gz_run
  | convEq A d1 d2 ih1 ih2 => intro J hc; have h := gzConvEq_lb P A d1 d2 ih1 ih2 J hc; gz_run
  | opCong d ih => intro J hc; have h := gzOpCong_lb P d ih J hc; gz_run
  | ax k σ d ih => intro J hc; have h := gzAx_lb P k σ d ih J hc; gz_run
  | sortRefl d ih => intro J hc; have h := gzSortRefl_lb P d ih J hc; gz_run
  | sortSymm d ih => intro J hc; have h := gzSortSymm_lb P d ih J hc; gz_run
  | sortTrans B d1 d2 ih1 ih2 => intro J hc; have h := gzSortTrans_lb P B d1 d2 ih1 ih2 J hc; gz_run
  | sortCong d ih => intro J hc; have h := gzSortCong_lb P d ih J hc; gz_run
  | sortAx k σ d ih => intro J hc; have h := gzSortAx_lb P k σ d ih J hc; gz_run
  | argsNil d ih => intro J hc; have h := gzArgsNil_lb P d ih J hc; gz_run
  | argsCons d1 d2 ih1 ih2 => intro J hc; have h := gzArgsCons_lb P d1 d2 ih1 ih2 J hc; gz_run
  | argsEqNil d ih => intro J hc; have h := gzArgsEqNil_lb P d ih J hc; gz_run
  | argsEqCons d1 d2 ih1 ih2 => intro J hc; have h := gzArgsEqCons_lb P d1 d2 ih1 ih2 J hc; gz_run

/-- **Every accepting run of the checker tree costs at least 2,500 steps per
node of the derivation**, for every presentation and judgement. -/
theorem gzCheckT_size {P : Pres} {J : Judgement} {d : Deriv} {m : Nat}
    (h : Tree.EvalC gxCheckT (gtEnc P J d) Tree.tt m) : 2500 * gxDerivSize d + 18 ≤ m := by
  have hc : check P J d = true := gxCheckT_tt.1 h.eval
  obtain ⟨k, n, hrun, hw⟩ := (gzChk_lb P d J hc).toRunC
  have e := (h.det (gcCheckT_sim hrun)).2
  omega

/-- Within budget `k` only derivations of at most `(k - 18) / 2500` nodes are
accepted. -/
theorem gzProv_size {P : Pres} {k : Nat} {J : Judgement} (h : glProv P k J) :
    ∃ d, check P J d = true ∧ 2500 * gxDerivSize d + 18 ≤ k := by
  obtain ⟨d, m, hm, hc⟩ := h
  exact ⟨d, gxCheckT_tt.1 hc.eval, by have := gzCheckT_size hc; omega⟩

/-! ## The context of `n` copies of `M` -/

/-- A derivation of the sort `M` of monoids, in any context, is a derivation
of that context under two nodes. -/
theorem gzMonSort (Γ : Ctx) (d : Deriv) (h : check Mon.pres (.sort Γ Mon.M) d = true) :
    ∃ dΓ, d = .sortSym (.argsNil dΓ) ∧ check Mon.pres (.ctx Γ) dΓ = true := by
  cases d with
  | sortSym dσ =>
    cases dσ with
    | argsNil dΓ => exact ⟨dΓ, rfl, by simpa [check, Mon.M, Mon.pres] using h⟩
    | _ => simp [check, Mon.M, Mon.pres] at h
  | _ => simp [check] at h

/-- Derivations of telescopes of copies of `M`: `M` (`a` times) `⊢ M, …, M`
(`b` times) needs `4 (2^(a+b) − 2^a) + 1` nodes. -/
theorem gzMonTele : ∀ (s : Nat) (d : Deriv) (a b : Nat), gxDerivSize d ≤ s →
    check Mon.pres (.tele (List.replicate a Mon.M) (List.replicate b Mon.M)) d = true →
    4 * 2 ^ (a + b) + 1 ≤ gxDerivSize d + 4 * 2 ^ a := by
  intro s
  induction s with
  | zero =>
    intro d a b hs _
    cases d <;> simp [gxDerivSize] at hs
  | succ s ih =>
    intro d a b hs h
    cases d with
    | teleNil =>
      cases b with
      | zero => simp only [gxDerivSize, Nat.add_zero]; omega
      | succ b => simp [check, List.replicate_succ] at h
    | teleCons dA dΔ =>
      cases b with
      | zero => simp [check] at h
      | succ b =>
        simp only [List.replicate_succ, check, Bool.and_eq_true] at h
        obtain ⟨dΓ, rfl, hΓ⟩ := gzMonSort _ _ h.1
        have h2 := h.2
        rw [← gcRep_snoc] at h2
        simp only [gxDerivSize] at hs ⊢
        have i1 := ih dΓ 0 a (by omega) hΓ
        have i2 := ih dΔ (a + 1) b (by omega) h2
        simp only [Nat.zero_add, Nat.pow_zero] at i1
        rw [show a + 1 + b = a + b + 1 by omega, Nat.pow_succ, Nat.pow_succ] at i2
        rw [show a + (b + 1) = a + b + 1 by omega, Nat.pow_succ]
        omega
    | _ => simp [check] at h

/-- **Every accepted derivation of the context of `n` copies of `M` has at
least `4 · 2ⁿ − 3` nodes.** -/
theorem gzMonCtx_nodes (n : Nat) (d : Deriv)
    (h : check Mon.pres (.ctx (List.replicate n Mon.M)) d = true) :
    4 * 2 ^ n ≤ gxDerivSize d + 3 := by
  have := gzMonTele _ d 0 n (Nat.le_refl _) h
  simp only [Nat.zero_add, Nat.pow_zero] at this
  omega

/-- The context of `n` copies is accepted by the checker tree, at some cost:
the bound below is not vacuous. -/
theorem gzMonCtx_accepted (n : Nat) :
    ∃ d m, Tree.EvalC gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d) Tree.tt m := by
  obtain ⟨d, hd⟩ := check_complete (gcMonCtx n)
  obtain ⟨m, hm⟩ := (gxCheckT_tt.2 hd).cost
  exact ⟨d, m, hm⟩

/-- **Accepting the context of `n` copies of `M` costs exponentially many
steps**: at least `2500 (4 · 2ⁿ − 3) + 18`, whatever the derivation. -/
theorem gzMonCtx_cost {n m : Nat} {d : Deriv}
    (h : Tree.EvalC gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d) Tree.tt m) :
    2500 * (4 * 2 ^ n - 3) + 18 ≤ m := by
  have h1 := gzCheckT_size h
  have h2 := gzMonCtx_nodes n d (gxCheckT_tt.1 h.eval)
  omega

/-- Within budget `k`, the context of `n` copies is provable only if
`2500 (4 · 2ⁿ − 3) + 18 ≤ k`. -/
theorem gzMonCtx_budget {n k : Nat} (h : glProv Mon.pres k (.ctx (List.replicate n Mon.M))) :
    2500 * (4 * 2 ^ n - 3) + 18 ≤ k := by
  obtain ⟨d, m, hm, hc⟩ := h
  have := gzMonCtx_cost hc
  omega

end Gat
end TreeCalculus
