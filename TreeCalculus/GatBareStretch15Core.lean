/-
# A linear program-name obstruction in the literal original S₁ checker

UNCOMPILED checkpoint. No checker, axiom scheme, numeral or bot is replaced.
The auxiliary interpretation below is used only to prove a lower bound on
original certificates. Boxes retain exactly `gpwTrue gpbAx`'s meaning.

`r15BareStretch_program_bound` replaces the doubly exponential general
conclusion-size ceiling by a linear ceiling for the *program* named by an
evaluation theorem. The input and returned value need not satisfy this bound.
Seals and box congruence retain their full original semantics.

Not proved here. The eventual literal equal-budget defection proposition is
open. This obstruction only applies when the actual program is larger than
both the certificate budget and `gpwSearchT`. It does not yield a growing
diagonal family: the actual diagonal source has logarithmic numeral size.
Certificate node count is not checker runtime, evaluation steps, allocation,
live storage or expanded output size.
-/
import TreeCalculus.GatBoundConExecBareDiag

namespace TreeCalculus
namespace Gat

/-- Original truth with a ceiling on programs in evaluation atoms only. -/
def r15BareStretchTruth (B : Nat) : Tree → Prop
  | .fork .leaf (.fork A C) => r15BareStretchTruth B A → r15BareStretchTruth B C
  | .fork (.stem .leaf) (.fork f (.fork x v)) =>
      (∃ n, Tree.ap n f x = some v) ∧ f.size ≤ B
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork f x)) =>
      ∃ n c, Tree.ap n f x = some c ∧ gpwPrv gpbAx (gpwVal kN) c
  | _ => False

/-- Every box has precisely its original interpretation, even if its
sentence contains programs exceeding the auxiliary ceiling. -/
theorem r15BareStretch_box (B : Nat) (kN f x : Tree) :
    r15BareStretchTruth B (gpwBox kN f x) ↔ gpwTrue gpbAx (gpwBox kN f x) :=
  Iff.rfl

theorem r15BareStretch_chain (B : Nat) : ∀ hs kN s,
    r15BareStretchTruth B (gpwChain hs (gpwQ kN s)) ↔
      gpwTrue gpbAx (gpwChain hs (gpwQ kN s))
  | .leaf, _, _ => Iff.rfl
  | .stem _, _, _ => Iff.rfl
  | .fork e r, kN, s => by
    change (_ → r15BareStretchTruth B (gpwChain r (gpwQ kN s))) ↔
      (_ → gpwTrue gpbAx (gpwChain r (gpwQ kN s)))
    constructor
    · intro h hb
      exact (r15BareStretch_chain B r kN s).1 (h hb)
    · intro h hb
      exact (r15BareStretch_chain B r kN s).2 (h hb)

/-- Axiom validity charges the source payload, plus the one fixed search
program explicitly supplied by R1 and R3. R4 remains genuinely vacuous only
because its *two actual evaluation premises* contradict determinism. -/
theorem r15BareStretch_axioms (B : Nat) (hS : gpwSearchT.size ≤ B)
    (Y : Tree) (hY : Y.size + 2 ≤ B) :
    r15BareStretchTruth B (gpbOut gpwSearchT Y) := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩
  · exact fun h => h
  · exact fun h => h
  · change gpwTrue gpbAx (gpwQ (gfbFst p) (gfbSnd p)) → _
    intro h
    exact ⟨gfbR1_true gpbAx (gfbFst p) (gfbSnd p) h, hS⟩
  · change (gpwTrue gpbAx (gpwQ p q) → False) → _
    intro h
    exact ⟨gpbR3_true gpbAx p q h, hS⟩
  · change ((_ ∧ _) → (_ ∧ _) → _)
    intro ht hf
    obtain ⟨n, hn⟩ := ht.1
    obtain ⟨m, hm⟩ := hf.1
    exact False.elim (gpbTT_ne_FF (gpvAp_det hn hm))
  · exact fun h => h
  · change ((_ ∧ _) → (_ ∧ _) → (_ ∧ _) → _)
    intro hx hy hz
    refine ⟨gfbR2_true gpbAx x y _ _ _ _ hx.1 hy.1 hz.1, ?_⟩
    simp only [Tree.size] at hY ⊢
    omega

/-- Restricted soundness, for a fixed ceiling exceeding the entire stored
certificate. Internal templates use original filling, not a capped-box rule. -/
theorem r15BareStretch_sound {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) :
    ∀ B, gpwSearchT.size ≤ B → t.size ≤ B → ctx = .leaf →
      r15BareStretchTruth B s := by
  induction h with
  | k => intro B _ _ _; exact fun h _ => h
  | s => intro B _ _ _; exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | @mp ctx p q A C c1 c2 hp hq ihp ihq =>
    intro B hS ht he
    have hps : p.size ≤ B := by simp only [gpwPMP, Tree.size] at ht; omega
    have hqs : q.size ≤ B := by simp only [gpwPMP, Tree.size] at ht; omega
    exact (ihp B hS hps he) (ihq B hS hqs he)
  | @run ctx n f x v hv =>
    intro B _ ht _
    exact ⟨⟨_, hv⟩, by simp only [gpwPRun, Tree.size] at ht; omega⟩
  | nec hp hc _ =>
    intro B _ _ he
    subst he
    exact gpwQ_true.2 ⟨_, _, hp, hc⟩
  | bc h1 h2 =>
    intro B _ _ _
    rintro ⟨n, s, hs, hp⟩
    have he := gpvAp_det hs h1
    subst he
    exact ⟨_, _, h2, hp⟩
  | @tmpl ctx hs kN T s c hT hc _ =>
    intro B _ _ _
    apply (r15BareStretch_chain B hs kN s).2
    exact gpwChain_true _ _ (fun hctx =>
      gpwQ_true.2 (gpwPrv_mono hc (gpwFill hT hctx)))
  | hyp hi =>
    intro B _ _ he
    subst he
    simp [gpwNth] at hi
  | @ax ctx n Y s hv =>
    intro B hS ht _
    have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
    subst he
    apply r15BareStretch_axioms B hS Y
    simp only [gpwPAx, Tree.size] at ht
    omega

/-- Every original closed certificate of an evaluation theorem stores enough
nodes to name its program, except for the fixed search program in R1/R3. -/
theorem r15BareStretch_program_bound {k : Nat} {f x v : Tree}
    (h : gpwPrv gpbAx k (gpwEv f x v)) :
    f.size ≤ max gpwSearchT.size k := by
  obtain ⟨t, c, ht, hc⟩ := h
  have hs := gpwR_size ht rfl
  exact (r15BareStretch_sound ht _ (Nat.le_max_left _ _)
    (by have := Nat.le_max_right gpwSearchT.size k; omega) rfl).2

/-- The lower bound applies to literal successful calls of the old checker. -/
theorem r15BareStretch_checked_program_bound {t f x v : Tree} {c : Nat}
    (h : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) :
    f.size ≤ max gpwSearchT.size t.size := by
  have hr := gpwChk_iff.1 h
  exact r15BareStretch_program_bound
    ⟨t, c, hr, by have := gpwR_size hr rfl; omega⟩

/-- The fixed-search exception is always strictly smaller than this actual
source. No evaluation of the enormous fixed search tree is performed. -/
theorem r15BareStretch_source_gt_search (k j : Nat) :
    gpwSearchT.size < (gbsBareP k j).size := by
  simp only [gbsBareP, gbsBarePBOf, gbsBareP1, gbsBareC1, gbsBareQ1,
    gbsBareV1, gbsBareQ1B, gbsBarePBE, gbsBareD, gbsBareC2, gbsBareQ2,
    gbsBareQ2B, gpbI, gfbComp, gfbSelf, gfbEvE, gfbSelfE, gfbStemE,
    gpvMkF, Tree.Expr.abs, Tree.Expr.lam, gfbDB, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = S
  generalize gpbAx.size = A
  omega

/-- Exact syntax of the two original self-play queries. -/
def r15BareStretchFirst (k j : Nat) : Tree :=
  gpwEv (gbsBareP k j) (gbsBareP k j) Tree.tt

def r15BareStretchSecond (k j : Nat) : Tree :=
  gpwEv (gbsBareP k j) gfbDB Tree.ff

theorem r15BareStretch_first_lower {k j m : Nat}
    (h : gpwPrv gpbAx m (r15BareStretchFirst k j)) :
    (gbsBareP k j).size ≤ max gpwSearchT.size m :=
  r15BareStretch_program_bound h

theorem r15BareStretch_second_lower {k j m : Nat}
    (h : gpwPrv gpbAx m (r15BareStretchSecond k j)) :
    (gbsBareP k j).size ≤ max gpwSearchT.size m :=
  r15BareStretch_program_bound h

/-- For the original bare source the fixed-search exception disappears:
every second-query certificate really has at least the source's node count. -/
theorem r15BareStretch_second_source_lower {k j m : Nat}
    (h : gpwPrv gpbAx m (r15BareStretchSecond k j)) :
    (gbsBareP k j).size ≤ m := by
  have hb := r15BareStretch_second_lower h
  have hs := r15BareStretch_source_gt_search k j
  omega

theorem r15BareStretch_first_source_lower {k j m : Nat}
    (h : gpwPrv gpbAx m (r15BareStretchFirst k j)) :
    (gbsBareP k j).size ≤ m := by
  have hb := r15BareStretch_first_lower h
  have hs := r15BareStretch_source_gt_search k j
  omega

/-- Exact numeral multiplicities in a certificate-length necessary condition. -/
theorem r15BareStretch_second_numeral_lower {k j m : Nat}
    (h : gpwPrv gpbAx m (r15BareStretchSecond k j)) :
    gbsBarePc + 2 * (gpwN k).size + 3 * (gpwN j).size ≤ m := by
  simpa only [gbsBareP_size] using r15BareStretch_second_source_lower h

theorem r15BareStretch_first_failure {k j : Nat}
    (h : max gpwSearchT.size k < (gbsBareP k j).size) :
    ¬ gpwPrv gpbAx k (r15BareStretchFirst k j) :=
  fun hp => Nat.not_le_of_gt h (r15BareStretch_first_lower hp)

theorem r15BareStretch_defect {k j : Nat}
    (h : max gpwSearchT.size k < (gbsBareP k j).size) :
    Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.ff := by
  apply (gbsBareP_defect_iff k j _).2
  exact fun hp => r15BareStretch_first_failure h hp.1

/-- A concrete equal-budget interval is covered without a second-query
assumption. This interval is bounded, as shown in the Family module. -/
theorem r15BareStretch_diagonal_source_defect {k : Nat}
    (hk : k < gbsBarePc + 5 * (gpwN k).size) :
    Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.ff := by
  apply (gbsBareP_defect_iff k k _).2
  intro hp
  have hl := r15BareStretch_first_source_lower hp.1
  rw [gbsBareP_size] at hl
  omega

/-- The unresolved original diagonal, without a replacement modality. -/
def r15BareStretchDiagonalResidual : Prop :=
  ∃ k₀, ∀ k, k₀ ≤ k → Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.ff

end Gat
end TreeCalculus
