/-
# Unrestricted syntactic CBN beta and the source fix equation

**`irs14CbnBeta`** relates `(lambda A M) N` to the actual source term
`M.osubst (ircOInst N)` in both directed CBN simulations, for every typed
argument including divergent ones. The prefix-stable substitution views
are constructed from the typed argument using direct renaming simulation.
**`irs14CbnFixSource`** validates the actual syntactically unfolded fix RHS
at every existing result type, with free modal variables and quoted closures.

Not proved here. Contextual source-equation soundness and integration of Nat
with the injective-AST forcing representation are separate obligations.
-/
import TreeCalculus.IntRecSourceSubstitution

namespace TreeCalculus

open Tree

/-- Eliminate the forcing overhead on the left without dropping its cost. -/
theorem irs14CbnVar_left {A : IrcTy} {n i : Nat} {δ : Nat → Tree} {γ c η d γ' : Tree}
    (hp : Eval (ircProj i) γ (.fork c η)) (h : irbRun (irs14CbnRel A) n c η d γ') :
    irbRun (irs14CbnRel A) n (irs14CbnC δ (.v i)) γ d γ' := by
  intro r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2.eval.det hp
    obtain ⟨k, hk, hkm⟩ := irs14CbnForce_invC e3
    obtain ⟨s, hs, hrs⟩ := h r k hk (by omega)
    exact ⟨s, hs, irs14CbnRel_mono _ (by omega) hrs⟩

/-- Add the uncharged target forcing overhead on the right. -/
theorem irs14CbnVar_right {A : IrcTy} {n i : Nat} {δ : Nat → Tree} {γ c η d γ' : Tree}
    (hp : Eval (ircProj i) γ' (.fork d η)) (h : irbRun (irs14CbnRel A) n c γ d η) :
    irbRun (irs14CbnRel A) n c γ (irs14CbnC δ (.v i)) γ' := by
  intro r m hev hm
  obtain ⟨s, hs, hrs⟩ := h r m hev hm
  refine ⟨s, ?_, hrs⟩
  simpa only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] using
    (Eval.s (Eval.k irs14Force _) hp (irs14Force_eval hs))

/-- The beta substitution view is derived from typed N, even under arbitrary
future binders, using direct renaming rather than relation transitivity. -/
theorem irs14CbnBetaView_left {Δ Γ : List IrcTy} {N : IrcTm} {A : IrcTy}
    (hN : IrcHas Δ Γ N A) {n : Nat} {δ : Nat → Tree} {γ γ' : Tree}
    (hδ : irs14CbnMod Δ n δ) (hγ : irs14CbnEnv Γ n γ γ') :
    irs14CbnSubView (A :: Γ) IrcTm.v (ircOInst N) n δ
      (.fork γ (.fork (irs14CbnC δ N) γ)) γ' := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    have hview : irs14CbnView Γ id (fun k => k + Θ.length) j γ g' := by
      intro k C hk
      obtain ⟨a, a', ha, ha', haa⟩ := irs14CbnEnv_proj hk (irs14CbnEnv_mono hj hγ)
      exact ⟨a, a', ha, irs14CbnPrefix_right hp ha', haa⟩
    have hrun := irs14CbnRen hN id (fun k => k + Θ.length) j δ γ g'
      (irs14CbnMod_mono hj hδ) hview
    simp only [irs14Oren_id] at hrun
    simpa only [IrcTm.oren, ircOInst, Nat.zero_add] using
      irs14CbnVar_left (δ := δ) (irs14CbnPrefix_left hp (ircProj_eval_zero _ _)) hrun
  | succ i =>
    obtain ⟨a, a', ha, ha', haa⟩ := irs14CbnEnv_proj (by simpa using hi) (irs14CbnEnv_mono hj hγ)
    simpa only [IrcTm.oren, ircOInst] using
      irs14CbnVars (δ := δ) (irs14CbnPrefix_left hp (ircProj_eval_succ ha))
        (irs14CbnPrefix_right hp ha') haa

/-- The mirrored beta substitution view is derived independently. -/
theorem irs14CbnBetaView_right {Δ Γ : List IrcTy} {N : IrcTm} {A : IrcTy}
    (hN : IrcHas Δ Γ N A) {n : Nat} {δ : Nat → Tree} {γ γ' : Tree}
    (hδ : irs14CbnMod Δ n δ) (hγ : irs14CbnEnv Γ n γ γ') :
    irs14CbnSubView (A :: Γ) (ircOInst N) IrcTm.v n δ γ
      (.fork γ' (.fork (irs14CbnC δ N) γ')) := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    have hview : irs14CbnView Γ (fun k => k + Θ.length) id j g γ' := by
      intro k C hk
      obtain ⟨a, a', ha, ha', haa⟩ := irs14CbnEnv_proj hk (irs14CbnEnv_mono hj hγ)
      exact ⟨a, a', irs14CbnPrefix_left hp ha, ha', haa⟩
    have hrun := irs14CbnRen hN (fun k => k + Θ.length) id j δ g γ'
      (irs14CbnMod_mono hj hδ) hview
    simp only [irs14Oren_id] at hrun
    simpa only [IrcTm.oren, ircOInst, Nat.zero_add] using
      irs14CbnVar_right (δ := δ) (irs14CbnPrefix_right hp (ircProj_eval_zero _ _)) hrun
  | succ i =>
    obtain ⟨a, a', ha, ha', haa⟩ := irs14CbnEnv_proj (by simpa using hi) (irs14CbnEnv_mono hj hγ)
    simpa only [IrcTm.oren, ircOInst] using
      irs14CbnVars (δ := δ) (irs14CbnPrefix_left hp ha)
        (irs14CbnPrefix_right hp (ircProj_eval_succ ha')) haa

/-- Both directed CBN simulations, without asserting finite-index transitivity. -/
def irs14CbnBoth (Δ Γ : List IrcTy) (M N : IrcTm) (A : IrcTy) : Prop :=
  irs14CbnSem Δ Γ M N A ∧ irs14CbnSem Δ Γ N M A

/-- **Unrestricted source beta**, with the actual syntactically substituted RHS. -/
theorem irs14CbnBeta {Δ Γ : List IrcTy} {M N : IrcTm} {A B : IrcTy}
    (hM : IrcHas Δ (A :: Γ) M B) (hN : IrcHas Δ Γ N A) :
    irs14CbnBoth Δ Γ (.app (.lam A M) N) (M.osubst (ircOInst N)) B := by
  constructor
  · intro n δ γ γ' hδ hγ r m hev hm
    change EvalC (.fork (.stem (irs14CbnC δ (.lam A M)))
      ((irs14ThunkT (irs14CbnTmpl N)).plug δ)) γ r m at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1.eval.det (irs14Cbn_lam δ A M γ)
      cases e2.eval.det (irs14Thunk_eval δ _ γ)
      obtain ⟨k, hk, hkm⟩ := ircClo_apply_inv e3
      obtain ⟨s, hs, hrs⟩ := irs14CbnSubst hM IrcTm.v (ircOInst N) n δ
        (.fork γ (.fork (irs14CbnC δ N) γ)) γ' hδ (irs14CbnBetaView_left hN hδ hγ)
        r k (by simpa only [irs14Osubst_id, irs14CbnC] using hk) (by omega)
      exact ⟨s, hs, irs14CbnRel_mono B (by omega) hrs⟩
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨s, hs, hrs⟩ := irs14CbnSubst hM (ircOInst N) IrcTm.v n δ γ
      (.fork γ' (.fork (irs14CbnC δ N) γ')) hδ (irs14CbnBetaView_right hN hδ hγ)
      r m hev hm
    exact ⟨s, irs14Cbn_beta (by simpa only [irs14Osubst_id] using hs), hrs⟩

/-- **Actual source fix unfolding for the CBN compiler**, at every existing type. -/
theorem irs14CbnFixSource {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ [.box A] M A) :
    irs14CbnBoth Δ Γ (.fix A M) (M.osubst (ircOInst (.box (.fix A M)))) A := by
  have hN : IrcHas Δ [] (.box (.fix A M)) (.box A) := .box (.fix hM)
  constructor
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨k, hk, hkm⟩ := irs14CbnFix_unfoldC hev
    obtain ⟨s, hs, hrs⟩ := irs14CbnSubst hM IrcTm.v (ircOInst (.box (.fix A M))) n δ
      (.fork .leaf (.fork (irs14CbnC δ (.box (.fix A M))) .leaf)) γ' hδ
      (irs14CbnBetaView_left hN hδ (γ := .leaf) (γ' := γ') trivial)
      r k (by simpa only [irs14Osubst_id, irs14CbnC, irs14CbnTmpl, ircK, IrcT.plug] using hk) (by omega)
    exact ⟨s, hs, irs14CbnRel_mono A (by omega) hrs⟩
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨s, hs, hrs⟩ := irs14CbnSubst hM (ircOInst (.box (.fix A M))) IrcTm.v n δ γ
      (.fork .leaf (.fork (irs14CbnC δ (.box (.fix A M))) .leaf)) hδ
      (irs14CbnBetaView_right hN hδ (γ := γ) (γ' := .leaf) trivial) r m hev hm
    exact ⟨s, irs14CbnFix_unfold.mpr (by simpa only [irs14Osubst_id, irs14CbnC, irs14CbnTmpl, ircK, IrcT.plug] using hs), hrs⟩

end TreeCalculus
