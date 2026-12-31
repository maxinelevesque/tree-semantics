/-
# Full-ground source beta and fixed-point equations

**`irs14FullBeta`** and **`irs14FullFixSource`** prove actual unrestricted
source beta and source fix unfolding at every full source type. Their proof extends the direct binary ordinary-substitution argument
to the full Bool/Nat/product/arrow/box source, retaining paired literal code
and unrestricted recursion. Ordinary arguments remain delayed, including
ones that diverge. Mixed binders use literal paired modal coherence.

Not proved here. No finite-index transitivity is assumed. Full permitted-context
equation soundness and categorical naturality remain separate obligations.
-/
import TreeCalculus.IntRecSourceFullSubstitution

namespace TreeCalculus

open Tree

theorem irs14FullOsubst_id (M : irs14Tm) : M.osubst irs14Tm.v = M := by
  induction M with
  | mv i => rfl
  | v k => rfl
  | lam A M ih =>
    have he : irs14FullOUp irs14Tm.v = irs14Tm.v := by
      funext k
      cases k <;> rfl
    simpa only [irs14Tm.osubst, he] using congrArg (irs14Tm.lam A) ih
  | app M N ih1 ih2 => simp only [irs14Tm.osubst, ih1, ih2]
  | pair M N ih1 ih2 => simp only [irs14Tm.osubst, ih1, ih2]
  | fst M ih => simp only [irs14Tm.osubst, ih]
  | snd M ih => simp only [irs14Tm.osubst, ih]
  | tru => rfl
  | fls => rfl
  | ite M N P ih1 ih2 ih3 => simp only [irs14Tm.osubst, ih1, ih2, ih3]
  | box M ih => rfl
  | letbox M N ih1 ih2 => simpa only [irs14Tm.osubst, irs14Tm.mren, ih1, ih2]
  | fix A M ih => rfl
  | eqc A => rfl
  | numeral n => rfl
  | succ => rfl
  | pred => rfl
  | iszero => rfl


/-- Eliminate the forcing overhead on the left without dropping its cost. -/
theorem irs14FullVar_left {A : irs14Ty} {n i : Nat} {δ : Nat → Tree} {γ c η d γ' : Tree}
    (hp : Eval (ircProj i) γ (.fork c η)) (h : irbRun (irs14FullRel A) n c η d γ') :
    irbRun (irs14FullRel A) n (irs14FullC δ (.v i)) γ d γ' := by
  intro r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2.eval.det hp
    obtain ⟨k, hk, hkm⟩ := irs14CbnForce_invC e3
    obtain ⟨s, hs, hrs⟩ := h r k hk (by omega)
    exact ⟨s, hs, irs14FullRel_mono _ (by omega) hrs⟩

/-- Add the uncharged target forcing overhead on the right. -/
theorem irs14FullVar_right {A : irs14Ty} {n i : Nat} {δ : Nat → Tree} {γ c η d γ' : Tree}
    (hp : Eval (ircProj i) γ' (.fork d η)) (h : irbRun (irs14FullRel A) n c γ d η) :
    irbRun (irs14FullRel A) n c γ (irs14FullC δ (.v i)) γ' := by
  intro r m hev hm
  obtain ⟨s, hs, hrs⟩ := h r m hev hm
  refine ⟨s, ?_, hrs⟩
  simpa only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] using
    (Eval.s (Eval.k irs14Force _) hp (irs14Force_eval hs))

/-- The beta substitution view is derived from typed N, even under arbitrary
future binders, using direct renaming rather than relation transitivity. -/
theorem irs14FullBetaView_left {Δ Γ : List irs14Ty} {N : irs14Tm} {A : irs14Ty}
    (hN : irs14Has Δ Γ N A) {n : Nat} {δ : Nat → Tree} {γ γ' : Tree}
    (hδ : irs14FullMod Δ n δ) (hγ : irs14FullEnv Γ n γ γ') :
    irs14FullSubView (A :: Γ) irs14Tm.v (irs14FullOInst N) n δ
      (.fork γ (.fork (irs14FullC δ N) γ)) γ' := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    have hview : irs14FullView Γ id (fun k => k + Θ.length) j γ g' := by
      intro k C hk
      obtain ⟨a, a', ha, ha', haa⟩ := irs14FullEnv_proj hk (irs14FullEnv_mono hj hγ)
      exact ⟨a, a', ha, irs14FullPrefix_right hp ha', haa⟩
    have hrun := irs14FullOrdRen hN id (fun k => k + Θ.length) j δ γ g'
      (irs14FullMod_mono hj hδ) hview
    simp only [irs14FullOren_id] at hrun
    simpa only [irs14Tm.oren, irs14FullOInst, Nat.zero_add] using
      irs14FullVar_left (δ := δ) (irs14FullPrefix_left hp (ircProj_eval_zero _ _)) hrun
  | succ i =>
    obtain ⟨a, a', ha, ha', haa⟩ := irs14FullEnv_proj (by simpa using hi) (irs14FullEnv_mono hj hγ)
    simpa only [irs14Tm.oren, irs14FullOInst] using
      irs14FullVars (δ := δ) (irs14FullPrefix_left hp (ircProj_eval_succ ha))
        (irs14FullPrefix_right hp ha') haa

/-- The mirrored beta substitution view is derived independently. -/
theorem irs14FullBetaView_right {Δ Γ : List irs14Ty} {N : irs14Tm} {A : irs14Ty}
    (hN : irs14Has Δ Γ N A) {n : Nat} {δ : Nat → Tree} {γ γ' : Tree}
    (hδ : irs14FullMod Δ n δ) (hγ : irs14FullEnv Γ n γ γ') :
    irs14FullSubView (A :: Γ) (irs14FullOInst N) irs14Tm.v n δ γ
      (.fork γ' (.fork (irs14FullC δ N) γ')) := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    have hview : irs14FullView Γ (fun k => k + Θ.length) id j g γ' := by
      intro k C hk
      obtain ⟨a, a', ha, ha', haa⟩ := irs14FullEnv_proj hk (irs14FullEnv_mono hj hγ)
      exact ⟨a, a', irs14FullPrefix_left hp ha, ha', haa⟩
    have hrun := irs14FullOrdRen hN (fun k => k + Θ.length) id j δ g γ'
      (irs14FullMod_mono hj hδ) hview
    simp only [irs14FullOren_id] at hrun
    simpa only [irs14Tm.oren, irs14FullOInst, Nat.zero_add] using
      irs14FullVar_right (δ := δ) (irs14FullPrefix_right hp (ircProj_eval_zero _ _)) hrun
  | succ i =>
    obtain ⟨a, a', ha, ha', haa⟩ := irs14FullEnv_proj (by simpa using hi) (irs14FullEnv_mono hj hγ)
    simpa only [irs14Tm.oren, irs14FullOInst] using
      irs14FullVars (δ := δ) (irs14FullPrefix_left hp ha)
        (irs14FullPrefix_right hp (ircProj_eval_succ ha')) haa

/-- Both directed CBN simulations, without asserting finite-index transitivity. -/
def irs14FullBoth (Δ Γ : List irs14Ty) (M N : irs14Tm) (A : irs14Ty) : Prop :=
  irs14FullSem Δ Γ M N A ∧ irs14FullSem Δ Γ N M A

/-- **Unrestricted source beta**, with the actual syntactically substituted RHS. -/
theorem irs14FullBeta {Δ Γ : List irs14Ty} {M N : irs14Tm} {A B : irs14Ty}
    (hM : irs14Has Δ (A :: Γ) M B) (hN : irs14Has Δ Γ N A) :
    irs14FullBoth Δ Γ (.app (.lam A M) N) (M.osubst (irs14FullOInst N)) B := by
  constructor
  · intro n δ γ γ' hδ hγ r m hev hm
    change EvalC (.fork (.stem (irs14FullC δ (.lam A M)))
      ((irs14ThunkT (irs14FullTmpl N)).plug δ)) γ r m at hev
    cases hev with
    | s e1 e2 e3 =>
      cases e1.eval.det (irs14Full_lam δ A M γ)
      cases e2.eval.det (irs14Thunk_eval δ _ γ)
      obtain ⟨k, hk, hkm⟩ := ircClo_apply_inv e3
      obtain ⟨s, hs, hrs⟩ := irs14FullSubst hM irs14Tm.v (irs14FullOInst N) n δ
        (.fork γ (.fork (irs14FullC δ N) γ)) γ' hδ (irs14FullBetaView_left hN hδ hγ)
        r k (by simpa only [irs14FullOsubst_id, irs14FullC] using hk) (by omega)
      exact ⟨s, hs, irs14FullRel_mono B (by omega) hrs⟩
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨s, hs, hrs⟩ := irs14FullSubst hM (irs14FullOInst N) irs14Tm.v n δ γ
      (.fork γ' (.fork (irs14FullC δ N) γ')) hδ (irs14FullBetaView_right hN hδ hγ)
      r m hev hm
    exact ⟨s, irs14Full_beta (by simpa only [irs14FullOsubst_id] using hs), hrs⟩

/-- **Actual source fix unfolding for the CBN compiler**, at every existing type. -/
theorem irs14FullFixSource {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty}
    (hM : irs14Has Δ [.box A] M A) :
    irs14FullBoth Δ Γ (.fix A M) (M.osubst (irs14FullOInst (.box (.fix A M)))) A := by
  have hN : irs14Has Δ [] (.box (.fix A M)) (.box A) := .box (.fix hM)
  constructor
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨k, hk, hkm⟩ := irs14FullFix_unfoldC hev
    obtain ⟨s, hs, hrs⟩ := irs14FullSubst hM irs14Tm.v (irs14FullOInst (.box (.fix A M))) n δ
      (.fork .leaf (.fork (irs14FullC δ (.box (.fix A M))) .leaf)) γ' hδ
      (irs14FullBetaView_left hN hδ (γ := .leaf) (γ' := γ') trivial)
      r k (by simpa only [irs14FullOsubst_id, irs14FullC, irs14FullTmpl, ircK, IrcT.plug, irs14FullDiagonalEnv] using hk) (by omega)
    exact ⟨s, hs, irs14FullRel_mono A (by omega) hrs⟩
  · intro n δ γ γ' hδ hγ r m hev hm
    obtain ⟨s, hs, hrs⟩ := irs14FullSubst hM (irs14FullOInst (.box (.fix A M))) irs14Tm.v n δ γ
      (.fork .leaf (.fork (irs14FullC δ (.box (.fix A M))) .leaf)) hδ
      (irs14FullBetaView_right hN hδ (γ := γ) (γ' := .leaf) trivial) r m hev hm
    exact ⟨s, irs14FullFix_unfold.mpr (by simpa only [irs14FullOsubst_id, irs14FullC, irs14FullTmpl, ircK, IrcT.plug, irs14FullDiagonalEnv] using hs), hrs⟩

end TreeCalculus
