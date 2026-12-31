/-
# Positive evaluation provenance for the literal original S₁ checker

Every accepted closed evaluation atom has a derivation using only run
leaves and original R1/R2/R3 instances on MP paths of its certificate.
Implication is interpreted compositionally, so arbitrary MP intermediates
are covered. Boxes have exactly their original `gpwTrue gpbAx` meaning.
Necessitation, congruence and templates therefore cannot introduce a new
unboxed evaluation dependency. R4 is discharged by actual determinism.

Not proved here. The extracted derivation need not have the input's size:
propositional reasoning may duplicate dependencies. This is a dependency
theorem, not a normalization bound, proof-search bound, or diagonal result.
In particular an R2 dependency is not automatically an R3 dependency.
-/
import TreeCalculus.GatBareStretch15Core

namespace TreeCalculus
namespace Gat

/-- A certificate occurrence reached using only MP edges. Proofs stored
inside a quoted necessitation or a sealed template are opaque here. -/
inductive gbpAt : Tree → Tree → Prop where
  | refl (t : Tree) : gbpAt t t
  | left {l p q : Tree} : gbpAt l p → gbpAt l (gpwPMP p q)
  | right {l p q : Tree} : gbpAt l q → gbpAt l (gpwPMP p q)

theorem gbpAt_trans {a b c : Tree} (hab : gbpAt a b) (hbc : gbpAt b c) :
    gbpAt a c := by
  induction hbc with
  | refl => exact hab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem gbpAt_size {a b : Tree} (h : gbpAt a b) : a.size ≤ b.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => simp only [gpwPMP, Tree.size]; omega
  | right _ ih => simp only [gpwPMP, Tree.size]; omega

/-- Active occurrences in an accepted closed proof are themselves accepted
closed proofs. This concerns actual original-checker certificates. -/
theorem gbpAt_accepted {l t : Tree} (hl : gbpAt l t) :
    ∀ {s : Tree} {c : Nat}, GpwChkR gpbAx .leaf t s c →
      ∃ A a, GpwChkR gpbAx .leaf l A a := by
  induction hl with
  | refl => intro s c h; exact ⟨s, c, h⟩
  | left _ ih => intro s c h; cases h with | mp hp hq => exact ih hp
  | right _ ih => intro s c h; cases h with | mp hp hq => exact ih hq

/-- An actual accepted original axiom leaf, together with its MP path. -/
def gbpAxAt (t Y : Tree) : Prop :=
  ∃ u, gbpAt (gpwPAx u Y) t ∧
    Tree.ap (gpwFuel u) gpbAx Y = some (gpbOut gpwSearchT Y)

theorem gbpAxAt_mono {t t' Y : Tree} (h : gbpAxAt t Y) (ht : gbpAt t t') :
    gbpAxAt t' Y := by
  obtain ⟨u, hu, hv⟩ := h
  exact ⟨u, gbpAt_trans hu ht, hv⟩

theorem gbpAxAt_checked {t Y : Tree} (h : gbpAxAt t Y) :
    ∃ u, gbpAt (gpwPAx u Y) t ∧
      gpwChk gpbAx .leaf (gpwPAx u Y) =
        some (gpbOut gpwSearchT Y, (gpwPAx u Y).size) := by
  obtain ⟨u, hu, hv⟩ := h
  have hr : GpwChkR gpbAx .leaf (gpwPAx u Y) (gpbOut gpwSearchT Y) _ := .ax hv
  have hc := gpwChk_of_R hr
  rw [gpwR_size hr rfl] at hc
  exact ⟨u, hu, hc⟩

/-- R1's actual parser is retained, including noncanonical payloads. -/
def gbpR1At (t kN φ : Tree) : Prop :=
  ∃ p, gbpAxAt t (.stem (.stem p)) ∧ gfbFst p = kN ∧ gfbSnd p = φ

/-- R2's actual parser is retained, including malformed projection tails. -/
def gbpR2At (t a b z az bz r : Tree) : Prop :=
  ∃ p, gbpAxAt t (.fork (.fork a b) p) ∧
    gfbFst p = z ∧ gfbFst (gfbSnd p) = az ∧
    gfbFst (gfbSnd (gfbSnd p)) = bz ∧ gfbSnd (gfbSnd (gfbSnd p)) = r

theorem gbpR1At_mono {t t' kN φ : Tree} (h : gbpR1At t kN φ) (ht : gbpAt t t') :
    gbpR1At t' kN φ := by
  obtain ⟨p, hp, hk, hφ⟩ := h
  exact ⟨p, gbpAxAt_mono hp ht, hk, hφ⟩

theorem gbpR2At_mono {t t' a b z az bz r : Tree}
    (h : gbpR2At t a b z az bz r) (ht : gbpAt t t') :
    gbpR2At t' a b z az bz r := by
  obtain ⟨p, hp, hz, ha, hb, hr⟩ := h
  exact ⟨p, gbpAxAt_mono hp ht, hz, ha, hb, hr⟩

/-- The supported R2 is an actual accepted leaf of the same certificate,
not just a semantically valid instance of the schema. -/
theorem gbpR2At_checked {t a b z az bz r : Tree}
    (h : gbpR2At t a b z az bz r) :
    ∃ p u, gbpAt (gpwPAx u (.fork (.fork a b) p)) t ∧
      gpwChk gpbAx .leaf (gpwPAx u (.fork (.fork a b) p)) =
        some (gfbR2 a b z az bz r, (gpwPAx u (.fork (.fork a b) p)).size) := by
  obtain ⟨p, hp, hz, ha, hb, hr⟩ := h
  obtain ⟨u, hu, hc⟩ := gbpAxAt_checked hp
  refine ⟨p, u, hu, ?_⟩
  simpa only [gpbOut, gpbR2Out, hz, ha, hb, hr] using hc

/-- Positive evaluation evidence supported by one original certificate.
Only the original R2 supplies composition. Reflection requires an actual
R1/R3 leaf AND the original box's truth/falsity, not a new modality. -/
inductive gbpEval (t : Tree) : Tree → Tree → Tree → Prop where
  | run (u f x v : Tree) : gbpAt (gpwPRun u f x) t →
      Tree.ap (gpwFuel u) f x = some v → gbpEval t f x v
  | r1 (kN φ : Tree) : gbpR1At t kN φ → gpwPrv gpbAx (gpwVal kN) φ →
      gbpEval t gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.tt
  | r3 (kN φ : Tree) : gbpAxAt t (.stem (.fork kN φ)) →
      (¬ gpwPrv gpbAx (gpwVal kN) φ) →
      gbpEval t gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff
  | step (a b z az bz r : Tree) : gbpR2At t a b z az bz r →
      gbpEval t a z az → gbpEval t b z bz → gbpEval t az bz r →
      gbpEval t (.fork (.stem a) b) z r

/-- Provenance evidence always describes the actual unchanged evaluator. -/
theorem gbpEval_sound {t f x v : Tree} (h : gbpEval t f x v) :
    ∃ n, Tree.ap n f x = some v := by
  induction h with
  | run u f x v _ hv => exact ⟨_, hv⟩
  | r1 kN φ _ hp => exact gfbR1_true gpbAx kN φ (gpwQ_true.2 hp)
  | r3 kN φ _ hn =>
    exact gpbR3_true gpbAx kN φ (fun hb => hn (gpwQ_true.1 hb))
  | step a b z az bz r _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    exact Tree.eval_iff_ap.1
      (Tree.Eval.s (Tree.ap_sound _ _ _ _ h1) (Tree.ap_sound _ _ _ _ h2)
        (Tree.ap_sound _ _ _ _ h3))

theorem gbpEval_eval {t f x v : Tree} (h : gbpEval t f x v) : Tree.Eval f x v :=
  Tree.eval_iff_ap.2 (gbpEval_sound h)

theorem gbpEval_mono {t t' f x v : Tree} (h : gbpEval t f x v) (ht : gbpAt t t') :
    gbpEval t' f x v := by
  induction h with
  | run u f x v hu hv => exact .run u f x v (gbpAt_trans hu ht) hv
  | r1 kN φ ha hp => exact .r1 kN φ (gbpR1At_mono ha ht) hp
  | r3 kN φ ha hn => exact .r3 kN φ (gbpAxAt_mono ha ht) hn
  | step a b z az bz r ha _ _ _ ih1 ih2 ih3 =>
    exact .step a b z az bz r (gbpR2At_mono ha ht) ih1 ih2 ih3

/-- Auxiliary interpretation only: evaluation atoms carry provenance;
boxes keep precisely their original meaning. -/
def gbpTruth (t : Tree) : Tree → Prop
  | .fork .leaf (.fork A B) => gbpTruth t A → gbpTruth t B
  | .fork (.stem .leaf) (.fork f (.fork x v)) => gbpEval t f x v
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork f x)) =>
      ∃ n c, Tree.ap n f x = some c ∧ gpwPrv gpbAx (gpwVal kN) c
  | _ => False

theorem gbpTruth_box (t kN f x : Tree) :
    gbpTruth t (gpwBox kN f x) ↔ gpwTrue gpbAx (gpwBox kN f x) := Iff.rfl

theorem gbpTruth_chain (t : Tree) : ∀ hs kN s,
    gbpTruth t (gpwChain hs (gpwQ kN s)) ↔
      gpwTrue gpbAx (gpwChain hs (gpwQ kN s))
  | .leaf, _, _ => Iff.rfl
  | .stem _, _, _ => Iff.rfl
  | .fork e r, kN, s => by
    change (_ → gbpTruth t (gpwChain r (gpwQ kN s))) ↔
      (_ → gpwTrue gpbAx (gpwChain r (gpwQ kN s)))
    constructor
    · intro h hb; exact (gbpTruth_chain t r kN s).1 (h hb)
    · intro h hb; exact (gbpTruth_chain t r kN s).2 (h hb)

/-- Every original axiom shape, with no R1--R4 restriction. R4's arbitrary
conclusion is harmless because its two actual evaluation premises conflict. -/
theorem gbpTruth_axioms {t Y : Tree} (hY : gbpAxAt t Y) :
    gbpTruth t (gpbOut gpwSearchT Y) := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | u | ⟨a, b⟩), v⟩
  · exact fun h => h
  · exact fun h => h
  · change gpwTrue gpbAx (gpwQ (gfbFst p) (gfbSnd p)) → _
    intro h
    exact gbpEval.r1 _ _ ⟨p, hY, rfl, rfl⟩ (gpwQ_true.1 h)
  · change (gpwTrue gpbAx (gpwQ p q) → False) → _
    intro h
    exact gbpEval.r3 p q hY (fun hp => h (gpwQ_true.2 hp))
  · change gbpEval t _ _ Tree.tt → gbpEval t _ _ Tree.ff → _
    intro ht hf
    obtain ⟨n, hn⟩ := gbpEval_sound ht
    obtain ⟨m, hm⟩ := gbpEval_sound hf
    exact False.elim (gpbTT_ne_FF (gpvAp_det hn hm))
  · exact fun h => h
  · change gbpEval t a (gfbFst v) (gfbFst (gfbSnd v)) →
      gbpEval t b (gfbFst v) (gfbFst (gfbSnd (gfbSnd v))) →
      gbpEval t (gfbFst (gfbSnd v)) (gfbFst (gfbSnd (gfbSnd v)))
        (gfbSnd (gfbSnd (gfbSnd v))) → _
    intro h1 h2 h3
    exact gbpEval.step _ _ _ _ _ _ ⟨v, hY, rfl, rfl, rfl, rfl⟩ h1 h2 h3

/-- Full accepted-constructor invariant. The ambient certificate may be
larger; this is the support monotonicity needed for arbitrary MP formulas.
The template case uses actual filling and the original box, not induction
under an invented evaluation interpretation of template hypotheses. -/
theorem gbpTruth_sound {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) :
    ∀ ambient, gbpAt t ambient → ctx = .leaf → gbpTruth ambient s := by
  induction h with
  | k => intro _ _ _; exact fun a _ => a
  | s => intro _ _ _; exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | mp hp hq ihp ihq =>
    intro ambient ha he
    exact (ihp ambient (gbpAt_trans (.left (.refl _)) ha) he)
      (ihq ambient (gbpAt_trans (.right (.refl _)) ha) he)
  | @run ctx n f x v hv => intro ambient ha _; exact .run n f x v ha hv
  | nec hp hc _ =>
    intro _ _ he
    subst he
    exact gpwQ_true.2 ⟨_, _, hp, hc⟩
  | bc h1 h2 =>
    intro _ _ _
    rintro ⟨n, s, hs, hp⟩
    have he := gpvAp_det hs h1
    subst he
    exact ⟨_, _, h2, hp⟩
  | @tmpl ctx hs kN T s c hT hc _ =>
    intro ambient _ _
    apply (gbpTruth_chain ambient hs kN s).2
    exact gpwChain_true _ _ (fun hctx =>
      gpwQ_true.2 (gpwPrv_mono hc (gpwFill hT hctx)))
  | hyp hi => intro _ _ he; subst he; simp [gpwNth] at hi
  | @ax ctx n Y s hv =>
    intro ambient ha _
    have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
    subst he
    exact gbpTruth_axioms ⟨n, ha, hv⟩

/-- Complete positive dependency theorem for the literal original checker. -/
theorem gbpChecked_provenance {t f x v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) : gbpEval t f x v :=
  gbpTruth_sound (gpwChk_iff.1 hc) t (.refl _) rfl

/-- No certificate transformation or cost slack is hidden in provenance. -/
theorem gbpPrv_provenance {k : Nat} {f x v : Tree}
    (hp : gpwPrv gpbAx k (gpwEv f x v)) :
    ∃ t, gpwChk gpbAx .leaf t = some (gpwEv f x v, t.size) ∧
      t.size ≤ k ∧ gbpEval t f x v := by
  obtain ⟨t, c, ht, hb⟩ := hp
  have he := gpwR_size ht rfl
  have hc := gpwChk_of_R ht
  rw [he] at hc
  exact ⟨t, hc, by omega, gbpChecked_provenance hc⟩

/-- If a particular call cannot be an affordable run leaf and is not the
fixed search program, its exact S-step and all three supported premises
are unavoidable, however many propositional MP intermediates were used. -/
theorem gbpEval_step_of_no_run {t f x v : Tree} (h : gbpEval t f x v)
    (hS : f ≠ gpwSearchT)
    (hRun : ∀ u, gbpAt (gpwPRun u f x) t →
      Tree.ap (gpwFuel u) f x ≠ some v) :
    ∃ a b az bz, f = .fork (.stem a) b ∧ gbpR2At t a b x az bz v ∧
      gbpEval t a x az ∧ gbpEval t b x bz ∧ gbpEval t az bz v := by
  cases h with
  | run u f x v hl hv => exact False.elim (hRun u hl hv)
  | r1 => exact False.elim (hS rfl)
  | r3 => exact False.elim (hS rfl)
  | step a b z az bz r ha h1 h2 h3 => exact ⟨a, b, az, bz, rfl, ha, h1, h2, h3⟩

end Gat
end TreeCalculus
