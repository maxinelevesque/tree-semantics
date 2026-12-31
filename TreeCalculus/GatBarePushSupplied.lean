/-
# Object antecedents supplied to original reflection

This is a second logical relation for the unchanged original checker.
Every interpreted formula carries a closed original object certificate.
An interpreted implication is applied to that stronger evidence, so an
R1/R3 evaluation node records an accepted object proof of the particular
boxed/negative-box premise supplied to that node. K, S and arbitrary MP
may reconstruct such a proof; it need not be a stored source subterm.

Not proved here. The reconstructed premise's grade is its own exact tree
size. No comparison with the source certificate's grade is asserted. In
particular, original boxed truth, a proof of a box, and a cheap proof of
the box's contents remain three different assertions. No normalization
bound, joint-query exclusion or diagonal result follows here. This new
module is an unbuilt continuation; the queued checkpoint is unchanged.
-/
import TreeCalculus.GatBarePushBoxOrigin

namespace TreeCalculus
namespace Gat

/-- MP reconstruction over actual accepted stored subproofs. Source nodes
may be reused. Quotation and templates are opaque native source nodes;
this relation never opens them or replaces the checker. -/
inductive gbpRebuild (t : Tree) : Tree → Tree → Prop where
  | source {p s : Tree} : gbpAt p t →
      GpwChkR gpbAx .leaf p s p.size → gbpRebuild t p s
  | mp {p q A B : Tree} : gbpRebuild t p (gpwImp A B) →
      gbpRebuild t q A → gbpRebuild t (gpwPMP p q) B

theorem gbpRebuild_native {t p s : Tree} (h : gbpRebuild t p s) :
    GpwChkR gpbAx .leaf p s p.size := by
  induction h with
  | source _ hp => exact hp
  | mp _ _ ihp ihq =>
    have hm := GpwChkR.mp ihp ihq
    simpa only [gpwR_size hm rfl] using hm

theorem gbpRebuild_checked {t p s : Tree} (h : gbpRebuild t p s) :
    gpwChk gpbAx .leaf p = some (s, p.size) :=
  gpwChk_of_R (gbpRebuild_native h)

/-- An actual closed object certificate reconstructed from the same stored
source. Its exact native grade is not bounded by the ambient source size. -/
def gbpObject (t s : Tree) : Prop := ∃ p, gbpRebuild t p s

theorem gbpObject_of_R {t p s : Tree} {c : Nat}
    (h : GpwChkR gpbAx .leaf p s c) (ha : gbpAt p t) : gbpObject t s := by
  have he := gpwR_size h rfl
  exact ⟨p, .source ha (by simpa only [he] using h)⟩

theorem gbpObject_mp {t A B : Tree} (hf : gbpObject t (gpwImp A B))
    (ha : gbpObject t A) : gbpObject t B := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := ha
  exact ⟨gpwPMP p q, .mp hp hq⟩

theorem gbpObject_true {t s : Tree} (h : gbpObject t s) : gpwTrue gpbAx s := by
  obtain ⟨p, hp⟩ := h
  exact gpwSound gpbAx_true (gbpRebuild_native hp) rfl

/-- Positive execution evidence recording the actual object antecedent at
each reflection use. The occurrence of the axiom alone is insufficient.
All stored-leaf paths still use precisely the frozen MP-only relation. -/
inductive gbpSuppliedEval (t : Tree) : Tree → Tree → Tree → Prop where
  | run (u f x v : Tree) : gbpAt (gpwPRun u f x) t →
      Tree.ap (gpwFuel u) f x = some v → gbpSuppliedEval t f x v
  | r1 (kN φ p : Tree) : gbpR1At t kN φ →
      gbpRebuild t p (gpwQ kN φ) →
      gbpBoxOrigin t kN φ →
      gbpSuppliedEval t gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.tt
  | r3 (kN φ p : Tree) : gbpAxAt t (.stem (.fork kN φ)) →
      gbpRebuild t p (gpwImp (gpwQ kN φ) .leaf) →
      (¬ gpwPrv gpbAx (gpwVal kN) φ) →
      gbpSuppliedEval t gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff
  | step (a b z az bz r : Tree) : gbpR2At t a b z az bz r →
      gbpSuppliedEval t a z az → gbpSuppliedEval t b z bz →
      gbpSuppliedEval t az bz r → gbpSuppliedEval t (.fork (.stem a) b) z r

theorem gbpSuppliedEval_erase {t f x v : Tree} (h : gbpSuppliedEval t f x v) :
    gbpEval t f x v := by
  induction h with
  | run u f x v ha hv => exact .run u f x v ha hv
  | r1 kN φ p ha _ hp => exact .r1 kN φ ha (gbpBoxOrigin_prv hp)
  | r3 kN φ p ha _ hp => exact .r3 kN φ ha hp
  | step a b z az bz r ha _ _ _ ih1 ih2 ih3 =>
    exact .step a b z az bz r ha ih1 ih2 ih3

/-- Object certificates accompany every formula, including higher-order
implications. Box producers erase to the original bounded-provability
interpretation; they do not add an object-language modal rule. -/
def gbpSupply (t : Tree) (s : Tree) : Prop :=
  gbpObject t s ∧ match s with
  | .fork .leaf (.fork A B) => gbpSupply t A → gbpSupply t B
  | .fork (.stem .leaf) (.fork f (.fork x v)) => gbpSuppliedEval t f x v
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork f x)) =>
      gbpBoxRunOrigin t kN f x
  | _ => False

theorem gbpSupply_object {t s : Tree} (h : gbpSupply t s) : gbpObject t s := by
  rw [gbpSupply.eq_def] at h
  exact h.1

/-- This application reconstructs exactly an original MP certificate.
Its size is the sum of the two chosen object grades plus five. The
logical payload may subsequently use either argument more than once. -/
theorem gbpSupply_mp {t A B : Tree} (hf : gbpSupply t (gpwImp A B))
    (ha : gbpSupply t A) : gbpSupply t B := by
  have hb := hf.2 ha
  have hobj := gbpObject_mp (gbpSupply_object hf) (gbpSupply_object ha)
  rw [gbpSupply.eq_def] at hb ⊢
  exact ⟨hobj, hb.2⟩

theorem gbpSupply_chain (t : Tree) : ∀ hs kN s,
    gbpObject t (gpwChain hs (gpwQ kN s)) →
    (gbpOriginCtx t hs → gbpBoxOrigin t kN s) →
    gbpSupply t (gpwChain hs (gpwQ kN s))
  | .leaf, _, _, hp, ht => by
    exact ⟨hp, gbpBoxRunOrigin_quote.2 (ht (fun i e he => by simp [gpwNth] at he))⟩
  | .stem _, _, _, hp, ht => by
    exact ⟨hp, gbpBoxRunOrigin_quote.2 (ht (fun i e he => by simp [gpwNth] at he))⟩
  | .fork e r, kN, s, hp, ht => by
    refine ⟨hp, fun hq => ?_⟩
    have hqe := gbpBoxRunOrigin_quote.1 hq.2
    exact gbpSupply_chain t r kN s (gbpObject_mp hp hq.1)
      (fun hr => ht (by
        intro i e' hi
        cases i with
        | zero =>
          simp only [gpwNth, Option.some.injEq] at hi
          subst e'
          exact hqe
        | succ i => exact hr i e' hi))

/-- Full original axiom scheme. R4 is excluded by actual deterministic
evaluations, rather than by deleting it from the checker. -/
theorem gbpSupply_axioms {t Y : Tree} (hY : gbpAxAt t Y) :
    gbpSupply t (gpbOut gpwSearchT Y) := by
  obtain ⟨u, hu, hc⟩ := gbpAxAt_checked hY
  have ho : gbpObject t (gpbOut gpwSearchT Y) :=
    gbpObject_of_R (gpwChk_iff.1 hc) hu
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | u | ⟨a, b⟩), v⟩
  · exact ⟨ho, fun h => h⟩
  · exact ⟨ho, fun h => h⟩
  · refine ⟨ho, fun hq => ⟨gbpObject_mp ho hq.1, ?_⟩⟩
    obtain ⟨pQ, hpQ⟩ := hq.1
    exact gbpSuppliedEval.r1 _ _ pQ ⟨p, hY, rfl, rfl⟩ hpQ
      (gbpBoxRunOrigin_quote.1 hq.2)
  · refine ⟨ho, fun hn => ⟨gbpObject_mp ho hn.1, ?_⟩⟩
    obtain ⟨pN, hpN⟩ := hn.1
    exact gbpSuppliedEval.r3 p q pN hY hpN
      (fun hp => gbpObject_true ⟨pN, hpN⟩ (gpwQ_true.2 hp))
  · refine ⟨ho, fun ht => ?_⟩
    refine ⟨gbpObject_mp ho ht.1, fun hf => ?_⟩
    obtain ⟨n, hn⟩ := gbpEval_sound (gbpSuppliedEval_erase ht.2)
    obtain ⟨m, hm⟩ := gbpEval_sound (gbpSuppliedEval_erase hf.2)
    exact False.elim (gpbTT_ne_FF (gpvAp_det hn hm))
  · exact ⟨ho, fun h => h⟩
  · refine ⟨ho, fun h1 => ?_⟩
    have ho1 := gbpObject_mp ho h1.1
    refine ⟨ho1, fun h2 => ?_⟩
    have ho2 := gbpObject_mp ho1 h2.1
    refine ⟨ho2, fun h3 => ?_⟩
    exact ⟨gbpObject_mp ho2 h3.1,
      gbpSuppliedEval.step _ _ _ _ _ _ ⟨v, hY, rfl, rfl, rfl, rfl⟩ h1.2 h2.2 h3.2⟩

/-- Every accepted constructor, including arbitrary MP, quotation, box
congruence and sealed templates. The native proof attached inside the
logical relation can be reconstructed by K/S applications; no bound on
its size relative to the ambient source is inserted by this theorem. -/
theorem gbpSupply_sound {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) :
    ∀ ambient, gbpAt t ambient → ctx = .leaf → gbpSupply ambient s := by
  induction h with
  | k ctx φ ψ =>
    intro ambient ha _
    have ho := gbpObject_of_R (GpwChkR.k (Ax := gpbAx) .leaf φ ψ) ha
    refine ⟨ho, fun hφ => ?_⟩
    exact ⟨gbpObject_mp ho (gbpSupply_object hφ), fun _ => hφ⟩
  | s ctx φ ψ χ =>
    intro ambient ha _
    have ho := gbpObject_of_R (GpwChkR.s (Ax := gpbAx) .leaf φ ψ χ) ha
    refine ⟨ho, fun h1 => ?_⟩
    have ho1 := gbpObject_mp ho h1.1
    refine ⟨ho1, fun h2 => ?_⟩
    exact ⟨gbpObject_mp ho1 h2.1,
      fun h3 => gbpSupply_mp (gbpSupply_mp h1 h3) (gbpSupply_mp h2 h3)⟩
  | mp hp hq ihp ihq =>
    intro ambient ha he
    exact gbpSupply_mp
      (ihp ambient (gbpAt_trans (.left (.refl _)) ha) he)
      (ihq ambient (gbpAt_trans (.right (.refl _)) ha) he)
  | @run ctx n f x v hv =>
    intro ambient ha _
    exact ⟨gbpObject_of_R (GpwChkR.run (ctx := .leaf) hv) ha, .run n f x v ha hv⟩
  | nec hp hc _ =>
    intro _ ha he
    subst he
    exact ⟨gbpObject_of_R (.nec hp hc) ha,
      gbpBoxRunOrigin_quote.2 (.nec ha hp hc)⟩
  | @bc ctx kN n f x m g y r h1 h2 =>
    intro _ ha _
    have ho := gbpObject_of_R (GpwChkR.bc (ctx := .leaf) (kN := kN) h1 h2) ha
    refine ⟨ho, fun hq => ?_⟩
    have hb := gbpObject_mp ho hq.1
    obtain ⟨n', s', hs', horigin⟩ := hq.2
    have he := gpvAp_det hs' h1
    subst s'
    exact ⟨hb, _, _, h2, horigin⟩
  | @tmpl ctx hs kN T s c hT hc _ =>
    intro ambient ha _
    apply gbpSupply_chain ambient hs kN s
    · exact gbpObject_of_R (GpwChkR.tmpl (ctx := .leaf) hT hc) ha
    · exact fun hctx => .seal ha hT hc hctx
  | hyp hi => intro _ _ he; subst he; simp [gpwNth] at hi
  | @ax ctx n Y s hv =>
    intro ambient ha _
    have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
    subst he
    exact gbpSupply_axioms ⟨n, ha, hv⟩

/-- Existence of object premises for every extracted positive evaluation,
with the actual source's stored-leaf provenance and original checker. -/
theorem gbpChecked_supplied {t f x v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) :
    gbpSuppliedEval t f x v :=
  (gbpSupply_sound (gpwChk_iff.1 hc) t (.refl _) rfl).2

/-- Full original-checker boxed provenance through arbitrary MP. A box's
contents have original grade-bounded proofs, but the producer can be a
seal whose nominal fill cost exceeds its stored code size. -/
theorem gbpChecked_box_origin {t kN s : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwQ kN s, c)) : gbpBoxOrigin t kN s :=
  gbpBoxRunOrigin_quote.1 (gbpSupply_sound (gpwChk_iff.1 hc) t (.refl _) rfl).2

/-- The witness carries a separate, exact object grade for the premise.
It is a genuine certificate assertion, stronger than mere semantic truth. -/
def gbpSuppliedReflection (t kN φ v : Tree) : Prop :=
  (v = Tree.tt ∧ gbpR1At t kN φ ∧
    ∃ p, gbpRebuild t p (gpwQ kN φ) ∧
      gpwChk gpbAx .leaf p = some (gpwQ kN φ, p.size) ∧ gbpBoxOrigin t kN φ) ∨
  (v = Tree.ff ∧ gbpAxAt t (.stem (.fork kN φ)) ∧
    ∃ p, gbpRebuild t p (gpwImp (gpwQ kN φ) .leaf) ∧
      gpwChk gpbAx .leaf p = some (gpwImp (gpwQ kN φ) .leaf, p.size))

theorem gbpSuppliedReflection_erase {t kN φ v : Tree}
    (h : gbpSuppliedReflection t kN φ v) : gbpReflected t kN φ v := by
  rcases h with ⟨hv, ha, p, _, hp, _⟩ | ⟨hv, ha, p, _, hp⟩
  · exact Or.inl ⟨hv, ha, gpwQ_true.1
      (gpwSound gpbAx_true (gpwChk_iff.1 hp) rfl)⟩
  · exact Or.inr ⟨hv, ha, fun hq =>
      gpwSound gpbAx_true (gpwChk_iff.1 hp) rfl (gpwQ_true.2 hq)⟩

/-- Reapply the accepted stored axiom to the reconstructed supplied
negative premise. This exact original MP cost is paid, without claiming
that the reconstructed application was stored in the source. -/
theorem gbpSupplied_R3_application {t kN φ : Tree}
    (ha : gbpAxAt t (.stem (.fork kN φ))) {p : Tree}
    (hp : gpwChk gpbAx .leaf p = some (gpwImp (gpwQ kN φ) .leaf, p.size)) :
    ∃ u, let a := gpwPAx u (.stem (.fork kN φ))
      gbpAt a t ∧ gpwChk gpbAx .leaf (gpwPMP a p) =
        some (gpwEv gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff,
          a.size + p.size + 5) := by
  obtain ⟨u, hu, hc⟩ := gbpAxAt_checked ha
  refine ⟨u, hu, ?_⟩
  exact gpwChk_of_R (GpwChkR.mp (gpwChk_iff.1 hc) (gpwChk_iff.1 hp))

end Gat
end TreeCalculus
