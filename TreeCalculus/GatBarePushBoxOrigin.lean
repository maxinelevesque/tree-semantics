/-
# Box producers in the literal original certificate

This auxiliary provenance retains the original bounded-provability
meaning. A box is produced by a stored necessitation or a stored seal
whose boxed context entries have their own producers. Congruence changes
the naming program while retaining the same actual output sentence.
All source paths are the frozen MP paths; quotation is opened only by
the explicit necessitation producer, not by an invented modal rule.

Not proved here. A seal's nominal body cost may exceed its stored size.
The producer relation by itself therefore does not make unboxing cheap.
Strict paid grade descent is available only for identified nonroot
context dependencies; identity seals need separate pass-through handling.
No joint-query contradiction or diagonal theorem is asserted. Unbuilt.
-/
import TreeCalculus.GatBarePushQuantitative

namespace TreeCalculus
namespace Gat

inductive gbpBoxOrigin (t : Tree) : Tree → Tree → Prop where
  | nec {kN p s : Tree} {c : Nat} : gbpAt (gpwPNec kN p) t →
      GpwChkR gpbAx .leaf p s c → c ≤ gpwVal kN → gbpBoxOrigin t kN s
  | seal {hs kN T s : Tree} {c : Nat} : gbpAt (gpwPSeal hs kN T) t →
      GpwChkR gpbAx hs T s c → c ≤ gpwVal kN →
      (∀ i e, gpwNth hs i = some e →
        gbpBoxOrigin t (gpwEntK e) (gpwEntS e)) → gbpBoxOrigin t kN s

def gbpOriginCtx (t hs : Tree) : Prop :=
  ∀ i e, gpwNth hs i = some e → gbpBoxOrigin t (gpwEntK e) (gpwEntS e)

/-- Each producer gives precisely the original bounded proof, with no
claim comparing that proof's grade to the stored source's size. -/
theorem gbpBoxOrigin_prv {t kN s : Tree} (h : gbpBoxOrigin t kN s) :
    gpwPrv gpbAx (gpwVal kN) s := by
  induction h with
  | nec _ hp hc => exact ⟨_, _, hp, hc⟩
  | «seal» _ hT hc hctx ih =>
    exact gpwPrv_mono hc (gpwFill hT (fun i e he => ih i e he))

def gbpBoxRunOrigin (t kN f x : Tree) : Prop :=
  ∃ n s, Tree.ap n f x = some s ∧ gbpBoxOrigin t kN s

theorem gbpBoxRunOrigin_true {t kN f x : Tree} (h : gbpBoxRunOrigin t kN f x) :
    gpwTrue gpbAx (gpwBox kN f x) := by
  obtain ⟨n, s, hs, hp⟩ := h
  exact ⟨n, s, hs, gbpBoxOrigin_prv hp⟩

theorem gbpBoxRunOrigin_quote {t kN s : Tree} :
    gbpBoxRunOrigin t kN (.fork .leaf s) .leaf ↔ gbpBoxOrigin t kN s := by
  constructor
  · rintro ⟨n, r, hr, hp⟩
    have he := gpvAp_K hr
    subst r
    exact hp
  · intro hp
    exact ⟨1, s, gpvAp_K1 _ _, hp⟩

/-- Necessitation has genuine paid stored-source descent. This concerns
the actual quoted body and exact original grade, not the truth of a box. -/
theorem gbpBoxOrigin_nec_paid {t kN p s : Tree} {c : Nat}
    (ha : gbpAt (gpwPNec kN p) t) (hp : GpwChkR gpbAx .leaf p s c) :
    gpwChk gpbAx .leaf p = some (s, p.size) ∧
      p.size + kN.size + 7 ≤ t.size ∧ p.size < t.size := by
  have he := gpwR_size hp rfl
  have hc := gpwChk_of_R hp
  rw [he] at hc
  have hs := gbpAt_size ha
  simp only [gpwPNec, Tree.size] at hs
  exact ⟨hc, by omega, by omega⟩

/-- A genuine producer after identity-seal pass-throughs are removed.
The output sentence stays exactly s, and the producer budget never
increases. The second alternative is an explicit non-hypothesis body. -/
theorem gbpBoxOrigin_producer {t kN s : Tree} (h : gbpBoxOrigin t kN s) :
    (∃ jN p c, gbpAt (gpwPNec jN p) t ∧
      GpwChkR gpbAx .leaf p s c ∧ c ≤ gpwVal jN ∧ gpwVal jN ≤ gpwVal kN) ∨
    (∃ hs jN T c, gbpAt (gpwPSeal hs jN T) t ∧ GpwChkR gpbAx hs T s c ∧
      c ≤ gpwVal jN ∧ gpwVal jN ≤ gpwVal kN ∧ gbpOriginCtx t hs ∧
      ∀ i, T ≠ gpwPHyp i) := by
  classical
  induction h with
  | @nec jN p s c ha hp hc => exact Or.inl ⟨jN, p, c, ha, hp, hc, Nat.le_refl _⟩
  | @«seal» hs jN T s c ha hT hc hctx ih =>
    by_cases hh : ∃ i, T = gpwPHyp i
    · obtain ⟨i, hi⟩ := hh
      subst T
      cases hT with
      | hyp he =>
        rcases ih _ _ he with ⟨aN, p, a, hpath, hp, hbudget, hle⟩ |
            ⟨hs', aN, T', a, hpath, hp, hbudget, hle, hctx', hnon⟩
        · exact Or.inl ⟨aN, p, a, hpath, hp, hbudget, by omega⟩
        · exact Or.inr ⟨hs', aN, T', a, hpath, hp, hbudget, by omega, hctx', hnon⟩
    · exact Or.inr ⟨hs, jN, T, c, ha, hT, hc, Nat.le_refl _, hctx,
        fun i he => hh ⟨i, he⟩⟩

end Gat
end TreeCalculus
