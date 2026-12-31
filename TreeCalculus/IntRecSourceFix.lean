/-
# The syntactic intensional fix equation at every existing source type

**`irs14FixSource`** proves `irbBoth Δ Γ (fix A M)
(M.osubst (ircOInst (box (fix A M)))) A` for every derivation
`IrcHas Δ [box A] M A`. Both sides are actual source terms. Modal parameters,
closures and recursive bodies are unrestricted by a fix-free condition.
**`irs14FixFunction_not_exact`** shows why equality of returned closure trees
would be a false strengthening. Boolean, function, product and boxed-function
instances exercise the source equation, including a modal parameter.

Not proved here. This remains the existing call-by-value compiler's binary
source equation. Unrestricted call-by-name beta, call-by-name adequacy and
categorical naturality are separate obligations.
-/
import TreeCalculus.IntRecSourceSubst

namespace TreeCalculus

open Tree

/-- The substitution in the source fix equation consists of values. -/
theorem irs14FixSubst_value (A : IrcTy) (M : IrcTm) :
    ∀ k, irs14Value (ircOInst (.box (.fix A M)) k) := by
  intro k
  cases k with
  | zero => exact .box (.fix A M)
  | succ j => exact .var j

/-- **Actual syntactic fix unfolding, in both directed binary relations,
at every result type and with arbitrary free modal variables.** -/
theorem irs14FixSource {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ [.box A] M A) :
    irbBoth Δ Γ (.fix A M) (M.osubst (ircOInst (.box (.fix A M)))) A := by
  constructor
  · intro n δ γ γ' hδ hγ r m hev hm
    have hc := irbFix_code (irbFundamental hM) n δ hδ
    obtain ⟨k, hk, hkm⟩ := ircFix_unfoldC hev
    obtain ⟨s, hs, hrs⟩ := irs14ValueSubst hM IrcTm.v
      (ircOInst (.box (.fix A M))) (fun k => .var k) (irs14FixSubst_value A M)
      n δ (.fork .leaf (ircC δ (.fix A M))) γ' hδ (by
        intro i B hi
        cases i with
        | zero =>
          have he : .box A = B := by simpa using hi
          subst he
          exact ⟨_, _, by rw [ircC_v]; exact ircProj_eval_zero _ _,
            ircBox_eval δ (.fix A M) γ', hc⟩
        | succ i => simp at hi)
      r k (by simpa only [irs14Osubst_id] using hk) (by omega)
    exact ⟨s, hs, irbRel_mono A (by omega) hrs⟩
  · intro n δ γ γ' hδ hγ r m hev hm
    have hc := irbFix_code (irbFundamental hM) n δ hδ
    obtain ⟨s, hs, hrs⟩ := irs14ValueSubst hM (ircOInst (.box (.fix A M)))
      IrcTm.v (irs14FixSubst_value A M) (fun k => .var k)
      n δ γ (.fork .leaf (ircC δ (.fix A M))) hδ (by
        intro i B hi
        cases i with
        | zero =>
          have he : .box A = B := by simpa using hi
          subst he
          exact ⟨_, _, ircBox_eval δ (.fix A M) γ,
            by rw [ircC_v]; exact ircProj_eval_zero _ _, hc⟩
        | succ i => simp at hi) r m hev hm
    exact ⟨s, ircFix_unfold.mpr (by simpa only [irs14Osubst_id] using hs), hrs⟩

/-- Function-valued fix whose body ignores its diagonal variable. -/
def irs14FixFunction : IrcTm := .fix (.arr .bool .bool) (.lam .bool .tru)

/-- A concrete inhabited function instance of the full source equation. -/
theorem irs14FixFunction_source {Δ Γ : List IrcTy} :
    irbBoth Δ Γ irs14FixFunction (.lam .bool .tru) (.arr .bool .bool) := by
  simpa only [irs14FixFunction, IrcTm.osubst] using
    (irs14FixSource (Δ := Δ) (Γ := Γ) (IrcHas.lam IrcHas.tru))

/-- The recursive term really returns a closure with its captured diagonal. -/
theorem irs14FixFunction_eval (δ : Nat → Tree) (γ : Tree) :
    Eval (ircC δ irs14FixFunction) γ
      (ircClo (ircC δ .tru) (.fork .leaf (ircC δ irs14FixFunction))) := by
  exact ircFix_unfold.mpr (ircLam_eval δ .bool .tru _)

/-- **The source equation is not equality of result trees.** At the empty
environment the unfolded lambda returns a different captured environment. -/
theorem irs14FixFunction_not_exact (δ : Nat → Tree) :
    ¬ Eval (ircC δ irs14FixFunction) .leaf (ircClo (ircC δ .tru) .leaf) := by
  intro h
  have he := h.det (irs14FixFunction_eval δ .leaf)
  simp only [ircClo, Tree.fork.injEq, Tree.stem.injEq] at he
  cases he.2

/-- A modal parameter is allowed in a Boolean recursive body. -/
theorem irs14FixModalBool_source {Γ : List IrcTy} :
    irbBoth [.bool] Γ (.fix .bool (.mv 0)) (.mv 0) .bool := by
  simpa only [IrcTm.osubst] using
    (irs14FixSource (Γ := Γ) (IrcHas.mv (Δ := [.bool]) (by rfl)))

/-- Product-valued recursive source unfolding, with no fix-free side premise. -/
theorem irs14FixProduct_source {Δ Γ : List IrcTy} :
    irbBoth Δ Γ (.fix (.prod .bool .bool) (.pair .tru .fls))
      (.pair .tru .fls) (.prod .bool .bool) := by
  simpa only [IrcTm.osubst] using
    (irs14FixSource (Δ := Δ) (Γ := Γ) (IrcHas.pair IrcHas.tru IrcHas.fls))

/-- A boxed closure containing a free modal parameter also unfolds. -/
theorem irs14FixQuotedClosure_source {Γ : List IrcTy} :
    irbBoth [.bool] Γ
      (.fix (.box (.arr .bool .bool)) (.box (.lam .bool (.mv 0))))
      (.box (.lam .bool (.mv 0))) (.box (.arr .bool .bool)) := by
  simpa only [IrcTm.osubst] using
    (irs14FixSource (Γ := Γ) (IrcHas.box (IrcHas.lam (IrcHas.mv (by rfl)))))

end TreeCalculus
