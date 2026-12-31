/-
# Strict LTC compilation soundness in every interaction order

**`StrictCharges.sound`** executes the plan of any charged strict derivation
with exact count `size t - 1 + surcharge + copied + dropped`. Its output
contains exactly the value's constructor region, has one free result port
and no scalar loop, and reads back the source answer. **`strict_sound`**
obtains such a charged execution from every `StrictEval` derivation.
**`strict_every_run`** extends every reduction prefix to the same literal
named output, identifies every finishing length and excludes infinite runs.
The source rules are LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. Adequacy and completeness for unrestricted LTC reduction
are not claimed. Equality of the individual net copy/erase pulse totals
with the source volumes is a separate labelled-run accounting obligation.
-/
import TreeCalculus.LtcNetSoundStrictPlan

namespace TreeCalculus.Ltc.Interaction

/-- Exact, garbage-free compiled execution of a charged strict derivation [disp]. -/
theorem StrictCharges.sound {t v : Tm} {s c d q : Nat} (h : StrictCharges t v s c d q) :
    ∃ G, Ix.Steps table (compile t) (size t - 1 + q + c + d) G ∧
      Output G (treeOf v) ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth (treeOf v) + 1) (.free 0) = some v := by
  obtain ⟨G, ns, hs, hv, hc⟩ := Ix.Region.eval_circuit_local table_wellFormed
    h.plan_exact (compile t) (.free 0) (compileNames t) (compile_wf t) (compile_circuit t)
  have ho := Ix.Region.output_of_replacement (compile_support t).2 hv hc rfl rfl
  have read := output_readback ho (Ix.Region.depth (treeOf v) + 1) (by omega)
  rw [valueTerm_treeOf h.strict.nf] at read
  exact ⟨G, hs, ho, output_normal ho, read⟩

/-- Every strictly evaluating LTC source compiles soundly, with explicit charges [disp]. -/
theorem strict_sound {t v : Tm} (h : StrictEval t v) :
    ∃ s c d q G, StrictCharges t v s c d q ∧
      Ix.Steps table (compile t) (size t - 1 + q + c + d) G ∧
      Output G (treeOf v) ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth (treeOf v) + 1) (.free 0) = some v := by
  obtain ⟨s, c, d, q, hc⟩ := h.charges
  obtain ⟨G, hs, ho, hn, hr⟩ := hc.sound
  exact ⟨s, c, d, q, G, hc, hs, ho, hn, hr⟩

/-- Every interaction order has the same exact cost and the same named answer [disp]. -/
theorem strict_every_run {t v : Tm} (h : StrictEval t v) :
    ∃ s c d q G, StrictCharges t v s c d q ∧
      Ix.Steps table (compile t) (size t - 1 + q + c + d) G ∧ Output G (treeOf v) ∧
      (∀ k M, Ix.Steps table (compile t) k M →
        k ≤ size t - 1 + q + c + d ∧
        Ix.Steps table M (size t - 1 + q + c + d - k) G) ∧
      (∀ k H, Ix.Steps table (compile t) k H → Ix.Normal table H →
        k = size t - 1 + q + c + d ∧ H = G) ∧
      ¬ ∃ seq : Nat → Ix.Net signature,
        seq 0 = compile t ∧ ∀ i, Ix.Step table (seq i) (seq (i + 1)) := by
  obtain ⟨s, c, d, q, G, hc, hs, ho, hn, _⟩ := strict_sound h
  exact ⟨s, c, d, q, G, hc, hs, ho,
    (fun _ _ hp => finishing_bound (compile_wf _) hs hn hp),
    (fun _ _ hp hh => finishing_unique (compile_wf _) hs hn hp hh),
    Ix.no_infinite_run table_wellFormed table_deterministic (compile_wf _) hs hn⟩

end TreeCalculus.Ltc.Interaction
