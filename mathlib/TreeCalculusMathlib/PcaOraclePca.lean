/-
# The genuine oracle partial combinatory algebra

**`pco14K_exists`** and **`pco14S_exists`** construct real indices for K
and S using effective currying and the constructed relative universal
evaluator. **`pco14Pca_app`** identifies the resulting PCA application
with the independent oracle program semantics, without changing its carrier
or replacing it by ordinary K1.

Not proved here. The canonical numeral decoder, actual Boolean oracle
realizer, and non-equivalence to ordinary K1 require the subsequent proofs.
-/
import TreeCalculusMathlib.PcaOracleUniversal
import TreeCalculus.PcaK1

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

theorem pco14Computable_representable (O : Nat → Bool) {f : Nat → Nat}
    (hf : Computable f) : ∃ e, ∀ n, pco14Eval O e n = Part.some (f n) :=
  pco14Ordinary_representable O (Partrec.nat_iff.mp hf.partrec)

theorem pco14K_exists (O : Nat → Bool) :
    ∃ k, ∀ a b, ∃ ka, pco14App O k a ka ∧ pco14App O ka b a := by
  obtain ⟨k, hk⟩ := pco14Computable_representable O pco14Const_primrec.to_comp
  refine ⟨k, fun a b => ⟨pco14Const a, ?_, ?_⟩⟩
  · simp [pco14App, hk]
  · simp [pco14App, pco14Eval_const]

noncomputable def pco14S_body (O : Nat → Bool) (z : Nat) : Part Nat :=
  pco14Eval O z.unpair.1.unpair.1 z.unpair.2 >>= fun ac =>
    pco14Eval O z.unpair.1.unpair.2 z.unpair.2 >>= fun bc =>
      pco14Eval O ac bc

theorem pco14S_body_recursiveIn (O : Nat → Bool) :
    Nat.RecursiveIn (pco14OracleSet O) (pco14S_body O) := by
  have hA := (pco14Universal_recursiveIn O).comp (pco14Relative_ordinary
    (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)))
  have hB := (pco14Universal_recursiveIn O).comp (pco14Relative_ordinary
    (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp
        (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
  have hR := (pco14Universal_recursiveIn O).comp (pco14Relative_ordinary
    (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)))
  have hA' : Nat.RecursiveIn (pco14OracleSet O) (fun z =>
      pco14Eval O z.unpair.1.unpair.1 z.unpair.2) := by
    apply hA.of_eq; intro z; simp
  have hB' : Nat.RecursiveIn (pco14OracleSet O) (fun z =>
      pco14Eval O z.unpair.1.unpair.1.unpair.2 z.unpair.1.unpair.2) := by
    apply hB.of_eq; intro z; simp
  have hR' : Nat.RecursiveIn (pco14OracleSet O) (fun z =>
      pco14Eval O z.unpair.1.unpair.2 z.unpair.2) := by
    apply hR.of_eq; intro z; simp
  exact pco14Relative_bind
    (g := fun z ac => Part.bind
      (pco14Eval O z.unpair.1.unpair.2 z.unpair.2)
      (fun bc : Nat => pco14Eval O ac bc))
    hA' (pco14Relative_bind
      (g := fun p bc => pco14Eval O p.unpair.2 bc) hB' hR')

theorem pco14S_exists (O : Nat → Bool) :
    ∃ s, ∀ a b, ∃ sa sab, pco14App O s a sa ∧ pco14App O sa b sab ∧
      ∀ c ac bc r, pco14App O a c ac → pco14App O b c bc →
        pco14App O ac bc r → pco14App O sab c r := by
  obtain ⟨C, hC⟩ := pco14Recursive_representable O (pco14S_body_recursiveIn O)
  have hcurry : ∀ e, Primrec (pco14Curry e) := fun e =>
    pco14Curry_primrec.comp (Primrec.const e) Primrec.id
  obtain ⟨D, hD⟩ := pco14Computable_representable O (hcurry C).to_comp
  obtain ⟨s, hs⟩ := pco14Computable_representable O (hcurry D).to_comp
  refine ⟨s, fun a b =>
    ⟨pco14Curry D a, pco14Curry C (Nat.pair a b), ?_, ?_, ?_⟩⟩
  · simp [pco14App, hs]
  · simp [pco14App, pco14Eval_curry, hD]
  · intro c ac bc r hac hbc hr
    rw [pco14App, pco14Eval_curry, hC]
    simp only [pco14S_body, Nat.unpair_pair]
    exact Part.mem_bind hac (Part.mem_bind hbc hr)

/-- The carrier and application are exactly the raw oracle program indices. -/
noncomputable abbrev pco14Pca (O : Nat → Bool) : Pk1Pca where
  A := Nat
  app := pco14App O
  det := pco14Eval_det O
  k := Classical.choose (pco14K_exists O)
  s := Classical.choose (pco14S_exists O)
  k_ax := Classical.choose_spec (pco14K_exists O)
  s_ax := Classical.choose_spec (pco14S_exists O)

theorem pco14Pca_app (O : Nat → Bool) : (pco14Pca O).app = pco14App O := rfl

theorem pco14Pca_nontrivial (O : Nat → Bool) : ∃ a b : (pco14Pca O).A, a ≠ b := by
  change ∃ a b : Nat, a ≠ b
  exact ⟨0, 1, Nat.zero_ne_one⟩

end Bridge
end TreeCalculus
