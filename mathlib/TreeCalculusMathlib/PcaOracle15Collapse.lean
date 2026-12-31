/-
# Computable-oracle collapse to the existing ordinary K1

`pco15K1_exact` embeds ordinary K1 application into every oracle PCA with
an exact tracker. `pco15Computable_exact` constructs the reverse exact
tracker when the specified oracle is ordinarily computable. Both identity
carrier relations have constructed Boolean decoders, and
`pco15Computable_equiv` supplies all four applicative comparisons.

Not proved here. A computable oracle is a necessary hypothesis for collapse,
not a convention identifying two applications. No geometric morphism of
topoi and no complexity bound for the trackers is asserted.
-/
import TreeCalculusMathlib.PcaOracle15Ordinary
import TreeCalculusMathlib.PcaOracleExtract

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Ordinary K1 represents every ordinarily computable function on raw numbers. -/
theorem pco15K1_computable_index {f : Nat → Nat} (hf : Computable f) :
    ∃ e, ∀ n, pk1K1.app e n (f n) := by
  obtain ⟨c, hc⟩ := prec_of_partrec (Partrec.nat_iff.mp hf.partrec)
  obtain ⟨e, he⟩ := Tree.knat_universal c
  exact ⟨e, fun n => he n (f n) ((hc n (f n)).mpr (Part.mem_some _))⟩

/-- Ordinary K1's actual tree-code application is interpreted in the raw oracle algebra. -/
theorem pco15K1_exact (B : Nat → Bool) :
    Tree.ExactMor pk1K1.app (pco14Pca B).app id := by
  obtain ⟨f, hf, hspec⟩ := prec_partrec_binary Tree.evalP
  obtain ⟨c, hc⟩ := pco14Ordinary_representable B hf
  have hcur : Primrec (pco14Curry c) :=
    pco14Curry_primrec.comp (Primrec.const c) Primrec.id
  obtain ⟨r, hr⟩ := pco14Computable_representable B hcur.to_comp
  refine ⟨r, fun e => ⟨pco14Curry c e, ?_, fun n y => ?_⟩⟩
  · change pco14Curry c e ∈ pco14Eval B r e
    simp [hr]
  · change (y ∈ pco14Eval B (pco14Curry c e) n) ↔
      ∃ z, Tree.KNat e n z ∧ y = z
    rw [pco14Eval_curry, hc, ← hspec]
    change Tree.KNat e n y ↔ ∃ z, Tree.KNat e n z ∧ y = z
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨_, hz, he⟩ => he.symm ▸ hz⟩

noncomputable def pco15K1_mor (B : Nat → Bool) : Pk1Mor pk1K1 (pco14Pca B) :=
  pk2MorOfExact id (pco15K1_exact B)

@[simp] theorem pco15K1_mor_rel (B : Nat → Bool) (a b : Nat) :
    (pco15K1_mor B).rel a b ↔ b = a := Iff.rfl

theorem pco15K1_mor_decidable (B : Nat → Bool) : pcn14Decidable (pco15K1_mor B) := by
  have hsel : Primrec (fun n : Nat =>
      if n = pk1K1.k then (pco14Pca B).k else (pco14Pca B).ffE) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.const _) (Primrec.const _)
  obtain ⟨d, hd⟩ := pco14Computable_representable B hsel.to_comp
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    change b = pk1K1.k at hb
    subst b
    change (pco14Pca B).k ∈ pco14Eval B d pk1K1.k
    simp [hd]
  · intro b hb
    change b = pk1K1.ffE at hb
    subst b
    change (pco14Pca B).ffE ∈ pco14Eval B d pk1K1.ffE
    simp [hd, Ne.symm pco14K1_booleans_ne]

/-- The explicit ordinary instruction compiler makes the joint source evaluator partial recursive. -/
theorem pco15Universal_partrec (A : Nat → Bool) (hA : Computable A) :
    Nat.Partrec (fun p => pco14Eval A p.unpair.1 p.unpair.2) := by
  obtain ⟨C, hC, hsim⟩ := pco15Computable_compile A hA
  apply Partrec.nat_iff.mp
  exact (Nat.Partrec.Code.eval_part.comp
    (hC.to_comp.comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)).of_eq
      (fun p => hsim p.unpair.1 p.unpair.2)

/-- Ordinary K1 compiles actual A-oracle indices when A is computable. -/
theorem pco15Computable_exact (A : Nat → Bool) (hA : Computable A) :
    Tree.ExactMor (pco14Pca A).app pk1K1.app id := by
  obtain ⟨c, hc⟩ := prec_of_partrec₂ (pco15Universal_partrec A hA)
  have hspec : ∀ e n y, c.Ev [e, n] y ↔ pco14App A e n y := by
    intro e n y
    simpa only [Nat.unpair_pair, pco14App] using hc e n y
  obtain ⟨r, hr⟩ := Tree.knat_smn_exact c
  refine ⟨r, fun e => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hr e
  refine ⟨s, hs, fun n y => ?_⟩
  change Tree.KNat s n y ↔ ∃ z, pco14App A e n z ∧ y = z
  rw [← hs' n y, hspec]
  exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨_, hz, he⟩ => he.symm ▸ hz⟩

noncomputable def pco15Computable_mor (A : Nat → Bool) (hA : Computable A) :
    Pk1Mor (pco14Pca A) pk1K1 :=
  pk2MorOfExact id (pco15Computable_exact A hA)

@[simp] theorem pco15Computable_mor_rel (A : Nat → Bool) (hA : Computable A) (a b : Nat) :
    (pco15Computable_mor A hA).rel a b ↔ b = a := Iff.rfl

theorem pco15Computable_mor_decidable (A : Nat → Bool) (hA : Computable A) :
    pcn14Decidable (pco15Computable_mor A hA) := by
  let selectBool : Nat → Nat := fun n =>
    if n = (pco14Pca A).k then pk1K1.k else pk1K1.ffE
  have hsel : Primrec selectBool :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.const _) (Primrec.const _)
  obtain ⟨d, hd⟩ := pco15K1_computable_index (f := selectBool) hsel.to_comp
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    change b = (pco14Pca A).k at hb
    subst b
    simpa [selectBool] using hd (pco14Pca A).k
  · intro b hb
    change b = (pco14Pca A).ffE at hb
    subst b
    simpa [selectBool, Ne.symm (pco15Oracle_booleans_ne A)] using hd (pco14Pca A).ffE

/-- An inhabited applicative equivalence to the existing ordinary K1, with exact trackers. -/
theorem pco15Computable_equiv (A : Nat → Bool) (hA : Computable A) :
    Pk1Equiv (pco14Pca A) pk1K1 :=
  pk2Equiv_of_exact id id (pco15Computable_exact A hA) (pco15K1_exact A)
    (fun _ => rfl) (fun _ => rfl)

theorem pco15Computable_equiv_iff (A : Nat → Bool) :
    Pk1Equiv (pco14Pca A) pk1K1 ↔ Computable A := by
  constructor
  · rintro ⟨γ, δ, _, hP, _, hK⟩
    exact pco14Characteristic_extract (pco14Pca A) A (pco14Oracle_characteristic A) γ
      (pcn14Equiv_decidable γ δ hP hK).1
  · exact pco15Computable_equiv A

/-- A closed positive control, requiring no oracle information. -/
theorem pco15Empty_equiv : Pk1Equiv (pco14Pca (fun _ => false)) pk1K1 :=
  pco15Computable_equiv _ (Computable.const false)

end Bridge
end TreeCalculus
