/-
# Supplied programs, concrete compilation, and the comparison boundary

Programs are natural-number inputs, not chosen from a reducibility proof.
The universal index and ordinary producer implementation may also be supplied
as finite code inputs. `popSpecialize` is then the concrete returned tracker
program. Its specification and the compiler's specifications are THEOREMS.

Not proved here. The existence theorem for an ordinary producer is not an
algorithm extracting a witness from an arbitrary proposition. Abstract PCA
Booleans/canonical numeral realizers retain their accepted noncomputable
choices. No stronger S axiom or uniqueness of individual morphisms is asserted.
-/
import TreeCalculusMathlib.PcaOraclePushCode
import TreeCalculusMathlib.PcaOracle15Extract

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popRealizes (A B : Nat → Bool) (q : Nat) : Prop :=
  ∀ n, pco14Eval B q n = pco14OracleFn A n

def popCompile (q e : Nat) : Nat := pco15Subst q e

def popCompose (q r : Nat) : Nat := pco15Subst r q

theorem popCompile_correct {A B : Nat → Bool} {q : Nat}
    (hq : popRealizes A B q) (e n : Nat) :
    pco14Eval B (popCompile q e) n = pco14Eval A e n :=
  pco15Subst_eval A B q hq e n

theorem popCompose_correct {A B C : Nat → Bool} {q r : Nat}
    (hq : popRealizes A B q) (hr : popRealizes B C r) :
    popRealizes A C (popCompose q r) := pco15Reduction_compiler hq hr

theorem popCompile_staged (q r e : Nat) :
    popCompile r (popCompile q e) = popCompile (popCompose q r) e :=
  pco15Subst_composition r q e

theorem popCompile_identity (e : Nat) : popCompile pco14Oracle e = e :=
  pco15Subst_identity e

theorem popCompile_primrec : Primrec₂ popCompile := pco15Subst_primrec

/-- This raw code, rather than a carrier identification, implements application. -/
def popSpecialize (u q e : Nat) : Nat := pco14Curry u (popCompile q e)

theorem popSpecialize_correct {A B : Nat → Bool} (u q : Nat)
    (hu : ∀ e n, pco14Eval B u (Nat.pair e n) = pco14Eval B e n)
    (hq : popRealizes A B q) (e n : Nat) :
    pco14Eval B (popSpecialize u q e) n = pco14Eval A e n := by
  rw [popSpecialize, pco14Eval_curry, hu, popCompile_correct hq]

/-- The finite producer code is a parameter when an executable tracker is wanted. -/
theorem popProducer_exists (u q : Nat) : ∃ c : Nat.Partrec.Code,
    ∀ e, c.eval e = Part.some (popSpecialize u q e) := by
  have hp : Primrec (popSpecialize u q) :=
    pco14Curry_primrec.comp (Primrec.const u)
      (pco15Subst_primrec.comp (Primrec.const q) Primrec.id)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp.to_comp.partrec)
  exact ⟨c, fun e => congrFun hc e⟩

/-- Exactness for the SAME explicitly supplied producer and returned programs. -/
theorem popWitness_exact {A B : Nat → Bool} (q u : Nat) (c : Nat.Partrec.Code)
    (hq : popRealizes A B q)
    (hu : ∀ e n, pco14Eval B u (Nat.pair e n) = pco14Eval B e n)
    (hc : ∀ e, c.eval e = Part.some (popSpecialize u q e)) :
    Tree.ExactMor (pco14Pca A).app (pco14Pca B).app id := by
  refine ⟨pco14Embed c, fun e => ⟨popSpecialize u q e, ?_, ?_⟩⟩
  · change popSpecialize u q e ∈ pco14Eval B (pco14Embed c) e
    rw [pco14Embed_eval, hc]
    exact Part.mem_some _
  · intro n y
    change (y ∈ pco14Eval B (popSpecialize u q e) n) ↔
      ∃ z, pco14App A e n z ∧ y = z
    rw [popSpecialize_correct u q hu hq]
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨_, hz, he⟩ => he.symm ▸ hz⟩

noncomputable def popWitnessMor {A B : Nat → Bool} (q u : Nat) (c : Nat.Partrec.Code)
    (hq : popRealizes A B q)
    (hu : ∀ e n, pco14Eval B u (Nat.pair e n) = pco14Eval B e n)
    (hc : ∀ e, c.eval e = Part.some (popSpecialize u q e)) :
    Pk1Mor (pco14Pca A) (pco14Pca B) :=
  pk2MorOfExact id (popWitness_exact q u c hq hu hc)

/-- Decoding quantifies over every image, through the accepted comparison API. -/
theorem popWitnessMor_decidable {A B : Nat → Bool} (q u : Nat) (c : Nat.Partrec.Code)
    (hq : popRealizes A B q)
    (hu : ∀ e n, pco14Eval B u (Nat.pair e n) = pco14Eval B e n)
    (hc : ∀ e, c.eval e = Part.some (popSpecialize u q e)) :
    pcn14Decidable (popWitnessMor q u c hq hu hc) := by
  let hAB := (pco15Reducible_iff_index A B).mpr ⟨q, hq⟩
  apply pcn14Decidable_le (δ := pco15Reduction_mor A B hAB)
    (pk2Le_of_subset (fun _ _ hb => hb))
  exact pco15Reduction_mor_decidable A B hAB

/-- Canonical Curry numerals are compared with the transported raw K1
representation in BOTH directions; the representatives are not identified. -/
theorem popWitness_canonical {A B : Nat → Bool} (q u : Nat) (c : Nat.Partrec.Code)
    (hq : popRealizes A B q)
    (hu : ∀ e n, pco14Eval B u (Nat.pair e n) = pco14Eval B e n)
    (hc : ∀ e, c.eval e = Part.some (popSpecialize u q e)) :
    Pk1Le (pco14Pca B) (pcn14Nu (pco14Pca B)).rel
      (pk2MorComp (pco15K1_mor A) (popWitnessMor q u c hq hu hc)).rel ∧
    Pk1Le (pco14Pca B)
      (pk2MorComp (pco15K1_mor A) (popWitnessMor q u c hq hu hc)).rel
      (pcn14Nu (pco14Pca B)).rel :=
  pcn14Initiality (pco14Pca B) _
    (pcn14Decidable_comp _ _ (pco15K1_mor_decidable A)
      (popWitnessMor_decidable q u c hq hu hc))

/-- The four comparisons are retained explicitly for any supplied identity-carrier
legs. Equality of raw indices does not assert equality of the two applications. -/
theorem popFourComparisons {A B : Nat → Bool}
    (F : Pk1Mor (pco14Pca A) (pco14Pca B))
    (G : Pk1Mor (pco14Pca B) (pco14Pca A))
    (hF : ∀ a b, F.rel a b ↔ b = a) (hG : ∀ a b, G.rel a b ↔ b = a) :
    Pk1Le (pco14Pca A) (fun a b => a = b) (pk1Comp F.rel G.rel) ∧
    Pk1Le (pco14Pca A) (pk1Comp F.rel G.rel) (fun a b => a = b) ∧
    Pk1Le (pco14Pca B) (fun a b => a = b) (pk1Comp G.rel F.rel) ∧
    Pk1Le (pco14Pca B) (pk1Comp G.rel F.rel) (fun a b => a = b) := by
  have hAB : ∀ a b, pk1Comp F.rel G.rel a b ↔ a = b := by
    intro a b
    simp only [pk1Comp, hF, hG]
    simp [eq_comm]
  have hBA : ∀ a b, pk1Comp G.rel F.rel a b ↔ a = b := by
    intro a b
    simp only [pk1Comp, hF, hG]
    simp [eq_comm]
  exact ⟨pk2Le_of_subset (fun a b h => (hAB a b).mpr h),
    pk2Le_of_subset (fun a b h => (hAB a b).mp h),
    pk2Le_of_subset (fun a b h => (hBA a b).mpr h),
    pk2Le_of_subset (fun a b h => (hBA a b).mp h)⟩

/-- Divergence is separate from all finite ledgers. -/
theorem popCompile_diverges_iff {A B : Nat → Bool} {q : Nat}
    (hq : popRealizes A B q) (e n : Nat) :
    (¬ ∃ r, pco14App B (popCompile q e) n r) ↔
      (¬ ∃ r, pco14App A e n r) := by
  simp only [pco14App, popCompile_correct hq]

end TreeCalculus.Bridge
