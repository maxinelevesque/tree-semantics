/-
# Decidability of the canonical numeral morphism

**pcn14K1_bool_ne** separates the actual chosen K1 Booleans.
**pcn14Nu_decidable** constructs a Boolean decoder for the singleton
canonical numeral morphism using partial-recursive distance from the raw
K1 true element and the target Curry zero test.

Prior work. The initiality theorem below formalizes Longley's thesis,
Proposition 2.4.18, with uniqueness up to mutual applicative comparison.
The retained round-12 literature survey, section P, records this attribution;
the Lean construction is not a claim of a new mathematical universal property.

Not proved here. The Boolean elements of K1 are not raw 0 and 1. This
construction tests their actual natural-number values and makes no such
identification. Canonical criterion transport is separate.
-/
import TreeCalculus.PcaCanonicalReverse

namespace TreeCalculus

noncomputable def pcn14K1True : Nat := pk1K1.k

noncomputable def pcn14K1False : Nat := pk1K1.ffE

theorem pcn14K1_bool_ne : pk1K1.k ≠ pk1K1.ffE := by
  intro h
  exact Nat.zero_ne_one (pk1K1.trivial_of_k_eq_ff h (0 : Nat) (1 : Nat))

noncomputable def pcn14TrueDistP : PRec :=
  PRec.c2 PRec.distP (.proj 0) (Tree.constP pcn14K1True)

theorem pcn14TrueDistP_spec (n : Nat) :
    pcn14TrueDistP.Ev [n] ((n - pcn14K1True) + (pcn14K1True - n)) :=
  PRec.c2_ev (PRec.proj0 _ _) (Tree.constP_ev _ _) (PRec.distP_ev _ _)

theorem pcn14Nu_decidable (P : Pk1Pca) : pcn14Decidable (pcn14Nu P) := by
  obtain ⟨tf, hf⟩ := pcn14PRec_representable P pcn14TrueDistP
  let d := pcn14Lam P (pcn14Empty P)
    (.app (.const (pcn14Fst P)) (.app (.const tf)
      (pcn14PairTm P (.var none) (.const P.iE))))
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    change b = pcn14Num P pcn14K1True at hb
    subst b
    have hp : pcn14TrueDistP.Ev [pcn14K1True] 0 := by
      simpa using pcn14TrueDistP_spec pcn14K1True
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.const _) (pcn14PairTm_ev P (.var none) (.const _)) (hf _ _ hp))
      (pcn14Zero_spec P 0))
  · intro b hb
    change b = pcn14Num P pcn14K1False at hb
    subst b
    let v : Nat := (pcn14K1False - pcn14K1True) + (pcn14K1True - pcn14K1False)
    have hv : v ≠ 0 := by
      have hne : pcn14K1True ≠ pcn14K1False := pcn14K1_bool_ne
      dsimp [v]
      omega
    have hz : P.app (pcn14Fst P) (pcn14Num P v) P.ffE := by
      simpa [pcn14Bool, hv] using pcn14Zero_spec P v
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.const _) (pcn14PairTm_ev P (.var none) (.const _))
        (hf _ _ (pcn14TrueDistP_spec pcn14K1False))) hz)

theorem pcn14Initiality (P : Pk1Pca) (γ : Pk1Mor pk1K1 P)
    (hγ : pcn14Decidable γ) :
    Pk1Le P (pcn14Nu P).rel γ.rel ∧ Pk1Le P γ.rel (pcn14Nu P).rel :=
  ⟨pcn14Nu_le P γ, pcn14Le_nu P γ hγ⟩

end TreeCalculus
