/-
# The forward uniform initiality comparison

**pcn14Forward** constructs one realizer sending every target Curry numeral
for n to an image of the raw K1 number n under any applicative morphism.
**pcn14Nu_le** states the resulting preorder comparison for the canonical
numeral morphism. No Boolean-decoder premise is used in this direction.

Not proved here. The reverse comparison requires decoding every Boolean
representative of the given morphism, and is constructed separately.
-/
import TreeCalculus.PcaCanonicalPRec

namespace TreeCalculus

noncomputable def pcn14IterBody (P : Pk1Pca) (z s : P.A) :
    Pk1Tm P.A (Option (Option Empty)) :=
  pcn14If P (.app (.const (pcn14Fst P)) (.var none)) (.const z)
    (.app (.const s) (.app (.var (some none))
      (.app (.const (pcn14Pred P)) (.var none))))

noncomputable def pcn14Iter (P : Pk1Pca) (z s : P.A) : P.A :=
  pcn14Rec P (pcn14IterBody P z s)

theorem pcn14Iter_zero (P : Pk1Pca) (z s : P.A) :
    P.app (pcn14Iter P z s) (pcn14Num P 0) z :=
  pcn14Rec_spec P _ (pcn14If_true P
    (.app (.const _) (.var none) (pcn14Zero_spec P 0)) (.const _))

theorem pcn14Iter_succ (P : Pk1Pca) (z s : P.A) {n : Nat} {b r : P.A}
    (hb : P.app (pcn14Iter P z s) (pcn14Num P n) b) (hs : P.app s b r) :
    P.app (pcn14Iter P z s) (pcn14Num P (n + 1)) r := by
  have hp := pcn14Pred_spec P (n + 1)
  simp only [Nat.add_sub_cancel] at hp
  exact pcn14Rec_spec P _ (pcn14If_false P
    (.app (.const _) (.var none) (pcn14Zero_spec P (n + 1)))
    (.app (.const _) (.app (.var (some none))
      (.app (.const _) (.var none) hp) hb) hs))

theorem pcn14Forward (P : Pk1Pca) (γ : Pk1Mor pk1K1 P) :
    ∃ t : P.A, ∀ n : Nat, ∃ b, P.app t (pcn14Num P n) b ∧ γ.rel n b := by
  obtain ⟨s, hs⟩ := Tree.knat_universal PRec.succ
  have hs' : ∀ n : Nat, pk1K1.app s n (n + 1) := fun n => hs n (n + 1) (.succ n [])
  obtain ⟨zΓ, hzΓ⟩ := γ.total (0 : Nat)
  obtain ⟨sΓ, hsΓ⟩ := γ.total s
  obtain ⟨r, hr⟩ := γ.realized
  let step := pcn14Lam P (pcn14Empty P)
    (.app (.app (.const r) (.const sΓ)) (.var none))
  have hstep : ∀ (n : Nat) b, γ.rel n b → ∃ b', P.app step b b' ∧ γ.rel (n + 1) b' := by
    intro n b hb
    obtain ⟨rs, out, h1, h2, ho⟩ := hr s n (n + 1) sΓ b (hs' n) hsΓ hb
    exact ⟨out, pcn14Lam_spec P
      (.app (.app (.const _) (.const _) h1) (.var none) h2), ho⟩
  refine ⟨pcn14Iter P zΓ step, fun n => ?_⟩
  induction n with
  | zero => exact ⟨zΓ, pcn14Iter_zero P zΓ step, hzΓ⟩
  | succ n ih =>
    obtain ⟨b, hb, hγ⟩ := ih
    obtain ⟨b', hb', hγ'⟩ := hstep n b hγ
    exact ⟨b', pcn14Iter_succ P zΓ step hb hb', hγ'⟩

theorem pcn14Nu_le (P : Pk1Pca) (γ : Pk1Mor pk1K1 P) :
    Pk1Le P (pcn14Nu P).rel γ.rel := by
  obtain ⟨t, ht⟩ := pcn14Forward P γ
  refine ⟨t, fun n b hb => ?_⟩
  change b = pcn14Num P n at hb
  subst b
  exact ht n

end TreeCalculus
