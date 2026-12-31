/-
# The reverse uniform initiality comparison

**pcn14Reverse** constructs one element mapping every representative of
every raw K1 number under a Boolean-decoding morphism to its target Curry
numeral. **pcn14Le_nu** states the resulting preorder comparison.
The proof tracks raw zero-test and predecessor, decodes every new Boolean
image, and inducts on the raw number with an arbitrary numeral counter.

Not proved here. The canonical Gödel criterion and equivalence examples
are assembled separately. No identification of raw and internal numerals,
or reflection of undefinedness, is assumed.
-/
import TreeCalculus.PcaCanonicalRaw

namespace TreeCalculus

noncomputable def pcn14DecodeBody (P : Pk1Pca) (z p : P.A) :
    Pk1Tm P.A (Option (Option Empty)) :=
  let b : Pk1Tm P.A (Option (Option Empty)) :=
    .app (.const (pcn14Fst P)) (.var none)
  let c : Pk1Tm P.A (Option (Option Empty)) :=
    .app (.const (pcn14Snd P)) (.var none)
  pcn14If P (.app (.const z) b) c
    (.app (.var (some none)) (pcn14PairTm P (.app (.const p) b)
      (.app (.const (pcn14Succ P)) c)))

noncomputable def pcn14DecodeLoop (P : Pk1Pca) (z p : P.A) : P.A :=
  pcn14Rec P (pcn14DecodeBody P z p)

theorem pcn14DecodeLoop_spec (P : Pk1Pca) (γ : Pk1Mor pk1K1 P) (z p : P.A)
    (hz : ∀ b, γ.rel (0 : Nat) b → P.app z b P.k)
    (hzs : ∀ (n : Nat) b, γ.rel (n + 1) b → P.app z b P.ffE)
    (hp : ∀ (n : Nat) b, γ.rel (n + 1) b → ∃ b', P.app p b b' ∧ γ.rel n b') :
    ∀ (n : Nat) b, γ.rel n b → ∀ m,
      P.app (pcn14DecodeLoop P z p) (pcn14Pair P b (pcn14Num P m))
        (pcn14Num P (n + m)) := by
  intro n
  induction n with
  | zero =>
    intro b hb m
    rw [Nat.zero_add]
    exact pcn14Rec_spec P _ (pcn14If_true P
      (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) (hz b hb))
      (.app (.const _) (.var none) (pcn14Snd_spec P _ _)))
  | succ n ih =>
    intro b hb m
    obtain ⟨b', hpb, hb'⟩ := hp n b hb
    have hrec := ih b' hb' (m + 1)
    have e : n + (m + 1) = n + 1 + m := by omega
    rw [e] at hrec
    exact pcn14Rec_spec P _ (pcn14If_false P
      (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) (hzs n b hb))
      (.app (.var (some none)) (pcn14PairTm_ev P
        (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) hpb)
        (.app (.const _) (.app (.const _) (.var none) (pcn14Snd_spec P _ _))
          (pcn14Succ_spec P m))) hrec))

theorem pcn14Reverse (P : Pk1Pca) (γ : Pk1Mor pk1K1 P) (hd : pcn14Decidable γ) :
    ∃ u : P.A, ∀ (n : Nat) b, γ.rel n b → P.app u b (pcn14Num P n) := by
  obtain ⟨d, hdT, hdF⟩ := hd
  obtain ⟨zΓ, hzΓ⟩ := γ.total pcn14RawZero
  obtain ⟨pΓ, hpΓ⟩ := γ.total pcn14RawPred
  obtain ⟨r, hr⟩ := γ.realized
  let z := pcn14Lam P (pcn14Empty P)
    (.app (.const d) (.app (.app (.const r) (.const zΓ)) (.var none)))
  let p := pcn14Lam P (pcn14Empty P)
    (.app (.app (.const r) (.const pΓ)) (.var none))
  have hz : ∀ b, γ.rel (0 : Nat) b → P.app z b P.k := by
    intro b hb
    obtain ⟨rz, out, h1, h2, ho⟩ := hr pcn14RawZero (0 : Nat) pk1K1.k zΓ b
      (pcn14RawZero_spec 0) hzΓ hb
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (hdT out ho))
  have hzs : ∀ (n : Nat) b, γ.rel (n + 1) b → P.app z b P.ffE := by
    intro n b hb
    obtain ⟨rz, out, h1, h2, ho⟩ := hr pcn14RawZero (n + 1) pk1K1.ffE zΓ b
      (pcn14RawZero_spec (n + 1)) hzΓ hb
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (hdF out ho))
  have hp : ∀ (n : Nat) b, γ.rel (n + 1) b → ∃ b', P.app p b b' ∧ γ.rel n b' := by
    intro n b hb
    have hn : pk1K1.app pcn14RawPred (n + 1) n := pcn14RawPred_spec (n + 1)
    obtain ⟨rp, out, h1, h2, ho⟩ := hr pcn14RawPred (n + 1) n pΓ b hn hpΓ hb
    exact ⟨out, pcn14Lam_spec P
      (.app (.app (.const _) (.const _) h1) (.var none) h2), ho⟩
  refine ⟨pcn14Lam P (pcn14Empty P)
    (.app (.const (pcn14DecodeLoop P z p))
      (pcn14PairTm P (.var none) (.const (pcn14Num P 0)))), fun n b hb => ?_⟩
  exact pcn14Lam_spec P (.app (.const _)
    (pcn14PairTm_ev P (.var none) (.const _))
    (pcn14DecodeLoop_spec P γ z p hz hzs hp n b hb 0))

theorem pcn14Le_nu (P : Pk1Pca) (γ : Pk1Mor pk1K1 P) (hd : pcn14Decidable γ) :
    Pk1Le P γ.rel (pcn14Nu P).rel := by
  obtain ⟨u, hu⟩ := pcn14Reverse P γ hd
  exact ⟨u, fun n b hb => ⟨pcn14Num P n, hu n b hb, rfl⟩⟩

end TreeCalculus
