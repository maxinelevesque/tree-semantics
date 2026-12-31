/-
# Delayed minimization in an arbitrary weak PCA

**pcn14Mu_spec** realizes the existing PRec minimization rule on Curry
numerals. The proof follows the supplied finite run to its first zero and
constructs every convergent application of the delayed search loop.

Not proved here. No global totality or convergence-reflection claim is
made for search. The complete representability theorem and K1 numeral
morphism are assembled in subsequent modules.
-/
import TreeCalculus.PcaCanonicalRec

namespace TreeCalculus

noncomputable def pcn14SearchBody (P : Pk1Pca) (tf : P.A) :
    Pk1Tm P.A (Option (Option Empty)) :=
  pcn14If P (.app (.const (pcn14Fst P)) (.app (.const tf) (.var none)))
    (.app (.const (pcn14Fst P)) (.var none))
    (.app (.var (some none)) (pcn14PairTm P
      (.app (.const (pcn14Succ P)) (.app (.const (pcn14Fst P)) (.var none)))
      (.app (.const (pcn14Snd P)) (.var none))))

noncomputable def pcn14Search (P : Pk1Pca) (tf : P.A) : P.A :=
  pcn14Rec P (pcn14SearchBody P tf)

noncomputable def pcn14Mu (P : Pk1Pca) (tf : P.A) : P.A :=
  pcn14Lam P (pcn14Empty P) (.app (.const (pcn14Search P tf))
    (pcn14PairTm P (.const (pcn14Num P 0)) (.var none)))

theorem pcn14Mu_spec (P : Pk1Pca) (f : PRec) (tf : P.A)
    (hf : ∀ xs r, f.Ev xs r → P.app tf (pcn14List P xs) (pcn14Num P r))
    (xs : List Nat) (n : Nat) (vs : Nat → Nat) (hz : f.Ev (n :: xs) 0)
    (hlt : ∀ k, k < n → f.Ev (k :: xs) (vs k + 1)) :
    P.app (pcn14Mu P tf) (pcn14List P xs) (pcn14Num P n) := by
  have loop : ∀ d k, k + d = n →
      P.app (pcn14Search P tf) (pcn14List P (k :: xs)) (pcn14Num P n) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have e : k = n := by omega
      subst k
      apply pcn14Rec_spec P (pcn14SearchBody P tf)
      exact pcn14If_true P
        (.app (.const _) (.app (.const _) (.var none) (hf _ _ hz))
          (pcn14Zero_spec P 0))
        (.app (.const _) (.var none) (pcn14Fst_spec P _ _))
    | succ d ih =>
      intro k hk
      have hrec := ih (k + 1) (by omega)
      apply pcn14Rec_spec P (pcn14SearchBody P tf)
      exact pcn14If_false P
        (.app (.const _) (.app (.const _) (.var none) (hf _ _ (hlt k (by omega))))
          (pcn14Zero_spec P (vs k + 1)))
        (.app (.var (some none)) (pcn14PairTm_ev P
          (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _))
            (pcn14Succ_spec P k))
          (.app (.const _) (.var none) (pcn14Snd_spec P _ _))) hrec)
  exact pcn14Lam_spec P (.app (.const _)
    (pcn14PairTm_ev P (.const _) (.var none)) (loop n 0 (by omega)))

end TreeCalculus
