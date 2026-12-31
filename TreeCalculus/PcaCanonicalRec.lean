/-
# Primitive recursion over Curry numeral arguments

**pcn14Prec_spec** constructs a realizer for the primitive-recursion
constructor of the existing PRec language, over an arbitrary weak PCA.
The recursive call occurs inside a delayed conditional branch.

Not proved here. Minimization and the complete constructor induction are
in subsequent modules. The result is forward representability of the
specified evaluation relation, with no assertion about undefined inputs.
-/
import TreeCalculus.PcaCanonicalList

namespace TreeCalculus

noncomputable def pcn14PrecBody (P : Pk1Pca) (tf tg : P.A) :
    Pk1Tm P.A (Option (Option Empty)) :=
  let n : Pk1Tm P.A (Option (Option Empty)) := .app (.const (pcn14Fst P)) (.var none)
  let xs : Pk1Tm P.A (Option (Option Empty)) := .app (.const (pcn14Snd P)) (.var none)
  let p : Pk1Tm P.A (Option (Option Empty)) := .app (.const (pcn14Pred P)) n
  pcn14If P (.app (.const (pcn14Fst P)) n)
    (.app (.const tf) xs)
    (.app (.const tg) (pcn14PairTm P p
      (pcn14PairTm P (.app (.var (some none)) (pcn14PairTm P p xs)) xs)))

noncomputable def pcn14Prec (P : Pk1Pca) (tf tg : P.A) : P.A :=
  pcn14Rec P (pcn14PrecBody P tf tg)

theorem pcn14Prec_spec (P : Pk1Pca) (f g : PRec) (tf tg : P.A)
    (hf : ∀ xs r, f.Ev xs r → P.app tf (pcn14List P xs) (pcn14Num P r))
    (hg : ∀ xs r, g.Ev xs r → P.app tg (pcn14List P xs) (pcn14Num P r)) :
    ∀ n xs r, (PRec.prec f g).Ev (n :: xs) r →
      P.app (pcn14Prec P tf tg) (pcn14List P (n :: xs)) (pcn14Num P r) := by
  intro n
  induction n with
  | zero =>
    intro xs r h
    cases h with
    | precZero hb =>
      apply pcn14Rec_spec P (pcn14PrecBody P tf tg)
      exact pcn14If_true P
        (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _))
          (pcn14Zero_spec P 0))
        (.app (.const _) (.app (.const _) (.var none) (pcn14Snd_spec P _ _))
          (hf xs r hb))
  | succ n ih =>
    intro xs r h
    cases h with
    | precSucc hb hs =>
      apply pcn14Rec_spec P (pcn14PrecBody P tf tg)
      have hp := pcn14Pred_spec P (n + 1)
      simp only [Nat.add_sub_cancel] at hp
      exact pcn14If_false P
        (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _))
          (pcn14Zero_spec P (n + 1)))
        (.app (.const _) (pcn14PairTm_ev P
          (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) hp)
          (pcn14PairTm_ev P
            (.app (.var (some none)) (pcn14PairTm_ev P
              (.app (.const _) (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) hp)
              (.app (.const _) (.var none) (pcn14Snd_spec P _ _))) (ih _ _ hb))
            (.app (.const _) (.var none) (pcn14Snd_spec P _ _))))
          (hg _ _ hs))

end TreeCalculus
