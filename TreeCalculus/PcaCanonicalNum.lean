/-
# Curry numerals relative to the chosen weak PCA combinators

**pcn14Pair_app**, **pcn14Pair_fst**, **pcn14Pair_snd** implement pairing
by three bracket abstractions. **pcn14Num**, **pcn14Succ_spec**,
**pcn14Zero_spec**, and **pcn14Pred_spec** give the standard Curry
convention: zero is the chosen identity `P.iE`, and successor is the pair of
false with its predecessor. No equality of that chosen identity with the
literal value of SKK is assumed.

Not proved here. Recursive representability and applicative initiality require
the delayed recursion and program constructions in subsequent modules. Raw
natural numbers in K1 are not identified with its internal Curry numerals.
-/
import TreeCalculus.PcaCanonicalBase

namespace TreeCalculus

def pcn14PairBody (P : Pk1Pca) : Pk1Tm P.A (Option (Option (Option Empty))) :=
  .app (.app (.var none) (.var (some (some none)))) (.var (some none))

noncomputable def pcn14PairE (P : Pk1Pca) : P.A :=
  pcn14Lam P (pcn14Empty P) (pk1Lam P.k P.s (pk1Lam P.k P.s (pcn14PairBody P)))

noncomputable def pcn14Pair1 (P : Pk1Pca) (a : P.A) : P.A :=
  pcn14Lam P (pk1Ext (pcn14Empty P) a) (pk1Lam P.k P.s (pcn14PairBody P))

noncomputable def pcn14Pair (P : Pk1Pca) (a b : P.A) : P.A :=
  pcn14Lam P (pk1Ext (pk1Ext (pcn14Empty P) a) b) (pcn14PairBody P)

theorem pcn14Pair_app1 (P : Pk1Pca) (a : P.A) :
    P.app (pcn14PairE P) a (pcn14Pair1 P a) :=
  pcn14Lam_spec P (pcn14Lam_ev P _ _)

theorem pcn14Pair_app (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14Pair1 P a) b (pcn14Pair P a b) :=
  pcn14Lam_spec P (pcn14Lam_ev P _ _)

theorem pcn14Pair_spec (P : Pk1Pca) (a b f fa r : P.A)
    (ha : P.app f a fa) (hb : P.app fa b r) : P.app (pcn14Pair P a b) f r :=
  pcn14Lam_spec P (.app (.app (.var none) (.var (some (some none))) ha)
    (.var (some none)) hb)

theorem pcn14Pair_fst (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14Pair P a b) P.k a :=
  pcn14Pair_spec P a b P.k (P.kv a) a (P.kv_app a) (P.kv_app2 a b)

theorem pcn14Pair_snd (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14Pair P a b) P.ffE b :=
  pcn14Pair_spec P a b P.ffE P.iE b (P.kv_app2 _ _) (P.iE_app b)

noncomputable def pcn14PairTm (P : Pk1Pca) {V : Type}
    (a b : Pk1Tm P.A V) : Pk1Tm P.A V :=
  .app (.app (.const (pcn14PairE P)) a) b

theorem pcn14PairTm_ev (P : Pk1Pca) {V : Type} {ρ : V → P.A}
    {a b : Pk1Tm P.A V} {a' b' : P.A}
    (ha : Pk1Ev P ρ a a') (hb : Pk1Ev P ρ b b') :
    Pk1Ev P ρ (pcn14PairTm P a b) (pcn14Pair P a' b') :=
  .app (.app (.const _) ha (pcn14Pair_app1 P a')) hb (pcn14Pair_app P a' b')

noncomputable def pcn14Fst (P : Pk1Pca) : P.A :=
  pcn14Lam P (pcn14Empty P) (.app (.var none) (.const P.k))

noncomputable def pcn14Snd (P : Pk1Pca) : P.A :=
  pcn14Lam P (pcn14Empty P) (.app (.var none) (.const P.ffE))

theorem pcn14Fst_spec (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14Fst P) (pcn14Pair P a b) a :=
  pcn14Lam_spec P (.app (.var none) (.const _) (pcn14Pair_fst P a b))

theorem pcn14Snd_spec (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14Snd P) (pcn14Pair P a b) b :=
  pcn14Lam_spec P (.app (.var none) (.const _) (pcn14Pair_snd P a b))

noncomputable def pcn14Num (P : Pk1Pca) : Nat → P.A
  | 0 => P.iE
  | n + 1 => pcn14Pair P P.ffE (pcn14Num P n)

noncomputable def pcn14Succ (P : Pk1Pca) : P.A := pcn14Pair1 P P.ffE

theorem pcn14Succ_spec (P : Pk1Pca) (n : Nat) :
    P.app (pcn14Succ P) (pcn14Num P n) (pcn14Num P (n + 1)) :=
  pcn14Pair_app P P.ffE (pcn14Num P n)

noncomputable def pcn14Bool (P : Pk1Pca) (b : Bool) : P.A := if b then P.k else P.ffE

theorem pcn14Zero_spec (P : Pk1Pca) (n : Nat) :
    P.app (pcn14Fst P) (pcn14Num P n) (pcn14Bool P (n == 0)) := by
  cases n with
  | zero => exact pcn14Lam_spec P (.app (.var none) (.const _) (P.iE_app _))
  | succ n => exact pcn14Fst_spec P P.ffE (pcn14Num P n)

theorem pcn14Num_snd (P : Pk1Pca) (n : Nat) :
    P.app (pcn14Num P n) P.ffE (if n = 0 then P.ffE else pcn14Num P (n - 1)) := by
  cases n with
  | zero => exact P.iE_app _
  | succ n => simpa [pcn14Num] using pcn14Pair_snd P P.ffE (pcn14Num P n)

noncomputable def pcn14Pred (P : Pk1Pca) : P.A :=
  pcn14Lam P (pcn14Empty P)
    (.app (.app (.app (.var none) (.const P.k)) (.const P.iE))
      (.app (.var none) (.const P.ffE)))

theorem pcn14Pred_spec (P : Pk1Pca) (n : Nat) :
    P.app (pcn14Pred P) (pcn14Num P n) (pcn14Num P (n - 1)) := by
  cases n with
  | zero =>
    exact pcn14Lam_spec P
      (.app (.app (.app (.var none) (.const _) (P.iE_app _))
        (.const _) (P.kv_app _))
        (.app (.var none) (.const _) (P.iE_app _)) (P.kv_app2 _ _))
  | succ n =>
    exact pcn14Lam_spec P
      (.app (.app (.app (.var none) (.const _) (pcn14Pair_fst P _ _))
        (.const _) (P.kv_app2 _ _))
        (.app (.var none) (.const _) (pcn14Pair_snd P _ _)) (P.iE_app _))

end TreeCalculus
