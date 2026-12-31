/-
# Partial-recursive representability on canonical Curry numerals

**pcn14PRec_representable** realizes every constructor of the existing PRec
language, including minimization, in every weak Pk1Pca.
**pcn14Nu** is the resulting singleton applicative morphism from raw K1
naturals to canonical Curry numerals; its tracker realizes the existing
universal application program Tree.evalP.

Not proved here. Boolean decoding and the two uniform initiality comparisons
are established separately. Representability preserves convergent PRec
evaluations and does not reflect undefinedness in a weak PCA.
-/
import TreeCalculus.PcaCanonicalMu

namespace TreeCalculus

theorem pcn14PRec_representable (P : Pk1Pca) (c : PRec) :
    ∃ t : P.A, ∀ xs r, c.Ev xs r →
      P.app t (pcn14List P xs) (pcn14Num P r) := by
  induction c with
  | zero =>
    refine ⟨P.kv (pcn14Num P 0), fun xs r h => ?_⟩
    cases h
    exact P.kv_app2 _ _
  | succ =>
    refine ⟨pcn14Lam P (pcn14Empty P)
      (.app (.const (pcn14Succ P)) (.app (.const (pcn14Fst P)) (.var none))),
      fun xs r h => ?_⟩
    cases h with
    | succ n ns =>
      exact pcn14Lam_spec P (.app (.const _)
        (.app (.const _) (.var none) (pcn14Fst_spec P _ _)) (pcn14Succ_spec P n))
  | proj i =>
    refine ⟨pcn14Proj P i, fun xs r h => ?_⟩
    cases h with
    | proj h => exact pcn14Proj_spec P i xs r h
  | comp m f gs ihf ihgs =>
    obtain ⟨tf, hf⟩ := ihf
    let ts : Fin m → P.A := fun i => Classical.choose (ihgs i)
    have hts : ∀ i xs r, (gs i).Ev xs r →
        P.app (ts i) (pcn14List P xs) (pcn14Num P r) :=
      fun i => Classical.choose_spec (ihgs i)
    refine ⟨pcn14Lam P (pcn14Empty P)
      (.app (.const tf) (.app (.const (pcn14Collect P m ts)) (.var none))),
      fun xs r h => ?_⟩
    cases h with
    | comp ys hys hfr =>
      exact pcn14Lam_spec P (.app (.const _)
        (.app (.const _) (.var none)
          (pcn14Collect_spec P m ts _ ys (fun i => hts i xs (ys i) (hys i))))
        (hf _ _ hfr))
  | prec f g ihf ihg =>
    obtain ⟨tf, hf⟩ := ihf
    obtain ⟨tg, hg⟩ := ihg
    refine ⟨pcn14Prec P tf tg, fun xs r h => ?_⟩
    cases h with
    | precZero hb => exact pcn14Prec_spec P f g tf tg hf hg 0 _ _ (.precZero hb)
    | precSucc hb hs => exact pcn14Prec_spec P f g tf tg hf hg _ _ _ (.precSucc hb hs)
  | mu f ihf =>
    obtain ⟨tf, hf⟩ := ihf
    refine ⟨pcn14Mu P tf, fun xs r h => ?_⟩
    cases h with
    | mu vs hz hlt => exact pcn14Mu_spec P f tf hf xs r vs hz hlt

noncomputable def pcn14Universal (P : Pk1Pca) : P.A :=
  Classical.choose (pcn14PRec_representable P Tree.evalP)

theorem pcn14Universal_spec (P : Pk1Pca) (n m r : Nat)
    (h : Tree.KNat n m r) :
    P.app (pcn14Universal P) (pcn14List P [n, m]) (pcn14Num P r) :=
  Classical.choose_spec (pcn14PRec_representable P Tree.evalP) [n, m] r h

noncomputable def pcn14NuBody (P : Pk1Pca) : Pk1Tm P.A (Option (Option Empty)) :=
  .app (.const (pcn14Universal P))
    (pcn14PairTm P (.var (some none)) (pcn14PairTm P (.var none) (.const P.iE)))

/-- Canonical numerals, as a genuine applicative morphism from raw K1. -/
noncomputable def pcn14Nu (P : Pk1Pca) : Pk1Mor pk1K1 P where
  rel := fun n b => b = pcn14Num P n
  total := fun n => ⟨pcn14Num P n, rfl⟩
  realized := ⟨pcn14Lam P (pcn14Empty P) (pk1Lam P.k P.s (pcn14NuBody P)), by
    rintro n m r b b' h rfl rfl
    refine ⟨pcn14Lam P (pk1Ext (pcn14Empty P) (pcn14Num P n)) (pcn14NuBody P),
      pcn14Num P r, pcn14Lam_spec P (pcn14Lam_ev P _ _), ?_, rfl⟩
    exact pcn14Lam_spec P (.app (.const _)
      (pcn14PairTm_ev P (.var (some none))
        (pcn14PairTm_ev P (.var none) (.const _))) (pcn14Universal_spec P n m r h))⟩

end TreeCalculus
