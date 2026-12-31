/-
# Encoded argument lists and finite collections

**pcn14List**, **pcn14Proj_spec**, **pcn14Collect_spec** implement argument
lists, projections, and simultaneous finite evaluation over the canonical
Curry numerals of an arbitrary weak PCA.

Not proved here. The finite collection operation does not itself supply
primitive recursion or minimization. Those constructions are separate.
-/
import TreeCalculus.PcaCanonicalFix

namespace TreeCalculus

noncomputable def pcn14List (P : Pk1Pca) : List Nat → P.A
  | [] => P.iE
  | n :: ns => pcn14Pair P (pcn14Num P n) (pcn14List P ns)

noncomputable def pcn14Proj (P : Pk1Pca) : Nat → P.A
  | 0 => pcn14Fst P
  | i + 1 => pcn14Lam P (pcn14Empty P)
      (.app (.const (pcn14Proj P i)) (.app (.const (pcn14Snd P)) (.var none)))

theorem pcn14Proj_spec (P : Pk1Pca) : ∀ (i : Nat) (xs : List Nat) (r : Nat),
    xs[i]? = some r → P.app (pcn14Proj P i) (pcn14List P xs) (pcn14Num P r)
  | 0, [], _, h => by cases h
  | 0, n :: ns, _, h => by
    cases h
    exact pcn14Fst_spec P _ _
  | i + 1, [], _, h => by cases h
  | i + 1, n :: ns, r, h =>
    pcn14Lam_spec P (.app (.const _)
      (.app (.const _) (.var none) (pcn14Snd_spec P _ _))
      (pcn14Proj_spec P i ns r h))

noncomputable def pcn14Collect (P : Pk1Pca) : (m : Nat) → (Fin m → P.A) → P.A
  | 0, _ => P.kv P.iE
  | m + 1, fs => pcn14Lam P (pcn14Empty P)
      (pcn14PairTm P (.app (.const (fs 0)) (.var none))
        (.app (.const (pcn14Collect P m (fun i => fs i.succ))) (.var none)))

theorem pcn14Collect_spec (P : Pk1Pca) :
    ∀ (m : Nat) (fs : Fin m → P.A) (x : P.A) (ys : Fin m → Nat),
      (∀ i, P.app (fs i) x (pcn14Num P (ys i))) →
      P.app (pcn14Collect P m fs) x (pcn14List P (listOf m ys))
  | 0, _, x, _, _ => P.kv_app2 _ x
  | m + 1, fs, x, ys, h =>
    pcn14Lam_spec P (pcn14PairTm_ev P
      (.app (.const _) (.var none) (h 0))
      (.app (.const _) (.var none)
        (pcn14Collect_spec P m (fun i => fs i.succ) x (fun i => ys i.succ)
          (fun i => h i.succ))))

end TreeCalculus
