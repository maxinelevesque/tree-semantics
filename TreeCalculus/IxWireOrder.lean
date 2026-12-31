/-
# Interchange of socket joins, including adjacent cycles

**`doubleGlue_interchange`** proves that two disjoint covered socket joins
commute as equal wire functions and scalar loop counts. No non-adjacency
hypothesis is imposed. `doubleGlue_crossing` handles a direct wire between
the two joins, including a second cross-wire that closes a scalar loop.
`glue_swap` proves orientation independence of one join.
`glue_interchange_nonadjacent` gives the complementary special case, and
`glue_interchange_loops` states the unrestricted scalar equality separately.

Not proved here. Permutations of whole join lists are treated in `IxWirePerm`.
The comparison of sequential net insertions and projections with a common
store is in `IxDoubleProjection` and `IxCommutation`; socket interchange alone
is not the net diamond.
-/
import TreeCalculus.IxWire

namespace TreeCalculus.Ix.Wire

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4096 in
/-- Disjoint covered joins produce the same total number of scalar loops,
even when their endpoints are directly wired to one another. -/
theorem glue_interchange_loops {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y u v : P}
    (hxy : x ≠ y) (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hx : (w x).isSome) (hy : (w y).isSome)
    (hu : (w u).isSome) (hv : (w v).isSome) :
    (glue w x y).2 + (glue (glue w x y).1 u v).2 =
      (glue w u v).2 + (glue (glue w u v).1 x y).2 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hv
  have ep := hw.reverse hp
  have eq := hw.reverse hq
  have er := hw.reverse hr
  have es := hw.reverse hs
  have np : p ≠ x := by intro e; subst p; exact hw.no_fixed hp
  have nq : q ≠ y := by intro e; subst q; exact hw.no_fixed hq
  have nr : r ≠ u := by intro e; subst r; exact hw.no_fixed hr
  have ns : s ≠ v := by intro e; subst s; exact hw.no_fixed hs
  by_cases hpy : p = y <;> by_cases hrv : r = v <;>
    simp only [glue, hxy, huv, hp, hq, hr, hs, hpy, hrv, ite_false, ite_true,
      Ne.symm hxu, Ne.symm hyu, Ne.symm hxv, Ne.symm hyv, hxu, hyu, hxv, hyv] <;>
    grind (splits := 30)

private theorem glue_some {P : Type} [DecidableEq P] {w : Wire P} {x y p q : P}
    (hne : x ≠ y) (hp : w x = some p) (hq : w y = some q) :
    glue w x y = if p = y then
      ((fun z => if z = x ∨ z = y then none else w z), 1)
    else ((fun z => if z = x ∨ z = y then none else
      if z = p then some q else if z = q then some p else w z), 0) := by
  simp [glue, hne, hp, hq]

/-- Non-adjacent covered socket joins commute as wire stores and scalars.
Internal wires within either join remain permitted. -/
theorem glue_interchange_nonadjacent {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y u v : P}
    (hxy : x ≠ y) (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hx : (w x).isSome) (hy : (w y).isSome)
    (hu : (w u).isSome) (hv : (w v).isSome)
    (wxu : w x ≠ some u) (wxv : w x ≠ some v)
    (wyu : w y ≠ some u) (wyv : w y ≠ some v) :
    ((glue (glue w x y).1 u v).1, (glue w x y).2 + (glue (glue w x y).1 u v).2) =
    ((glue (glue w u v).1 x y).1, (glue w u v).2 + (glue (glue w u v).1 x y).2) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hv
  have hpu : p ≠ u := by intro e; subst p; exact wxu hp
  have hpv : p ≠ v := by intro e; subst p; exact wxv hp
  have hqu : q ≠ u := by intro e; subst q; exact wyu hq
  have hqv : q ≠ v := by intro e; subst q; exact wyv hq
  have hrx : r ≠ x := by intro e; subst r; exact wxu (hw.reverse hr)
  have hry : r ≠ y := by intro e; subst r; exact wyu (hw.reverse hr)
  have hsx : s ≠ x := by intro e; subst s; exact wxv (hw.reverse hs)
  have hsy : s ≠ y := by intro e; subst s; exact wyv (hw.reverse hs)
  have inj : ∀ {i j k}, w i = some k → w j = some k → i = j := by
    intro i j k hi hj
    exact Option.some.inj ((hw.reverse hi).symm.trans (hw.reverse hj))
  have hpr : p ≠ r := by intro e; subst r; exact hxu (inj hp hr)
  have hps : p ≠ s := by intro e; subst s; exact hxv (inj hp hs)
  have hqr : q ≠ r := by intro e; subst r; exact hyu (inj hq hr)
  have hqs : q ≠ s := by intro e; subst s; exact hyv (inj hq hs)
  have eu := glue_preserves hw hr (Ne.symm hxu) (Ne.symm hyu) hrx hry
  have ev := glue_preserves hw hs (Ne.symm hxv) (Ne.symm hyv) hsx hsy
  have ex := glue_preserves hw hp hxu hxv hpu hpv
  have ey := glue_preserves hw hq hyu hyv hqu hqv
  rw [glue_some huv eu ev, glue_some hxy ex ey,
    glue_some hxy hp hq, glue_some huv hr hs]
  by_cases hpy : p = y <;> by_cases hrv : r = v <;>
    simp only [hpy, hrv, ite_true, ite_false]
  all_goals
    apply Prod.ext
    · funext z
      grind (splits := 12)
    · omega

/-- Joining sockets is independent of the orientation of the join. -/
theorem glue_swap {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w) (x y : P) :
    glue w x y = glue w y x := by
  by_cases hxy : x = y
  · subst y; rfl
  cases hx : w x with
  | none => cases hy : w y <;> simp [glue, hxy, Ne.symm hxy, hx, hy]
  | some p =>
    cases hy : w y with
    | none => simp [glue, hxy, Ne.symm hxy, hx, hy]
    | some q =>
      by_cases hpy : p = y
      · subst p
        have he : q = x := Option.some.inj (hy.symm.trans (hw.reverse hx))
        subst q
        apply Prod.ext
        · funext z; simp [glue, hxy, Ne.symm hxy, hx, hy, or_comm]
        · simp [glue, hxy, Ne.symm hxy, hx, hy]
      · have hqx : q ≠ x := by
          intro e; subst q
          exact hpy (Option.some.inj ((hw.reverse hy).symm.trans hx)).symm
        have hpq : p ≠ q := by
          intro e; subst q
          exact hxy (Option.some.inj ((hw.reverse hx).symm.trans (hw.reverse hy)))
        apply Prod.ext
        · funext z
          simp only [glue, hxy, Ne.symm hxy, hx, hy, hpy, hqx, ite_false]
          grind (splits := 8)
        · simp [glue, hxy, Ne.symm hxy, hx, hy, hpy, hqx]

/-- Two successive joins with the accumulated scalar count. -/
def doubleGlue {P : Type} [DecidableEq P] (w : Wire P) (x y u v : P) : Wire P × Nat :=
  ((glue (glue w x y).1 u v).1,
    (glue w x y).2 + (glue (glue w x y).1 u v).2)

/-- Interchange when one endpoint of each join is wired to the other.
The remaining two endpoints may also be wired, producing a scalar loop. -/
theorem doubleGlue_crossing {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w)
    {x y u v : P} (hxy : x ≠ y) (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (wx : w x = some u) (hy : (w y).isSome) (hv : (w v).isSome) :
    doubleGlue w x y u v = doubleGlue w u v x y := by
  obtain ⟨q, wy⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨s, wv⟩ := Option.isSome_iff_exists.mp hv
  have wu := hw.reverse wx
  have wq := hw.reverse wy
  have ws := hw.reverse wv
  have qx : q ≠ x := by
    intro e; subst q
    exact hyu (Option.some.inj (wq.symm.trans wx))
  have qy : q ≠ y := by intro e; subst q; exact hw.no_fixed wy
  have qu : q ≠ u := by
    intro e; subst q
    exact hxy (Option.some.inj (wu.symm.trans wq))
  have sx : s ≠ x := by
    intro e; subst s
    exact huv (Option.some.inj (ws.symm.trans wx)).symm
  have su : s ≠ u := by
    intro e; subst s
    exact hxv (Option.some.inj (wu.symm.trans ws))
  have sv : s ≠ v := by intro e; subst s; exact hw.no_fixed wv
  by_cases qv : q = v
  · subst q
    have sy : s = y := Option.some.inj (wv.symm.trans wq)
    subst s
    unfold doubleGlue
    apply Prod.ext
    · funext z
      simp only [glue, wx, wy, wu, wv, hxy, huv, hxu, hxv, hyu, hyv,
        Ne.symm hxy, Ne.symm huv, Ne.symm hxu, Ne.symm hxv, Ne.symm hyu, Ne.symm hyv,
        ite_false, ite_true]
      grind (splits := 8)
    · simp [glue, wx, wy, wu, wv, hxy, huv, hxu, hxv, hyu, hyv,
        Ne.symm hxy, Ne.symm huv, Ne.symm hxu, Ne.symm hxv, Ne.symm hyu, Ne.symm hyv]
  · have sy : s ≠ y := by
      intro e; subst s
      exact qv (Option.some.inj (wy.symm.trans ws))
    have qs : q ≠ s := by
      intro e; subst s
      exact hyv (Option.some.inj (wq.symm.trans ws))
    have eu : (glue w x y).1 u = some q := by
      simp [glue, wx, wy, hxy, Ne.symm hxu, Ne.symm hyu]
    have ev : (glue w x y).1 v = some s := by
      simp [glue, wx, wy, wv, hxy, Ne.symm hxv, Ne.symm hyv,
        Ne.symm huv, Ne.symm hyu, Ne.symm qv]
    have ex : (glue w u v).1 x = some s := by
      simp [glue, wu, wv, huv, hxu, hxv]
    have ey : (glue w u v).1 y = some q := by
      simp [glue, wu, wv, wy, huv, hyu, hyv, Ne.symm hxy, Ne.symm sy, hxv]
    unfold doubleGlue
    rw [glue_some huv eu ev, glue_some hxy ex ey,
      glue_some hxy wx wy, glue_some huv wu wv]
    simp only [qv, sy, Ne.symm hyu, hxv, ite_false]
    apply Prod.ext
    · funext z
      grind (splits := 12)
    · rfl

/-- **Covered disjoint socket joins commute as equal wire stores and scalars.**
No adjacency restriction is imposed. -/
theorem doubleGlue_interchange {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y u v : P}
    (hxy : x ≠ y) (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hx : (w x).isSome) (hy : (w y).isSome)
    (hu : (w u).isSome) (hv : (w v).isSome) :
    doubleGlue w x y u v = doubleGlue w u v x y := by
  by_cases wxu : w x = some u
  · exact doubleGlue_crossing hw hxy huv hxu hxv hyu hyv wxu hy hv
  by_cases wxv : w x = some v
  · have he := doubleGlue_crossing hw hxy (Ne.symm huv) hxv hxu hyv hyu wxv hy hu
    unfold doubleGlue at he ⊢
    rw [glue_swap hw v u, glue_swap (glue_valid hw x y) v u] at he
    exact he
  by_cases wyu : w y = some u
  · have he := doubleGlue_crossing hw (Ne.symm hxy) huv hyu hyv hxu hxv wyu hx hv
    unfold doubleGlue at he ⊢
    rw [glue_swap hw y x, glue_swap (glue_valid hw u v) y x] at he
    exact he
  by_cases wyv : w y = some v
  · have he := doubleGlue_crossing hw (Ne.symm hxy) (Ne.symm huv) hyv hyu hxv hxu wyv hx hu
    unfold doubleGlue at he ⊢
    rw [glue_swap hw y x, glue_swap hw v u,
      glue_swap (glue_valid hw x y) v u, glue_swap (glue_valid hw u v) y x] at he
    exact he
  exact glue_interchange_nonadjacent hw hxy huv hxu hxv hyu hyv hx hy hu hv wxu wxv wyu wyv

end TreeCalculus.Ix.Wire
