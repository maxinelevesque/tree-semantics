/-
# A lower bound on the cost of the checker tree

`GatRun`'s tree `gxCheckT` checks derivations of every GAT, and `GatRefl`
reads its runs within a budget. Nothing there bounded the cost from below:
`glBudget_not_total` shows the total principle failing only below 3,659 steps,
the cost of one small example. Here every accepting run of the checker is
bounded below by the height of the derivation, for every presentation and
judgement, and so no budget is complete.

**Locality.** Two trees agree to depth `n` (`gcAgree`) when they have the same
nodes down to depth `n`. A run of cost `k` reads its two trees only down to
depth `2k`: trees agreeing with them to depth `n + 2k` run with the same cost,
and the results agree to depth `n` (`gcLocal`). Each rule of `EvalC` looks at
most two levels into the trees it is given, and the depths add up along the
run. For the checker: if `gxCheckT` accepts a tree in `m` steps, it accepts,
in `m` steps, every tree agreeing with it to depth `2m + 1` (`gcCheck_agree`,
`gcCheck_code`).

**The lower bound.** `gcBreak d` replaces a deepest leaf of `d` (the `teleNil`
at the end of a longest branch) by `var teleNil`, which derives nothing. As
`check` is a conjunction over the nodes, `gcBreak d` is rejected whatever the
presentation and the goal (`gcBreak_rejected`). Its code agrees with the code
of `d` to depth `gcHeight d`, the number of rule nodes on a longest branch,
since every rule node is at least one level of the code (`gcBreak_agree`). A
run cheaper than half the height cannot tell the two apart, so

  `EvalC gxCheckT (gtEnc P J d) tt m → gcHeight d + 2 ≤ 2m`   (`gcCheck_height`).

**No budget is complete.** A derivation of a telescope `Γ ⊢ Δ` is a chain of
`teleCons`, of height more than the length of `Δ` (`gcTele_height`). In the
theory of monoids the context of `n` copies of `M` is derivable (`gcMonCtx`)
and is provable within budget `k` only if `n + 3 ≤ 2k` (`gcMonCtx_cost`). So
at budget `k` the context of `2k` copies is derivable and not provable
(`gcMon_not_prov`, `gcBudget_incomplete`), and the model of `glCodeTh` whose
verdict is the budgeted run of `gxCheckT` is a model of `glTotalTh` at no
budget (`gcBudget_not_total`). This strengthens `glBudget_not_total` from
`k < 3659` to every `k`, and settles for the plain checker the item left open
in `GatRefl` and `GatReflCode`.

* `gcAgree`, `gcAgree.refl`, `gcAgree.mono`, **`gcLocal`**
                                  **`EvalC a b r k → gcAgree (n + 2k) a a' → gcAgree (n + 2k) b b' →
                                  ∃ r', EvalC a' b' r' k ∧ gcAgree n r r'`**
* `gcCheck_agree`, **`gcCheck_code`**   an accepting run of cost `m` accepts every code agreeing
                                  with its input to depth `2m + 1`, at the same cost
* `gcHeight`, `gcBreak`, **`gcBreak_rejected`**, `gcBreak_agree`
* **`gcCheck_height`**             **`EvalC gxCheckT (gtEnc P J d) tt m → gcHeight d + 2 ≤ 2 * m`**
* `gcProv_height`                 within budget `k` only derivations of height at most `2k − 2`
                                  are accepted
* `gcTele_height`, `gcTele_snoc`, `gcMonCtx`, **`gcMonCtx_cost`**
* **`gcMon_not_prov`**, `gcBudget_incomplete`, **`gcBudget_not_total`**
                                  **`¬ (glCM … (glBudgetVerdict k) w).IsModel glTotalTh`**, every `k`

Not proved here. The bound is in the height of the derivation, not in its
size. The measured costs (`GatRun`, `GatCostDemo`) grow with the number of
nodes; every derivation of the context of `n` copies of `M` has at least
`2^n` nodes (each sort premise carries a derivation of the context before it;
the count is proved later, in `GatCostSize`, as `gzMonCtx_nodes`), while the
bound proved here for it is linear in `n`. (`GatCostSize` also proves a lower
bound in the number of nodes, `gzCheckT_size`.) A bound in the
size would need to count how many places of the input a run reads, which
agreement to a depth does not do. Rejections are not bounded below: a
derivation whose rule does not fit the goal is rejected after a few steps.
Upper bounds are in `GatCostSim` and `GatCostFO`.
-/
import TreeCalculus.GatReflCode

namespace TreeCalculus
namespace Tree

/-! ## Agreement to a depth, and locality of evaluation -/

/-- **Two trees agree to depth `n`**: they have the same nodes down to depth
`n` (the root at depth 1); below that, anything. -/
inductive gcAgree : Nat → Tree → Tree → Prop where
  | zero (a b : Tree) : gcAgree 0 a b
  | leaf (n : Nat) : gcAgree (n + 1) leaf leaf
  | stem {n : Nat} {a b : Tree} : gcAgree n a b → gcAgree (n + 1) (stem a) (stem b)
  | fork {n : Nat} {a b c d : Tree} : gcAgree n a c → gcAgree n b d →
      gcAgree (n + 1) (fork a b) (fork c d)

theorem gcAgree.refl : ∀ (n : Nat) (t : Tree), gcAgree n t t
  | 0, t => .zero t t
  | _ + 1, Tree.leaf => .leaf _
  | n + 1, Tree.stem t => .stem (gcAgree.refl n t)
  | n + 1, Tree.fork a b => .fork (gcAgree.refl n a) (gcAgree.refl n b)

theorem gcAgree.mono {n : Nat} {a b : Tree} (h : gcAgree n a b) : ∀ {m : Nat}, m ≤ n → gcAgree m a b := by
  induction h with
  | zero a b =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact .zero a b
  | leaf n =>
    intro m hm
    cases m with
    | zero => exact .zero _ _
    | succ m => exact .leaf m
  | stem _ ih =>
    intro m hm
    cases m with
    | zero => exact .zero _ _
    | succ m => exact .stem (ih (by omega))
  | fork _ _ ih1 ih2 =>
    intro m hm
    cases m with
    | zero => exact .zero _ _
    | succ m => exact .fork (ih1 (by omega)) (ih2 (by omega))

theorem gcAgree.cast {n m : Nat} {a b : Tree} (h : gcAgree n a b) (e : n = m) : gcAgree m a b :=
  e ▸ h

theorem gcAgree.fork_l {n : Nat} {a b c : Tree} (h : gcAgree n a c) :
    gcAgree (n + 1) (Tree.fork a b) (Tree.fork c b) :=
  .fork h (gcAgree.refl n b)

theorem gcAgree.fork_r {n : Nat} {a b d : Tree} (h : gcAgree n b d) :
    gcAgree (n + 1) (Tree.fork a b) (Tree.fork a d) :=
  .fork (gcAgree.refl n a) h

theorem gcAgree_leaf_inv {n : Nat} {t : Tree} (h : gcAgree (n + 1) leaf t) : t = leaf := by
  cases h; rfl

theorem gcAgree_stem_inv {n : Nat} {a t : Tree} (h : gcAgree (n + 1) (stem a) t) :
    ∃ b, t = stem b ∧ gcAgree n a b := by
  cases h with
  | stem h => exact ⟨_, rfl, h⟩

theorem gcAgree_fork_inv {n : Nat} {a b t : Tree} (h : gcAgree (n + 1) (fork a b) t) :
    ∃ c d, t = fork c d ∧ gcAgree n a c ∧ gcAgree n b d := by
  cases h with
  | fork h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

/-- **Locality of evaluation.** A run of cost `k` looks at its two trees only
down to depth `2k` (plus the depth `n` of the result one wants to know):
trees that agree with them that far run with the same cost, and the results
agree to depth `n`. -/
theorem gcLocal {a b r : Tree} {k : Nat} (h : EvalC a b r k) :
    ∀ (n : Nat) (a' b' : Tree), gcAgree (n + 2 * k) a a' → gcAgree (n + 2 * k) b b' →
      ∃ r', EvalC a' b' r' k ∧ gcAgree n r r' := by
  induction h with
  | leaf z =>
    intro n a' b' ha hb
    have e := gcAgree_leaf_inv (ha.cast (by omega : n + 2 * 1 = (n + 1) + 1))
    subst e
    refine ⟨_, EvalC.leaf b', ?_⟩
    cases n with
    | zero => exact .zero _ _
    | succ n => exact .stem (hb.mono (by omega))
  | stem u z =>
    intro n a' b' ha hb
    obtain ⟨u', rfl, hu⟩ := gcAgree_stem_inv (ha.cast (by omega : n + 2 * 1 = (n + 1) + 1))
    refine ⟨_, EvalC.stem u' b', ?_⟩
    cases n with
    | zero => exact .zero _ _
    | succ n => exact .fork (hu.mono (by omega)) (hb.mono (by omega))
  | k y z =>
    intro n a' b' ha hb
    obtain ⟨c, y', rfl, hc, hy⟩ :=
      gcAgree_fork_inv (ha.cast (by omega : n + 2 * 1 = (n + 1) + 1))
    have e := gcAgree_leaf_inv hc
    subst e
    exact ⟨_, EvalC.k y' b', hy.mono (by omega)⟩
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    intro n a' b' ha hb
    obtain ⟨sx, y', rfl, hsx, hy⟩ := gcAgree_fork_inv
      (ha.cast (by omega : n + 2 * (n1 + n2 + n3 + 1) = (n + 2 * (n1 + n2 + n3) + 1) + 1))
    obtain ⟨x', rfl, hx⟩ := gcAgree_stem_inv hsx
    obtain ⟨xz', e1, a1⟩ := ih1 (n + 2 * n3) x' b' (hx.mono (by omega)) (hb.mono (by omega))
    obtain ⟨yz', e2, a2⟩ := ih2 (n + 2 * n3) y' b' (hy.mono (by omega)) (hb.mono (by omega))
    obtain ⟨r', e3, a3⟩ := ih3 n xz' yz' a1 a2
    exact ⟨r', EvalC.s e1 e2 e3, a3⟩
  | tleaf w x y =>
    intro n a' b' ha hb
    obtain ⟨wx, y', rfl, hwx, -⟩ :=
      gcAgree_fork_inv (ha.cast (by omega : n + 2 * 1 = (n + 1) + 1))
    obtain ⟨w', x', rfl, hw, -⟩ := gcAgree_fork_inv hwx
    have e := gcAgree_leaf_inv (hb.cast (by omega : n + 2 * 1 = (n + 1) + 1))
    subst e
    exact ⟨w', EvalC.tleaf w' x' y', hw⟩
  | @tstem w x y u r n0 _ ih =>
    intro n a' b' ha hb
    obtain ⟨wx, y', rfl, hwx, -⟩ := gcAgree_fork_inv
      (ha.cast (by omega : n + 2 * (n0 + 1) = (n + 2 * n0 + 1) + 1))
    obtain ⟨w', x', rfl, -, hx⟩ := gcAgree_fork_inv hwx
    obtain ⟨u', rfl, hu⟩ := gcAgree_stem_inv
      (hb.cast (by omega : n + 2 * (n0 + 1) = (n + 2 * n0 + 1) + 1))
    obtain ⟨r', e, a⟩ := ih n x' u' hx (hu.mono (by omega))
    exact ⟨r', EvalC.tstem e, a⟩
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro n a' b' ha hb
    obtain ⟨wx, y', rfl, hwx, hy⟩ := gcAgree_fork_inv
      (ha.cast (by omega : n + 2 * (n1 + n2 + 1) = (n + 2 * (n1 + n2) + 1) + 1))
    obtain ⟨w', x', rfl, -, -⟩ := gcAgree_fork_inv hwx
    obtain ⟨u', v', rfl, hu, hv⟩ := gcAgree_fork_inv
      (hb.cast (by omega : n + 2 * (n1 + n2 + 1) = (n + 2 * (n1 + n2) + 1) + 1))
    obtain ⟨yu', e1, a1⟩ := ih1 (n + 2 * n2) y' u' (hy.mono (by omega)) (hu.mono (by omega))
    obtain ⟨r', e2, a2⟩ := ih2 n yu' v' a1 (hv.mono (by omega))
    exact ⟨r', EvalC.tfork e1 e2, a2⟩

end Tree

namespace Gat
open Examples

/-! ## The checker cannot accept without reading the input -/

/-- **A run of the checker of cost `m` that accepts sees only the top
`2m + 1` levels of its input**: any tree agreeing with the input that far is
also accepted (its result is a stem, `tt` on codes), with the same cost. -/
theorem gcCheck_agree {x x' : Tree} {m : Nat} (h : Tree.EvalC gxCheckT x Tree.tt m)
    (hx : Tree.gcAgree (2 * m + 1) x x') : ∃ u, Tree.EvalC gxCheckT x' (.stem u) m := by
  obtain ⟨r', e, a⟩ := Tree.gcLocal h 1 gxCheckT x' (Tree.gcAgree.refl _ _)
    (hx.cast (by omega))
  obtain ⟨u, rfl, -⟩ := Tree.gcAgree_stem_inv (n := 0) a
  exact ⟨u, e⟩

/-- On codes: an input agreeing with an accepted one to depth `2m + 1` is a
code the checker accepts, with the same cost. -/
theorem gcCheck_code {P P' : Pres} {J J' : Judgement} {d d' : Deriv} {m : Nat}
    (h : Tree.EvalC gxCheckT (gtEnc P J d) Tree.tt m)
    (hx : Tree.gcAgree (2 * m + 1) (gtEnc P J d) (gtEnc P' J' d')) :
    check P' J' d' = true ∧ Tree.EvalC gxCheckT (gtEnc P' J' d') Tree.tt m := by
  obtain ⟨u, hu⟩ := gcCheck_agree h hx
  have hs := (gxCheckT_spec P' J' d' _).1 hu.eval
  cases hc : check P' J' d' with
  | false => rw [hc] at hs; simp [gtBool] at hs
  | true =>
    rw [hc] at hs
    simp only [gtBool, Tree.stem.injEq] at hs
    subst hs
    exact ⟨rfl, hu⟩

/-! ## Breaking a derivation at its deepest leaf -/

/-- The height of a derivation: rule nodes on its longest branch. -/
def gcHeight : Deriv → Nat
  | .teleNil => 1
  | .teleCons a b => max (gcHeight a) (gcHeight b) + 1
  | .sortSym d => gcHeight d + 1
  | .var d => gcHeight d + 1
  | .op d => gcHeight d + 1
  | .conv _ a b => max (gcHeight a) (gcHeight b) + 1
  | .refl d => gcHeight d + 1
  | .symm d => gcHeight d + 1
  | .trans _ a b => max (gcHeight a) (gcHeight b) + 1
  | .convEq _ a b => max (gcHeight a) (gcHeight b) + 1
  | .opCong d => gcHeight d + 1
  | .ax _ _ d => gcHeight d + 1
  | .sortRefl d => gcHeight d + 1
  | .sortSymm d => gcHeight d + 1
  | .sortTrans _ a b => max (gcHeight a) (gcHeight b) + 1
  | .sortCong d => gcHeight d + 1
  | .sortAx _ _ d => gcHeight d + 1
  | .argsNil d => gcHeight d + 1
  | .argsCons a b => max (gcHeight a) (gcHeight b) + 1
  | .argsEqNil d => gcHeight d + 1
  | .argsEqCons a b => max (gcHeight a) (gcHeight b) + 1

/-- **The derivation broken at a deepest leaf**: following a longest branch,
the leaf `teleNil` at its end is replaced by `var teleNil`, which no
judgement accepts. -/
def gcBreak : Deriv → Deriv
  | .teleNil => .var .teleNil
  | .teleCons a b =>
    if gcHeight b ≤ gcHeight a then .teleCons (gcBreak a) b else .teleCons a (gcBreak b)
  | .sortSym d => .sortSym (gcBreak d)
  | .var d => .var (gcBreak d)
  | .op d => .op (gcBreak d)
  | .conv A a b =>
    if gcHeight b ≤ gcHeight a then .conv A (gcBreak a) b else .conv A a (gcBreak b)
  | .refl d => .refl (gcBreak d)
  | .symm d => .symm (gcBreak d)
  | .trans u a b =>
    if gcHeight b ≤ gcHeight a then .trans u (gcBreak a) b else .trans u a (gcBreak b)
  | .convEq A a b =>
    if gcHeight b ≤ gcHeight a then .convEq A (gcBreak a) b else .convEq A a (gcBreak b)
  | .opCong d => .opCong (gcBreak d)
  | .ax k σ d => .ax k σ (gcBreak d)
  | .sortRefl d => .sortRefl (gcBreak d)
  | .sortSymm d => .sortSymm (gcBreak d)
  | .sortTrans B a b =>
    if gcHeight b ≤ gcHeight a then .sortTrans B (gcBreak a) b else .sortTrans B a (gcBreak b)
  | .sortCong d => .sortCong (gcBreak d)
  | .sortAx k σ d => .sortAx k σ (gcBreak d)
  | .argsNil d => .argsNil (gcBreak d)
  | .argsCons a b =>
    if gcHeight b ≤ gcHeight a then .argsCons (gcBreak a) b else .argsCons a (gcBreak b)
  | .argsEqNil d => .argsEqNil (gcBreak d)
  | .argsEqCons a b =>
    if gcHeight b ≤ gcHeight a then .argsEqCons (gcBreak a) b else .argsEqCons a (gcBreak b)

/-- **A broken derivation is rejected, whatever the goal**: `check` is a
conjunction over the nodes, and `var teleNil` derives nothing (its variable
would need a nonempty context, its context derivation an empty one). -/
theorem gcBreak_rejected (P : Pres) : ∀ (d : Deriv) (J : Judgement), check P J (gcBreak d) = false := by
  intro d
  induction d with
  | teleNil =>
    intro J
    cases J with
    | tm Γ t A =>
      cases t with
      | var i => cases Γ <;> simp [gcBreak, check]
      | op f ts => simp [gcBreak, check]
    | _ => simp [gcBreak, check]
  | teleCons a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortSym d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | var d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | op d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | conv A a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | refl d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | symm d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | trans u a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | convEq A a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | opCong d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | ax k σ d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortRefl d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortSymm d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortTrans B a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortCong d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | sortAx k σ d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | argsNil d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | argsCons a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | argsEqNil d ih =>
    intro J; simp only [gcBreak]; cases J <;> simp only [check] <;> (repeat' split) <;> simp_all
  | argsEqCons a b iha ihb =>
    intro J; simp only [gcBreak]
    split <;> cases J <;> simp only [check] <;> (repeat' split) <;> simp_all

theorem gcMax_l {a b : Nat} (h : b ≤ a) : max a b ≤ a := Nat.max_le.2 ⟨Nat.le_refl a, h⟩

theorem gcMax_r {a b : Nat} (h : ¬ b ≤ a) : max a b ≤ b := Nat.max_le.2 ⟨by omega, Nat.le_refl b⟩

/-- **The broken derivation's code agrees with the original's to the depth
of the derivation**: every rule node is at least one level of the code. -/
theorem gcBreak_agree : ∀ d : Deriv, Tree.gcAgree (gcHeight d) (gtDeriv d) (gtDeriv (gcBreak d)) := by
  intro d
  induction d with
  | teleNil => exact .fork (.zero _ _) (.zero _ _)
  | teleCons a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | sortSym d ih => exact ih.fork_r
  | var d ih => exact ih.fork_r
  | op d ih => exact ih.fork_r
  | conv A a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | refl d ih => exact ih.fork_r
  | symm d ih => exact ih.fork_r
  | trans u a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | convEq A a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | opCong d ih => exact ih.fork_r
  | ax k σ d ih => exact ih.fork_r.fork_r.fork_r.mono (by first | omega | (simp only [gcHeight]; omega))
  | sortRefl d ih => exact ih.fork_r
  | sortSymm d ih => exact ih.fork_r
  | sortTrans B a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | sortCong d ih => exact ih.fork_r
  | sortAx k σ d ih => exact ih.fork_r.fork_r.fork_r.mono (by first | omega | (simp only [gcHeight]; omega))
  | argsNil d ih => exact ih.fork_r
  | argsCons a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.mono (by have := gcMax_r h; omega)
  | argsEqNil d ih => exact ih.fork_r
  | argsEqCons a b iha ihb =>
    simp only [gcHeight, gcBreak]
    split
    next h => exact iha.fork_l.fork_r.mono (by have := gcMax_l h; omega)
    next h => exact ihb.fork_r.fork_r.mono (by have := gcMax_r h; omega)

/-! ## The lower bound -/

/-- **Every accepting run of the checker tree costs at least half the height
of the derivation**: `gcHeight d + 2 ≤ 2m`. Otherwise the run could not tell
`d` from `gcBreak d`, which is rejected. Holds for every presentation and
judgement. -/
theorem gcCheck_height {P : Pres} {J : Judgement} {d : Deriv} {m : Nat}
    (h : Tree.EvalC gxCheckT (gtEnc P J d) Tree.tt m) : gcHeight d + 2 ≤ 2 * m := by
  apply Nat.le_of_not_lt
  intro hlt
  have hag : Tree.gcAgree (gcHeight d + 2) (gtEnc P J d) (gtEnc P J (gcBreak d)) :=
    (gcBreak_agree d).fork_r.fork_r
  have := (gcCheck_code h (hag.mono (by omega))).1
  rw [gcBreak_rejected] at this
  exact Bool.false_ne_true this

/-- Within budget `k` only derivations of height at most `2k - 2` are
accepted. -/
theorem gcProv_height {P : Pres} {k : Nat} {J : Judgement} (h : glProv P k J) :
    ∃ d, check P J d = true ∧ gcHeight d + 2 ≤ 2 * k := by
  obtain ⟨d, m, hm, hc⟩ := h
  exact ⟨d, gxCheckT_tt.1 hc.eval, by have := gcCheck_height hc; omega⟩

/-! ## Telescopes need tall derivations -/

/-- A derivation of a telescope `Γ ⊢ Δ` has height more than the length of
`Δ`: it is a chain of `teleCons`. -/
theorem gcTele_height {P : Pres} : ∀ (d : Deriv) (Γ Δ : Ctx), check P (.tele Γ Δ) d = true →
    Δ.length + 1 ≤ gcHeight d := by
  intro d
  induction d <;> intro Γ Δ h
  case teleNil =>
    cases Δ with
    | nil => simp [gcHeight]
    | cons _ _ => simp [check] at h
  case teleCons a b iha ihb =>
    cases Δ with
    | nil => simp [check] at h
    | cons A Δ =>
      simp only [check, Bool.and_eq_true] at h
      have := ihb _ _ h.2
      simp only [gcHeight, List.length_cons, Nat.max_def]
      split <;> omega
  all_goals simp [check] at h

/-- Telescopes grow one sort at a time. -/
theorem gcTele_snoc {P : Pres} : ∀ {Γ Δ : Ctx} {A : Srt}, Derivable P (.tele Γ Δ) →
    Derivable P (.sort (Γ ++ Δ) A) → Derivable P (.tele Γ (Δ ++ [A]))
  | Γ, [], A, _, hA => .teleCons (by simpa using hA) .teleNil
  | Γ, B :: Δ, A, h, hA => by
    cases h with
    | teleCons hB hΔ =>
      exact .teleCons hB (gcTele_snoc hΔ (by simpa using hA))

theorem gcRep_snoc {α : Type} : ∀ (n : Nat) (a : α),
    List.replicate (n + 1) a = List.replicate n a ++ [a]
  | 0, _ => rfl
  | n + 1, a => congrArg (a :: ·) (gcRep_snoc n a)

/-- In the theory of monoids, `M, …, M` (`n` times) is a context. -/
theorem gcMonCtx : ∀ n : Nat, Derivable Mon.pres (.ctx (List.replicate n Mon.M))
  | 0 => .teleNil
  | n + 1 => by
    have hs : Derivable Mon.pres (.sort (List.replicate n Mon.M) Mon.M) :=
      Derivable.sortSym (S := 0) (Δ := []) (σ := []) rfl (Derivable.argsNil (gcMonCtx n))
    rw [gcRep_snoc]
    exact gcTele_snoc (gcMonCtx n) hs

/-- **Accepting the context `M, …, M` costs at least half its length**: a
budget `k` accepts it only if `n + 3 ≤ 2k`. -/
theorem gcMonCtx_cost {n k : Nat} (h : glProv Mon.pres k (.ctx (List.replicate n Mon.M))) :
    n + 3 ≤ 2 * k := by
  obtain ⟨d, hd, hk⟩ := gcProv_height h
  have := gcTele_height d [] _ hd
  simp only [List.length_replicate] at this
  omega

/-- **At every budget some derivable judgement is not provable**: the context
of `2k` copies of `M` in the theory of monoids. -/
theorem gcMon_not_prov (k : Nat) :
    Derivable Mon.pres (.ctx (List.replicate (2 * k) Mon.M)) ∧
      ¬ glProv Mon.pres k (.ctx (List.replicate (2 * k) Mon.M)) :=
  ⟨gcMonCtx _, fun h => by have := gcMonCtx_cost h; omega⟩

/-- **No budget is complete**: for every `k`, `glProv · k` misses derivable
judgements. -/
theorem gcBudget_incomplete (k : Nat) : ∃ J, Derivable Mon.pres J ∧ ¬ glProv Mon.pres k J :=
  ⟨_, gcMon_not_prov k⟩

/-- **The total principle fails at every budget**, for every interpretation
of the other operations: the model of `glCodeTh` whose verdict is the budgeted
run of `gxCheckT` is never a model of `glTotalTh`. This strengthens
`glBudget_not_total`, which needs `k < 3659`. -/
theorem gcBudget_not_total (k : Nat) (w : Tree) :
    ¬ (glCM glIsP glIsJ glIsD glHoldsP glGoodP (glBudgetVerdict k) w).IsModel glTotalTh := by
  intro h
  have htot := (glCM_isModel_total_iff.1 h).2
  obtain ⟨d, hd⟩ := check_complete (gcMonCtx (2 * k))
  have hv := htot (gtPres Mon.pres) (gtJ (.ctx (List.replicate (2 * k) Mon.M))) (gtDeriv d)
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨Mon.pres, _, d, rfl, rfl, rfl, hd⟩
  have hr : glRunK k (gtEnc Mon.pres (.ctx (List.replicate (2 * k) Mon.M)) d) = true :=
    gtBool_eq_tt hv
  exact (gcMon_not_prov k).2 ⟨d, glRunK_iff.1 hr⟩

end Gat
end TreeCalculus
