/-
# Coefficient-one bounded Loeb for the actual shared checker

Both uses of the diagonal witness are cached: the inner shared seal pays
one unknown lambda proof, and the outer tail stores p12 once. Bounds here
refer to the NEW own-box checker, never to frozen-old proof search.

**`grc14DagLob`** requires `m + 1400*|psi| + 1600*B(k) + 40000 <= k`
and produces a certificate of size at most
`m + 700*|psi| + 800*B(k) + 20000`. **`grc14DagLob_serialized`** gives
actual tree-checker acceptance. **`grc14DagNoCheapConsistency`** specializes
the obstacle to Ax0. **`grc14DagWindow_inhabited`** and
**`grc14DagNearEqual_example`** supply reciprocal-slack budgets and actual
accepted Ax0 hypotheses/conclusions for every integer `q >= 2`.

Not proved here. Positive overhead excludes exact equal budgets. No
near-equal theorem for the frozen old checker, expansion-cost transfer,
or runtime feasibility theorem is claimed.
-/
import TreeCalculus.GatRefusalCheapDagSound

namespace TreeCalculus
namespace Gat

def grc14DagProp (Ax : Tree) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := grc14DagPrv Ax
  mono := fun h p => grc14DagMono h p
  sz := Tree.size
  κI := 3
  szImp := (gpwProp Ax).szImp
  cMP := 5
  mp := grc14DagMP
  κK := 3
  axK := fun A B => grc14DagInclude (gpwPrv_K Ax A B)
  κS := 5
  axS := fun A B C => grc14DagInclude (gpwPrv_S Ax A B C)

theorem grc14DagSyl {Ax A B C : Tree} {a b : Nat}
    (h1 : grc14DagPrv Ax a (gpwImp A B)) (h2 : grc14DagPrv Ax b (gpwImp B C)) :
    grc14DagPrv Ax (a + b + 2*A.size + 2*B.size + 2*C.size + 26) (gpwImp A C) := by
  have h := gpwSyl (grc14DagProp Ax) h1 h2
  simp only [grc14DagProp] at h
  exact grc14DagMono (by omega) h

/-- Actual coefficient-one theorem; the result and condition include all serialized tree nodes. -/
theorem grc14DagLob {Ax psi : Tree} {k m : Nat}
    (hH : grc14DagPrv Ax m (gpwImp (gpwBx k psi) psi))
    (hk : m + 1400*psi.size + 1600*gpwB k + 40000 ≤ k) :
    grc14DagPrv Ax (m + 700*psi.size + 800*gpwB k + 20000) psi := by
  let s := psi.size
  let b := gpwB k
  let a := m + 700*s + 800*b + 20000
  have hak : a ≤ k := by dsimp [a, s, b]; omega
  have hBa : gpwB a ≤ b := gpwB_mono hak
  have hna := gpwN_size a
  have hnk := gpwN_size k
  have sl : (gpwFix a psi).size ≤ 4*s + 4*b + 200 := by
    have h := (gpwSys Ax).szDiag a psi
    change (gpwFix a psi).size ≤ 4*psi.size + 4*gpwB a + 200 at h
    dsimp [s, b] at *
    omega
  have sA : (gpwBx a (gpwFix a psi)).size ≤ 4*s + 5*b + 209 := by
    simp only [gpwBx, gpwQ, gpwBox, Tree.size]
    omega
  obtain ⟨f, cf, hf, hcf⟩ := gpwDiagFwd Ax a psi
  let q := grc14Dag.old f
  have hq : grc14DagR Ax q
      (gpwImp (gpwFix a psi) (gpwImp (gpwBx a (gpwFix a psi)) psi)) := .old hf
  have hqs : grc14DagSize q ≤ 300*s + 300*b + 6000 := by
    have he := gpwR_size hf rfl
    dsimp [q, grc14DagSize, grc14DagCode, s, b]
    omega
  let j := a + grc14DagDelta (gpwN a) q
  have hjk : j ≤ k := by
    dsimp [j, grc14DagDelta, a, s, b] at *
    omega
  have hnj : (gpwN j).size ≤ b := Nat.le_trans (gpwN_size j) (gpwB_mono hjk)
  have hseal : grc14DagPrv Ax (300*s + 301*b + 6008)
      (gpwImp (gpwBx a (gpwFix a psi)) (gpwBx j psi)) := by
    refine ⟨.seal (gpwN a) q, ?_, ?_⟩
    · simpa only [gpwVal_N, gpwBx, j] using (grc14DagR.seal hq)
    · rw [grc14DagSize_seal]
      omega
  have hmono := grc14DagInclude (gpwPrv_mono_box Ax (a := j) (b := k) psi hjk)
  have hj : grc14DagPrv Ax (s + 2*b + 23)
      (gpwImp (gpwBx j psi) (gpwBx k psi)) := grc14DagMono (by dsimp [s]; omega) hmono
  have sj : (gpwBx j psi).size ≤ s + b + 9 := by
    simp only [gpwBx, gpwQ, gpwBox, Tree.size]
    omega
  have sk : (gpwBx k psi).size ≤ s + b + 9 := by
    simp only [gpwBx, gpwQ, gpwBox, Tree.size]
    omega
  have h1 := grc14DagSyl hseal hj
  have h2 := grc14DagSyl h1 hH
  have h12 : grc14DagPrv Ax (m + 325*s + 329*b + 7073)
      (gpwImp (gpwBx a (gpwFix a psi)) psi) := grc14DagMono (by dsimp [s]; omega) h2
  obtain ⟨p12, hp12, hs12⟩ := h12
  obtain ⟨pB, cB, hpB, hcB⟩ := gpwDiagBwd Ax a psi
  have hsB : grc14DagSize (.old pB) ≤ 300*s + 300*b + 6000 := by
    have he := gpwR_size hpB rfl
    dsimp [grc14DagSize, grc14DagCode, s, b]
    omega
  simp only [grc14DagSize_old] at hsB
  refine ⟨.tail (gpwN a) p12 (.old pB), .tail hp12 (.old hpB) ?_, ?_⟩
  · rw [gpwVal_N]
    dsimp [a]
    omega
  · rw [grc14DagSize_tail]
    dsimp [s, b] at *
    omega

/-- The end theorem is accepted as an actual serialized tree by a finite checker. -/
theorem grc14DagLob_serialized {Ax psi : Tree} {k m : Nat}
    (hH : grc14DagPrv Ax m (gpwImp (gpwBx k psi) psi))
    (hk : m + 1400*psi.size + 1600*gpwB k + 40000 ≤ k) :
    ∃ t, grc14DagTreeCheck Ax t = some psi ∧
      t.size ≤ m + 700*psi.size + 800*gpwB k + 20000 := by
  obtain ⟨p, hp, hs⟩ := grc14DagLob hH hk
  exact ⟨grc14DagCode p, grc14DagTreeCheck_complete hp, hs⟩

/-- The sharper consistency obstacle for the new checker, with coefficient one. -/
theorem grc14DagNoCheapConsistency {k m : Nat}
    (hk : m + 1400*Tree.leaf.size + 1600*gpwB k + 40000 ≤ k) :
    ¬ grc14DagPrv gpwAx0 m (gpwImp (gpwBx k .leaf) .leaf) := by
  intro h
  exact grc14DagConsistent0 _ (grc14DagLob h hk)

/-- Explicit arithmetic window with relative slack 1/q, for every positive q.
For q≥2 this approaches equal budgets as q grows, but excludes equality. -/
theorem grc14DagWindow (psi : Tree) (q k : Nat) (hq : 0 < q)
    (hk : 2*q*(1400*psi.size + 40000) + 64*(1600*q)*(1600*q) ≤ k) :
    (k - k/q) + 1400*psi.size + 1600*gpwB k + 40000 ≤ k := by
  have hl := gpwLogThr (Q := 1600*q) (gpwB_sq k) (by omega)
  have he : q*(1400*psi.size + 1600*gpwB k + 40000) ≤ k := by
    simp only [Nat.mul_add, Nat.mul_assoc] at *
    rw [Nat.mul_left_comm q 1600 (gpwB k)]
    omega
  have hd : 1400*psi.size + 1600*gpwB k + 40000 ≤ k/q := by
    exact (Nat.le_div_iff_mul_le hq).2 (by simpa only [Nat.mul_comm] using he)
  have hdiv : k/q ≤ k := Nat.div_le_self k q
  omega

/-- The near-equal window is inhabited for arbitrarily small reciprocal slack. -/
theorem grc14DagWindow_inhabited (psi : Tree) (q : Nat) (hq : 0 < q) :
    ∃ k m, 0 < k ∧ m = k-k/q ∧
      m + 1400*psi.size + 1600*gpwB k + 40000 ≤ k := by
  let k := 2*q*(1400*psi.size + 40000) + 64*(1600*q)*(1600*q) + 1
  exact ⟨k, k-k/q, by dsimp [k]; omega, rfl,
    grc14DagWindow psi q k hq (by dsimp [k]; omega)⟩

/-- A fixed true sentence used to exhibit actual hypotheses in every window. -/
def grc14DagIdentity : Tree := gpwImp .leaf .leaf

/-- Small arithmetic facts are kept independent of executable certificate terms. -/
theorem grc14DagExampleLarge {q k D : Nat} (hq : 2 ≤ q)
    (hk : 2*q*47000 + D ≤ k) : 256 ≤ k := by omega

theorem grc14DagExampleBudget {q k b : Nat} (hq : 2 ≤ q)
    (hk : 256 ≤ k) (hl : 4*b ≤ k) : b + 50 ≤ k-k/q := by
  have hd := Nat.div_mul_le_self k q
  have hd2 := Nat.mul_le_mul_left (k/q) hq
  omega

theorem grc14DagExampleCost {b n m : Nat} (hb : b + 50 ≤ m) (hn : n ≤ b) :
    n + 41 ≤ m := by omega

theorem grc14DagExampleStrict {m s b k : Nat}
    (h : m + 1400*s + 1600*b + 40000 ≤ k) : m < k := by omega

theorem grc14DagIdentityCost (k : Nat) :
    grc14DagIdentity.size + (gpwBx k grc14DagIdentity).size + 3 + 14 + 5 =
      (gpwN k).size + 41 := by
  simp only [grc14DagIdentity, gpwBx, gpwQ, gpwBox, gpwImp, Tree.size]
  omega

/-- Nonvacuous near-equal instances: for every reciprocal slack 1/q, q≥2,
there are an actual checked Lob hypothesis and its serialized conclusion. -/
theorem grc14DagNearEqual_example (q : Nat) (hq : 2 ≤ q) :
    ∃ k m t, 0 < k ∧ m = k-k/q ∧ m < k ∧
      m + 1400*grc14DagIdentity.size + 1600*gpwB k + 40000 ≤ k ∧
      grc14DagPrv gpwAx0 m
        (gpwImp (gpwBx k grc14DagIdentity) grc14DagIdentity) ∧
      grc14DagTreeCheck gpwAx0 t = some grc14DagIdentity ∧
      t.size ≤ m + 700*grc14DagIdentity.size + 800*gpwB k + 20000 := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2*q*(1400*grc14DagIdentity.size + 40000) +
      64*(1600*q)*(1600*q) + 1 := ⟨_, rfl⟩
  let m := k-k/q
  have hkT : 2*q*(1400*grc14DagIdentity.size + 40000) +
      64*(1600*q)*(1600*q) ≤ k := by omega
  have hw := grc14DagWindow grc14DagIdentity q k (by omega) hkT
  have hkbig : 256 ≤ k := grc14DagExampleLarge hq (by
    change 2*q*47000 + 64*(1600*q)*(1600*q) ≤ k at hkT
    exact hkT)
  have hl := gpwLogThr (Q := 2) (gpwB_sq k) hkbig
  have hb : gpwB k + 50 ≤ m := grc14DagExampleBudget hq hkbig hl
  have hn := gpwN_size k
  have hi : gpwPrv gpwAx0 14 grc14DagIdentity := by
    have hr : Tree.ap 1 gpwAx0 .leaf = some grc14DagIdentity := gpvAp_K1 _ _
    simpa only [Tree.size] using (gpwPrv_ax hr)
  have hh := grc14DagMP
    (grc14DagInclude (gpwPrv_K gpwAx0 grc14DagIdentity (gpwBx k grc14DagIdentity)))
    (grc14DagInclude hi)
  have hH : grc14DagPrv gpwAx0 m
      (gpwImp (gpwBx k grc14DagIdentity) grc14DagIdentity) := by
    apply grc14DagMono (h := hh)
    rw [grc14DagIdentityCost]
    exact grc14DagExampleCost hb hn
  obtain ⟨t, ht, hs⟩ := grc14DagLob_serialized hH hw
  exact ⟨k, m, t, Nat.lt_of_lt_of_le (by decide : 0 < 256) hkbig,
    rfl, grc14DagExampleStrict hw, hw, hH, ht, hs⟩

end Gat
end TreeCalculus
