/-
# Checked one-hole templates with controlled stored size

Open checker witnesses can have large hypothesis indices at no nominal
cost. In a one-entry context all successful indices name its sole entry.
Replacing those indices by zero preserves the checked sentence and exact
nominal cost, and bounds the new stored tree by three times that cost plus
ten. Sealed inner templates are preserved: their complete raw storage is
already charged by their enclosing seal.

* **`grc14Normalize`**: an accepted one-hole witness of nominal cost `c`
  has another accepted witness of the same sentence and cost, with stored
  size at most `3*c+10`.
* **`grc14CtxSys`**, **`grc14CtxLob`**: the actual checker under a context
  satisfies the same graded modal interface as the closed checker; bounded
  Loeb therefore produces checked open witnesses at the original grades.
* **`grc14SealBottom`**: a checked open contradiction yields a closed
  `Box_m E -> Box_R bottom` certificate with an explicit size bound.
* **`grc14RefutationSeal`**: a closed checked refutation and one canonical
  hole give this sealed implication at grade `R=m+q+5`.
* **`grc14ZeroIndex`** checks cost zero and arbitrarily large malformed
  fuel-zero indices against the same ten-node canonical hypothesis.

Not proved here. The stored-size bound is linear in nominal cost, not
logarithmic in the hole grade. No bound on an arbitrary original open
witness is asserted. The full true-proposal refusal certificate and its
consistency discharge are separate from this template interface.
-/
import TreeCalculus.GatProvLobXSys

namespace TreeCalculus
namespace Gat

/-- One old-checker hypothesis, with a binary grade. -/
def grc14Ctx (m : Nat) (E : Tree) : Tree := .fork (.fork (gpwN m) E) .leaf

/-- Bounded acceptance by the actual checker under an explicit context. -/
def grc14CtxPrv (Ax ctx : Tree) (n : Nat) (s : Tree) : Prop :=
  ∃ t c, GpwChkR Ax ctx t s c ∧ c ≤ n

/-- Closed checked trees weaken unchanged, including their exact cost. -/
theorem grc14Weak {Ax t s : Tree} {c : Nat} (h : GpwChkR Ax .leaf t s c)
    (ctx : Tree) : GpwChkR Ax ctx t s c := by
  generalize he : (Tree.leaf : Tree) = old at h
  induction h with
  | k _ φ ψ => exact .k ctx φ ψ
  | s _ φ ψ χ => exact .s ctx φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp (ih1 he) (ih2 he)
  | run hv => exact .run hv
  | nec _ hk ih => exact .nec (ih he) hk
  | bc h1 h2 => exact .bc h1 h2
  | tmpl ht hk _ => exact .tmpl ht hk
  | hyp hx => rw [← he] at hx; simp [gpwNth] at hx
  | ax hx => exact .ax hx

theorem grc14Include {Ax ctx s : Tree} {n : Nat} (h : gpwPrv Ax n s) :
    grc14CtxPrv Ax ctx n s := by
  obtain ⟨t, c, ht, hc⟩ := h
  exact ⟨t, c, grc14Weak ht ctx, hc⟩

theorem grc14Mono {Ax ctx s : Tree} {a b : Nat} (hab : a ≤ b)
    (h : grc14CtxPrv Ax ctx a s) : grc14CtxPrv Ax ctx b s := by
  obtain ⟨t, c, ht, hc⟩ := h
  exact ⟨t, c, ht, by omega⟩

theorem grc14MP {Ax ctx φ ψ : Tree} {a b : Nat}
    (hp : grc14CtxPrv Ax ctx a (gpwImp φ ψ)) (hq : grc14CtxPrv Ax ctx b φ) :
    grc14CtxPrv Ax ctx (a + b + 5) ψ := by
  obtain ⟨p, c1, hp, hc1⟩ := hp
  obtain ⟨q, c2, hq, hc2⟩ := hq
  exact ⟨_, _, .mp hp hq, by omega⟩

theorem grc14Nec {Ax ctx φ : Tree} {a k : Nat}
    (h : grc14CtxPrv Ax ctx a φ) (hak : a ≤ k) :
    grc14CtxPrv Ax ctx (a + (gpwN k).size + 7) (gpwBx k φ) := by
  obtain ⟨p, c, hp, hc⟩ := h
  exact ⟨_, _, .nec (kN := gpwN k) hp (by rw [gpwVal_N]; omega), by omega⟩

/-- Only the sole context entry can be returned by a successful lookup. -/
theorem grc14Lookup {e i r : Tree} (h : gpwNth (.fork e .leaf) (gpwFuel i) = some r) :
    r = e := by
  cases hf : gpwFuel i with
  | zero => simpa [hf, gpwNth] using h.symm
  | succ j => simp [hf, gpwNth] at h

/-- Construct a new canonical witness; this is not a bound on the input tree. -/
theorem grc14Normalize {Ax e t s : Tree} {c : Nat}
    (h : GpwChkR Ax (.fork e .leaf) t s c) :
    ∃ t', GpwChkR Ax (.fork e .leaf) t' s c ∧ t'.size ≤ 3 * c + 10 := by
  generalize he : (.fork e .leaf : Tree) = ctx at h
  induction h with
  | k _ φ ψ =>
    refine ⟨_, .k _ φ ψ, ?_⟩
    simp only [gpwPK, Tree.size]
    omega
  | s _ φ ψ χ =>
    refine ⟨_, .s _ φ ψ χ, ?_⟩
    simp only [gpwPS, Tree.size]
    omega
  | mp hp hq ih1 ih2 =>
    obtain ⟨p, hp, hs1⟩ := ih1 he
    obtain ⟨q, hq, hs2⟩ := ih2 he
    refine ⟨gpwPMP p q, .mp hp hq, ?_⟩
    simp only [gpwPMP, Tree.size]
    omega
  | run hv =>
    refine ⟨_, .run hv, ?_⟩
    simp only [gpwPRun, Tree.size]
    omega
  | nec hp hk ih =>
    obtain ⟨p, hp, hs⟩ := ih he
    refine ⟨_, .nec hp hk, ?_⟩
    simp only [gpwPNec, Tree.size]
    omega
  | bc h1 h2 =>
    refine ⟨_, .bc h1 h2, ?_⟩
    simp only [gpwPBc, Tree.size]
    omega
  | tmpl ht hk _ =>
    refine ⟨_, .tmpl ht hk, ?_⟩
    simp only [gpwPSeal, Tree.size]
    omega
  | hyp hx =>
    rw [← he] at hx ⊢
    have hr := grc14Lookup hx
    subst hr
    refine ⟨gpwPHyp (Tree.num 0), .hyp (i := Tree.num 0) rfl, ?_⟩
    simp only [gpwPHyp, Tree.num, Tree.size]
    omega
  | ax hx =>
    refine ⟨_, .ax hx, ?_⟩
    simp only [gpwPAx, Tree.size]
    omega

def grc14CtxProp (Ax ctx : Tree) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := grc14CtxPrv Ax ctx
  mono := fun h p => grc14Mono h p
  sz := Tree.size
  κI := 3
  szImp := (gpwProp Ax).szImp
  cMP := 5
  mp := grc14MP
  κK := 3
  axK := fun φ ψ => grc14Include (ctx := ctx) (gpwPrv_K Ax φ ψ)
  κS := 5
  axS := fun φ ψ χ => grc14Include (ctx := ctx) (gpwPrv_S Ax φ ψ χ)

/-- The actual open checker, retaining the original closed-checker box. -/
def grc14CtxSys (Ax ctx : Tree) : GpwSys where
  toGpwProp := grc14CtxProp Ax ctx
  box := gpwBx
  B := gpwB
  B_mono := gpwB_mono
  κB := 9
  szBox := (gpwSys Ax).szBox
  κN := 7
  nec := fun {n k φ} h hk => by
    have hs := gpwN_size k
    exact grc14Mono (by omega) (grc14Nec h hk)
  κM := 40
  boxMono := fun φ h => grc14Include (ctx := ctx) ((gpwSys Ax).boxMono φ h)
  gD := 5
  κDi := 60
  dist := fun a b φ ψ => grc14Include (ctx := ctx) ((gpwSys Ax).dist a b φ ψ)
  gE := gpwGE
  κE := 7
  gE_le := (gpwSys Ax).gE_le
  κIn := 40
  intNec := fun k φ => grc14Include (ctx := ctx) ((gpwSys Ax).intNec k φ)
  diag := gpwFix
  κL := 200
  szDiag := (gpwSys Ax).szDiag
  κDg := 6000
  diagFwd := fun k φ => grc14Include (ctx := ctx) (gpwDiagFwd Ax k φ)
  diagBwd := fun k φ => grc14Include (ctx := ctx) (gpwDiagBwd Ax k φ)

theorem grc14CtxSys_K (Ax ctx : Tree) : gpwK (grc14CtxSys Ax ctx) = 6384 := by
  simp [gpwK, grc14CtxSys, grc14CtxProp]

theorem grc14CtxLob {Ax ctx ψ : Tree} {k m : Nat}
    (h : grc14CtxPrv Ax ctx m (gpwImp (gpwBx k ψ) ψ))
    (hk : 2 * m + 1700 * ψ.size + 1800 * gpwB k + 3192000 ≤ k) :
    grc14CtxPrv Ax ctx (2 * m + 1100 * ψ.size + 1200 * gpwB k + 1915200) ψ := by
  have hp := gpwLob (grc14CtxSys Ax ctx) (ψ := ψ) (k := k) (m := m) h
    (by rw [grc14CtxSys_K]; exact hk)
  rw [grc14CtxSys_K] at hp
  exact hp

/-- A raw size ceiling for a seal containing a normalized open witness. -/
def grc14SealCost (m R : Nat) (E : Tree) : Nat :=
  (grc14Ctx m E).size + (gpwN R).size + 3 * R + 20

theorem grc14SealBottom {Ax E : Tree} {m R : Nat}
    (h : grc14CtxPrv Ax (grc14Ctx m E) R .leaf) :
    gpwPrv Ax (grc14SealCost m R E) (gpwImp (gpwBx m E) (gpwBx R .leaf)) := by
  obtain ⟨t, c, ht, hc⟩ := h
  obtain ⟨t', ht', hs⟩ := grc14Normalize ht
  have hp := GpwChkR.tmpl (ctx := .leaf) (kN := gpwN R) ht'
    (by rw [gpwVal_N]; exact hc)
  refine ⟨gpwPSeal (grc14Ctx m E) (gpwN R) t',
    (grc14Ctx m E).size + (gpwN R).size + t'.size + 10, ?_, ?_⟩
  · simpa only [grc14Ctx, gpwChain, gpwEntK, gpwEntS, gpwBx] using hp
  · unfold grc14SealCost
    omega

/-- A canonical one-hole proof has nominal grade m even when m is zero. -/
theorem grc14Hole (Ax : Tree) (m : Nat) (E : Tree) :
    grc14CtxPrv Ax (grc14Ctx m E) m E := by
  refine ⟨gpwPHyp (Tree.num 0), m, ?_, Nat.le_refl _⟩
  simpa only [gpwEntS, gpwEntK, gpwVal_N] using
    (GpwChkR.hyp (Ax := Ax) (ctx := grc14Ctx m E) (i := Tree.num 0)
      (e := .fork (gpwN m) E) rfl)

/-- The first full checked mini-instance: refute the one hole, then seal it. -/
theorem grc14RefutationSeal {Ax φ : Tree} {m q : Nat}
    (h : gpwPrv Ax q (gpwImp φ .leaf)) :
    gpwPrv Ax (grc14SealCost m (m + q + 5) φ)
      (gpwImp (gpwBx m φ) (gpwBx (m + q + 5) .leaf)) := by
  apply grc14SealBottom
  exact grc14Mono (by omega) (grc14MP (grc14Include h) (grc14Hole Ax m φ))

/-- Arbitrarily large fuel-zero indices normalize even at nominal grade zero. -/
theorem grc14ZeroIndex (Ax E t : Tree) :
    GpwChkR Ax (grc14Ctx 0 E) (gpwPHyp (.fork t t)) E 0 ∧
    GpwChkR Ax (grc14Ctx 0 E) (gpwPHyp (Tree.num 0)) E 0 ∧
    (gpwPHyp (Tree.num 0)).size = 10 ∧
    (gpwPHyp (.fork t t)).size = 2 * t.size + 10 := by
  have hb : GpwChkR Ax (grc14Ctx 0 E) (gpwPHyp (.fork t t)) E 0 := by
    simpa only [gpwEntS, gpwEntK, gpwVal_N] using
      (GpwChkR.hyp (Ax := Ax) (ctx := grc14Ctx 0 E) (i := .fork t t)
        (e := .fork (gpwN 0) E) rfl)
  have hz : GpwChkR Ax (grc14Ctx 0 E) (gpwPHyp (Tree.num 0)) E 0 := by
    simpa only [gpwEntS, gpwEntK, gpwVal_N] using
      (GpwChkR.hyp (Ax := Ax) (ctx := grc14Ctx 0 E) (i := Tree.num 0)
        (e := .fork (gpwN 0) E) rfl)
  exact ⟨hb, hz, rfl, by simp only [gpwPHyp, Tree.size]; omega⟩

end Gat
end TreeCalculus
