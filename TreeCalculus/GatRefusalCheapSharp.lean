/-
# The actual old checker's charge for repeated outer hypotheses

Hypotheses in the current context are counted through mp and nec. A seal
starts its own inner context, so its internal hypotheses are excluded.
Every accepted old-checker proof under the sole grade-m entry pays at
least m times this number of occurrences.

* **`grc14OuterCost`**: `m * grc14OuterHoles t <= c` for actual accepted
  `GpwChkR` witnesses under `grc14Ctx m E`.
* **`grc14OldReuse_checked`**: the literal old tree that uses a lambda
  witness for both application and necessitation has two outer holes and
  nominal charge `2*a + q + |numeral a| + 17`.
* **`grc14LobTail_holes`**: the literal p12/p13/p15 tail duplicates all
  outer-hole occurrences of p12. This is separate from the earlier two-a
  inner distribution grade in the old Loeb construction.

Not proved here. This is a structural lower bound for a named use pattern,
not an impossibility theorem for every old proof of the same sentence.
Witness reuse and a sharper bounded Loeb theorem require another checker
or a genuinely different old proof; neither follows from this diagnostic.
-/
import TreeCalculus.GatRefusalCheapCtx

namespace TreeCalculus
namespace Gat

/-- Only occurrences in the outer context; inner sealed contexts are private. -/
def grc14OuterHoles : Tree → Nat
  | .fork (.stem (.stem .leaf)) (.fork p q) => grc14OuterHoles p + grc14OuterHoles q
  | .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork _ p) => grc14OuterHoles p
  | .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) _ => 1
  | _ => 0

theorem grc14OuterCost {Ax E t s : Tree} {m c : Nat}
    (h : GpwChkR Ax (grc14Ctx m E) t s c) : m * grc14OuterHoles t ≤ c := by
  generalize he : grc14Ctx m E = ctx at h
  induction h with
  | k _ φ ψ => simp [gpwPK, grc14OuterHoles]
  | s _ φ ψ χ => simp [gpwPS, grc14OuterHoles]
  | mp hp hq ih1 ih2 =>
    have h1 := ih1 he
    have h2 := ih2 he
    simp only [gpwPMP, grc14OuterHoles, Nat.mul_add]
    omega
  | run hv => simp [gpwPRun, grc14OuterHoles]
  | nec hp hk ih =>
    have hh := ih he
    simp only [gpwPNec, grc14OuterHoles]
    omega
  | bc h1 h2 => simp [gpwPBc, grc14OuterHoles]
  | tmpl ht hk ih => simp [gpwPSeal, grc14OuterHoles]
  | hyp hx =>
    rw [← he] at hx
    have hr := grc14Lookup hx
    subst hr
    simp only [gpwPHyp, grc14OuterHoles, gpwEntK, gpwVal_N, Nat.mul_one]
    omega
  | ax hx => simp [gpwPAx, grc14OuterHoles]

theorem grc14TwoUsesCost {Ax E t s : Tree} {m c : Nat}
    (h : GpwChkR Ax (grc14Ctx m E) t s c) (hn : 2 ≤ grc14OuterHoles t) :
    2 * m ≤ c := by
  have hm := Nat.mul_le_mul_left m hn
  have hc := grc14OuterCost h
  omega

/-- A closed proof has no outer hypotheses, even if it has sealed templates. -/
theorem grc14Closed_no_holes {Ax t s : Tree} {c : Nat}
    (h : GpwChkR Ax .leaf t s c) : grc14OuterHoles t = 0 := by
  by_cases hz : grc14OuterHoles t = 0
  · exact hz
  have h1 : 1 ≤ grc14OuterHoles t := by omega
  have hm := Nat.mul_le_mul_left (c + 1) h1
  have hc := grc14OuterCost (m := c + 1) (E := .leaf) (grc14Weak h (grc14Ctx (c + 1) .leaf))
  omega

/-- The old inner witness pattern: apply q to the hole, and quote that hole. -/
def grc14OldReuse (a : Nat) (q : Tree) : Tree :=
  gpwPMP (gpwPMP q (gpwPHyp (Tree.num 0)))
    (gpwPNec (gpwN a) (gpwPHyp (Tree.num 0)))

theorem grc14OldReuse_holes (a : Nat) (q : Tree) :
    grc14OuterHoles (grc14OldReuse a q) = grc14OuterHoles q + 2 := by
  simp [grc14OldReuse, gpwPMP, gpwPNec, gpwPHyp, grc14OuterHoles]

theorem grc14OldReuse_checked {Ax lam ψ q : Tree} {a cq : Nat}
    (hq : GpwChkR Ax .leaf q (gpwImp lam (gpwImp (gpwBx a lam) ψ)) cq) :
    GpwChkR Ax (grc14Ctx a lam) (grc14OldReuse a q) ψ
      (cq + a + 5 + (a + (gpwN a).size + 7) + 5) ∧
    grc14OuterHoles (grc14OldReuse a q) = 2 := by
  have h0 : GpwChkR Ax (grc14Ctx a lam) (gpwPHyp (Tree.num 0)) lam a := by
    simpa only [gpwEntK, gpwEntS, gpwVal_N] using
      (GpwChkR.hyp (Ax := Ax) (ctx := grc14Ctx a lam) (i := Tree.num 0)
        (e := .fork (gpwN a) lam) rfl)
  have hn := GpwChkR.nec (kN := gpwN a) h0 (by rw [gpwVal_N]; exact Nat.le_refl _)
  exact ⟨.mp (.mp (grc14Weak hq (grc14Ctx a lam)) h0) hn,
    by rw [grc14OldReuse_holes, grc14Closed_no_holes hq]⟩

/-- The literal old Loeb tail stores p12 twice, including beneath nec. -/
def grc14LobTail (a : Nat) (p12 pBwd : Tree) : Tree :=
  gpwPMP p12 (gpwPNec (gpwN a) (gpwPMP pBwd p12))

theorem grc14LobTail_holes (a : Nat) (p12 pBwd : Tree) :
    grc14OuterHoles (grc14LobTail a p12 pBwd) =
      2 * grc14OuterHoles p12 + grc14OuterHoles pBwd := by
  simp only [grc14LobTail, gpwPMP, gpwPNec, grc14OuterHoles]
  omega

theorem grc14LobTail_cost {Ax E p12 pBwd ψ : Tree} {a m c : Nat}
    (h : GpwChkR Ax (grc14Ctx m E) (grc14LobTail a p12 pBwd) ψ c)
    (hp12 : 1 ≤ grc14OuterHoles p12) : 2 * m ≤ c := by
  apply grc14TwoUsesCost h
  rw [grc14LobTail_holes]
  omega

end Gat
end TreeCalculus
