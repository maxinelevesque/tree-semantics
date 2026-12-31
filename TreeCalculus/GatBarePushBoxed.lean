/-
# Paid declared-grade descent inside original templates

Template grades are nominal costs, not stored template sizes. A path
preserving the current hypothesis context may follow MP or necessitation;
it stops at a nested seal because that seal binds its own context. Every
MP edge pays at least five nominal units, and necessitation pays at least
eight. Thus a nonroot supplying hypothesis of an accepted template has
strictly smaller declared grade than its output box budget.

Not proved here. This is not yet a provenance theorem for arbitrary
boxed conclusions through higher-order MP. It gives a paid local edge
when the relevant context dependency has been identified. The identity
seal below has equal input/output grade and must be treated as a
pass-through rather than a strict edge. No joint cycle or diagonal
contradiction is asserted. This module is unbuilt research source.
-/
import TreeCalculus.GatBarePushResources

namespace TreeCalculus
namespace Gat

/-- Context-preserving stored dependency with a lower bound on its paid
nominal overhead. Necessitation bodies are included; seals are opaque. -/
inductive gbpCtxAt : Nat → Tree → Tree → Prop where
  | refl (p : Tree) : gbpCtxAt 0 p p
  | left {d : Nat} {q p r : Tree} : gbpCtxAt d q p →
      gbpCtxAt (d + 5) q (gpwPMP p r)
  | right {d : Nat} {q p r : Tree} : gbpCtxAt d q r →
      gbpCtxAt (d + 5) q (gpwPMP p r)
  | nec {d : Nat} {q p : Tree} (kN : Tree) : gbpCtxAt d q p →
      gbpCtxAt (d + 8) q (gpwPNec kN p)

theorem gbpCtxAt_trans {a b : Nat} {p q r : Tree}
    (h1 : gbpCtxAt a p q) (h2 : gbpCtxAt b q r) : gbpCtxAt (a + b) p r := by
  revert h1
  induction h2 with
  | refl => intro h1; simpa only [Nat.add_zero] using h1
  | left _ ih => intro h1; simpa only [Nat.add_assoc] using gbpCtxAt.left (ih h1)
  | right _ ih => intro h1; simpa only [Nat.add_assoc] using gbpCtxAt.right (ih h1)
  | nec kN _ ih => intro h1; simpa only [Nat.add_assoc] using gbpCtxAt.nec kN (ih h1)

theorem gbpAt_ctx {p t : Tree} (h : gbpAt p t) : ∃ d, gbpCtxAt d p t := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | left _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 5, .left hd⟩
  | right _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 5, .right hd⟩

theorem gbpCtxAt_size {d : Nat} {p t : Tree} (h : gbpCtxAt d p t) :
    p.size + d ≤ t.size := by
  induction h with
  | refl => omega
  | left _ ih => simp only [gpwPMP, Tree.size]; omega
  | right _ ih => simp only [gpwPMP, Tree.size]; omega
  | nec kN _ ih =>
    have hs := gpwSize_pos kN
    simp only [gpwPNec, Tree.size]
    omega

/-- A syntactic context-preserving path induces an actually accepted
subproof, with the path's overhead subtracted from the nominal cost. -/
theorem gbpCtxAt_accepted {d : Nat} {q t : Tree} (h : gbpCtxAt d q t) :
    ∀ {ctx s : Tree} {c : Nat}, GpwChkR gpbAx ctx t s c →
      ∃ A a, GpwChkR gpbAx ctx q A a ∧ a + d ≤ c := by
  induction h with
  | refl p => intro ctx s c hc; exact ⟨s, c, hc, by omega⟩
  | left h ih =>
    intro ctx s c hc
    cases hc with
    | mp hp hq =>
      obtain ⟨A, a, ha, hb⟩ := ih hp
      exact ⟨A, a, ha, by omega⟩
  | right h ih =>
    intro ctx s c hc
    cases hc with
    | mp hp hq =>
      obtain ⟨A, a, ha, hb⟩ := ih hq
      exact ⟨A, a, ha, by omega⟩
  | nec kN h ih =>
    intro ctx s c hc
    cases hc with
    | nec hp hbudget =>
      obtain ⟨A, a, ha, hb⟩ := ih hp
      have hs := gpwSize_pos kN
      exact ⟨A, a, ha, by omega⟩

theorem gbpCtxAt_zero {d : Nat} {q t : Tree} (h : gbpCtxAt d q t)
    (hz : d = 0) : q = t := by
  cases h with
  | refl => rfl
  | left => omega
  | right => omega
  | nec => omega

/-- If no hypothesis of the ambient context occurs on a context-preserving
checker path, the same literal code checks closed at the same nominal
grade. A nested seal keeps its own checked context and is unchanged. -/
theorem gbpCtxNoHyp_erase {ctx T s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx T s c) :
    (∀ i d, ¬ gbpCtxAt d (gpwPHyp i) T) → GpwChkR gpbAx .leaf T s c := by
  induction h with
  | k ctx φ ψ => intro _; exact .k .leaf φ ψ
  | s ctx φ ψ χ => intro _; exact .s .leaf φ ψ χ
  | mp hp hq ihp ihq =>
    intro hn
    exact .mp (ihp (fun i d hd => hn i (d + 5) (.left hd)))
      (ihq (fun i d hd => hn i (d + 5) (.right hd)))
  | run hv => intro _; exact .run hv
  | @nec ctx kN p s c hp hc ih =>
    intro hn
    exact .nec (ih (fun i d hd => hn i (d + 8) (.nec kN hd))) hc
  | bc h1 h2 => intro _; exact .bc h1 h2
  | tmpl hT hc _ => intro _; exact .tmpl hT hc
  | @hyp ctx i e he => intro hn; exact False.elim (hn i 0 (.refl _))
  | ax hv => intro _; exact .ax hv

/-- Exact declared hypothesis grade, rather than physical PHyp size. -/
theorem gbpCtxAt_hyp_grade {ctx T s i e : Tree} {c d : Nat}
    (hT : GpwChkR gpbAx ctx T s c)
    (hpath : gbpCtxAt d (gpwPHyp i) T)
    (he : gpwNth ctx (gpwFuel i) = some e) :
    gpwVal (gpwEntK e) + d ≤ c := by
  obtain ⟨A, a, ha, hb⟩ := gbpCtxAt_accepted hpath hT
  have hh : gpwChk gpbAx ctx (gpwPHyp i) =
      some (gpwEntS e, gpwVal (gpwEntK e)) := by
    simp only [gpwPHyp, gpwChk, gpwHypC, he]
  have hc := (gpwChk_of_R ha).symm.trans hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  omega

/-- The original seal's checked numerical side condition forces paid
grade descent for each identified nonroot context dependency. This
requires no normalization or ambient source-size estimate. -/
theorem gbpSeal_dependency_grade {hs kN T s i e : Tree} {c d : Nat}
    (hT : GpwChkR gpbAx hs T s c) (hk : c ≤ gpwVal kN)
    (hpath : gbpCtxAt d (gpwPHyp i) T)
    (he : gpwNth hs (gpwFuel i) = some e) :
    gpwVal (gpwEntK e) + d ≤ gpwVal kN ∧
      (T = gpwPHyp i ∨ gpwVal (gpwEntK e) < gpwVal kN) := by
  have hg := gbpCtxAt_hyp_grade hT hpath he
  refine ⟨by omega, ?_⟩
  by_cases hz : d = 0
  · exact Or.inl (gbpCtxAt_zero hpath hz).symm
  · exact Or.inr (by omega)

def gbpOneHyp (k : Nat) (φ : Tree) : Tree := .fork (.fork (gpwN k) φ) .leaf

def gbpHypZero : Tree := gpwPHyp (Tree.num 0)

theorem gbpHypZero_size : gbpHypZero.size = 10 := rfl

theorem gbpHypZero_nominal (k : Nat) (φ : Tree) :
    GpwChkR gpbAx (gbpOneHyp k φ) gbpHypZero φ k := by
  have h : GpwChkR gpbAx (gbpOneHyp k φ) gbpHypZero
      (gpwEntS (.fork (gpwN k) φ)) (gpwVal (gpwEntK (.fork (gpwN k) φ))) :=
    .hyp (e := .fork (gpwN k) φ) rfl
  simpa only [gpwEntS, gpwEntK, gpwVal_N] using h

/-- A literal accepted no-drop box step. Its input grade and output grade
are both k, and its nominal body cost can be much larger than body.size. -/
theorem gbpIdentitySeal_checked (k : Nat) (φ : Tree) :
    let p := gpwPSeal (gbpOneHyp k φ) (gpwN k) gbpHypZero
    gpwChk gpbAx .leaf p = some (gpwImp (gpwBx k φ) (gpwBx k φ), p.size) ∧
      p.size = 2 * (gpwN k).size + φ.size + 23 := by
  have h := GpwChkR.tmpl (ctx := .leaf) (kN := gpwN k) (gbpHypZero_nominal k φ)
    (by rw [gpwVal_N]; exact Nat.le_refl _)
  have hc := gpwChk_of_R h
  have hs := gpwR_size h rfl
  rw [hs] at hc
  refine ⟨?_, ?_⟩
  · simpa only [gpwChain, gbpOneHyp, gpwEntK, gpwEntS, gpwBx] using hc
  · simp only [gpwPSeal, gbpOneHyp, gbpHypZero, gpwPHyp, Tree.num, Tree.size]
    omega

/-- Explicitly refutes charging a template hypothesis by its stored code
size: the ten-node body has nominal cost N+11. This is context cost,
not a closed proof of an impossible sentence. -/
theorem gbpHyp_nominal_exceeds_stored (N : Nat) :
    GpwChkR gpbAx (gbpOneHyp (N + 11) .leaf) gbpHypZero .leaf (N + 11) ∧
      N + gbpHypZero.size < N + 11 := by
  exact ⟨gbpHypZero_nominal (N + 11) .leaf, by rw [gbpHypZero_size]; omega⟩

end Gat
end TreeCalculus
