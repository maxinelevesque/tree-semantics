/-
# What respect at a quotient gives, and what it does not

`SymQuotient` checks that a function respects a normalizer: `Resp F nf t` says that,
wherever `F t`, `nf t` and `F (nf t)` finish, the two answers of `F` agree. That compares
`F t` with `F (nf t)`, not the answers of `F` at two related inputs, and it asks nothing
where `F` does not finish at the normal form. Here the two are related.

**With `F` finishing at the normal form, respect preserves the relation.** If `F` respects
`nf` at `x` and `y`, `x` and `y` are related at the quotient (equal, or with the same normal
form), and `F` finishes at every normal form of `x`, then `F` answers `x` and `y` alike
wherever it finishes on both (`resp_rel`).

**Without it, it does not.** The normalizer `K △` sends every tree to `△`; it is total and
idempotent and maps naturals to naturals. A function that never finishes at `△` and is the
identity elsewhere (`respGapF`) respects it at every tree, vacuously; yet `1` and `2` are
related at the quotient of `Nat` by it, and the function answers them with `1` and `2`
(`resp_not_rel`).

* `resp_rel`                      respect preserves the relation where `F` finishes at the
                                  normal form
* `respGapF`, `respGapF_zero`     a function that never finishes at `△` and is the identity
                                  at a stem or fork
* `resp_not_rel`                  respect without that condition: related inputs, different
                                  answers

Not proved here. Whether `checkResp` proves `respGapF` against `K △` is not checked; the
gap is in what `Resp` means, not in the check. Totality, idempotence and mapping the base
into itself, even together, do not close the gap: `K △` has all three.
-/
import TreeCalculus.SymQuotient
import TreeCalculus.SymTermination

namespace TreeCalculus
namespace Tree
namespace SymM

/-- **Respect preserves the relation where `F` finishes at the normal form.** If `F`
respects `nf` at `x` and at `y`, `x` and `y` are related at the quotient of `b` by `nf`,
and `F` finishes at every normal form of `x`, then `F` answers `x` and `y` alike, wherever
it finishes on both. -/
theorem resp_rel {F nf : Tree} {b : Code} {x y a c : Tree} {ka kc : Nat}
    (hx : Resp F nf x) (hy : Resp F nf y)
    (hfin : ∀ u k, EvalDisp nf x u k → ∃ r kr, EvalDisp F u r kr)
    (hrel : Code.Rel (.quot b nf) x y) (ha : EvalDisp F x a ka) (hc : EvalDisp F y c kc) :
    a = c := by
  rcases hrel with rfl | ⟨u, k, k', hnx, hny⟩
  · exact (ha.det hc).1
  · obtain ⟨r, kr, hr⟩ := hfin u k hnx
    exact (hx _ _ _ _ _ _ ha hnx hr).trans (hy _ _ _ _ _ _ hc hny hr).symm

/-- A function that never finishes at `△` and is the identity at a stem or fork: the first
branch of its S node selects `sOm` at `△` and the identity elsewhere. -/
def respGapF : Tree :=
  .fork (.stem (.fork (.fork sOm (.fork .leaf idL)) (.fork .leaf (.fork .leaf idL)))) idL

theorem respGapF_zero (r : Tree) (k : Nat) : ¬ EvalDisp respGapF .leaf r k := by
  intro h
  have hs : EvalDisp (.fork (.fork sOm (.fork .leaf idL)) (.fork .leaf (.fork .leaf idL)))
      .leaf sOm 1 := .tleaf _ _ _
  cases h with
  | sk h1 =>
    have he := (h1.det hs).1
    simp [sOm] at he
  | s h1 _ h2 h3 =>
    obtain ⟨rfl, _⟩ := h1.det hs
    obtain ⟨rfl, _⟩ := h2.det (idL_eval .leaf)
    exact sOm_diverges .leaf r _ h3

/-- **Without that condition, respect does not preserve the relation.** `respGapF`
respects `K △` at every tree, vacuously, since it never finishes at `△`; `1` and `2` are
related at the quotient of `Nat` by `K △`; and `respGapF` answers `1` with `1` and `2`
with `2`. -/
theorem resp_not_rel :
    (∀ t, Resp respGapF (.fork .leaf .leaf) t) ∧
    Code.Rel (.quot .nat (.fork .leaf .leaf)) oneD twoD ∧
    (∃ ka, EvalDisp respGapF oneD oneD ka) ∧ (∃ kc, EvalDisp respGapF twoD twoD kc) ∧
    oneD ≠ twoD := by
  refine ⟨fun t => ?_, Or.inr ⟨.leaf, 1, 1, .k _ _, .k _ _⟩,
    ⟨6, runDisp_sound 100 _ _ _ _ (by decide)⟩, ⟨6, runDisp_sound 100 _ _ _ _ (by decide)⟩,
    by decide⟩
  intro r1 u r2 k1 k2 k3 _ hn h2
  obtain ⟨rfl, _⟩ := hn.det (EvalDisp.k .leaf t)
  exact absurd h2 (respGapF_zero r2 k3)

end SymM
end Tree
end TreeCalculus
