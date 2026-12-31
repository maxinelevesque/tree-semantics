/-
# Priced reflection and the original second-level collapse

This module uses the frozen old boxes of `GatBoundConFull`. **`gbsRefl`**
proves `□_K φ ⇒ φ` at cost `|φ| + 8510 K + 2 B K + 39043`, and
**`gbsCon_prv`** proves the original S₁ consistency sentence at cost
`8510 K + 2 B K + 39044`. **`gbsCollapse`** takes an actual round-11
`gpbPrv2 K s ψ` proof to this extension at cost `s + 8510 K + 2 B K + 39049`.
The old S₁ proof tree is embedded unchanged; one checked scheme instance,
a guard run and modus ponens discharge consistency. **`gbsCollapse_linear`**
gives the simpler overhead `8514 K + 39051` using `B K ≤ 2 K + 1`.

All are object-system derivations, not merely truth assertions. Reflection
is a primitive scheme reflecting the weaker checker; the construction is
in the stronger-system/old-reflection pattern (Cook 1975 [Rec], survey §K),
not Pudlák's self-consistency theorem or a result about Problem 2 (Pudlák
1986; 1998 §6 [F]). Cost counts tree nodes and K is the numeral's value.

Not proved here. A theorem of the extension cannot be automatically boxed
as an S₁ theorem. The reverse translation to S₂, a checker tree/search for
the extension, FairBot/PrudentBot over that search, their sixteen cells,
and bare-second-budget self-play remain open.
-/
import TreeCalculus.GatBoundConFull
import TreeCalculus.GatBoundConIface

namespace TreeCalculus
namespace Gat

/-- The old search-to-cooperation rule, with its original sentence and cost. -/
theorem gbsAx_R1 (kN φ : Tree) :
    gbsPrv (kN.size + φ.size + 1015) (gfbR1 gpwSearchT gpbAx kN φ) :=
  gbsInclude (gpbAx_R1 kN φ)

/-- The old converse search-reflection rule, retaining its S₁ search. -/
theorem gbsAx_R3 (kN φ : Tree) :
    gbsPrv (kN.size + φ.size + 20014) (gpbR3 gpwSearchT gpbAx kN φ) :=
  gbsInclude (gpbAx_R3 kN φ)

/-- The old deterministic evaluation rule. -/
theorem gbsAx_R4 (f x ψ : Tree) :
    gbsPrv (f.size + x.size + ψ.size + 20016) (gpbR4 f x ψ) :=
  gbsInclude (gpbAx_R4 f x ψ)

/-- The old evaluation S rule. -/
theorem gbsAx_R2 (x y z xz yz r : Tree) :
    gbsPrv (x.size + y.size + z.size + xz.size + yz.size + r.size + 40017)
      (gfbR2 x y z xz yz r) :=
  gbsInclude (gpbAx_R2 x y z xz yz r)

/-- A priced old-box reflection instance, produced by the scheme. -/
theorem gbsAx_R5 (kN φ w : Tree) :
    gbsPrv (kN.size + φ.size + w.size + 20020) (gbkR5 kN φ w) := by
  obtain ⟨n, hn, h⟩ := gbsRun5 kN (.fork φ w)
  have hp := gbsPrv_ax h.ap
  exact gbsPrv_mono (by simp only [Tree.size]; omega) hp

/-- The guard is proved with an unmodified S₁ execution certificate. -/
theorem gbsGuard_prv (k : Nat) :
    gbsPrv (8405 * k + gbkGT.size + gpwB k + 2130)
      (gpwEv gbkGT (.fork (gpwN k) (gbkWit (gpwN k))) Tree.tt) := by
  obtain ⟨n, hn, h⟩ := gbkGuard_run k
  have hp := gbsInclude (gpwPrv_run (Ax := gpbAx) h)
  have := gbkWit_N k
  have := gpwN_size k
  exact gbsPrv_mono (by simp only [Tree.size]; omega) hp

/-- **Reflection for S₁'s box, derived in the extension at a linear price.** -/
theorem gbsRefl (k : Nat) (φ : Tree) :
    gbsPrv (φ.size + 8510 * k + 2 * gpwB k + 39043) (gpwImp (gpwBx k φ) φ) := by
  have h1 := gbsAx_R5 (gpwN k) φ (gbkWit (gpwN k))
  have h2 := gbsGuard_prv k
  have h3 := gbsPrv_mp h1 h2
  have := gbkWit_N k
  have := gpwN_size k
  rw [gbkGT_size] at h3
  exact gbsPrv_mono (by omega) h3

/-- **The extension proves the original S₁ bounded consistency statement.** -/
theorem gbsCon_prv (K : Nat) :
    gbsPrv (8510 * K + 2 * gpwB K + 39044) (gpbCon K) := by
  have h := gbsRefl K .leaf
  exact gbsPrv_mono (by simp only [Tree.size]; omega) h

/-- **The original S₂ collapses, with additive overhead linear in K.** -/
theorem gbsCollapse {K s : Nat} {ψ : Tree} (h : gpbPrv2 K s ψ) :
    gbsPrv (s + 8510 * K + 2 * gpwB K + 39049) ψ := by
  exact gbsPrv_mono (by omega) (gbsPrv_mp (gbsInclude h) (gbsCon_prv K))

/-- **A bound depending linearly on K alone, for every conclusion size.** -/
theorem gbsCollapse_linear {K s : Nat} {ψ : Tree} (h : gpbPrv2 K s ψ) :
    gbsPrv (s + 8514 * K + 39051) ψ := by
  have := gbkB_le K
  exact gbsPrv_mono (by omega) (gbsCollapse h)

/-- Budget k pays for old-box reflection at grade k'. -/
def gbsTrusts (k k' : Nat) : Prop := 39100 + 8520 * k' ≤ k

/-- Reflection in the small trust interface, including conclusion size. -/
theorem gbsTrust_refl {k k' : Nat} (φ : Tree) (h : gbsTrusts k k') :
    gbsPrv (k + φ.size) (gpwImp (gpwBx k' φ) φ) := by
  have := gbkB_le k'
  unfold gbsTrusts at h
  exact gbsPrv_mono (by omega) (gbsRefl k' φ)

/-- Consistency in the small trust interface. -/
theorem gbsTrust_con {k k' : Nat} (h : gbsTrusts k k') : gbsPrv k (gpbCon k') := by
  have := gbkB_le k'
  unfold gbsTrusts at h
  exact gbsPrv_mono (by omega) (gbsCon_prv k')

/-- **Every collapsed old S₂ theorem retains its original truth meaning.** -/
theorem gbsCollapse_sound {K s : Nat} {ψ : Tree} (h : gpbPrv2 K s ψ) : gpwTrue gpbAx ψ :=
  gbsSound (gbsCollapse h)

/-- A checked proof can be enumerated at a size-bounded grade. -/
theorem gbsPrv_finite {t s : Tree} {c k : Nat} (h : gbsChkR t s c) (hc : c ≤ k) :
    t ∈ gpwAll k := by
  apply gpwAll_complete k t
  rw [← gbsR_size h]
  exact hc

end Gat
end TreeCalculus
