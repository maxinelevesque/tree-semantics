/-
# Tiling in one system with priced self-trust: an agent certifies its own design's refusals, one budget down

The tower of `GatTilingTower` pays for a refusal with an extra level. Here
the system stays the same and the *budget* pays, an analogy with
Fallenstein's parametric (model) polymorphism, with the budget in the role of
the counter `κ` (only an analogy: that construction concerns safety over time
and variation of models, which these finite budgeted calls do not establish). The theorem is parametric in a hypothesis on the scheme:

  **priced self-trust** `GtiTrust P T`: whenever `T k k'`, the scheme proves its
  own reflection `□_{k'} φ ⇒ φ`, for every sentence `φ`, at cost `k + |φ|`.

**One-system licence of a refusal** (`gtiTrustRef`). With priced self-trust,
`T k₀ j`, and a proposal `B` on `x` whose action `G` rejects (explicit runs),
the system itself (level `[]`) proves "the agent `gtiAg P G d [] j` is safe on
`△ B x`" at cost `gtiTRc … = k₀ + nB + nG + nd + 1100 · sizes + 4 · 10⁵`:
reflection at grade `j` turns the run's refutation of the safety claim into
`□_j φ ⇒ ⊥`, converse search reflection (R3) gives the search's `ff`, and the
agent's run under it gives `d` (`gtiAgH_ff`; the closed run `A (△ B x) ⇓ d` is
`gtiTrustCR`). So a parent with budget
`k ≥ gtiTRc …` adopts the child (`gtiTrust_run`): the same design hands
control to itself at a smaller budget.

**Instance: item K's `S₁⁺`** (`gtiSP`, from `GatBoundConIface`). The scheme
`gbkAx` has R1–R4 about itself at the same costs and is sound (`gbkSound`), and
its priced reflection gives `GtiTrust gtiSP gbkTrusts` (`gtiSP_trust`) with
`gbkTrusts k k' :⇔ 39100 + 8520 k' ≤ k`. Two-sided, for the clone facing a bad
proposal (`gtiSP_window`):

* **licensed** at cost `gtiTRc gtiSP … (39100 + 8520 j) …`, linear in the
  child's budget `j` (`gtiSP_lic`), so a parent with that budget adopts it;
* **not licensed** by any proof of cost `m` with
  `2 (m + gtiObC …) + 1700 |φ| + 1800 B j + 3192000 ≤ j` (`gtiObst` for this
  scheme, bounded Löb).

So in one system the budget of a parent that certifies its own design's
refusal at grade `j` is, up to additive terms and `log j`, between `j / 2`
and `8520 j`: trust is linear both ways, as `gbkTrust_upper` says for
consistency.

* `GtiTrust`, `gtiTCc`, **`gtiTrustCR`**, `gtiTRc`, **`gtiTrustRef`**, **`gtiTrust_run`**   the parametric theorem
* `gtiSP`, **`gtiSP_trust`**, **`gtiSP_lic`**, **`gtiSP_window`**   item K's system

Not proved here. The theorem is for the given input and a proposal refuted
by a run; refusals of good proposals whose proof does not fit the child's
budget are not covered here; `GatTilingTightRefusal` supplies expensive
certificates for a specific obstacle-derived family of true proposals.
Chains longer than one hop are in `GatTilingChain`; `GatTilingShareChain`
separately gives static proof-carrying installations with exact certified inputs.
`gbkAx` and `gpbAx` are different schemes: an `S₁⁺` agent and an `S₁` agent
search different systems, and nothing is proved about mixed chains. The
upper end `8520 j` is what `gbkTrust_refl` gives, not optimal.
-/
import TreeCalculus.GatTilingTower
import TreeCalculus.GatBoundConIface

namespace TreeCalculus
namespace Gat

variable {P : GtiSch}

/-- **Priced self-trust**: whenever `T k k'`, the scheme proves its own
reflection at grade `k'` for every sentence, at cost `k + |φ|`. -/
def GtiTrust (P : GtiSch) (T : Nat → Nat → Prop) : Prop :=
  ∀ k k' (φ : Tree), T k k' → gpwPrv P.Ax (k + φ.size) (gpwImp (gpwBx k' φ) φ)

/-- The cost of the one-system certified refusal. -/
def gtiTCc (P : GtiSch) (G d B x : Tree) (j k₀ nB nG : Nat) : Nat :=
  k₀ + nB + nG + 1000 * ((gtiAg P G d [] j).size + B.size + x.size + G.size) + 300000

/-- **The certified refusal, in one system**: with priced self-trust at
`(k₀, j)`, the system proves `gtiAg P G d [] j (△ B x) ⇓ d` (closed) when `G`
rejects `B`'s action. -/
theorem gtiTrustCR {T : Nat → Nat → Prop} (hT : GtiTrust P T) {G d B x a : Tree}
    {j k₀ nB nG : Nat} (hk : T k₀ j)
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) :
    gpwPrv P.Ax (gtiTCc P G d B x j k₀ nB nG) (gpwEv (gtiAg P G d [] j) (.fork B x) d) := by
  have refl := hT k₀ j (gtiSafe G B x) hk
  have r0 : Tree.EvalC (gfbComp G B) x Tree.ff (1 + nB + nG + 1) :=
    Tree.EvalC.s (Tree.EvalC.k G x) hB hG
  have hm : gpwPrv P.Ax (gtiM0 G B x nB nG) (gpwEv (gfbComp G B) x Tree.ff) :=
    gpwPrv_mono (by unfold gtiM0; omega) (gpwPrv_run r0)
  have r4 := P.r4 (gfbComp G B) x .leaf
  have p1 := gpbPerm r4 hm
  have s1 := gpbSyl refl p1
  have R3 : gpwPrv P.Ax _ (gpwImp (gpwImp (gpwBx j (gtiWrap [] (gtiSafe G B x))) .leaf)
      (gpwEv gpwSearchT (gtiQuery P G [] j B x) Tree.ff)) :=
    P.r3 (gpwN j) (gtiWrap [] (gtiSafe G B x))
  have st := gpwPrv_mp R3 s1
  have P1 := gpbW_prv gtiTop st
  have t := gtiAgH_ff (d := d) P1
  have e := gpwPrv_mp t gtiTop_prv
  have hA := gtiAg_size P G d [] j
  have hQs := gtiQ_size_ge P G [] j
  have hq := gtiQuery_size P G [] j B x
  refine gpwPrv_mono ?_ e
  unfold gtiTCc gtiM0
  simp only [gtiWrap, gtiTop, gtiSafe, gfbComp, gpwBx, gpwQ, gpwBox, gpwImp, gpwEv, Tree.size,
    Tree.tt, Tree.ff] at hq ⊢
  omega

/-- The cost of the one-system licence of a refusal. -/
def gtiTRc (P : GtiSch) (G d B x : Tree) (j k₀ nB nG nd : Nat) : Nat :=
  k₀ + nB + nG + nd
    + 1100 * ((gtiAg P G d [] j).size + B.size + x.size + G.size + d.size) + 400000

/-- **One system licenses its own design's refusal, one budget down**: with
priced self-trust at `(k₀, j)`, the system proves that `gtiAg P G d [] j` is
safe on `△ B x` when `G` rejects `B`'s action. -/
theorem gtiTrustRef {T : Nat → Nat → Prop} (hT : GtiTrust P T) {G d B x a : Tree}
    {j k₀ nB nG nd : Nat} (hk : T k₀ j)
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd) :
    gtiPrv P [] (gtiTRc P G d B x j k₀ nB nG nd) (gtiSafe G (gtiAg P G d [] j) (.fork B x)) := by
  have c := gtiTrustCR (d := d) hT hk hB hG
  have u := gtiCompH (gpbW_prv gtiTop c) hd
  have e := gpwPrv_mp u gtiTop_prv
  have hA := gtiAg_size P G d [] j
  unfold gtiPrv
  refine gpwPrv_mono ?_ e
  unfold gtiTRc gtiTCc
  simp only [gtiTop, gpwImp, gpwEv, Tree.size, Tree.tt]
  omega

/-- **The parent adopts its child, and the two answer `d`**: a same-design
parent with budget `k ≥ gtiTRc …` hands control to the budget-`j` agent on
`△ A (△ B x)`, which refuses `B`. -/
theorem gtiTrust_run {T : Nat → Nat → Prop} (hT : GtiTrust P T) {G d B x a : Tree}
    {j k k₀ nB nG nd : Nat} (hk : T k₀ j)
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd)
    (hkk : gtiTRc P G d B x j k₀ nB nG nd ≤ k) :
    Tree.Eval (gtiAg P G d [] k) (.fork (gtiAg P G d [] j) (.fork B x)) d := by
  have hno : ¬ gtiPrv P [] j (gtiSafe G B x) := by
    intro hp
    obtain ⟨r, h1, h2⟩ := gtiSafe_true.1 (gtiPrv_sound (P := P) (fun _ h => by cases h) hp)
    have e := Tree.Eval.det h1 hB.eval
    subst e
    have e2 := Tree.Eval.det h2 hG.eval
    simp [Tree.tt, Tree.ff] at e2
  have hA : Tree.Eval (gtiAg P G d [] j) (.fork B x) d := gtiAg_ref (z := .fork B x) hno
  exact gtiAg_acc2 (gtiPrv_mono hkk (gtiTrustRef hT hk hB hG hd)) hA

/-! ## Item K's system `S₁⁺` -/

/-- **Item K's `S₁⁺ = gpwPrv gbkAx`**, as a scheme for the agents. -/
def gtiSP : GtiSch where
  Ax := gbkAx
  sound := gbkSound
  r1 := gbkAx_R1
  r2 := gbkAx_R2
  r3 := gbkAx_R3
  r4 := gbkAx_R4

/-- **`S₁⁺` has priced self-trust**, at the price `gbkTrusts`. -/
theorem gtiSP_trust : GtiTrust gtiSP gbkTrusts :=
  fun _ _ φ h => gbkTrust_refl φ h

/-- **`S₁⁺` licenses its own design's refusal at a linear price**. -/
theorem gtiSP_lic {G d B x a : Tree} {j nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd) :
    gtiPrv gtiSP [] (gtiTRc gtiSP G d B x j (gbkC + 8520 * j) nB nG nd)
      (gtiSafe G (gtiAg gtiSP G d [] j) (.fork B x)) :=
  gtiTrustRef gtiSP_trust (show gbkTrusts (gbkC + 8520 * j) j from Nat.le_refl _) hB hG hd

/-- **The window, in `S₁⁺`**: the clone's safety on a bad proposal is provable
at cost `gtiTRc … (39100 + 8520 j) …`, and not at any cost `m` with
`2 (m + gtiObC …) + 1700 |φ| + 1800 B j + 3192000 ≤ j`. -/
theorem gtiSP_window {G d B x a : Tree} {j nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd) :
    gtiPrv gtiSP [] (gtiTRc gtiSP G d B x j (gbkC + 8520 * j) nB nG nd)
        (gtiSafe G (gtiAg gtiSP G d [] j) (.fork B x)) ∧
      ∀ m, 2 * (m + gtiObC gtiSP G d B x a [] j nB nG) + 1700 * (gtiWrap [] (gtiSafe G B x)).size
          + 1800 * gpwB j + 3192000 ≤ j →
        ¬ gtiPrv gtiSP [] m (gtiSafe G (gtiAg gtiSP G d [] j) (.fork B x)) :=
  ⟨gtiSP_lic hB hG hd, fun _ hm => gtiObst (fun _ h => by cases h) hB hG hm⟩

end Gat
end TreeCalculus
