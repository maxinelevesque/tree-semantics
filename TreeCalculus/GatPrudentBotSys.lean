/-
# The second level: the base system plus its own bounded consistency

PrudentBot must prove, about an opponent like FairBot, that it defects against
DefectBot, which for FairBot means that a search *fails*: an unprovability
claim about the base system `S₁ = gpwPrv gpbAx` of `GatPrudentBotAx`. In
arithmetic PrudentBot uses PA + Con(PA). Here the second level is the
bounded analogue, `S₂ = S₁ + Con_K`:

  `gpbCon K = □_K ⊥ ⇒ ⊥`,   `gpbPrv2 K n ψ :⇔ gpwPrv gpbAx n (gpbCon K ⇒ ψ)`.

So `S₂`-provability is `S₁`-provability of an implication, and the search for
an `S₂`-proof is the same search tree on the query `△ gpbAx (△ ⌜n⌝ (Con_K ⇒ ψ))`
(`gpbSearch2_tt`). This is what lets a FairBot over `S₁` check PrudentBot's
second condition with R1 alone: an `S₂`-search is an `S₁`-search.

**Why `S₂` is sound** (`gpbPrv2_sound`, `gpbPrv2_consistent`): `S₁` is sound
(`gpbAx_true`, a Lean theorem about the four rules of the scheme), so it proves
no `⊥` (`gpbConsistent`), so `Con_K` is true for every `K` (`gpbCon_true`), and
then every `S₂`-theorem `Con_K ⇒ ψ` has a true conclusion. `S₂` contains `S₁`
(`gpbPrv2_of`) and is closed under modus ponens (`gpbPrv2_mp`).

**Reflection for unprovability, in `S₂`** (`gpbRefute`). If `S₁` proves
`f x ⇓ ff` at cost `m`, and `m + 5 (|f| + |x|) + 20100 + j + 5 ≤ K`, then

  `S₁ ⊢ Con_K ⇒ (□_j (f x ⇓ tt) ⇒ ⊥)`  at cost `m + 30 (|f| + |x|) + 60 B K + 30000`,

that is, `S₂` proves the bounded reflection `□_j (f x ⇓ tt) ⇒ ⊥` for this
refuted claim. The proof is inside `S₁`: determinism (R4) refutes `f x ⇓ tt`
at some cost `M₁`, necessitation boxes the refutation, distribution gives
`□_j (f x ⇓ tt) ⇒ □_{M₁+j+5} ⊥`, monotonicity raises the grade to `K`, and
suffixing turns `□_K ⊥` into the hypothesis `Con_K`. With converse search
reflection (R3), `S₂` proves that the search answers `ff`
(`gpbS2_searchFF`): `S₂ ⊢ gpwSearchT (△ gpbAx (△ ⌜j⌝ ⌜f x ⇓ tt⌝)) ⇓ ff`.

**`S₂` is strictly stronger at bounded proof cost.** With proof budgets
unbounded, `S₁` proves the same theorems: for each fixed `K` a finite failed
search for `⊥` (consistency and `gpwSearchT_ff`) becomes an `S₁` proof by
`gpwPrv_run`, and R1 with R4 then derive `Con_K`. The separations below are
lower bounds on proof cost, which is what PrudentBot's budgets see.

* `S₂` proves `Con_K` at cost `10 |Con_K| + 30` (`gpbPrv2_con`); `S₁` does not
  prove it at any cost `m` with `2m + 1700 + 1800 B K + 3192000 ≤ K`
  (`gpbS1_noCon`, bounded second incompleteness: bounded Löb for `S₁` would give
  `⊥`).
* `S₁` does not prove the unprovability claim `gpwSearchT (△ gpbAx (△ ⌜j⌝ ⌜f x ⇓ tt⌝)) ⇓ ff`
  for any `f x` that does not evaluate to `tt`, at any cost `m` with
  `2 (m + 10 |S| + 10 |gpbAx| + 20 (|f| + |x|) + 20 B j + 30000) + 1700 (|f| + |x| + 7)
  + 1800 B j + 3192000 ≤ j` (`gpbS1_cannot`): from such a proof, R1 and R4 give
  `□_j φ ⇒ φ` for the false `φ = f x ⇓ tt`, and bounded Löb gives `φ`. `S₂` proves
  the same claim at cost linear in `|f| + |x|` and `B K` when `f x ⇓ ff` is
  cheap in `S₁` (`gpbS2_searchFF`). For FairBot's search against DefectBot
  this is `gpbS2_FB_DB` vs `gpbS1_FB_DB`. (The `S₂` cost also counts the size
  of the sentence, which contains the search tree and the scheme: a constant.)

* `gpbCon`, `gpbPrv2`, `gpbCon_size`, `gpbSearch2_tt`, `gpbSearch2_ff`
* `gpbCon_true`, **`gpbPrv2_sound`**, **`gpbPrv2_consistent`**, `gpbPrv2_of`, `gpbPrv2_mp`
* **`gpbRefute`**, **`gpbS2_searchFF`**   reflection for unprovability, in `S₂`
* `gpbPrv2_con`, **`gpbS1_noCon`**, **`gpbS1_cannot`**, `gpbS2_FB_DB`, `gpbS1_FB_DB`   the separation

Not proved here. `Con_K` is bounded: `S₂` reflects only claims refuted within
`K` minus the box's grade, and a PrudentBot over `S₂` fixes `K`. `S₂` is not
given as its own axiom scheme, nor as a `GpwSys` (it is `S₁` under one
hypothesis, so its own Löb is not used). Separation is shown for the
search's `ff` answer (and `Con_K`); that `S₁` cannot cheaply prove the
evaluation claim `FairBot DefectBot ⇓ ff` itself is not proved (it would need
the inversion of R2 inside `S₁`). Unbounded reflection (`□ φ ⇒ φ` for all
grades) is not expressible: the language has no quantifiers.
-/
import TreeCalculus.GatPrudentBotAx

namespace TreeCalculus
namespace Gat

/-- **Bounded consistency of `S₁`**: `□_K ⊥ ⇒ ⊥`. -/
def gpbCon (K : Nat) : Tree := gpwImp (gpwBx K .leaf) .leaf

/-- **Provability in the second level `S₂ = S₁ + Con_K`.** -/
def gpbPrv2 (K n : Nat) (ψ : Tree) : Prop := gpwPrv gpbAx n (gpwImp (gpbCon K) ψ)

theorem gpbCon_size (K : Nat) : (gpbCon K).size = (gpwN K).size + 14 := by
  simp only [gpbCon, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size]; omega

/-- The search for an `S₂`-proof is the search for an `S₁`-proof of an implication. -/
theorem gpbSearch2_tt (K k : Nat) (ψ : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwImp (gpbCon K) ψ)) Tree.tt ↔ gpbPrv2 K k ψ := by
  have h := gpwSearchT_tt (Ax := gpbAx) (kN := gpwN k) (s := gpwImp (gpbCon K) ψ)
  rw [gpwVal_N] at h
  exact h

theorem gpbSearch2_ff (K k : Nat) (ψ : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwImp (gpbCon K) ψ)) Tree.ff ↔ ¬ gpbPrv2 K k ψ := by
  have h := gpwSearchT_ff (Ax := gpbAx) (kN := gpwN k) (s := gpwImp (gpbCon K) ψ)
  rw [gpwVal_N] at h
  exact h

/-- `Con_K` is true, for every `K`: `S₁` is sound, so it proves no `⊥`. -/
theorem gpbCon_true (K : Nat) : gpwTrue gpbAx (gpbCon K) := by
  show gpwTrue gpbAx (gpwBx K .leaf) → gpwTrue gpbAx .leaf
  intro h
  exact gpbConsistent _ (gpwQ_true.1 h)

/-- **`S₂` is sound**, because `S₁` is. -/
theorem gpbPrv2_sound {K n : Nat} {ψ : Tree} (h : gpbPrv2 K n ψ) : gpwTrue gpbAx ψ :=
  (gpwSound_prv gpbAx_true h) (gpbCon_true K)

/-- **`S₂` is consistent.** -/
theorem gpbPrv2_consistent (K n : Nat) : ¬ gpbPrv2 K n .leaf :=
  fun h => gpbPrv2_sound h

/-- `S₂` contains `S₁`. -/
theorem gpbPrv2_of {K n : Nat} {ψ : Tree} (h : gpwPrv gpbAx n ψ) :
    gpbPrv2 K (n + ψ.size + (gpbCon K).size + 8) ψ :=
  gpbW_prv (gpbCon K) h

/-- `S₂` is closed under modus ponens. -/
theorem gpbPrv2_mp {K a b : Nat} {φ ψ : Tree} (h1 : gpbPrv2 K a (gpwImp φ ψ)) (h2 : gpbPrv2 K b φ) :
    gpbPrv2 K (a + b + (gpbCon K).size + φ.size + ψ.size + 15) ψ :=
  gpbCMP h1 h2

/-- `S₂` proves `Con_K`, cheaply. -/
theorem gpbPrv2_con (K : Nat) : gpbPrv2 K (10 * (gpbCon K).size + 30) (gpbCon K) :=
  gpbId gpbAx (gpbCon K)

/-- **Bounded second incompleteness for `S₁`**: `Con_K` has no proof of cost `m`
once `2m + 1700 + 1800 B K + 3192000 ≤ K`. -/
theorem gpbS1_noCon {K m : Nat} (hk : 2 * m + 1700 + 1800 * gpwB K + 3192000 ≤ K) :
    ¬ gpwPrv gpbAx m (gpbCon K) :=
  fun h => gpbConsistent _ (gpwTreeLob h (by simp only [Tree.size]; omega))

/-! ## Reflection for unprovability, in `S₂` -/

/-- **`S₂` refutes the box of a refuted claim.** If `S₁` proves `f x ⇓ ff` at
cost `m`, then `S₁ ⊢ Con_K ⇒ (□_j (f x ⇓ tt) ⇒ ⊥)`, for `K` large enough. -/
theorem gpbRefute {f x : Tree} {m j K : Nat} (hm : gpwPrv gpbAx m (gpwEv f x Tree.ff))
    (hK : m + 5 * (f.size + x.size) + 20100 + j + 5 ≤ K) :
    gpwPrv gpbAx (m + 30 * (f.size + x.size) + 60 * gpwB K + 30000)
      (gpwImp (gpbCon K) (gpwImp (gpwBx j (gpwEv f x Tree.tt)) .leaf)) := by
  have r4 := gpbAx_R4 f x .leaf
  have p1 := gpbPerm r4 hm
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = m + 5 * (f.size + x.size) + 20100 := ⟨_, rfl⟩
  have p1' : gpwPrv gpbAx M1 (gpwImp (gpwEv f x Tree.tt) .leaf) :=
    gpwPrv_mono (by simp only [gpwEv, Tree.size, Tree.tt, Tree.ff]; omega) p1
  have p2 := gpwPrv_nec p1' (Nat.le_refl M1)
  have p3 := gpwPrv_dist gpbAx M1 j (gpwEv f x Tree.tt) .leaf
  have p4 := gpwPrv_mp p3 p2
  have p5 := gpwPrv_mono_box gpbAx (a := M1 + j + 5) (b := K) .leaf (by omega)
  have p6 := gpbSyl p4 p5
  have p7 := gpbSuf .leaf p6
  have b1 := gpwN_size M1
  have b2 := gpwN_size j
  have b3 := gpwN_size (M1 + j + 5)
  have b4 := gpwN_size K
  have c1 := gpwB_mono (show M1 ≤ K by omega)
  have c2 := gpwB_mono (show j ≤ K by omega)
  have c3 := gpwB_mono (show M1 + j + 5 ≤ K by omega)
  refine gpwPrv_mono ?_ p7
  simp only [gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

/-- **`S₂` proves that the search fails**, for a claim `S₁` refutes cheaply:
`Con_K ⇒ gpwSearchT (△ gpbAx (△ ⌜j⌝ ⌜f x ⇓ tt⌝)) ⇓ ff`, by `gpbRefute` and R3. -/
theorem gpbS2_searchFF {f x : Tree} {m j K : Nat} (hm : gpwPrv gpbAx m (gpwEv f x Tree.ff))
    (hK : m + 5 * (f.size + x.size) + 20100 + j + 5 ≤ K) :
    gpbPrv2 K (m + 60 * (f.size + x.size) + 3 * (gpwSearchT.size + gpbAx.size) + 70 * gpwB K
        + 80 * gpwB j + 60000)
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv f x Tree.tt)) Tree.ff) := by
  have h1 := gpbRefute hm hK
  have h2 : gpwPrv gpbAx _ (gpwImp (gpwImp (gpwBx j (gpwEv f x Tree.tt)) .leaf)
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv f x Tree.tt)) Tree.ff)) :=
    gpbAx_R3 (gpwN j) (gpwEv f x Tree.tt)
  have h3 := gpbSyl h1 h2
  have b1 := gpwN_size j
  have b2 := gpwN_size K
  unfold gpbPrv2
  refine gpwPrv_mono ?_ h3
  simp only [gpbCon, gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
  omega

/-- **`S₁` cannot cheaply prove that a search fails**, for a claim that is
false: from such a proof, R1 and R4 give `□_j φ ⇒ φ`, and bounded Löb gives `φ`. -/
theorem gpbS1_cannot {f x : Tree} {j m : Nat} (hno : ¬ Tree.Eval f x Tree.tt)
    (hj : 2 * (m + 10 * gpwSearchT.size + 10 * gpbAx.size + 20 * (f.size + x.size)
        + 20 * gpwB j + 30000) + 1700 * (f.size + x.size + 7) + 1800 * gpwB j + 3192000 ≤ j) :
    ¬ gpwPrv gpbAx m (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv f x Tree.tt)) Tree.ff) := by
  intro hm
  have r1 : gpwPrv gpbAx _ (gpwImp (gpwBx j (gpwEv f x Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv f x Tree.tt)) Tree.tt)) :=
    gpbAx_R1 (gpwN j) (gpwEv f x Tree.tt)
  have r4 := gpbAx_R4 gpwSearchT (gfbQuery gpbAx j (gpwEv f x Tree.tt)) (gpwEv f x Tree.tt)
  have p := gpbSyl r1 r4
  have p' := gpbPerm p hm
  have b1 := gpwN_size j
  have p'' : gpwPrv gpbAx (m + 10 * gpwSearchT.size + 10 * gpbAx.size + 20 * (f.size + x.size)
      + 20 * gpwB j + 30000) (gpwImp (gpwBx j (gpwEv f x Tree.tt)) (gpwEv f x Tree.tt)) := by
    refine gpwPrv_mono ?_ p'
    simp only [gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
    clear p' p r4 r1 hm hno
    revert hj
    generalize gpwSearchT.size = cS
    generalize gpbAx.size = cA
    intro hj
    simp only [Nat.mul_add] at hj ⊢
    omega
  have hE : (gpwEv f x Tree.tt).size = f.size + x.size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have L := gpwTreeLob p'' (by rw [hE]; exact hj)
  have ht : ∃ n, Tree.ap n f x = some Tree.tt := gpwSound_prv gpbAx_true L
  exact hno (Tree.eval_iff_ap.2 ht)

/-- DefectBot refuses FairBot over `S₁`, in one step. -/
theorem gpbDB_FB_prv (j : Nat) :
    gpwPrv gpbAx ((gpbFB j).size + 12) (gpwEv gfbDB (gpbFB j) Tree.ff) := by
  have h := gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.ff (gpbFB j))
  exact gpwPrv_mono (by simp only [Tree.size, Tree.ff]; omega) h

/-- **`S₂` proves that FairBot's search against DefectBot fails**, once `K`
exceeds the budget by a linear function of FairBot's size. -/
theorem gpbS2_FB_DB {j K : Nat} (hK : 6 * (gpbFB j).size + 20150 + j ≤ K) :
    gpbPrv2 K (61 * (gpbFB j).size + 3 * (gpwSearchT.size + gpbAx.size) + 70 * gpwB K
        + 80 * gpwB j + 60300)
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv gfbDB (gpbFB j) Tree.tt)) Tree.ff) := by
  have h := gpbS2_searchFF (gpbDB_FB_prv j) (j := j) (K := K)
    (by simp only [gfbDB, Tree.size, Tree.ff]; omega)
  exact gpwPrv_mono (by simp only [gfbDB, Tree.size, Tree.ff]; omega) h

/-- **`S₁` does not prove it cheaply**: not at any cost `m` with
`2 (m + 10 |S| + 10 |gpbAx| + 20 (|DB| + |F|) + 20 B j + 30000) + 1700 (|DB| + |F| + 7) + 1800 B j + 3192000 ≤ j`
(`|DB| = 3`). -/
theorem gpbS1_FB_DB {j m : Nat}
    (hj : 2 * (m + 10 * gpwSearchT.size + 10 * gpbAx.size + 20 * (gfbDB.size + (gpbFB j).size)
        + 20 * gpwB j + 30000) + 1700 * (gfbDB.size + (gpbFB j).size + 7) + 1800 * gpwB j
        + 3192000 ≤ j) :
    ¬ gpwPrv gpbAx m
      (gpwEv gpwSearchT (gfbQuery gpbAx j (gpwEv gfbDB (gpbFB j) Tree.tt)) Tree.ff) := by
  have hno : ¬ Tree.Eval gfbDB (gpbFB j) Tree.tt := by
    intro h
    have e := Tree.Eval.det h (Tree.Eval.k Tree.ff (gpbFB j))
    simp [Tree.tt, Tree.ff] at e
  exact gpbS1_cannot hno hj

end Gat
end TreeCalculus
