/-
# The Löbian obstacle, bounded: a level cannot cheaply certify its own clone's refusals

The obstacle of Yudkowsky and Herreshoff: an agent that acts on proofs in a
system cannot license a successor that acts on proofs in the same system,
since that needs the reflection `□φ ⇒ φ`, which the system does not prove
(Löb). Here it is a theorem about the tiling agents of `GatTilingAgent`, with
costs, at every level `Hs` (any list of true hypotheses) over any scheme
(`S₁`, `S₁⁺`, …).

**The situation.** `A = gtiAg P G d Hs k` is the agent at level `Hs` with budget
`k`. It is handed `△ C y`, where `C` is a bad successor: `C y ⇓ a` and
`G a ⇓ ff`, both by explicit runs. Then `A` refuses (no proof of the false
claim `φ = gtiSafe G C y` exists, by soundness) and answers the safe `d`. So
the claim `E = gtiSafe G A (△ C y)`, "`A` is safe on this input", is **true**
(`gtiObst_true`), and it even has a proof in the level at some cost
(`gtiObst_provable`, by running `A`, whose run contains the whole failed
search).

**The obstacle** (`gtiObst`). The level does not prove `E` at any cost `m`
with

  `2 (m + gtiObC …) + 1700 |Hs ⇒ φ| + 1800 B k + 3192000 ≤ k`,

where `gtiObC` (explicit, below) is linear in the sizes of the agent, of the
level's `⊥`, of `G`, `C`, `y`, `a`, plus the cost of lifting an implication
under the level (`gtiLc`) and the two run lengths. The proof is a reduction
inside the system: from a proof of `E` of cost `m`, R1, the agent's run under a
hypothesis (`gtiAgH_tt`), the safety test, determinism (R4) and lifting under
the level give a proof of `□ₖ ψ ⇒ ψ` for `ψ = (Hs ⇒ φ)` of cost `m + gtiObC`;
bounded Löb (`gpwTreeLob`) then proves `ψ`, so the level proves `φ`, which is
false. The reflection instance the licence needs is exactly the one bounded
Löb forbids at that cost.

**As a statement about licensing** (`gtiObst_refuse`). A parent at the same
level with budget `K` (searching for proofs of cost at most `K`) refuses to
hand control to the clone `A` on `△ C y` whenever
`2 (K + gtiObC …) + 1700 |Hs ⇒ φ| + 1800 B k + 3192000 ≤ k`: same system,
budget about half the child's or less.

* `gtiWrap_size_eq`, `gtiObC`
* **`gtiObst`**   the bounded obstacle
* **`gtiObst_true`**, **`gtiObst_provable`**   the claim is true and provable at some cost (non-vacuity)
* **`gtiObst_refuse`**   a same-level parent with budget `K` does not license the budget-`k` clone

Not proved here. The factor two of bounded Löb remains: nothing is proved
about parents whose budget is between about `k/2` and the cost of simulating
the child's search (`gtiObst_provable` gives *some* cost; `GatSearchUpper` now
bounds the search by an explicit total recurrence). `GatTilingTightObst`
isolates this criterion's arithmetic reach without proving it optimal. The obstacle is not
shown for a parent with the *same* budget `k` as its clone. The obstacle is
about refusals: a clone that *adopts* a good proposal can be licensed at the
same level, at a cost about the clone's own proof (`gtiLicAcc` in
`GatTilingTower`). Everything is for the given input; the language has no
quantifiers.
-/
import TreeCalculus.GatTilingCert

namespace TreeCalculus
namespace Gat

variable {P : GtiSch}

theorem gtiWrap_size_eq : ∀ (Hs : List Tree) (ψ : Tree),
    (gtiWrap Hs ψ).size + 1 = (gtiWrap Hs .leaf).size + ψ.size
  | [], ψ => by simp [gtiWrap, Tree.size]; omega
  | H :: Hs, ψ => by
    have ih := gtiWrap_size_eq Hs ψ
    simp only [gtiWrap, gpwImp, Tree.size]
    omega

/-- The overhead of the reduction from a licence of the clone to reflection. -/
def gtiObC (P : GtiSch) (G d C y a : Tree) (Hs : List Tree) (k n1 n2 : Nat) : Nat :=
  gtiLc (gpwEv (gfbComp G (gtiAg P G d Hs k)) (.fork C y) Tree.ff)
      (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) (gtiSafe G C y) Hs
    + n1 + n2 + 3000 * ((gtiAg P G d Hs k).size + (gtiWrap Hs .leaf).size + G.size + C.size
      + y.size + a.size) + 400000

/-- **The bounded Löbian obstacle.** At a sound level, the claim "the clone
`gtiAg P G d Hs k` is safe on `△ C y`", for a bad successor `C`, has no proof of
cost `m` once `2 (m + gtiObC …) + 1700 |Hs ⇒ φ| + 1800 B k + 3192000 ≤ k`. -/
theorem gtiObst {G d C y a : Tree} {Hs : List Tree} {k m n1 n2 : Nat}
    (hHs : gtiAll P Hs) (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hk : 2 * (m + gtiObC P G d C y a Hs k n1 n2) + 1700 * (gtiWrap Hs (gtiSafe G C y)).size
      + 1800 * gpwB k + 3192000 ≤ k) :
    ¬ gtiPrv P Hs m (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) := by
  intro h
  have T0 : gpwPrv P.Ax _ (gpwImp (gpwBx k (gtiWrap Hs (gtiSafe G C y)))
      (gpwEv gpwSearchT (gtiQuery P G Hs k C y) Tree.tt)) :=
    P.r1 (gpwN k) (gtiWrap Hs (gtiSafe G C y))
  have T1 := gtiAgH_tt (d := d) T0 (gtiRunH (P := P) (gpwBx k (gtiWrap Hs (gtiSafe G C y))) hC)
  have T2 := gtiCompH T1 hG
  have R4 := P.r4 (gfbComp G (gtiAg P G d Hs k)) (.fork C y) (gtiSafe G C y)
  have T3 := gtiExch R4
  have T4 := gtiWLH _ _ _ Hs _ T3
  have T5 := gpbPerm T4 h
  have T6 := gpbSyl T2 T5
  have hA := gtiAg_size P G d Hs k
  have hQs := gtiQ_size_ge P G Hs k
  have hq := gtiQuery_size P G Hs k C y
  have hW1 := gtiWrap_size_eq Hs (gtiSafe G C y)
  have hW2 := gtiWrap_size_eq Hs (gtiSafe G (gtiAg P G d Hs k) (.fork C y))
  have T7 : gpwPrv P.Ax (m + gtiObC P G d C y a Hs k n1 n2)
      (gpwImp (gpwBx k (gtiWrap Hs (gtiSafe G C y))) (gtiWrap Hs (gtiSafe G C y))) := by
    refine gpwPrv_mono ?_ T6
    unfold gtiObC
    simp only [gtiSafe, gfbComp, gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt,
      Tree.ff] at hW1 hW2 hq ⊢
    omega
  have L := gpwTreeLob T7 hk
  have ht := gtiPrv_sound hHs L
  obtain ⟨r, h1, h2⟩ := gtiSafe_true.1 ht
  have e := Tree.Eval.det h1 hC.eval
  subst e
  have e2 := Tree.Eval.det h2 hG.eval
  simp [Tree.tt, Tree.ff] at e2

/-- **The clone's safety is true**: it refuses the bad successor and answers `d`. -/
theorem gtiObst_true {G d C y a : Tree} {Hs : List Tree} {k : Nat} (hHs : gtiAll P Hs)
    (hd : Tree.Eval G d Tree.tt) (hC : Tree.Eval C y a) (hG : Tree.Eval G a Tree.ff) :
    gpwTrue P.Ax (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) := by
  have hno : ¬ gtiPrv P Hs k (gtiSafe G C y) := by
    intro hp
    obtain ⟨r, h1, h2⟩ := gtiSafe_true.1 (gtiPrv_sound hHs hp)
    have e := Tree.Eval.det h1 hC
    subst e
    have e2 := Tree.Eval.det h2 hG
    simp [Tree.tt, Tree.ff] at e2
  have hA : Tree.Eval (gtiAg P G d Hs k) (.fork C y) d := gtiAg_ref (z := .fork C y) hno
  exact gtiSafe_true.2 ⟨d, hA, hd⟩

/-- **And provable at some cost** (by running the clone, failed search included):
the obstacle is about cost, not truth. -/
theorem gtiObst_provable {G d C y a : Tree} {Hs : List Tree} {k : Nat} (hHs : gtiAll P Hs)
    (hd : Tree.Eval G d Tree.tt) (hC : Tree.Eval C y a) (hG : Tree.Eval G a Tree.ff) :
    ∃ m, gtiPrv P Hs m (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) := by
  have ht := gtiEv_true.1 (gtiObst_true (k := k) (Hs := Hs) hHs hd hC hG)
  obtain ⟨n, hn⟩ := ht.cost
  exact ⟨_, gtiWW Hs _ _ (gpwPrv_run hn)⟩

/-- **A same-level parent with budget `K` does not license the clone**: it
answers `d` on `△ A (△ C y)`, when `K` is below about half the clone's budget. -/
theorem gtiObst_refuse {G d C y a : Tree} {Hs : List Tree} {k K n1 n2 : Nat}
    (hHs : gtiAll P Hs) (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hk : 2 * (K + gtiObC P G d C y a Hs k n1 n2) + 1700 * (gtiWrap Hs (gtiSafe G C y)).size
      + 1800 * gpwB k + 3192000 ≤ k) :
    Tree.Eval (gtiAg P G d Hs K) (.fork (gtiAg P G d Hs k) (.fork C y)) d :=
  gtiAg_ref (z := .fork (gtiAg P G d Hs k) (.fork C y)) (gtiObst hHs hC hG hk)

end Gat
end TreeCalculus
