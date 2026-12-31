/-
# Tiling up a tower of bounded consistency: level `i + 1` licenses level-`i` agents

The positive side, in the form of the towers `T, T + Con(T), …` of Yudkowsky
and Herreshoff (and the `PA + n` of Fallenstein and Soares), made bounded.
Over any scheme (`S₁`, or `S₁⁺`), level `0` is `[]` and level `i + 1` adds the bounded consistency of
level `i` at a grade `K i`:

  `gtiCon Hs K = □_K (Hs ⇒ ⊥) ⇒ ⊥`,   `gtiTw K (i + 1) = gtiTw K i ++ [gtiCon (gtiTw K i) (K i)]`,

so a level-`(i+1)` proof of `ψ` is a level-`i` proof of `Con_i ⇒ ψ`
(`gtiTw_succ`), and over `S₁` level `1` is round 11's `S₂ = S₁ + Con_K` (`gtiTw_one`).
Every level is sound (`gtiTw_all`): `Con_i` is true because level `i` is
sound (`gtiCon_true`), by induction on `i`, a Lean metatheorem.

**Refusals are certified one level up** (`gtiLicRef`). Let `A` be the agent
at any level `Hs` with budget `j`, handed `△ B x` where `B x ⇓ a` and
`G a ⇓ ff` (explicit runs). The level `Hs ++ [gtiCon Hs K]` proves "`A` is
safe on `△ B x`" (it refuses and answers `d`, which is in `G`) at the explicit
cost `gtiLRc …`, once `K` exceeds `j` plus the cost `gtiRM` of refuting `B`'s
action under `Hs`. Inside the system: the run of `G ∘ B` refutes the safety
claim (R4), lifting puts the refutation under `Hs`, consistency of `Hs` at
grade `K` turns it into `□_j (Hs ⇒ φ) ⇒ ⊥` (`gtiRefute`, by `gtiBoxRefl`),
converse search reflection (R3) gives the search's `ff`, and the agent's run
under the hypothesis gives `d` (`gtiAgH_ff`). By `GatTilingObst` the level
`Hs` itself cannot do this at cost below about `j/2`: the extra level is what
pays for the refusal.

**Adoptions are certified at any level** (`gtiLicAcc`): if `B x ⇓ a`,
`G a ⇓ tt` and the child's proof of `B`'s safety fits its budget `j`, every
level proves "`A` is safe on `△ B x`" at a cost about `j` plus sizes
(`gtiLAc`): the parent reproduces the child's proof, boxes it (necessitation)
and reads the search's `tt` off the box (R1). No reflection is needed.

**Licensing, as behaviour** (`gtiTw_lic`). For the tower, the agent at level
`i + 1` with budget `k ≥ gtiLRc …` adopts the level-`i` agent on
`△ A (△ B x)`, and the whole chain answers `d` (`gtiTw_lic_run`), which is
safe.

* `gtiCon`, `gtiWrap_append`, `gtiCon_true`, `gtiAll_append`
* `gtiTw`, **`gtiTw_all`**, `gtiTw_succ`, **`gtiTw_one`**   the tower and its soundness
* `gtiRM`, **`gtiRefute`**, `gtiCRc`, **`gtiCRRef`**   refusals under consistency, inside the system
* `gtiLRc`, **`gtiLicRef`**, `gtiLAc`, **`gtiLicAcc`**   the two licences
* **`gtiTw_lic`**, **`gtiTw_lic_run`**   level `i + 1` adopts level `i`; the chain's answer

Not proved here. A refusal is certified only for a proposal whose action is
refuted by a run (`G a ⇓ ff`); a child that refuses a *good* proposal because
its proof does not fit its budget is not covered (that refusal is a claim
that no proof of cost at most `j` exists, which consistency does not give).
`GatTilingTightRefusal` now certifies particular true-proposal refusals by
deriving unprovability from the obstacle and pricing the exhaustive search;
it does not supply a cheap general licence for good proposals.
Safety is for the given input. Soundness holds for arbitrary grades `K i`;
licensing imposes local inequalities (each `Con_i` must exceed the refutation
cost of the level below plus the child's budget); the sizes of the levels grow with `i` (each `Con_i`
contains all lower ones), and no closed form for them is given. Chains
longer than one hop are built in `GatTilingChain` only within one level
(level `[]`); multi-level tower chains and their bookkeeping are not
constructed.
-/
import TreeCalculus.GatTilingObst

namespace TreeCalculus
namespace Gat

variable {P : GtiSch}

/-! ## The tower -/

/-- **Bounded consistency of a level**: `□_K (Hs ⇒ ⊥) ⇒ ⊥`. -/
def gtiCon (Hs : List Tree) (K : Nat) : Tree := gpwImp (gpwBx K (gtiWrap Hs .leaf)) .leaf

theorem gtiWrap_append : ∀ (Hs : List Tree) (H ψ : Tree),
    gtiWrap (Hs ++ [H]) ψ = gtiWrap Hs (gpwImp H ψ)
  | [], _, _ => rfl
  | H' :: Hs, H, ψ => by
    show gpwImp H' (gtiWrap (Hs ++ [H]) ψ) = gpwImp H' (gtiWrap Hs (gpwImp H ψ))
    rw [gtiWrap_append Hs H ψ]

/-- **The consistency of a sound level is true.** -/
theorem gtiCon_true {Hs : List Tree} (hHs : gtiAll P Hs) (K : Nat) :
    gpwTrue P.Ax (gtiCon Hs K) := by
  show gpwTrue P.Ax (gpwBx K (gtiWrap Hs .leaf)) → gpwTrue P.Ax .leaf
  intro h
  have hp := gpwQ_true.1 h
  rw [gpwVal_N] at hp
  exact (gtiWrap_true Hs .leaf).1 (P.sound hp) hHs

theorem gtiAll_append {Hs : List Tree} {H : Tree} (hHs : gtiAll P Hs) (hH : gpwTrue P.Ax H) :
    gtiAll P (Hs ++ [H]) := by
  intro H' hm
  rcases List.mem_append.1 hm with h | h
  · exact hHs H' h
  · rw [List.mem_singleton.1 h]; exact hH

/-- **The tower**: level `i + 1` is level `i` plus its consistency at grade `K i`. -/
def gtiTw (K : Nat → Nat) : Nat → List Tree
  | 0 => []
  | i + 1 => gtiTw K i ++ [gtiCon (gtiTw K i) (K i)]

/-- **Every level of the tower is sound.** -/
theorem gtiTw_all (K : Nat → Nat) : ∀ i, gtiAll P (gtiTw K i)
  | 0 => by intro H h; simp [gtiTw] at h
  | i + 1 => gtiAll_append (gtiTw_all K i) (gtiCon_true (gtiTw_all K i) (K i))

theorem gtiTw_succ (K : Nat → Nat) (i n : Nat) (ψ : Tree) :
    gtiPrv P (gtiTw K (i + 1)) n ψ ↔
      gtiPrv P (gtiTw K i) n (gpwImp (gtiCon (gtiTw K i) (K i)) ψ) := by
  unfold gtiPrv
  rw [show gtiTw K (i + 1) = gtiTw K i ++ [gtiCon (gtiTw K i) (K i)] from rfl, gtiWrap_append]

/-- **Level one is round 11's `S₂ = S₁ + Con_K`.** -/
theorem gtiTw_one (K : Nat → Nat) (n : Nat) (ψ : Tree) :
    gtiPrv gtiS1 (gtiTw K 1) n ψ ↔ gpbPrv2 (K 0) n ψ := Iff.rfl

/-! ## Refusals, inside the system, under consistency -/

/-- The cost of refuting `f x ⇓ tt` under the level `Hs`, from a refutation of cost `m`. -/
def gtiRM (Hs : List Tree) (f x : Tree) (m : Nat) : Nat :=
  m + 7 * (f.size + x.size) + gtiLc gtiTop (gpwEv f x Tree.tt) .leaf Hs + 20200

/-- **Consistency of a level refutes the box of a refuted claim**: if
`S₁ ⊢_m f x ⇓ ff`, then `Con_K(Hs) ⇒ (□_j (Hs ⇒ f x ⇓ tt) ⇒ ⊥)`. -/
theorem gtiRefute {Hs : List Tree} {f x : Tree} {m j K : Nat}
    (hm : gpwPrv P.Ax m (gpwEv f x Tree.ff)) (hK : gtiRM Hs f x m + j + 5 ≤ K) :
    gpwPrv P.Ax (gtiRM Hs f x m + 30 * ((gtiWrap Hs (gpwEv f x Tree.tt)).size
        + (gtiWrap Hs .leaf).size) + 60 * gpwB K + 2000)
      (gpwImp (gtiCon Hs K) (gpwImp (gpwBx j (gtiWrap Hs (gpwEv f x Tree.tt))) .leaf)) := by
  have r4 := P.r4 f x .leaf
  have p1 := gpbPerm r4 hm
  have p2 := gtiWL _ _ Hs p1
  have p3 : gpwPrv P.Ax (gtiRM Hs f x m)
      (gpwImp (gtiWrap Hs (gpwEv f x Tree.tt)) (gtiWrap Hs .leaf)) := by
    refine gpwPrv_mono ?_ p2
    unfold gtiRM
    simp only [gpwEv, Tree.size, Tree.tt, Tree.ff]
    omega
  exact gtiBoxRefl p3 hK

/-- The refutation cost of `B`'s action, from its runs. -/
def gtiM0 (G B x : Tree) (nB nG : Nat) : Nat := nB + nG + 2 + (gfbComp G B).size + x.size + 8

/-- The cost of the certified refusal. -/
def gtiCRc (P : GtiSch) (G d B x : Tree) (Hs : List Tree) (j K nB nG : Nat) : Nat :=
  gtiRM Hs (gfbComp G B) x (gtiM0 G B x nB nG)
    + 1200 * ((gtiAg P G d Hs j).size + (gtiWrap Hs .leaf).size + B.size + x.size + G.size)
    + 1000 * gpwB K + 300000

/-- **The certified refusal**: `Con_K(Hs) ⇒ A (△ B x) ⇓ d`, for the level-`Hs`
agent `A` with budget `j` and a proposal whose action `G` rejects. -/
theorem gtiCRRef {G d B x a : Tree} {Hs : List Tree} {j K nB nG : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG)
    (hK : gtiRM Hs (gfbComp G B) x (gtiM0 G B x nB nG) + j + 5 ≤ K) :
    gpwPrv P.Ax (gtiCRc P G d B x Hs j K nB nG)
      (gpwImp (gtiCon Hs K) (gpwEv (gtiAg P G d Hs j) (.fork B x) d)) := by
  have r0 : Tree.EvalC (gfbComp G B) x Tree.ff (1 + nB + nG + 1) :=
    Tree.EvalC.s (Tree.EvalC.k G x) hB hG
  have hm : gpwPrv P.Ax (gtiM0 G B x nB nG) (gpwEv (gfbComp G B) x Tree.ff) :=
    gpwPrv_mono (by unfold gtiM0; omega) (gpwPrv_run r0)
  have R := gtiRefute (j := j) hm hK
  have R3 : gpwPrv P.Ax _ (gpwImp (gpwImp (gpwBx j (gtiWrap Hs (gtiSafe G B x))) .leaf)
      (gpwEv gpwSearchT (gtiQuery P G Hs j B x) Tree.ff)) :=
    P.r3 (gpwN j) (gtiWrap Hs (gtiSafe G B x))
  have s := gpbSyl R R3
  have t := gtiAgH_ff (d := d) s
  have hA := gtiAg_size P G d Hs j
  have hQs := gtiQ_size_ge P G Hs j
  have hq := gtiQuery_size P G Hs j B x
  have hW := gtiWrap_size_eq Hs (gtiSafe G B x)
  have b1 := gpwN_size K
  refine gpwPrv_mono ?_ t
  unfold gtiCRc
  simp only [gtiCon, gtiSafe, gfbComp, gpwBx, gpwQ, gpwBox, gpwImp, gpwEv, Tree.size, Tree.tt,
    Tree.ff] at hW hq ⊢
  omega

/-- The cost of the licence for a refusal. -/
def gtiLRc (P : GtiSch) (G d B x : Tree) (Hs : List Tree) (j K nB nG nd : Nat) : Nat :=
  gtiWc Hs (gpwImp (gtiCon Hs K) (gtiSafe G (gtiAg P G d Hs j) (.fork B x)))
    + gtiCRc P G d B x Hs j K nB nG + nd
    + 100 * ((gtiAg P G d Hs j).size + (gtiWrap Hs .leaf).size + B.size + x.size + G.size + d.size)
    + 100 * gpwB K + 50000

/-- **Level `Hs + Con_K(Hs)` licenses the level-`Hs` agent facing a bad
proposal**: it proves that the agent is safe on `△ B x` (the agent refuses). -/
theorem gtiLicRef {G d B x a : Tree} {Hs : List Tree} {j K nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd)
    (hK : gtiRM Hs (gfbComp G B) x (gtiM0 G B x nB nG) + j + 5 ≤ K) :
    gtiPrv P (Hs ++ [gtiCon Hs K]) (gtiLRc P G d B x Hs j K nB nG nd)
      (gtiSafe G (gtiAg P G d Hs j) (.fork B x)) := by
  have t := gtiCRRef (P := P) (d := d) hB hG hK
  have u := gtiCompH t hd
  have w := gtiWW Hs _ _ u
  have hA := gtiAg_size P G d Hs j
  have b1 := gpwN_size K
  unfold gtiPrv
  rw [gtiWrap_append]
  refine gpwPrv_mono ?_ w
  unfold gtiLRc
  simp only [gtiCon, gtiSafe, gfbComp, gpwBx, gpwQ, gpwBox, gpwImp, gpwEv, Tree.size, Tree.tt]
  omega

/-! ## Adoptions, at any level -/

/-- The cost of the licence for an adoption. -/
def gtiLAc (P : GtiSch) (G d B x a : Tree) (Hs Hp : List Tree) (j nB nG : Nat) : Nat :=
  gtiWc Hp (gtiSafe G (gtiAg P G d Hs j) (.fork B x)) + j + nB + nG
    + 1500 * ((gtiAg P G d Hs j).size + (gtiWrap Hs .leaf).size + B.size + x.size + G.size + a.size)
    + 20 * gpwB j + 300000

/-- **Any level licenses an agent that adopts a good proposal within its
budget**, by reproducing the agent's proof and reading the search's answer off
its box (R1). -/
theorem gtiLicAcc {G d B x a : Tree} {Hs Hp : List Tree} {j nB nG : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.tt nG)
    (hj : gtiM0 G B x nB nG + gtiWc Hs (gtiSafe G B x) ≤ j) :
    gtiPrv P Hp (gtiLAc P G d B x a Hs Hp j nB nG) (gtiSafe G (gtiAg P G d Hs j) (.fork B x)) := by
  have r0 : Tree.EvalC (gfbComp G B) x Tree.tt (1 + nB + nG + 1) :=
    Tree.EvalC.s (Tree.EvalC.k G x) hB hG
  have p : gpwPrv P.Ax (gtiM0 G B x nB nG) (gtiSafe G B x) :=
    gpwPrv_mono (by unfold gtiM0; omega) (gpwPrv_run r0)
  have pw := gtiWW Hs _ _ p
  have n := gpwPrv_nec pw hj
  have r1 : gpwPrv P.Ax _ (gpwImp (gpwBx j (gtiWrap Hs (gtiSafe G B x)))
      (gpwEv gpwSearchT (gtiQuery P G Hs j B x) Tree.tt)) :=
    P.r1 (gpwN j) (gtiWrap Hs (gtiSafe G B x))
  have st := gpwPrv_mp r1 n
  have P1 := gpbW_prv gtiTop st
  have P2 := gtiRunH (P := P) gtiTop hB
  have t := gtiAgH_tt (d := d) P1 P2
  have u := gtiCompH t hG
  have e := gpwPrv_mp u gtiTop_prv
  have w := gtiWW Hp _ _ e
  have hA := gtiAg_size P G d Hs j
  have hQs := gtiQ_size_ge P G Hs j
  have hq := gtiQuery_size P G Hs j B x
  have hW := gtiWrap_size_eq Hs (gtiSafe G B x)
  have b2 := gpwN_size j
  refine gpwPrv_mono ?_ w
  unfold gtiLAc
  simp only [gtiTop, gtiSafe, gfbComp, gpwImp, gpwEv, Tree.size, Tree.tt] at hW hq hj ⊢
  omega

/-! ## The tower licenses down -/

/-- **Level `i + 1` adopts the level-`i` agent** facing a bad proposal, once its
budget covers the licence: on `△ A (△ B x)` it answers what `A` answers. -/
theorem gtiTw_lic {G d B x a : Tree} (K : Nat → Nat) (i : Nat) {j k nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd)
    (hK : gtiRM (gtiTw K i) (gfbComp G B) x (gtiM0 G B x nB nG) + j + 5 ≤ K i)
    (hk : gtiLRc P G d B x (gtiTw K i) j (K i) nB nG nd ≤ k) :
    gtiPrv P (gtiTw K (i + 1)) k (gtiSafe G (gtiAg P G d (gtiTw K i) j) (.fork B x)) :=
  gtiPrv_mono hk (gtiLicRef hB hG hd hK)

/-- **The two-agent chain answers `d`**: the level-`(i+1)` agent adopts the
level-`i` agent, which refuses `B`. Both answers are in `G`. -/
theorem gtiTw_lic_run {G d B x a : Tree} (K : Nat → Nat) (i : Nat) {j k nB nG nd : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd)
    (hK : gtiRM (gtiTw K i) (gfbComp G B) x (gtiM0 G B x nB nG) + j + 5 ≤ K i)
    (hk : gtiLRc P G d B x (gtiTw K i) j (K i) nB nG nd ≤ k) :
    Tree.Eval (gtiAg P G d (gtiTw K (i + 1)) k) (.fork (gtiAg P G d (gtiTw K i) j) (.fork B x)) d := by
  have hno : ¬ gtiPrv P (gtiTw K i) j (gtiSafe G B x) := by
    intro hp
    obtain ⟨r, h1, h2⟩ := gtiSafe_true.1 (gtiPrv_sound (gtiTw_all K i) hp)
    have e := Tree.Eval.det h1 hB.eval
    subst e
    have e2 := Tree.Eval.det h2 hG.eval
    simp [Tree.tt, Tree.ff] at e2
  have hA : Tree.Eval (gtiAg P G d (gtiTw K i) j) (.fork B x) d := gtiAg_ref (z := .fork B x) hno
  exact gtiAg_acc2 (gtiTw_lic K i hB hG hd hK hk) hA

end Gat
end TreeCalculus
