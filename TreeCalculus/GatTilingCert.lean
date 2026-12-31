/-
# Tiling agents: what the system proves about an agent's run, without running its search

The tiling agent `gtiAg G d Hs k` of `GatTilingAgent` runs the search tree on
a query and then either adopts its successor or answers `d`. A predecessor
that wants to license it has to prove, inside the system, what it does; the
search itself is doubly exponential in `k` and is never run in these proofs.
As for FairBot (`gpbFB_defC`), the system reads the agent's code: the four S
steps of the agent's run are assembled by the S rule R2 under a hypothesis
(`gtiSH`, `gpbSH` for any scheme), the cheap sub-runs are proved by running them, and the search's
answer is taken as a hypothesis.

**The agent's run under a hypothesis** (`gtiAgH_tt`, `gtiAgH_ff`). For any
sentence `H`:

* from `H ⇒ search(query) ⇓ tt` and `H ⇒ B x ⇓ r`, the system proves
  `H ⇒ gtiAg … (△ B x) ⇓ r`;
* from `H ⇒ search(query) ⇓ ff` it proves `H ⇒ gtiAg … (△ B x) ⇓ d`;

at the cost of the premises plus `100`–`400` times the sizes of the agent, the
query, `B`, `x`, `r` and `H`, plus a constant (`2 · 10⁵`). Composing with the
safety test (`gtiCompH`) turns a run into a safety claim
`H ⇒ (G ∘ A) z ⇓ g`. With R1 (`□ₖ φ ⇒ search ⇓ tt`) the first gives the
agent's adoption from a box; with R3 (`(□ₖ φ ⇒ ⊥) ⇒ search ⇓ ff`) the second
gives its refusal from an unprovability claim.

**Moving proofs between levels.** A level `Hs` proves `ψ` when `S₁` proves
`Hs ⇒ ψ`. Weakening into a level (`gtiWW`, cost `gtiWc Hs ψ ≤ |Hs| (|Hs ⇒ ψ| + 5)`,
`gtiWc_le`), exchange of premises (`gtiExch`), prefixing (`gtiPre`), and the
lifting of an implication under the hypotheses of a level, itself under a
hypothesis (`gtiWLH`: from `H ⇒ (X ⇒ Y)`, `H ⇒ ((Hs ⇒ X) ⇒ (Hs ⇒ Y))`, cost
`gtiLc`), closed (`gtiWL`).

**Refuting a box** (`gtiBoxRefl`). From a proof of `A ⇒ B` of cost `M`, if
`M + j + 5 ≤ K`, the system proves `(□_K B ⇒ ⊥) ⇒ (□_j A ⇒ ⊥)` at cost
`M + 30 (|A| + |B|) + 60 B K + 2000`, by necessitation, distribution,
monotonicity and suffixing (the argument of `gpbRefute`, for any `A`, `B`).
With `B` the level's `⊥`, its premise is the level's bounded consistency.

* `gtiTop`, `gtiTop_prv`, `gtiRunH`, `gtiSH`   runs and the S step under a hypothesis, any scheme
* `gtiAgH`, **`gtiAgH_tt`**, **`gtiAgH_ff`**, **`gtiCompH`**   runs of the agent, under a hypothesis
* `gtiWc`, **`gtiWW`**, `gtiWc_le`, `gtiExch`, `gtiPre`, `gtiLc`, **`gtiWLH`**, `gtiWL`   levels
* **`gtiBoxRefl`**   refuting a box from a bounded consistency hypothesis

Not proved here. The cost bounds are upper bounds checked by `omega`, with
round coefficients, not exact costs. All proofs are trees of the scheme's system
`gpwPrv P.Ax`; nothing here uses a level's hypotheses, which only enter
through `gtiWW`. The agent's run is reasoned about only on inputs of the form
`△ B x`.
-/
import TreeCalculus.GatTilingAgent

namespace TreeCalculus
namespace Gat

variable {P : GtiSch}

/-- `⊥ ⇒ ⊥`, a hypothesis that costs nothing to discharge. -/
def gtiTop : Tree := gpwImp .leaf .leaf

theorem gtiTop_prv : gpwPrv P.Ax 40 gtiTop :=
  gpwPrv_mono (by simp [Tree.size]) (gpbId P.Ax .leaf)

/-- A run, under a hypothesis (`gpbRunH`, for any scheme). -/
theorem gtiRunH {f x v : Tree} {n : Nat} (H : Tree) (h : Tree.EvalC f x v n) :
    gpwPrv P.Ax (n + 2 * f.size + 2 * x.size + v.size + H.size + 21) (gpwImp H (gpwEv f x v)) := by
  have h1 := gpbW_prv H (gpwPrv_run (Ax := P.Ax) h)
  refine gpwPrv_mono ?_ h1
  simp only [gpwEv, Tree.size]
  omega

/-- The S step under a hypothesis (`gpbSH`, for any scheme). -/
theorem gtiSH {H x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gpwPrv P.Ax a (gpwImp H (gpwEv x z xz)))
    (h2 : gpwPrv P.Ax b (gpwImp H (gpwEv y z yz)))
    (h3 : gpwPrv P.Ax c (gpwImp H (gpwEv xz yz r))) :
    gpwPrv P.Ax (a + b + c + 4 * H.size
        + 12 * (x.size + y.size + z.size + xz.size + yz.size + r.size) + 41000)
      (gpwImp H (gpwEv (.fork (.stem x) y) z r)) := by
  have w := gpbW_prv H (P.r2 x y z xz yz r)
  have c1 := gpbCMP w h1
  have c2 := gpbCMP c1 h2
  have c3 := gpbCMP c2 h3
  refine gpwPrv_mono ?_ c3
  simp only [gfbR2, gpwImp, gpwEv, Tree.size]
  omega

/-! ## The agent's run, under a hypothesis -/

/-- The four S steps of the agent's run on `△ B x`, assembled under `H`, for
a search answer `b` taken from the premise `P1`. -/
theorem gtiAgH {H G d B x b Tb sel r : Tree} {Hs : List Tree} {k a c n1 n2 : Nat}
    (hT : Tree.EvalC (gtiSel d) b Tb n1) (hn1 : n1 ≤ 2) (hb : b.size ≤ 2)
    (hS : Tree.EvalC Tb B sel n2) (hn2 : n2 ≤ 4) (hTb : Tb.size ≤ sel.size + 5)
    (P1 : gpwPrv P.Ax a (gpwImp H (gpwEv gpwSearchT (gtiQuery P G Hs k B x) b)))
    (P2 : gpwPrv P.Ax c (gpwImp H (gpwEv sel x r))) :
    gpwPrv P.Ax (a + c + 100 * ((gtiAg P G d Hs k).size + (gtiQuery P G Hs k B x).size + B.size
        + x.size + r.size + sel.size + H.size) + 200000)
      (gpwImp H (gpwEv (gtiAg P G d Hs k) (.fork B x) r)) := by
  have e1 := gtiRunH (P := P) H (Tree.EvalC.k gpwSearchT (.fork B x))
  have e2 := gtiRunH (P := P) H (gtiQ_run2 P G Hs k B x)
  have s1 := gtiSH e1 e2 P1
  have f1 := gtiRunH (P := P) H (Tree.EvalC.k (gtiSel d) (.fork B x))
  have f3 := gtiRunH (P := P) H hT
  have s2 := gtiSH f1 s1 f3
  have g2 := gtiRunH (P := P) H (gfbFst_run (.fork B x))
  have g3 := gtiRunH (P := P) H hS
  have s3 := gtiSH s2 g2 g3
  have h2 := gtiRunH (P := P) H (gfbSnd_run (.fork B x))
  have s4 := gtiSH s3 h2 P2
  have hA := gtiAg_size P G d Hs k
  have hQ := gtiQuery_size P G Hs k B x
  have hL := gtiWrap_size Hs (gtiSafe G B x)
  refine gpwPrv_mono ?_ s4
  simp only [gfbFstC, gfbSndC, gfbFst, gfbSnd, gtiSel, gtiI, Tree.size] at hA ⊢
  omega

/-- **Adoption, inside the system**: `H ⇒ search ⇓ tt` and `H ⇒ B x ⇓ r` give
`H ⇒ A (△ B x) ⇓ r`. -/
theorem gtiAgH_tt {H G d B x r : Tree} {Hs : List Tree} {k a c : Nat}
    (P1 : gpwPrv P.Ax a (gpwImp H (gpwEv gpwSearchT (gtiQuery P G Hs k B x) Tree.tt)))
    (P2 : gpwPrv P.Ax c (gpwImp H (gpwEv B x r))) :
    gpwPrv P.Ax (a + c + 200 * ((gtiAg P G d Hs k).size + (gtiQuery P G Hs k B x).size + B.size
        + x.size + r.size + H.size) + 200000)
      (gpwImp H (gpwEv (gtiAg P G d Hs k) (.fork B x) r)) := by
  have h := gtiAgH (d := d) (gtiSel_tt d) (by omega) (by simp [Tree.tt, Tree.size]) (gtiI_run B)
    (by omega) (by simp only [gtiI, Tree.size]; omega) P1 P2
  exact gpwPrv_mono (by omega) h

/-- **Refusal, inside the system**: `H ⇒ search ⇓ ff` gives `H ⇒ A (△ B x) ⇓ d`. -/
theorem gtiAgH_ff {H G d B x : Tree} {Hs : List Tree} {k a : Nat}
    (P1 : gpwPrv P.Ax a (gpwImp H (gpwEv gpwSearchT (gtiQuery P G Hs k B x) Tree.ff))) :
    gpwPrv P.Ax (a + 400 * ((gtiAg P G d Hs k).size + (gtiQuery P G Hs k B x).size + B.size
        + x.size + H.size) + 210000)
      (gpwImp H (gpwEv (gtiAg P G d Hs k) (.fork B x) d)) := by
  have P2 := gtiRunH (P := P) H (Tree.EvalC.k d x)
  have h := gtiAgH (G := G) (Hs := Hs) (k := k) (gtiSel_ff d) (by omega)
    (by simp [Tree.ff, Tree.size]) (Tree.EvalC.k (.fork .leaf d) B) (by omega)
    (by simp only [Tree.size]; omega) P1 P2
  have hA := gtiAg_size P G d Hs k
  refine gpwPrv_mono ?_ h
  simp only [Tree.size]
  omega

/-- **Composing with the safety test**: from `H ⇒ A z ⇓ r` and a run `G r ⇓ g`,
`H ⇒ (G ∘ A) z ⇓ g`. -/
theorem gtiCompH {H G A z r g : Tree} {a n : Nat}
    (hP : gpwPrv P.Ax a (gpwImp H (gpwEv A z r))) (hG : Tree.EvalC G r g n) :
    gpwPrv P.Ax (a + n + 30 * (G.size + A.size + z.size + r.size + g.size + H.size) + 41100)
      (gpwImp H (gpwEv (gfbComp G A) z g)) := by
  have h1 := gtiRunH (P := P) H (Tree.EvalC.k G z)
  have h3 := gtiRunH (P := P) H hG
  have s := gtiSH h1 hP h3
  refine gpwPrv_mono ?_ s
  simp only [Tree.size]
  omega

/-! ## Moving proofs between levels -/

/-- The cost of weakening into a level. -/
def gtiWc : List Tree → Tree → Nat
  | [], _ => 0
  | H :: Hs, ψ => gtiWc Hs ψ + (gtiWrap (H :: Hs) ψ).size + 5

/-- **Weakening into a level**: a proof of `ψ` gives a proof of `Hs ⇒ ψ`. -/
theorem gtiWW : ∀ (Hs : List Tree) (a : Nat) (ψ : Tree), gpwPrv P.Ax a ψ →
    gpwPrv P.Ax (a + gtiWc Hs ψ) (gtiWrap Hs ψ)
  | [], _, _, h => gpwPrv_mono (by simp [gtiWc]) h
  | H :: Hs, a, ψ, h => by
    have h2 := gpbW_prv H (gtiWW Hs a ψ h)
    refine gpwPrv_mono ?_ h2
    simp only [gtiWc, gtiWrap, gpwImp, Tree.size]
    omega

theorem gtiWc_le : ∀ (Hs : List Tree) (ψ : Tree),
    gtiWc Hs ψ ≤ Hs.length * ((gtiWrap Hs ψ).size + 5)
  | [], _ => by simp [gtiWc]
  | H :: Hs, ψ => by
    have ih := gtiWc_le Hs ψ
    have hw : (gtiWrap Hs ψ).size ≤ (gtiWrap (H :: Hs) ψ).size := by
      simp only [gtiWrap, gpwImp, Tree.size]; omega
    have hm := Nat.mul_le_mul_left Hs.length (Nat.add_le_add_right hw 5)
    simp only [gtiWc, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Exchange**: from `A ⇒ (B ⇒ C)`, `B ⇒ (A ⇒ C)`. -/
theorem gtiExch {a : Nat} {A B C : Tree} (h : gpwPrv P.Ax a (gpwImp A (gpwImp B C))) :
    gpwPrv P.Ax (a + 20 * (A.size + B.size + C.size) + 100) (gpwImp B (gpwImp A C)) := by
  have s := gpwPrv_mp (gpwPrv_S P.Ax A B C) h
  have k := gpwPrv_K P.Ax B A
  have t := gpbSyl k s
  refine gpwPrv_mono ?_ t
  simp only [gpwImp, Tree.size]
  omega

/-- **Prefixing**, a closed schema: `(U ⇒ V) ⇒ ((C ⇒ U) ⇒ (C ⇒ V))`. -/
theorem gtiPre (U V C : Tree) :
    gpwPrv P.Ax (8 * (U.size + V.size + C.size) + 80)
      (gpwImp (gpwImp U V) (gpwImp (gpwImp C U) (gpwImp C V))) := by
  have k := gpwPrv_K P.Ax (gpwImp U V) C
  have s := gpwPrv_S P.Ax C U V
  have t := gpbSyl k s
  refine gpwPrv_mono ?_ t
  simp only [gpwImp, Tree.size]
  omega

/-- The cost of lifting an implication under a level's hypotheses. -/
def gtiLc (H X Y : Tree) : List Tree → Nat
  | [] => 0
  | C :: Hs => gtiLc H X Y Hs + 12 * ((gtiWrap Hs X).size + (gtiWrap Hs Y).size + C.size)
      + 2 * H.size + 130

/-- **Lifting under a level, under a hypothesis**: from `H ⇒ (X ⇒ Y)`,
`H ⇒ ((Hs ⇒ X) ⇒ (Hs ⇒ Y))`. -/
theorem gtiWLH (H X Y : Tree) : ∀ (Hs : List Tree) (a : Nat),
    gpwPrv P.Ax a (gpwImp H (gpwImp X Y)) →
    gpwPrv P.Ax (a + gtiLc H X Y Hs) (gpwImp H (gpwImp (gtiWrap Hs X) (gtiWrap Hs Y)))
  | [], _, h => gpwPrv_mono (by simp [gtiLc]) h
  | C :: Hs, a, h => by
    have ih := gtiWLH H X Y Hs a h
    have p := gtiPre (P := P) (gtiWrap Hs X) (gtiWrap Hs Y) C
    have t := gpbSyl ih p
    refine gpwPrv_mono ?_ t
    simp only [gtiLc, gpwImp, Tree.size]
    omega

/-- **Lifting under a level**, closed: from `X ⇒ Y`, `(Hs ⇒ X) ⇒ (Hs ⇒ Y)`. -/
theorem gtiWL (X Y : Tree) (Hs : List Tree) {a : Nat} (h : gpwPrv P.Ax a (gpwImp X Y)) :
    gpwPrv P.Ax (a + gtiLc gtiTop X Y Hs + 2 * (X.size + Y.size) + 100)
      (gpwImp (gtiWrap Hs X) (gtiWrap Hs Y)) := by
  have w := gpbW_prv gtiTop h
  have l := gtiWLH gtiTop X Y Hs _ w
  have m := gpwPrv_mp l gtiTop_prv
  refine gpwPrv_mono ?_ m
  simp only [gtiTop, gpwImp, Tree.size]
  omega

/-! ## Refuting a box -/

/-- **Refuting a box from bounded consistency**: from `A ⇒ B` at cost `M`,
`(□_K B ⇒ ⊥) ⇒ (□_j A ⇒ ⊥)`, once `M + j + 5 ≤ K`. -/
theorem gtiBoxRefl {A B : Tree} {M j K : Nat} (h : gpwPrv P.Ax M (gpwImp A B))
    (hK : M + j + 5 ≤ K) :
    gpwPrv P.Ax (M + 30 * (A.size + B.size) + 60 * gpwB K + 2000)
      (gpwImp (gpwImp (gpwBx K B) .leaf) (gpwImp (gpwBx j A) .leaf)) := by
  have p2 := gpwPrv_nec h (Nat.le_refl M)
  have p3 := gpwPrv_dist P.Ax M j A B
  have p4 := gpwPrv_mp p3 p2
  have p5 := gpwPrv_mono_box P.Ax (a := M + j + 5) (b := K) B hK
  have p6 := gpbSyl p4 p5
  have p7 := gpbSuf .leaf p6
  have b1 := gpwN_size M
  have b2 := gpwN_size j
  have b3 := gpwN_size (M + j + 5)
  have b4 := gpwN_size K
  have c1 := gpwB_mono (show M ≤ K by omega)
  have c2 := gpwB_mono (show j ≤ K by omega)
  have c3 := gpwB_mono (show M + j + 5 ≤ K by omega)
  refine gpwPrv_mono ?_ p7
  simp only [gpwBx, gpwQ, gpwBox, Tree.size]
  omega

end Gat
end TreeCalculus
