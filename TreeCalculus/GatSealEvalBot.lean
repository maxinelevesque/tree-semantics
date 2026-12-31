/-
# FairBot's defining fact from one sealed run and search reflection

`GatFairBot` proves FairBot's defining fact inside the sized system
(`gfbDef`), with two rules emitted by the axiom-scheme tree `gfbAx`: search
reflection R1, and the S step R2, used once, with two runs (`△ △ S` and the
query builder `Q` on the opponent) proved by the rule `run`. Here the S step,
the two runs and their assembly are replaced by **one** instance of the
generic rule `sev` of `GatSealEvalSys`: a sealed run of FairBot's own code on
an unknown opponent.

**FairBot on an unknown opponent.** FairBot is `gfbFOf S A k = △ (△ (△ △ S)) Q`.
In the template `△ (△ (△ △ v₀)) Q` (`gsvFBT`), the search is the variable `v₀`
and `Q` is written out. Run on the unknown opponent `v₁`, the sealed run
(`gsvFB_run`) takes the S step, discards by K, runs `Q` on `v₁` symbolically
(`gsvQ_run`: a fixed point `S W (K W)` whose `W` is a closure built by
bracket abstraction, so the run goes through the sealed abstraction lemmas
`gsvLam_cost`, `gsvAbs_ev`, `gsvMkF_ev`; `v₁` is only built into the query,
never inspected), and then calls `v₀` on the query, naming its answer `tt`.
It has count `gfbNQ S A k + 2` (at most 222) and one call. The run does not
depend on the opponent: for fixed `S`, `A` and `k` (the template embeds the
search tree through the query builder), one sealed run stands for every
opponent, in the branch where the search answers `tt` (the call names its
answer `tt`).

**In Lean** (`gsvFB_fill`, by `GsvEval.fill`): for every opponent `Y`, if the
search answers `tt` on FairBot's query in `m` steps, FairBot answers `tt` to `Y`
in `gfbNQ S A k + 2 + m` steps.

**In the variant system** (`gsvFB_prv`): for every `Ax, S, A, k, Y`, the
variant proves `S q ⇓ tt ⇒ (gfbFOf S A k) Y ⇓ tt` (with `q` FairBot's query on
`Y`) at cost `2|Q| + |S| + |Y| + 259`, by the one node `sev`.

**The defining fact** (`gsvDef`): for every `k` and opponent `Y`,

  `gsvPrv gfbAx (12 |gfbF k| + 8 |Y| + 1000) (□ₖ (Y (gfbF k) ⇓ tt) ⇒ (gfbF k) Y ⇓ tt)`,

from search reflection R1 (an instance of `gfbAx`, through `orig`), the one
`sev` node, and hypothetical syllogism (the K and S axioms and modus ponens).
R2 and `run` are not used. The sentence is the one of `gfbDef`, proved there
at cost `16 |gfbF k| + 12 |Y| + 3600`; by `gsvSound` it is true.

* `gsvAbs_ev`, `gsvStemE_ev`, `gsvMkF_ev`   sealed evaluation of FairBot's building blocks
* `gsvQry`, `gsvBF_ev`, **`gsvQ_run`**     the query builder on an unknown opponent
* `gsvFBT`, `gsvFBCall`, **`gsvFB_run`**   **FairBot on an unknown opponent and an unknown search**
* `gsvFB_fill`, `gsvFB_concl`, **`gsvFB_prv`**
* **`gsvDef`**, `gsvDef_true`             **the defining fact from `sev` and search reflection**

Not proved here. Search reflection is still an axiom of the system (an output of
`gfbAx`, used through `orig`); it is not an instance of `sev`. The variant's boxes read the
sized system's provability, which is what FairBot searches, so the defining
fact here is the same sentence as `gfbDef`; but a proof that uses `sev` is not
a proof of the sized system and cannot be boxed, so the games of
`GatFairBotGames`, which apply bounded Löb to the defining fact, are not
redone in the variant. Only the branch where the search answers `tt` is
reasoned about. The cost bound is what the proof gives, not optimal.
-/
import TreeCalculus.GatSealEvalSys

namespace TreeCalculus
namespace Gat

/-! ## FairBot's building blocks, sealed -/

section
variable {V : Type}

/-- **Bracket abstraction on unknowns**: the closure of an abstraction is built
at the cost `gfbAbsCost`, with no calls. -/
theorem gsvAbs_ev (ρ : V → GsvT) : ∀ e : Tree.Expr (Option V),
    GsvEvC ρ (Tree.Expr.abs e) (gsvLam ρ e) (gfbAbsCost e) []
  | .var none => GsvEvC.const _
  | .var (some x) =>
    (GsvEvC.app (GsvEvC.const (.stem .leaf)) (GsvEvC.var x) (GsvEval.stem .leaf _)).cast
      (by simp [gfbAbsCost]) rfl
  | .const _ => GsvEvC.const _
  | .app p q =>
    (GsvEvC.app
      (GsvEvC.app (GsvEvC.const .leaf)
        (GsvEvC.app (GsvEvC.const .leaf) (gsvAbs_ev ρ p) (GsvEval.leaf _))
        (GsvEval.leaf _))
      (gsvAbs_ev ρ q) (GsvEval.stem _ _)).cast
      (by simp only [gfbAbsCost]; omega) rfl

variable {ρ : V → GsvT}

theorem gsvStemE_ev {p : Tree.Expr V} {a : GsvT} {n : Nat} {c : List GsvCall}
    (h : GsvEvC ρ p a n c) : GsvEvC ρ (gfbStemE p) (.stem a) (n + 1) c :=
  (GsvEvC.app (GsvEvC.const .leaf) h (GsvEval.leaf a)).cast (by omega) (by simp)

theorem gsvMkF_ev {p q : Tree.Expr V} {a b : GsvT} {n1 n2 : Nat} {c1 c2 : List GsvCall}
    (h1 : GsvEvC ρ p a n1 c1) (h2 : GsvEvC ρ q b n2 c2) :
    GsvEvC ρ (gpvMkF p q) (.fork a b) (n1 + n2 + 2) (c1 ++ c2) :=
  (GsvEvC.app (GsvEvC.app (GsvEvC.const Tree.leaf) h1 (GsvEval.leaf a)) h2
    (GsvEval.stem a b)).cast (by omega) (by simp)

end

/-! ## The query builder on an unknown opponent -/

/-- FairBot's query on the unknown opponent `v₁`:
`△ A (△ ⌜k⌝ ⌜v₁ (gfbFOf S A k) ⇓ tt⌝)`. -/
def gsvQry (S A : Tree) (k : Nat) : GsvT :=
  .fork (gsvOf A) (.fork (gsvOf (gpwN k))
    (.fork (.stem .leaf) (.fork (.var 1) (.fork (gsvOf (gfbFOf S A k)) (gsvOf Tree.tt)))))

/-- The environment of the query builder's body: the opponent unknown, the
self known. -/
def gsvEnvQ (S A : Tree) (k : Nat) : Option (Option Empty) → GsvT :=
  gsvExt (gsvExt (fun x => gsvOf (gfbE0 x)) (.var 1)) (gsvOf (gfbV S A k))

theorem gsvBF_ev (S A : Tree) (k : Nat) :
    GsvEvC (gsvEnvQ S A k) (gfbBF S A k) (gsvQry S A k) 17 [] := by
  have hy : GsvEvC (gsvEnvQ S A k) (.var (some none)) (.var 1) 0 [] := GsvEvC.var _
  have hw : GsvEvC (gsvEnvQ S A k) (.var none) (gsvOf (gfbV S A k)) 0 [] := GsvEvC.var _
  exact (gsvMkF_ev (GsvEvC.const A) (gsvMkF_ev (GsvEvC.const (gpwN k))
    (gsvMkF_ev (GsvEvC.const (.stem .leaf)) (gsvMkF_ev hy (gsvMkF_ev
      (gsvMkF_ev (GsvEvC.const (.stem (.fork .leaf S)))
        (gsvMkF_ev (gsvStemE_ev hw) (gsvMkF_ev (GsvEvC.const .leaf) hw)))
      (GsvEvC.const Tree.tt)))))).cast (by omega) (by simp)

/-- **The query builder, run on an unknown opponent**, builds FairBot's query
around it, at the cost `gfbNQ` of the concrete runs, with no calls. -/
theorem gsvQ_run (S A : Tree) (k : Nat) :
    GsvEval (gsvOf (gfbQ S A k)) (.var 1) (gsvQry S A k) (gfbNQ S A k) [] := by
  have hW : gsvOf (gfbV S A k)
      = gsvLam (fun x => gsvOf (gfbE0 x)) (Tree.Expr.abs (gfbBF S A k)) :=
    gsvLam_of gfbE0 _
  have h1 : GsvEval (gsvOf (gfbV S A k)) (.var 1)
      (gsvLam (gsvExt (fun x => gsvOf (gfbE0 x)) (.var 1)) (gfbBF S A k))
      (gfbAbsCost (gfbBF S A k) + Tree.Expr.overhead (Tree.Expr.abs (gfbBF S A k))) [] := by
    rw [hW]
    exact gsvLam_cost (gsvAbs_ev _ _)
  have h2 : GsvEval (gsvLam (gsvExt (fun x => gsvOf (gfbE0 x)) (.var 1)) (gfbBF S A k))
      (gsvOf (gfbV S A k)) (gsvQry S A k) (17 + Tree.Expr.overhead (gfbBF S A k)) [] :=
    gsvLam_cost (gsvBF_ev S A k)
  exact (GsvEval.s h1 (GsvEval.k _ _) h2).cast (by unfold gfbNQ; omega) rfl

/-! ## FairBot on an unknown opponent and an unknown search -/

/-- FairBot's code with its search as the variable `v₀`. -/
def gsvFBT (S A : Tree) (k : Nat) : GsvT := .fork (.stem (.fork .leaf (.var 0))) (gsvOf (gfbQ S A k))

/-- The one call: the search on the query, answering `tt`. -/
def gsvFBCall (S A : Tree) (k : Nat) : GsvCall := ⟨.var 0, gsvQry S A k, gsvOf Tree.tt⟩

/-- **FairBot, run on an unknown opponent `v₁`, with its search unknown**: one
sealed run, whose one call is the search on the query, answering `tt`. -/
theorem gsvFB_run (S A : Tree) (k : Nat) :
    GsvEval (gsvFBT S A k) (.var 1) (gsvOf Tree.tt) (gfbNQ S A k + 2) [gsvFBCall S A k] :=
  (GsvEval.s (GsvEval.k (.var 0) (.var 1)) (gsvQ_run S A k)
    (GsvEval.call 0 (gsvQry S A k) (gsvOf Tree.tt))).cast (by omega) rfl

/-- The filling of the search and the opponent. -/
def gsvFBσ (S Y : Tree) : Nat → Tree := gsvAt (gsvL [S, Y])

theorem gsvFB_fillT (S A Y : Tree) (k : Nat) : gsvFill (gsvFBσ S Y) (gsvFBT S A k) = gfbFOf S A k := by
  simp only [gsvFBT, gsvFill, gsvFill_of, gsvFBσ, gsvL, gsvAt, gfbFOf, gfbComp]

theorem gsvFB_fillQ (S A Y : Tree) (k : Nat) :
    gsvFill (gsvFBσ S Y) (gsvQry S A k) = gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt) := by
  simp only [gsvQry, gsvFill, gsvFill_of, gsvFBσ, gsvL, gsvAt, gfbQuery, gpwEv, Tree.tt]

/-- **In Lean, by the fill theorem**: for every opponent, if the search answers
`tt` on FairBot's query in `m` steps, FairBot answers `tt` in
`gfbNQ S A k + 2 + m` steps. -/
theorem gsvFB_fill (S A Y : Tree) (k : Nat) {m : Nat}
    (h : Tree.EvalC S (gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt)) Tree.tt m) :
    Tree.EvalC (gfbFOf S A k) Y Tree.tt (gfbNQ S A k + 2 + m) := by
  have hf := (gsvFB_run S A k).fill (gsvFBσ S Y) (fun _ => m) (by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    show Tree.EvalC (gsvFBσ S Y 0) (gsvFill (gsvFBσ S Y) (gsvQry S A k))
      (gsvFill (gsvFBσ S Y) (gsvOf Tree.tt)) m
    rw [gsvFB_fillQ, gsvFill_of]
    exact h)
  rw [gsvFB_fillT, gsvFill_of] at hf
  exact hf.cast (by simp)

/-- The conclusion of the generic rule for FairBot's sealed run. -/
theorem gsvFB_concl (S A Y : Tree) (k : Nat) :
    gsvSevConcl (gsvL [S, Y]) (gsvFBT S A k) (.var 1) (gsvOf Tree.tt) [gsvFBCall S A k]
      = gpwImp (gpwEv S (gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt)) Tree.tt)
          (gpwEv (gfbFOf S A k) Y Tree.tt) := by
  show gpwImp (gpwEv (gsvFill (gsvFBσ S Y) (.var 0)) (gsvFill (gsvFBσ S Y) (gsvQry S A k))
      (gsvFill (gsvFBσ S Y) (gsvOf Tree.tt)))
    (gpwEv (gsvFill (gsvFBσ S Y) (gsvFBT S A k)) (gsvFill (gsvFBσ S Y) (.var 1))
      (gsvFill (gsvFBσ S Y) (gsvOf Tree.tt))) = _
  rw [gsvFB_fillQ, gsvFB_fillT, gsvFill_of]
  rfl

/-- **In the variant, by one node of the generic rule**: the search's `tt` on
FairBot's query gives FairBot's `tt`, for every opponent. -/
theorem gsvFB_prv (Ax S A Y : Tree) (k : Nat) :
    gsvPrv Ax (2 * (gfbQ S A k).size + S.size + Y.size + 259)
      (gpwImp (gpwEv S (gfbQuery A k (gpwEv Y (gfbFOf S A k) Tree.tt)) Tree.tt)
        (gpwEv (gfbFOf S A k) Y Tree.tt)) := by
  have hs := gsvSev (Ax := Ax) (gsvFB_run S A k) (gsvL [S, Y])
  rw [gsvFB_concl] at hs
  refine ⟨_, _, hs, ?_⟩
  have hQ := gsvEnc_of_size (gfbQ S A k)
  have hN := gfbNQ_le S A k
  rw [gsvNode_size]
  simp only [gsvFBT, gsvFBCall, gsvEnc, gsvEncL, gsvL, gsvOf, List.map, List.length, Tree.size,
    gpwNum_size, Tree.tt]
  omega

/-! ## The defining fact -/

/-- **FairBot's defining fact, from one sealed run and search reflection**:
`□ₖ (Y (gfbF k) ⇓ tt) ⇒ (gfbF k) Y ⇓ tt` in the variant, at cost
`12 |gfbF k| + 8 |Y| + 1000`. The proof is R1 (an output of `gfbAx`), the one
`sev` node of `gsvFB_prv`, and hypothetical syllogism. -/
theorem gsvDef (k : Nat) (Y : Tree) :
    gsvPrv gfbAx (12 * (gfbF k).size + 8 * Y.size + 1000)
      (gpwImp (gpwBx k (gpwEv Y (gfbF k) Tree.tt)) (gpwEv (gfbF k) Y Tree.tt)) := by
  have PR1 : gsvPrv gfbAx (421 + (Tree.stem (.fork (gpwN k) (gpwEv Y (gfbF k) Tree.tt))).size + 12)
      (gpwImp (gpwBx k (gpwEv Y (gfbF k) Tree.tt))
        (gpwEv gpwSearchT (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) Tree.tt)) :=
    gsvPrv_of_gpw (gpwPrv_ax (gfbAx_R1_ap (gpwN k) (gpwEv Y (gfbF k) Tree.tt)))
  have PS : gsvPrv gfbAx (2 * (gfbQ gpwSearchT gfbAx k).size + gpwSearchT.size + Y.size + 259)
      (gpwImp (gpwEv gpwSearchT (gfbQuery gfbAx k (gpwEv Y (gfbF k) Tree.tt)) Tree.tt)
        (gpwEv (gfbF k) Y Tree.tt)) :=
    gsvFB_prv gfbAx gpwSearchT gfbAx Y k
  have P := gpwSyl (gsvProp gfbAx) PR1 PS
  simp only [gsvProp] at P
  have hF := gfbFOf_size gpwSearchT gfbAx k
  have hQ := gfbQ_size_ge gpwSearchT gfbAx k
  have hF' : (gfbF k).size = gpwSearchT.size + (gfbQ gpwSearchT gfbAx k).size + 4 := hF
  refine gsvPrv_mono ?_ P
  simp only [gfbQuery, gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt]
  omega

/-- With soundness, the defining fact is true. -/
theorem gsvDef_true (k : Nat) (Y : Tree) :
    gpwTrue gfbAx (gpwImp (gpwBx k (gpwEv Y (gfbF k) Tree.tt)) (gpwEv (gfbF k) Y Tree.tt)) :=
  gsvPrv_sound gfbAx_true (gsvDef k Y)

end Gat
end TreeCalculus
