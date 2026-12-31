/-
# Tiling agents as trees: an agent that hands control to a successor only on a proof that the successor is safe

The setting of Yudkowsky and Herreshoff's tiling agents, for closed trees and
the sized provability systems of `GatProvLobXSys`: any *scheme* `P : GtiSch`,
an axiom-scheme tree `P.Ax` for the checker whose system `gpwPrv P.Ax` is sound
and has round 11's four rules about its own searches (R1 search reflection,
R2 the S step, R3 converse search reflection, R4 determinism). Round 11's
`S₁ = gpwPrv gpbAx` is `gtiS1`; item K's `S₁⁺ = gpwPrv gbkAx` is `gtiSP`
(`GatTilingTrust`). Below, `S` is the scheme's system. An *action* is a tree; the *safe set* is
`G = {r | G r ⇓ tt}` for a fixed tree `G` (the safety test, a parameter), and
`d` is a default action with `G d ⇓ tt`.

**Systems.** A *level* is a list of sentences `Hs`; it proves `ψ` at cost `n`
when `S` proves `H₁ ⇒ … ⇒ Hₘ ⇒ ψ` at cost `n` (`gtiPrv P Hs n ψ`, with
`gtiWrap Hs ψ` the wrapped sentence). The empty level is `S`; for `S₁`, round
11's `S₂ = S₁ + Con_K` is the level `[Con_K]`. A level is sound when its
hypotheses are true (`gtiAll P Hs`), since `S` is (`gtiPrv_sound`).

**The safety claim.** For a proposed successor `B` and an input `x`, the
sentence `gtiSafe G B x = (G ∘ B) x ⇓ tt` says: `B` on `x` halts with an action
in `G`. It is one evaluation claim, so it is expressible in the system, which
has no quantifiers; this is why safety is about *the given input*. "For all
inputs" or "for all future steps" is not expressible.

**The agent** `gtiAg P G d Hs k`, a closed tree. On an input `z = △ B x` (a
proposed successor and the input to hand it), it builds the query
`△ P.Ax (△ ⌜k⌝ ⌜gtiWrap Hs (gtiSafe G B x)⌝)`, runs the search tree
`gpwSearchT` on it, and if the search answers `tt` it *adopts* `B`: it runs
`B` on `x` and answers what `B` answers; otherwise it answers `d`. The search
is not run inside any proof here; its answer is known exactly from
`gpwSearchT_tt`/`gpwSearchT_ff`. Exactly (`gtiAg_eval_iff`, on every input `z`,
with `B = fst z`, `x = snd z`):

  `Eval (gtiAg P G d Hs k) z r ↔ (gtiPrv P Hs k (gtiSafe G B x) ∧ Eval B x r) ∨ (¬ gtiPrv … ∧ r = d)`.

**Safety, one step and along chains** (`gtiAg_safe`, `gtiChain_safe`). If the
level is sound and `G d ⇓ tt`, every answer of the agent, on every input, is
in `G`: an adoption happens only on a proof, and the proof is sound. A chain
`A₀, A₁, …, Aₙ` hands control along the input
`△ A₁ (△ A₂ (… (△ B x)))` (`gtiIn`); it is *licensed* when each `Aᵢ` proves
the safety of `Aᵢ₊₁` on its input (`gtiChainOK`). Along a licensed chain every
agent adopts its successor and the head answers exactly what the last agent
answers (`gtiChain_run`), and every action ever taken by any agent of the
chain, on its own input, is in `G` (`gtiChain_safe`).

* **`GtiSch`**, `gtiS1`   schemes; round 11's `S₁`
* `gtiWrap`, `gtiPrv`, `gtiAll`, `gtiWrap_true`, **`gtiPrv_sound`**   levels and their soundness
* `gtiSafe`, `gtiQuery`, `gtiQ`, **`gtiQ_run`**, `gtiSel`, `gtiI`, `gtiAg`   the agent
* `gtiAg_of`, `gtiAg_inv`, `gtiAg_acc`, `gtiAg_acc2`, `gtiAg_ref`, **`gtiAg_eval_iff`**   its behaviour, exactly
* **`gtiAg_safe`**   every answer is safe (sound level, `G d ⇓ tt`)
* `gtiIn`, `gtiAgs`, `gtiChainOK`, **`gtiChain_run`**, **`gtiChain_safe`**   chains
* `gtiAg_size`, `gtiQ_size_ge`, `gtiQuery_size`   sizes

Not proved here. Everything in this module is a Lean metatheorem about the
trees; the theorems *of the system* (licensing, the obstacle) are in
`GatTilingCert`, `GatTilingObst` and `GatTilingTower`. Safety is for the given
input (and so for every input separately), not a universally quantified claim
of the system; the agent's successor is applied once, to the input it is
handed, so "hand-off" is one call, not a persistent agent acting over time.
The safety test `G` and the default `d` are parameters; nothing requires `G`
to be total.
-/
import TreeCalculus.GatPrudentBotSys

namespace TreeCalculus
namespace Gat

/-! ## Schemes -/

/-- **A scheme for the tiling agents**: an axiom-scheme tree for the checker
`gpwChk`, whose system is sound, with the four rules of round 11's `gpbAx`
(search reflection both ways about its own searches, the S step,
determinism) at their costs. Round 11's `S₁` is `gtiS1`; item K's `S₁⁺`
(`gbkAx`) is another. -/
structure GtiSch where
  Ax : Tree
  sound : ∀ {n : Nat} {s : Tree}, gpwPrv Ax n s → gpwTrue Ax s
  r1 : ∀ kN φ : Tree, gpwPrv Ax (kN.size + φ.size + 1015) (gfbR1 gpwSearchT Ax kN φ)
  r2 : ∀ x y z xz yz r : Tree,
    gpwPrv Ax (x.size + y.size + z.size + xz.size + yz.size + r.size + 40017) (gfbR2 x y z xz yz r)
  r3 : ∀ kN φ : Tree, gpwPrv Ax (kN.size + φ.size + 20014) (gpbR3 gpwSearchT Ax kN φ)
  r4 : ∀ f x ψ : Tree, gpwPrv Ax (f.size + x.size + ψ.size + 20016) (gpbR4 f x ψ)

/-- **Round 11's base system `S₁ = gpwPrv gpbAx`**, as a scheme. -/
def gtiS1 : GtiSch where
  Ax := gpbAx
  sound := fun h => gpwSound_prv gpbAx_true h
  r1 := gpbAx_R1
  r2 := gpbAx_R2
  r3 := gpbAx_R3
  r4 := gpbAx_R4

variable {P : GtiSch}

/-! ## Levels: `S₁` under a list of hypotheses -/

/-- `H₁ ⇒ … ⇒ Hₘ ⇒ ψ`. -/
def gtiWrap : List Tree → Tree → Tree
  | [], ψ => ψ
  | H :: Hs, ψ => gpwImp H (gtiWrap Hs ψ)

/-- **Provability at a level**: `S₁` proves `Hs ⇒ ψ` at cost at most `n`. -/
def gtiPrv (P : GtiSch) (Hs : List Tree) (n : Nat) (ψ : Tree) : Prop := gpwPrv P.Ax n (gtiWrap Hs ψ)

/-- All hypotheses of the level are true. -/
def gtiAll (P : GtiSch) (Hs : List Tree) : Prop := ∀ H, H ∈ Hs → gpwTrue P.Ax H

theorem gtiWrap_true : ∀ (Hs : List Tree) (ψ : Tree),
    gpwTrue P.Ax (gtiWrap Hs ψ) ↔ (gtiAll P Hs → gpwTrue P.Ax ψ)
  | [], ψ => ⟨fun h _ => h, fun h => h (fun H hH => by cases hH)⟩
  | H :: Hs, ψ => by
    show (gpwTrue P.Ax H → gpwTrue P.Ax (gtiWrap Hs ψ)) ↔ _
    rw [gtiWrap_true Hs ψ]
    constructor
    · intro h hA
      exact h (hA H (List.Mem.head _)) (fun H' hH' => hA H' (List.Mem.tail _ hH'))
    · intro h h1 h2
      apply h
      intro H' hH'
      cases hH' with
      | head => exact h1
      | tail _ hm => exact h2 H' hm

/-- **A level whose hypotheses are true is sound.** -/
theorem gtiPrv_sound {Hs : List Tree} {n : Nat} {ψ : Tree} (hHs : gtiAll P Hs)
    (h : gtiPrv P Hs n ψ) : gpwTrue P.Ax ψ :=
  (gtiWrap_true Hs ψ).1 (P.sound h) hHs

theorem gtiPrv_mono {Hs : List Tree} {n m : Nat} {ψ : Tree} (h : n ≤ m) :
    gtiPrv P Hs n ψ → gtiPrv P Hs m ψ :=
  gpwPrv_mono h

/-! ## The safety claim and the agent -/

/-- **The safety claim** `(G ∘ B) x ⇓ tt`: `B` on `x` halts with an action in `G`. -/
def gtiSafe (G B x : Tree) : Tree := gpwEv (gfbComp G B) x Tree.tt

/-- The truth of an evaluation claim is evaluation. -/
theorem gtiEv_true {f x v : Tree} : gpwTrue P.Ax (gpwEv f x v) ↔ Tree.Eval f x v := by
  show (∃ n, Tree.ap n f x = some v) ↔ _
  exact Tree.eval_iff_ap.symm

/-- The safety claim is true exactly when `B x` halts in `G`. -/
theorem gtiSafe_true {G B x : Tree} :
    gpwTrue P.Ax (gtiSafe G B x) ↔ ∃ r, Tree.Eval B x r ∧ Tree.Eval G r Tree.tt := by
  rw [gtiSafe, gtiEv_true]
  constructor
  · intro h
    exact gfbComp_inv h
  · rintro ⟨r, h1, h2⟩
    exact gfbComp_eval h1 h2

/-- `H ⇒ …` in the language of expressions. -/
def gtiWrapE {V : Type} : List Tree → Tree.Expr V → Tree.Expr V
  | [], e => e
  | H :: Hs, e => gfbImpE (.const H) (gtiWrapE Hs e)

theorem gtiWrapE_ev {V : Type} {ρ : V → Tree} : ∀ (Hs : List Tree) (e : Tree.Expr V) (a : Tree)
    (n : Nat), Tree.Expr.EvC ρ e a n → Tree.Expr.EvC ρ (gtiWrapE Hs e) (gtiWrap Hs a) (n + 4 * Hs.length)
  | [], _, _, _, h => gpvEvC_cast h (by simp)
  | H :: Hs, e, a, n, h =>
    gpvEvC_cast (gfbImpE_ev (Tree.Expr.EvC.const H) (gtiWrapE_ev Hs e a n h))
      (by simp only [List.length_cons]; omega)

theorem gtiWrapE_overhead {V : Type} : ∀ (Hs : List Tree) (e : Tree.Expr (Option V)),
    Tree.Expr.overhead (gtiWrapE Hs e) = Tree.Expr.overhead e + 8 * Hs.length
  | [], e => by simp [gtiWrapE]
  | H :: Hs, e => by
    simp only [gtiWrapE, gfbImpE, gpvMkF, Tree.Expr.overhead, gtiWrapE_overhead Hs e,
      List.length_cons]
    omega

/-- The agent's query: the scheme, the budget and the wrapped safety claim. -/
def gtiQuery (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) (B x : Tree) : Tree :=
  gfbQuery P.Ax k (gtiWrap Hs (gtiSafe G B x))

/-- The query builder's body, in `z`: from `z = △ B x`, the query about `B` and `x`. -/
def gtiQB (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF (.const P.Ax) (gpvMkF (.const (gpwN k))
    (gtiWrapE Hs (gfbEvE (gpvMkF (.const (.stem (.fork .leaf G))) (gfbFstE (.var none)))
      (gfbSndE (.var none)) (.const Tree.tt))))

/-- The query builder `λz.` query. -/
def gtiQ (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) : Tree := Tree.Expr.lam gfbE0 (gtiQB P G Hs k)

theorem gtiQB_ev (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) (z : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext gfbE0 z) (gtiQB P G Hs k)
      (gtiQuery P G Hs k (gfbFst z) (gfbSnd z)) (12 + gfbFstC z + gfbSndC z + 4 * Hs.length) := by
  have hz : Tree.Expr.EvC (Tree.Expr.ext gfbE0 z) (.var none) z 0 := Tree.Expr.EvC.var _
  exact gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gtiWrapE_ev Hs _ _ _ (gfbEvE_ev (gpvMkF_ev (Tree.Expr.EvC.const _) (gfbFstE_ev hz))
        (gfbSndE_ev hz) (Tree.Expr.EvC.const _)))))
    (by omega)

theorem gtiQB_overhead (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) :
    Tree.Expr.overhead (gtiQB P G Hs k) = 35 + 8 * Hs.length := by
  simp only [gtiQB, gfbEvE, gfbFstE, gfbSndE, gpvMkF, Tree.Expr.overhead, gtiWrapE_overhead]
  omega

/-- **The query builder builds the query**, on every input. -/
theorem gtiQ_run (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) (z : Tree) :
    Tree.EvalC (gtiQ P G Hs k) z (gtiQuery P G Hs k (gfbFst z) (gfbSnd z))
      (47 + gfbFstC z + gfbSndC z + 12 * Hs.length) := by
  have h := Tree.Expr.lam_cost (gtiQB_ev P G Hs k z)
  rw [gtiQB_overhead] at h
  exact h.cast (by omega)

/-- On a pair `△ B x`, in `56 + 12 |Hs|` steps. -/
theorem gtiQ_run2 (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) (B x : Tree) :
    Tree.EvalC (gtiQ P G Hs k) (.fork B x) (gtiQuery P G Hs k B x) (56 + 12 * Hs.length) :=
  (gtiQ_run P G Hs k (.fork B x)).cast (by simp only [gfbFstC, gfbSndC] <;> omega)

/-- The identity `△ (△ (△ △)) △`. -/
def gtiI : Tree := .fork (.stem (.stem .leaf)) .leaf

theorem gtiI_run (B : Tree) : Tree.EvalC gtiI B B 4 :=
  Tree.EvalC.s (Tree.EvalC.stem .leaf B) (Tree.EvalC.leaf B) (Tree.EvalC.k B (.stem B))

/-- The selector: on `tt` it answers the identity, on `ff` the constant `K (K d)`. -/
def gtiSel (d : Tree) : Tree := .fork (.fork (.fork .leaf (.fork .leaf d)) (.fork .leaf gtiI)) .leaf

theorem gtiSel_tt (d : Tree) : Tree.EvalC (gtiSel d) Tree.tt gtiI 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k gtiI .leaf)

theorem gtiSel_ff (d : Tree) : Tree.EvalC (gtiSel d) Tree.ff (.fork .leaf (.fork .leaf d)) 1 :=
  Tree.EvalC.tleaf _ _ _

/-- The search after the query builder. -/
def gtiC (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) : Tree := gfbComp gpwSearchT (gtiQ P G Hs k)

/-- `λz. (gtiSel d (search (query z))) (fst z)`: the successor or `K d`. -/
def gtiX (P : GtiSch) (G d : Tree) (Hs : List Tree) (k : Nat) : Tree :=
  .fork (.stem (gfbComp (gtiSel d) (gtiC P G Hs k))) Tree.fstT

/-- **The agent** with safety test `G`, default `d`, level `Hs` and budget `k`:
on `△ B x` it adopts `B` (runs `B x`) if the level proves `gtiSafe G B x`
within `k`, and answers `d` otherwise. -/
def gtiAg (P : GtiSch) (G d : Tree) (Hs : List Tree) (k : Nat) : Tree :=
  .fork (.stem (gtiX P G d Hs k)) Tree.sndT

/-! ## The agent's behaviour, exactly -/

theorem gtiAg_of {G d : Tree} {Hs : List Tree} {k : Nat} {z b Tb sel r : Tree}
    (hS : Tree.Eval gpwSearchT (gtiQuery P G Hs k (gfbFst z) (gfbSnd z)) b)
    (hT : Tree.Eval (gtiSel d) b Tb) (hTB : Tree.Eval Tb (gfbFst z) sel)
    (hr : Tree.Eval sel (gfbSnd z) r) : Tree.Eval (gtiAg P G d Hs k) z r :=
  Tree.Eval.s
    (Tree.Eval.s (gfbComp_eval (gfbComp_eval (gtiQ_run P G Hs k z).eval hS) hT)
      (gfbFst_run z).eval hTB)
    (gfbSnd_run z).eval hr

theorem gtiAg_inv {G d : Tree} {Hs : List Tree} {k : Nat} {z r : Tree}
    (h : Tree.Eval (gtiAg P G d Hs k) z r) :
    ∃ b Tb sel, Tree.Eval gpwSearchT (gtiQuery P G Hs k (gfbFst z) (gfbSnd z)) b ∧
      Tree.Eval (gtiSel d) b Tb ∧ Tree.Eval Tb (gfbFst z) sel ∧ Tree.Eval sel (gfbSnd z) r := by
  unfold gtiAg at h
  cases h with
  | s h1 h2 h3 =>
    have e2 := Tree.Eval.det h2 (gfbSnd_run z).eval
    subst e2
    unfold gtiX at h1
    cases h1 with
    | s g1 g2 g3 =>
      have e1 := Tree.Eval.det g2 (gfbFst_run z).eval
      subst e1
      obtain ⟨b, c1, c2⟩ := gfbComp_inv g1
      obtain ⟨q, d1, d2⟩ := gfbComp_inv c1
      have e3 := Tree.Eval.det d1 (gtiQ_run P G Hs k z).eval
      subst e3
      exact ⟨b, _, _, d2, c2, g3, h3⟩

theorem gtiSearch_tt {G : Tree} {Hs : List Tree} {k : Nat} {B x : Tree} :
    Tree.Eval gpwSearchT (gtiQuery P G Hs k B x) Tree.tt ↔ gtiPrv P Hs k (gtiSafe G B x) := by
  have h := gpwSearchT_tt (Ax := P.Ax) (kN := gpwN k) (s := gtiWrap Hs (gtiSafe G B x))
  rw [gpwVal_N] at h
  exact h

theorem gtiSearch_ff {G : Tree} {Hs : List Tree} {k : Nat} {B x : Tree} :
    Tree.Eval gpwSearchT (gtiQuery P G Hs k B x) Tree.ff ↔ ¬ gtiPrv P Hs k (gtiSafe G B x) := by
  have h := gpwSearchT_ff (Ax := P.Ax) (kN := gpwN k) (s := gtiWrap Hs (gtiSafe G B x))
  rw [gpwVal_N] at h
  exact h

/-- **Adoption**: on a proof of the successor's safety within the budget, the
agent answers what the successor answers. -/
theorem gtiAg_acc {G d : Tree} {Hs : List Tree} {k : Nat} {z r : Tree}
    (hP : gtiPrv P Hs k (gtiSafe G (gfbFst z) (gfbSnd z))) (hr : Tree.Eval (gfbFst z) (gfbSnd z) r) :
    Tree.Eval (gtiAg P G d Hs k) z r :=
  gtiAg_of (gtiSearch_tt.2 hP) (gtiSel_tt d).eval (gtiI_run _).eval hr

theorem gtiAg_acc2 {G d : Tree} {Hs : List Tree} {k : Nat} {B x r : Tree}
    (hP : gtiPrv P Hs k (gtiSafe G B x)) (hr : Tree.Eval B x r) :
    Tree.Eval (gtiAg P G d Hs k) (.fork B x) r :=
  gtiAg_acc (z := .fork B x) hP hr

/-- **Refusal**: otherwise it answers `d`. -/
theorem gtiAg_ref {G d : Tree} {Hs : List Tree} {k : Nat} {z : Tree}
    (hP : ¬ gtiPrv P Hs k (gtiSafe G (gfbFst z) (gfbSnd z))) :
    Tree.Eval (gtiAg P G d Hs k) z d :=
  gtiAg_of (gtiSearch_ff.2 hP) (gtiSel_ff d).eval (Tree.Eval.k _ _) (Tree.Eval.k _ _)

/-- **The agent's behaviour, exactly**, on every input. -/
theorem gtiAg_eval_iff {G d : Tree} {Hs : List Tree} {k : Nat} {z r : Tree} :
    Tree.Eval (gtiAg P G d Hs k) z r ↔
      (gtiPrv P Hs k (gtiSafe G (gfbFst z) (gfbSnd z)) ∧ Tree.Eval (gfbFst z) (gfbSnd z) r) ∨
      (¬ gtiPrv P Hs k (gtiSafe G (gfbFst z) (gfbSnd z)) ∧ r = d) := by
  constructor
  · intro h
    obtain ⟨b, Tb, sel, h1, h2, h3, h4⟩ := gtiAg_inv h
    by_cases hP : gtiPrv P Hs k (gtiSafe G (gfbFst z) (gfbSnd z))
    · have e1 := Tree.Eval.det h1 (gtiSearch_tt.2 hP)
      subst e1
      have e2 := Tree.Eval.det h2 (gtiSel_tt d).eval
      subst e2
      have e3 := Tree.Eval.det h3 (gtiI_run _).eval
      subst e3
      exact Or.inl ⟨hP, h4⟩
    · have e1 := Tree.Eval.det h1 (gtiSearch_ff.2 hP)
      subst e1
      have e2 := Tree.Eval.det h2 (gtiSel_ff d).eval
      subst e2
      have e3 := Tree.Eval.det h3 (Tree.Eval.k _ _)
      subst e3
      have e4 := Tree.Eval.det h4 (Tree.Eval.k _ _)
      exact Or.inr ⟨hP, e4⟩
  · rintro (⟨hP, hr⟩ | ⟨hP, rfl⟩)
    · exact gtiAg_acc hP hr
    · exact gtiAg_ref hP

/-- **Every answer of the agent is safe**, on every input, when its level is
sound and the default is safe. -/
theorem gtiAg_safe {G d : Tree} {Hs : List Tree} {k : Nat} {z r : Tree} (hHs : gtiAll P Hs)
    (hd : Tree.Eval G d Tree.tt) (h : Tree.Eval (gtiAg P G d Hs k) z r) : Tree.Eval G r Tree.tt := by
  rcases gtiAg_eval_iff.1 h with ⟨hP, hr⟩ | ⟨_, rfl⟩
  · obtain ⟨r', h1, h2⟩ := gtiSafe_true.1 (gtiPrv_sound hHs hP)
    have e := Tree.Eval.det hr h1
    subst e
    exact h2
  · exact hd

/-! ## Chains -/

/-- The input of a chain: `△ A₁ (△ A₂ (… (△ B x)))`. -/
def gtiIn : List Tree → Tree → Tree → Tree
  | [], B, x => .fork B x
  | A :: As, B, x => .fork A (gtiIn As B x)

/-- The agents of a chain, from their levels and budgets. -/
def gtiAgs (P : GtiSch) (G d : Tree) (cs : List (List Tree × Nat)) : List Tree :=
  cs.map (fun c => gtiAg P G d c.1 c.2)

/-- **A licensed chain**: each agent proves, within its budget and at its level,
that its successor is safe on the successor's input. -/
def gtiChainOK (P : GtiSch) (G d B x : Tree) : List (List Tree × Nat) → Prop
  | [] => True
  | [_] => True
  | c :: c' :: cs =>
    gtiPrv P c.1 c.2 (gtiSafe G (gtiAg P G d c'.1 c'.2) (gtiIn (gtiAgs P G d cs) B x)) ∧
      gtiChainOK P G d B x (c' :: cs)

/-- **Along a licensed chain every agent adopts its successor**: the head
answers exactly what the last agent answers on `△ B x`. -/
theorem gtiChain_run {G d B x : Tree} :
    ∀ (c : List Tree × Nat) (cs : List (List Tree × Nat)) (r : Tree),
      gtiChainOK P G d B x (c :: cs) →
      Tree.Eval (gtiAg P G d ((c :: cs).getLast (List.cons_ne_nil _ _)).1
        ((c :: cs).getLast (List.cons_ne_nil _ _)).2) (.fork B x) r →
      Tree.Eval (gtiAg P G d c.1 c.2) (gtiIn (gtiAgs P G d cs) B x) r
  | c, [], r, _, h => h
  | c, c' :: cs, r, hOK, h => by
    have ih := gtiChain_run c' cs r hOK.2 h
    show Tree.Eval (gtiAg P G d c.1 c.2) (.fork (gtiAg P G d c'.1 c'.2) (gtiIn (gtiAgs P G d cs) B x)) r
    exact gtiAg_acc2 hOK.1 ih

/-- **Every action taken along a chain is safe**: if every level of the chain
is sound and `G d ⇓ tt`, each agent's answer on its own input is in `G`
(so in particular the head's). Licensing is not needed for this; it is what
makes the agents adopt (`gtiChain_run`). -/
theorem gtiChain_safe {G d B x : Tree} (hd : Tree.Eval G d Tree.tt) :
    ∀ (cs : List (List Tree × Nat)), (∀ c, c ∈ cs → gtiAll P c.1) →
      ∀ (pre post : List (List Tree × Nat)) (c : List Tree × Nat), cs = pre ++ c :: post →
      ∀ r, Tree.Eval (gtiAg P G d c.1 c.2) (gtiIn (gtiAgs P G d post) B x) r → Tree.Eval G r Tree.tt := by
  intro cs hcs pre post c e r h
  have hc : c ∈ cs := by rw [e]; exact List.mem_append_right _ (List.Mem.head _)
  exact gtiAg_safe (hcs c hc) hd h

/-! ## Sizes -/

theorem gtiAg_size (P : GtiSch) (G d : Tree) (Hs : List Tree) (k : Nat) :
    (gtiAg P G d Hs k).size =
      gpwSearchT.size + (gtiQ P G Hs k).size + d.size + Tree.fstT.size + Tree.sndT.size + 26 := by
  simp only [gtiAg, gtiX, gfbComp, gtiC, gtiSel, gtiI, Tree.size]
  omega

theorem gtiQ_size_ge (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) :
    P.Ax.size + (gpwN k).size ≤ (gtiQ P G Hs k).size := by
  simp only [gtiQ, gtiQB, gpvMkF, Tree.Expr.lam, Tree.size]
  omega

theorem gtiWrap_size : ∀ (Hs : List Tree) (ψ : Tree),
    ψ.size + 3 * Hs.length ≤ (gtiWrap Hs ψ).size
  | [], ψ => by simp [gtiWrap]
  | H :: Hs, ψ => by
    have ih := gtiWrap_size Hs ψ
    simp only [gtiWrap, gpwImp, Tree.size, List.length_cons]
    omega

theorem gtiQuery_size (P : GtiSch) (G : Tree) (Hs : List Tree) (k : Nat) (B x : Tree) :
    (gtiQuery P G Hs k B x).size =
      P.Ax.size + (gpwN k).size + (gtiWrap Hs (gtiSafe G B x)).size + 2 := by
  simp only [gtiQuery, gfbQuery, Tree.size]
  omega

end Gat
end TreeCalculus
