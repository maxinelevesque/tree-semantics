/-
# A generic proof rule from sealed evaluation, and the step rules as its instances

`GatSealEval` gives sealed evaluation for plain tree calculus and its fill
theorem. Here it becomes one proof rule, `sev`, of a variant `GsvR` of the
sized provability system of `GatProvLobXSys`, and the rules of evaluation that
round 10 added as outputs of an axiom-scheme tree become its instances.

**The variant.** `GsvR Ax t s c` (proofs are trees, `c` is the cost) has three
rules:

* `orig`: every proof of the sized system `GpwChkR Ax` (without hypotheses) is a
  proof, at the same cost; so all of its rules are here, K, S, modus ponens,
  `run`, necessitation, box congruence, the template rule `seal` with its
  instances (distribution, provability of provability, monotonicity), and the
  axiom scheme `Ax` (for `gfbAx`: search reflection R1 and the S step R2);
* `mp`: modus ponens between proofs of the variant;
* `sev` (tag 9), **the generic rule**: a proof node
  `gsvPSev ⌜f⌝ ⌜a⌝ ⌜b⌝ σ ⌜ans⌝` names two trees with variables `a`, `b`
  (encoded by `gsvEnc`), a filling `σ` (a fork-list of trees) and the answers
  of the calls; if the walker `gsvRun` with fuel `f` finds the sealed run of `a`
  on `b`, with result `r` and calls `c₁ … cₙ`, the node proves
  `σc₁ ⇒ … ⇒ σcₙ ⇒ (σa σb ⇓ σr)`, where `σcᵢ` is the evaluation claim
  "the filled call evaluates to its filled answer". Its cost is its size.

Every cost is the size of the proof (`gsvR_size`). The variant's sentences are
read by the same `gpwTrue Ax`: in particular its boxes are the provability of
the sized system `gpwPrv Ax`, which the search tree `gpwSearchT` decides, so
search reflection stays sound. **Soundness** (`gsvSound`): if every output of
`Ax` is true, everything the variant proves is true; `sev` is sound by the fill
theorem `GsvEval.fill_eval` (with `gsvRun_sound`).

**Instances.** A sealed run found once gives the rule for every filling
(`gsvSev`, from `GsvEval.run`). Instances proved here:

* **R2, the S step** (`gsvStepS`): the template `△ (△ x) y` on `z`, with the
  three sub-runs as calls, proves exactly `gfbR2 x y z xz yz r`, the second
  output of `gfbAx`, at cost `Σ + 67` (`Σ` the sizes of the six trees),
  against `Σ + 2736` as an instance of the axiom scheme;
* the two triage steps with their sub-runs as hypotheses (`gsvStepTS`,
  `gsvStepTF`), for which the sized system has no rule;
* **closed runs** (`gsvRunInst`): a run of cost `n` is a sealed run with no
  variables, so `run` is an instance too, at cost at most
  `n + 2|f| + 2|x| + 18` (against `n + |f| + |x| + 8`: the encoding of a tree
  with variables doubles the forks).

* `gsvEnc`, `gsvDec`, `gsvDec_enc`, `gsvEncL`, `gsvDecL`, `gsvL`, `gsvAt`, `gsvEnc_of_size`
* `gsvChain`, `gsvSevConcl`, `gsvPSev`, **`GsvR`**, `gsvPrv`, `gsvPrv_of_gpw`, `gsvProp`
* **`gsvR_size`**, `gsvChain_true`, **`gsvSound`**, `gsvPrv_sound`
* **`gsvSev`**                       **a sealed run, once, is the rule for every filling**
* **`gsvStepS`**, `gsvPrv_R2`, `gsvStepTS`, `gsvStepTF`, `gsvRunInst`   the instances

Not proved here. The variant is not the system FairBot searches: its boxes read
the provability of the sized system, not its own, so a proof that uses `sev`
cannot be boxed, necessitation and the template rule apply only to proofs of
the sized system, and bounded Löb is not claimed for the variant's own
provability. To put `sev` inside the sized system itself, the walker would have
to be a tree emitted by the axiom-scheme tree (as `gfbAx` emits R1 and R2),
with a bound on its fuel; that is not done, so in the sized system R2 remains a
primitive output of `gfbAx`, and only in the variant is it an instance (the
variant still has it through `orig` as well; `GatSealEvalBot` does not use it). There
is no checker function and no search for the variant. Search reflection (R1)
is not an instance: it reads a box, not an evaluation claim, and is sound
because of what `gpwSearchT` computes on every input. The three internal
conditions of round 9 remain instances of the template rule `seal`, sound by
`gpwFill`, not of `sev`: they conclude boxes, and a template check compares the
sentences and costs its hypotheses prove (modus ponens tests `A = A'`), which a
sealed run may not do, since no rule inspects a variable
(`gsvEval_triage_var`, `gsvEval_head_var`). The costs `Σ + 67` and
`n + 2|f| + 2|x| + 18` are bounds on these particular proofs' sizes (the
closed-run node can be smaller), not optimal.
-/
import TreeCalculus.GatSealEval
import TreeCalculus.GatFairBot

namespace TreeCalculus
namespace Gat

/-! ## Encoding trees with variables as trees -/

/-- Trees with variables as trees: a fork is marked by a stem on its left part,
and `var i` is `△ △ ⌜i⌝`. -/
def gsvEnc : GsvT → Tree
  | .leaf => .leaf
  | .stem u => .stem (gsvEnc u)
  | .fork u v => .fork (.stem (gsvEnc u)) (gsvEnc v)
  | .var i => .fork .leaf (Tree.num i)

/-- Read any tree as a tree with variables. -/
def gsvDec : Tree → GsvT
  | .leaf => .leaf
  | .stem t => .stem (gsvDec t)
  | .fork (.stem t) s => .fork (gsvDec t) (gsvDec s)
  | .fork .leaf t => .var (gpwFuel t)
  | .fork (.fork _ _) _ => .leaf

theorem gsvDec_enc : ∀ t : GsvT, gsvDec (gsvEnc t) = t
  | .leaf => rfl
  | .stem u => by simp only [gsvEnc, gsvDec, gsvDec_enc u]
  | .fork u v => by simp only [gsvEnc, gsvDec, gsvDec_enc u, gsvDec_enc v]
  | .var i => by simp only [gsvEnc, gsvDec, gpwFuel_num]

/-- A list of trees with variables, as a fork-list. -/
def gsvEncL : List GsvT → Tree
  | [] => .leaf
  | t :: ts => .fork (gsvEnc t) (gsvEncL ts)

def gsvDecL : Tree → List GsvT
  | .fork e r => gsvDec e :: gsvDecL r
  | _ => []

theorem gsvDecL_encL : ∀ ts : List GsvT, gsvDecL (gsvEncL ts) = ts
  | [] => rfl
  | t :: ts => by simp only [gsvEncL, gsvDecL, gsvDec_enc, gsvDecL_encL ts]

/-- A list of trees as a fork-list. -/
def gsvL : List Tree → Tree
  | [] => .leaf
  | t :: ts => .fork t (gsvL ts)

/-- The `i`-th entry of a fork-list, `△` when there is none. -/
def gsvAt : Tree → Nat → Tree
  | .fork e _, 0 => e
  | .fork _ r, i + 1 => gsvAt r i
  | _, _ => .leaf

/-- Encoding a tree without variables at most doubles its size. -/
theorem gsvEnc_of_size : ∀ t : Tree, (gsvEnc (gsvOf t)).size ≤ 2 * t.size
  | .leaf => by simp [gsvOf, gsvEnc, Tree.size]
  | .stem t => by
    have := gsvEnc_of_size t
    simp only [gsvOf, gsvEnc, Tree.size]; omega
  | .fork t s => by
    have := gsvEnc_of_size t
    have := gsvEnc_of_size s
    simp only [gsvOf, gsvEnc, Tree.size]; omega

/-! ## The generic rule and the variant system -/

/-- `σc₁ ⇒ … ⇒ σcₙ ⇒ concl`, each call read as the evaluation claim "the
filled call evaluates to its filled answer". -/
def gsvChain (σ : Nat → Tree) : List GsvCall → Tree → Tree
  | [], c => c
  | x :: cs, c =>
    gpwImp (gpwEv (gsvFill σ x.fn) (gsvFill σ x.arg) (gsvFill σ x.ans)) (gsvChain σ cs c)

/-- The conclusion of the generic rule for a sealed run of `a` on `b` with
result `r` and calls `cs`, filled by the fork-list `sg`. -/
def gsvSevConcl (sg : Tree) (a b r : GsvT) (cs : List GsvCall) : Tree :=
  gsvChain (gsvAt sg) cs (gpwEv (gsvFill (gsvAt sg) a) (gsvFill (gsvAt sg) b) (gsvFill (gsvAt sg) r))

/-- The proof node of the generic rule (tag 9): fuel, template, argument,
filling, answers of the calls. -/
def gsvPSev (fu a b sg ans : Tree) : Tree :=
  .fork (Tree.num 9) (.fork fu (.fork a (.fork b (.fork sg ans))))

theorem gsvPSev_size (fu a b sg ans : Tree) :
    (gsvPSev fu a b sg ans).size = fu.size + a.size + b.size + sg.size + ans.size + 15 := by
  simp only [gsvPSev, Tree.size, gpwNum_size]; omega

/-- **The variant of the sized system**: its proofs, the sentences they prove,
and their costs. -/
inductive GsvR (Ax : Tree) : Tree → Tree → Nat → Prop where
  | orig {t s : Tree} {c : Nat} : GpwChkR Ax .leaf t s c → GsvR Ax t s c
  | mp {p q A B : Tree} {c1 c2 : Nat} : GsvR Ax p (gpwImp A B) c1 → GsvR Ax q A c2 →
      GsvR Ax (gpwPMP p q) B (c1 + c2 + 5)
  | sev {fu a b sg ans : Tree} {r : GsvT} {n : Nat} {cs : List GsvCall} {rest : List GsvT} :
      gsvRun (gpwFuel fu) (gsvDecL ans) (gsvDec a) (gsvDec b) = some (r, n, cs, rest) →
      GsvR Ax (gsvPSev fu a b sg ans) (gsvSevConcl sg (gsvDec a) (gsvDec b) r cs)
        (gsvPSev fu a b sg ans).size

/-- **Every cost is the size of the proof.** -/
theorem gsvR_size {Ax : Tree} : ∀ {t s : Tree} {c : Nat}, GsvR Ax t s c → c = t.size := by
  intro t s c h
  induction h with
  | orig h => exact gpwR_size h rfl
  | mp _ _ ih1 ih2 => simp only [gpwPMP, Tree.size]; omega
  | sev _ => rfl

/-- Provability in the variant within a budget. -/
def gsvPrv (Ax : Tree) (n : Nat) (s : Tree) : Prop := ∃ t c, GsvR Ax t s c ∧ c ≤ n

theorem gsvPrv_mono {Ax : Tree} {n m : Nat} {s : Tree} (h : n ≤ m) :
    gsvPrv Ax n s → gsvPrv Ax m s
  | ⟨t, c, ht, hc⟩ => ⟨t, c, ht, by omega⟩

/-- The sized system's proofs are proofs of the variant, at the same cost. -/
theorem gsvPrv_of_gpw {Ax : Tree} {n : Nat} {s : Tree} : gpwPrv Ax n s → gsvPrv Ax n s
  | ⟨t, c, ht, hc⟩ => ⟨t, c, .orig ht, hc⟩

theorem gsvPrv_mp {Ax : Tree} {a b : Nat} {φ ψ : Tree} :
    gsvPrv Ax a (gpwImp φ ψ) → gsvPrv Ax b φ → gsvPrv Ax (a + b + 5) ψ
  | ⟨_, c1, hp, h1⟩, ⟨_, c2, hq, h2⟩ => ⟨_, _, .mp hp hq, by omega⟩

/-- The propositional part of the variant, as a `GpwProp`. -/
def gsvProp (Ax : Tree) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := gsvPrv Ax
  mono := fun h p => gsvPrv_mono h p
  sz := Tree.size
  κI := 3
  szImp := fun φ ψ => by simp only [gpwImp, Tree.size]; omega
  cMP := 5
  mp := gsvPrv_mp
  κK := 3
  axK := fun φ ψ => gsvPrv_of_gpw (gpwPrv_K Ax φ ψ)
  κS := 5
  axS := fun φ ψ χ => gsvPrv_of_gpw (gpwPrv_S Ax φ ψ χ)

/-! ## Soundness -/

theorem gsvChain_true {Ax : Tree} (σ : Nat → Tree) : ∀ (cs : List GsvCall) (c : Tree),
    ((∀ x ∈ cs, Tree.Eval (gsvFill σ x.fn) (gsvFill σ x.arg) (gsvFill σ x.ans)) → gpwTrue Ax c) →
    gpwTrue Ax (gsvChain σ cs c)
  | [], c, h => h (fun _ hx => nomatch hx)
  | x :: cs, c, h => by
    show gpwTrue Ax (gpwEv (gsvFill σ x.fn) (gsvFill σ x.arg) (gsvFill σ x.ans)) →
      gpwTrue Ax (gsvChain σ cs c)
    intro hx
    apply gsvChain_true σ cs c
    intro hcs
    apply h
    intro y hy
    rcases List.mem_cons.1 hy with e | hy
    · subst e
      obtain ⟨m, hm⟩ := (hx : ∃ m, Tree.ap m _ _ = some _)
      exact Tree.ap_sound _ _ _ _ hm
    · exact hcs y hy

/-- **Soundness.** If every output of the axiom scheme is true, every sentence
the variant proves is true; the generic rule is sound by the fill theorem. -/
theorem gsvSound {Ax : Tree} (hAx : GpwAxTrue Ax) : ∀ {t s : Tree} {c : Nat},
    GsvR Ax t s c → gpwTrue Ax s := by
  intro t s c h
  induction h with
  | orig h => exact gpwSound hAx h rfl
  | mp _ _ ih1 ih2 => exact ih1 ih2
  | sev hrun =>
    have hE := gsvRun_sound _ _ _ _ _ _ _ _ hrun
    unfold gsvSevConcl
    apply gsvChain_true
    intro hcs
    show ∃ m, Tree.ap m _ _ = some _
    exact Tree.eval_iff_ap.1 (hE.fill_eval _ hcs)

theorem gsvPrv_sound {Ax : Tree} (hAx : GpwAxTrue Ax) {n : Nat} {s : Tree} :
    gsvPrv Ax n s → gpwTrue Ax s
  | ⟨_, _, h, _⟩ => gsvSound hAx h

/-- With the axiom scheme of `GatFairBot`, the variant proves no `⊥`. -/
theorem gsvConsistent (n : Nat) : ¬ gsvPrv gfbAx n .leaf :=
  fun h => gsvPrv_sound gfbAx_true h

/-! ## A sealed run is the rule for every filling -/

/-- The proof node for a sealed run, filled by `sg`. -/
def gsvNode (a b : GsvT) (n : Nat) (cs : List GsvCall) (sg : Tree) : Tree :=
  gsvPSev (Tree.num (n + cs.length)) (gsvEnc a) (gsvEnc b) sg (gsvEncL (cs.map GsvCall.ans))

/-- **One sealed run, found once, is the rule for every filling.** -/
theorem gsvSev {Ax : Tree} {a b r : GsvT} {n : Nat} {cs : List GsvCall} (h : GsvEval a b r n cs)
    (sg : Tree) :
    GsvR Ax (gsvNode a b n cs sg) (gsvSevConcl sg a b r cs) (gsvNode a b n cs sg).size := by
  have hr := h.run (n + cs.length) [] (Nat.le_refl _)
  rw [List.append_nil] at hr
  have hr' : gsvRun (gpwFuel (Tree.num (n + cs.length))) (gsvDecL (gsvEncL (cs.map GsvCall.ans)))
      (gsvDec (gsvEnc a)) (gsvDec (gsvEnc b)) = some (r, n, cs, []) := by
    simp only [gpwFuel_num, gsvDecL_encL, gsvDec_enc]; exact hr
  have := GsvR.sev (Ax := Ax) (sg := sg) hr'
  simp only [gsvDec_enc] at this
  exact this

theorem gsvNode_size (a b : GsvT) (n : Nat) (cs : List GsvCall) (sg : Tree) :
    (gsvNode a b n cs sg).size = n + cs.length + 1 + (gsvEnc a).size + (gsvEnc b).size + sg.size
      + (gsvEncL (cs.map GsvCall.ans)).size + 15 := by
  rw [gsvNode, gsvPSev_size, gpwNum_size]

/-! ## Instances: the step rules of evaluation -/

/-- The template of the S step: `△ (△ x) y`. -/
def gsvTS : GsvT := .fork (.stem (.var 0)) (.var 1)

/-- The calls of the S step: `x z`, `y z`, `xz yz`. -/
def gsvCsS : List GsvCall :=
  [⟨.var 0, .var 2, .var 3⟩, ⟨.var 1, .var 2, .var 4⟩, ⟨.var 3, .var 4, .var 5⟩]

/-- The sealed run of the S step. -/
theorem gsvS_run : GsvEval gsvTS (.var 2) (.var 5) 1 gsvCsS :=
  (GsvEval.s (GsvEval.call 0 (.var 2) (.var 3)) (GsvEval.call 1 (.var 2) (.var 4))
    (GsvEval.call 3 (.var 4) (.var 5))).cast rfl rfl

/-- The proof of R2 by the generic rule. -/
def gsvPR2 (x y z xz yz r : Tree) : Tree := gsvNode gsvTS (.var 2) 1 gsvCsS (gsvL [x, y, z, xz, yz, r])

/-- **R2 is an instance of the generic rule**: one sealed run of `△ (△ x) y` on
an unknown `z`, its three calls answered by unknowns, proves
`x z ⇓ xz ⇒ y z ⇓ yz ⇒ xz yz ⇓ r ⇒ (△ (△ x) y) z ⇓ r`, the second output of
`gfbAx`. -/
theorem gsvStepS (Ax x y z xz yz r : Tree) :
    GsvR Ax (gsvPR2 x y z xz yz r) (gfbR2 x y z xz yz r) (gsvPR2 x y z xz yz r).size := by
  have h := gsvSev (Ax := Ax) gsvS_run (gsvL [x, y, z, xz, yz, r])
  exact h

/-- R2 by the generic rule costs the sizes of its six trees plus 67 (as an
output of `gfbAx`, with fuel 2719, it costs those sizes plus 2736). -/
theorem gsvPrv_R2 (Ax x y z xz yz r : Tree) :
    gsvPrv Ax (x.size + y.size + z.size + xz.size + yz.size + r.size + 67)
      (gfbR2 x y z xz yz r) := by
  refine ⟨_, _, gsvStepS Ax x y z xz yz r, ?_⟩
  simp only [gsvPR2, gsvNode_size, gsvTS, gsvCsS, gsvEnc, gsvEncL, gsvL, List.map, List.length,
    Tree.size, gpwNum_size]
  omega

/-- The triage step on a stem, with its sub-run as a hypothesis. -/
def gsvStemStep (w x y u r : Tree) : Tree :=
  gpwImp (gpwEv x u r) (gpwEv (.fork (.fork w x) y) (.stem u) r)

/-- The triage step on a fork, with its two sub-runs as hypotheses. -/
def gsvForkStep (w x y u v yu r : Tree) : Tree :=
  gpwImp (gpwEv y u yu) (gpwImp (gpwEv yu v r) (gpwEv (.fork (.fork w x) y) (.fork u v) r))

/-- The template of a triage node. -/
def gsvTT : GsvT := .fork (.fork (.var 0) (.var 1)) (.var 2)

theorem gsvTS_run : GsvEval gsvTT (.stem (.var 3)) (.var 4) 1 [⟨.var 1, .var 3, .var 4⟩] :=
  GsvEval.tstem (GsvEval.call 1 (.var 3) (.var 4))

theorem gsvTF_run :
    GsvEval gsvTT (.fork (.var 3) (.var 4)) (.var 6) 1
      [⟨.var 2, .var 3, .var 5⟩, ⟨.var 5, .var 4, .var 6⟩] :=
  (GsvEval.tfork (GsvEval.call 2 (.var 3) (.var 5)) (GsvEval.call 5 (.var 4) (.var 6))).cast rfl rfl

/-- **The triage step on a stem is an instance.** -/
theorem gsvStepTS (Ax w x y u r : Tree) :
    GsvR Ax (gsvNode gsvTT (.stem (.var 3)) 1 [⟨.var 1, .var 3, .var 4⟩] (gsvL [w, x, y, u, r]))
      (gsvStemStep w x y u r)
      (gsvNode gsvTT (.stem (.var 3)) 1 [⟨.var 1, .var 3, .var 4⟩] (gsvL [w, x, y, u, r])).size :=
  gsvSev gsvTS_run _

/-- **The triage step on a fork is an instance.** -/
theorem gsvStepTF (Ax w x y u v yu r : Tree) :
    GsvR Ax (gsvNode gsvTT (.fork (.var 3) (.var 4)) 1
        [⟨.var 2, .var 3, .var 5⟩, ⟨.var 5, .var 4, .var 6⟩] (gsvL [w, x, y, u, v, yu, r]))
      (gsvForkStep w x y u v yu r)
      (gsvNode gsvTT (.fork (.var 3) (.var 4)) 1
        [⟨.var 2, .var 3, .var 5⟩, ⟨.var 5, .var 4, .var 6⟩] (gsvL [w, x, y, u, v, yu, r])).size :=
  gsvSev gsvTF_run _

/-- **Closed runs are instances**: a run of cost `n` has a proof by the generic
rule of cost at most `n + 2|f| + 2|x| + 18`. -/
theorem gsvRunInst {Ax f x v : Tree} {n : Nat} (h : Tree.EvalC f x v n) :
    gsvPrv Ax (n + 2 * f.size + 2 * x.size + 18) (gpwEv f x v) := by
  have hs := gsvSev (Ax := Ax) (gsvEval_of h) .leaf
  have e : gsvSevConcl .leaf (gsvOf f) (gsvOf x) (gsvOf v) [] = gpwEv f x v := by
    simp only [gsvSevConcl, gsvChain, gsvFill_of]
  rw [e] at hs
  refine ⟨_, _, hs, ?_⟩
  have h1 := gsvEnc_of_size f
  have h2 := gsvEnc_of_size x
  rw [gsvNode_size]
  simp only [List.map, List.length, gsvEncL, Tree.size]
  omega

end Gat
end TreeCalculus
