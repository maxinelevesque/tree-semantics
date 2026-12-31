/-
# N3: a verdict-preserving, failure-gated flow over the input-derived installer

`GatDescentPushInstaller`'s `n3pIFlow` and `n3pIChain` discard the
installer's verdict and always dispatch the code of the returned state, so a
refused installation can produce the same output tree as a successful one
(installer review r1, NEW-1). This file adds new trees; the reviewed
installer bytes are unchanged.

**Output schema of the gated flow** `n3pVFlow` on `fork (fork s q) pay`:
- success: `fork tt (fork state' r)`, where `state'` is the state the
  installer returned and `r` is the answer of the code stored in `state'`,
  applied to `fork state' pay`;
- refusal: `fork ff state'`, where `state'` is the state the installer
  returned. For every installer refusal theorem this is the whole input state.

**Gating, by branch construction.** The installer output is placed next to
the payload. A triage selector reads the verdict and chooses one of two
fixed trees, which is then applied to the whole intermediate value:
- `n3pVFlowTT` (on `tt`) repackages and dispatches the stored code;
- `n3pVFlowFF` (on `ff`, and on a fork verdict) is a constant paired with
  two projections. It contains no application of the stored code.

The refusal theorem `n3pVFlow_refuse` has no hypothesis about the stored
code: it holds when that code diverges on every input. No trace property
(which subterms an EvalC derivation evaluates) is stated or proved; EvalC
outputs and determinism alone are not a trace property.

**Chain schema** `n3pVChain` on `fork i1 (fork r2 p2)`:
- the first gated flow runs on `i1`, giving `o1`;
- if `o1`'s verdict is `tt`, the second gated flow runs on
  `fork (fork state1 r2) p2`, with `state1` taken from `o1`, giving `o2`;
  the output is `fork o1 o2`;
- otherwise the second flow does not run (by branch construction) and the
  output is `fork o1 leaf`.

Both verdicts and the first answer are kept, so a refused step cannot
present as success.

**Exact EvalC overheads.** EvalC counts are tree-calculus reduction-rule
applications. They are distinct from FO steps `k`, FO weight `w` (related by
count `= w + 18` for compiled entries), serialized size and physical cost.
- Gated flow, success: `ni + nu + 86`.
- Gated flow, refusal: `ni + 51`.
- Chain, first step succeeds: `n1 + n2 + 96`.
- Chain, first step refused: `n1 + 43`.

Here `ni` is the installer's count and `nu` the stored code's count.

**Concrete.**
- Two gated migrations S0 → S1 → S2. The first carries the P1 task; the
  second carries a distinct P2 task with a `tt`/`ff` certificate pair.
- Refused flows: a third migration at zero, a stale proof (bad source) and a
  missing target law.
- Chains with a refused first step, and with a refused second step.

**Inversion.** `n3pVInst_inversion` holds on encoded inputs with a numeral
allowance, under the host premises `P.scoped`, `Q.scoped` and `gmArgsOK J`.
The verdict is `tt` iff the allowance is positive and the source, morphism
and regularity checks hold. In that case the output is the translated state,
whose target check holds by `gmD_ok`. No totality over raw inputs is claimed.

**Not claimed.**
- No authentication, ledger or anti-replay: the counter is self-asserted per
  lineage, and copies replay.
- Uses are unmetered.
- The stored code is fixed generic code, copied, unchecked and not
  generated.
- The host obligation producer is unpriced.
- No input-size, physical or axiom-audit claims.
- No non-regular witness is known.

Status: source draft, not compiled.
-/
import TreeCalculus.GatDescentPushInstaller

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Verdict selector and gate -/

/-- Triage on a verdict: `leaf ↦ onFF`, `stem _ ↦ onTT`, `fork _ _ ↦ onFF`. -/
def n3pVSel (onTT onFF : Tree) : Tree :=
  .fork (.fork onFF (.fork .leaf onTT)) (.fork .leaf (.fork .leaf onFF))

theorem n3pVSel_tt (onTT onFF : Tree) :
    Tree.EvalC (n3pVSel onTT onFF) (gtBool true) onTT 2 :=
  (Tree.EvalC.tstem (Tree.EvalC.k onTT .leaf)).cast (by omega)

theorem n3pVSel_ff (onTT onFF : Tree) :
    Tree.EvalC (n3pVSel onTT onFF) (gtBool false) onFF 1 :=
  Tree.EvalC.tleaf _ _ _

/-- Read the verdict at `fst (fst m)`, select a branch, and apply the
selected branch to the whole `m`. -/
def n3pVGate (onTT onFF : Tree) : Tree :=
  .fork (.stem (gfbComp (n3pVSel onTT onFF) n3pIFetch)) gtiI

theorem n3pVGate_tt {onTT onFF X pay r : Tree} {n : Nat}
    (h : Tree.EvalC onTT (.fork (.fork (gtBool true) X) pay) r n) :
    Tree.EvalC (n3pVGate onTT onFF) (.fork (.fork (gtBool true) X) pay) r (n + 17) :=
  (Tree.EvalC.s
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _))
      (n3pVSel_tt onTT onFF))
    (gtiI_run _) h).cast (by omega)

theorem n3pVGate_ff {onTT onFF X pay r : Tree} {n : Nat}
    (h : Tree.EvalC onFF (.fork (.fork (gtBool false) X) pay) r n) :
    Tree.EvalC (n3pVGate onTT onFF) (.fork (.fork (gtBool false) X) pay) r (n + 16) :=
  (Tree.EvalC.s
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _))
      (n3pVSel_ff onTT onFF))
    (gtiI_run _) h).cast (by omega)

/-! ## The gated flow -/

/-- `fork (fork s q) pay ↦ fork (installer output on fork s q) pay`. -/
def n3pVStage : Tree := n3pIPair (gfbComp n3pInstT Tree.fstT) Tree.sndT

theorem n3pVStage_exec {s q pay o : Tree} {ni : Nat}
    (hi : Tree.EvalC n3pInstT (.fork s q) o ni) :
    Tree.EvalC n3pVStage (.fork (.fork s q) pay) (.fork o pay) (ni + 16) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) hi) (Tree.gcSnd _ _)).cast (by omega)

/-- Refusal branch: a constant `ff` paired with the returned state. It
contains no application of the stored code. -/
def n3pVFlowFF : Tree := n3pIPair (.fork .leaf .leaf) (gfbComp Tree.sndT Tree.fstT)

theorem n3pVFlowFF_exec (s' pay : Tree) :
    Tree.EvalC n3pVFlowFF (.fork (.fork (gtBool false) s') pay) (.fork (gtBool false) s') 17 :=
  (n3pIPair_exec (Tree.EvalC.k Tree.leaf _)
    (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _))).cast (by omega)

/-- `fork (fork b s') pay ↦ fork s' pay`. -/
def n3pVRepack : Tree := n3pIPair (gfbComp Tree.sndT Tree.fstT) Tree.sndT

theorem n3pVRepack_exec (b s' pay : Tree) :
    Tree.EvalC n3pVRepack (.fork (.fork b s') pay) (.fork s' pay) 22 :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _))
    (Tree.gcSnd _ _)).cast (by omega)

/-- Success branch: `tt`, the returned state, and the answer of the code
fetched from that state (`n3pIAnswer`, via `n3pIDisp`). -/
def n3pVFlowTT : Tree := n3pIPair (.fork .leaf (gtBool true)) (gfbComp n3pIAnswer n3pVRepack)

theorem n3pVFlowTT_exec {code rest pay r : Tree} {nu : Nat}
    (hu : Tree.EvalC code (.fork (.fork code rest) pay) r nu) :
    Tree.EvalC n3pVFlowTT (.fork (.fork (gtBool true) (.fork code rest)) pay)
      (.fork (gtBool true) (.fork (.fork code rest) r)) (nu + 51) := by
  have h3 : Tree.EvalC n3pIAnswer (.fork (.fork code rest) pay) (.fork (.fork code rest) r)
      (nu + 21) :=
    (n3pIPair_exec (Tree.gcFst _ _) (n3pIDisp_exec hu)).cast (by omega)
  have h2 : Tree.EvalC (gfbComp n3pIAnswer n3pVRepack)
      (.fork (.fork (gtBool true) (.fork code rest)) pay) (.fork (.fork code rest) r) (nu + 45) :=
    (r15NetCompose_cost (n3pVRepack_exec (gtBool true) (.fork code rest) pay) h3).cast (by omega)
  exact (n3pIPair_exec (Tree.EvalC.k (gtBool true) _) h2).cast (by omega)

/-- **The gated flow.** -/
def n3pVFlow : Tree := gfbComp (n3pVGate n3pVFlowTT n3pVFlowFF) n3pVStage

/-- **Gated success.** The installer run `hi` and the stored code's run `hu`
are the actual runs; the count is exact. -/
theorem n3pVFlow_ok {s q pay code rest r : Tree} {ni nu : Nat}
    (hi : Tree.EvalC n3pInstT (.fork s q) (.fork (gtBool true) (.fork code rest)) ni)
    (hu : Tree.EvalC code (.fork (.fork code rest) pay) r nu) :
    Tree.EvalC n3pVFlow (.fork (.fork s q) pay)
      (.fork (gtBool true) (.fork (.fork code rest) r)) (ni + nu + 86) :=
  (r15NetCompose_cost (n3pVStage_exec hi) (n3pVGate_tt (n3pVFlowTT_exec hu))).cast (by omega)

/-- **Gated refusal.** The only premise is the installer's own refusing run;
nothing is assumed about the stored code, which may diverge. The returned
state is passed through and the verdict `ff` is kept. -/
theorem n3pVFlow_refuse {s q pay s' : Tree} {ni : Nat}
    (hi : Tree.EvalC n3pInstT (.fork s q) (.fork (gtBool false) s') ni) :
    Tree.EvalC n3pVFlow (.fork (.fork s q) pay) (.fork (gtBool false) s') (ni + 51) :=
  (r15NetCompose_cost (n3pVStage_exec hi) (n3pVGate_ff (n3pVFlowFF_exec s' pay))).cast
    (by omega)

/-- Gated refusal from any refusing installer run: the count is exact on the
same installer trace, and it is the unique answer and count. -/
theorem n3pVFlow_refuse_run {s q pay s' : Tree}
    (h : Tree.Run n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s')) :
    ∃ k w, Tree.gcRunC n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s') k w ∧
      Tree.EvalC n3pVFlow (.fork (.fork s q) pay) (.fork (gtBool false) s') (w + 18 + 51) ∧
      ∀ r m, Tree.EvalC n3pVFlow (.fork (.fork s q) pay) r m →
        r = .fork (gtBool false) s' ∧ m = w + 18 + 51 := by
  obtain ⟨k, w, hw, he, -, -, -⟩ := n3pInstT_exec h
  have hg := n3pVFlow_refuse (pay := pay) he
  exact ⟨k, w, hw, hg, fun r m hm => hm.det hg⟩

/-- Gated success outputs are unique (answer and count). -/
theorem n3pVFlow_ok_unique {s q pay code rest r : Tree} {ni nu : Nat}
    (hi : Tree.EvalC n3pInstT (.fork s q) (.fork (gtBool true) (.fork code rest)) ni)
    (hu : Tree.EvalC code (.fork (.fork code rest) pay) r nu) :
    ∀ r' m, Tree.EvalC n3pVFlow (.fork (.fork s q) pay) r' m →
      r' = .fork (gtBool true) (.fork (.fork code rest) r) ∧ m = ni + nu + 86 :=
  fun _ _ hm => hm.det (n3pVFlow_ok hi hu)

/-- A refused output never equals a success-shaped output. -/
theorem n3pV_ff_ne_tt (s X : Tree) : Tree.fork (gtBool false) s ≠ Tree.fork (gtBool true) X := by
  intro h
  injection h with h1 h2
  exact absurd h1 (by decide)

/-! ## The gated chain -/

/-- `fork i1 rest2 ↦ fork (gated flow on i1) rest2`. -/
def n3pVPre : Tree := n3pIPair (gfbComp n3pVFlow Tree.fstT) Tree.sndT

theorem n3pVPre_exec {i1 rest2 o1 : Tree} {n1 : Nat} (h1 : Tree.EvalC n3pVFlow i1 o1 n1) :
    Tree.EvalC n3pVPre (.fork i1 rest2) (.fork o1 rest2) (n1 + 16) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) h1) (Tree.gcSnd _ _)).cast (by omega)

/-- `fork (fork tt (fork s1 a1)) (fork r2 p2) ↦ fork (fork s1 r2) p2`: the
second input is built from the state the first flow returned. -/
def n3pVBuild2 : Tree :=
  n3pIPair
    (n3pIPair (gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT)) (gfbComp Tree.fstT Tree.sndT))
    (gfbComp Tree.sndT Tree.sndT)

theorem n3pVBuild2_exec (b s1 a1 r2 p2 : Tree) :
    Tree.EvalC n3pVBuild2 (.fork (.fork b (.fork s1 a1)) (.fork r2 p2)) (.fork (.fork s1 r2) p2)
      51 :=
  (n3pIPair_exec
    (n3pIPair_exec
      (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _))
      (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)))
    (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))).cast (by omega)

/-- After a successful first flow: keep its output, run the second flow. -/
def n3pVChainTT : Tree := n3pIPair Tree.fstT (gfbComp n3pVFlow n3pVBuild2)

/-- After a refused first flow: keep its output; the second flow is not part
of this branch. -/
def n3pVChainFF : Tree := n3pIPair Tree.fstT (.fork .leaf .leaf)

/-- **The gated chain.** -/
def n3pVChain : Tree := gfbComp (n3pVGate n3pVChainTT n3pVChainFF) n3pVPre

/-- First flow succeeds: the second flow (success or refusal) runs on the
returned state, and both outputs are kept. -/
theorem n3pVChain_ok {i1 s1 a1 r2 p2 o2 : Tree} {n1 n2 : Nat}
    (h1 : Tree.EvalC n3pVFlow i1 (.fork (gtBool true) (.fork s1 a1)) n1)
    (h2 : Tree.EvalC n3pVFlow (.fork (.fork s1 r2) p2) o2 n2) :
    Tree.EvalC n3pVChain (.fork i1 (.fork r2 p2))
      (.fork (.fork (gtBool true) (.fork s1 a1)) o2) (n1 + n2 + 96) := by
  have ht : Tree.EvalC n3pVChainTT (.fork (.fork (gtBool true) (.fork s1 a1)) (.fork r2 p2))
      (.fork (.fork (gtBool true) (.fork s1 a1)) o2) (n2 + 61) :=
    (n3pIPair_exec (Tree.gcFst _ _)
      (r15NetCompose_cost (n3pVBuild2_exec (gtBool true) s1 a1 r2 p2) h2)).cast (by omega)
  exact (r15NetCompose_cost (n3pVPre_exec h1) (n3pVGate_tt ht)).cast (by omega)

/-- First flow refused: its output is kept with `leaf` in second place.
Nothing is assumed about the second request or payload. -/
theorem n3pVChain_refused1 {i1 X1 rest2 : Tree} {n1 : Nat}
    (h1 : Tree.EvalC n3pVFlow i1 (.fork (gtBool false) X1) n1) :
    Tree.EvalC n3pVChain (.fork i1 rest2) (.fork (.fork (gtBool false) X1) .leaf) (n1 + 43) := by
  have hf : Tree.EvalC n3pVChainFF (.fork (.fork (gtBool false) X1) rest2)
      (.fork (.fork (gtBool false) X1) .leaf) 9 :=
    (n3pIPair_exec (Tree.gcFst _ _) (Tree.EvalC.k Tree.leaf _)).cast (by omega)
  exact (r15NetCompose_cost (n3pVPre_exec h1) (n3pVGate_ff hf)).cast (by omega)

/-! ## Success inversion on encoded inputs (host premises explicit) -/

/-- **Inversion.** On an encoded state with a numeral allowance and an
encoded request, under the host premises, the installer either succeeds with
the translated state, whose target check holds by `gmD_ok`, exactly when the
allowance is positive and the three checks hold, or refuses with the whole
state otherwise. -/
theorem n3pVInst_inversion (code : Tree) (t : Nat) {P Q : Pres} {F : GmMorph}
    {ds : List Deriv} {J : Judgement} {d : Deriv}
    (hP : P.scoped = true) (hQ : Q.scoped = true) (hJ : gmArgsOK J) {r : Tree}
    (h : Tree.Run n3pIProg [.fork (n3pIState code P (Tree.num t) J d) (n3pIReq Q F ds)]
      n3pInstF r) :
    (∃ t', t = t' + 1 ∧
        r = .fork (gtBool true) (n3pIState code Q (Tree.num t') (gmJ F J) (gmD P Q F ds J d)) ∧
        check Q (gmJ F J) (gmD P Q F ds J d) = true ∧
        check P J d = true ∧ gmCheck P Q F ds = true ∧ gmRegular P ds = true) ∨
      (r = .fork (gtBool false) (n3pIState code P (Tree.num t) J d) ∧
        ¬ (0 < t ∧ check P J d = true ∧ gmCheck P Q F ds = true ∧ gmRegular P ds = true)) := by
  cases t with
  | zero =>
    right
    refine ⟨Tree.Run.det h (n3pInst_zero code (gtPres P) (gtJ J) (gtDeriv d) (gtPres Q)
      (guMorph F) (gtDerivs ds)), ?_⟩
    intro hh
    exact absurd hh.1 (by omega)
  | succ t =>
    cases hc : check P J d with
    | false =>
      right
      exact ⟨Tree.Run.det h (n3pInst_badSource code (Tree.num t) hc),
        fun hh => Bool.false_ne_true hh.2.1⟩
    | true =>
      cases hF : gmCheck P Q F ds with
      | false =>
        right
        exact ⟨Tree.Run.det h (n3pInst_missingLaw code (Tree.num t) hc hF),
          fun hh => Bool.false_ne_true hh.2.2.1⟩
      | true =>
        cases hR : gmRegular P ds with
        | false =>
          right
          exact ⟨Tree.Run.det h (n3pInst_nonRegular code (Tree.num t) hc hF hR),
            fun hh => Bool.false_ne_true hh.2.2.2⟩
        | true =>
          left
          have hT := gmD_ok hP hQ hF hR d hc hJ
          exact ⟨t, rfl, Tree.Run.det h (n3pInst_core code (Tree.num t) hc hF hR hT), hT,
            rfl, rfl, rfl⟩

/-! ## Concrete: a distinct task in `P2` with a certificate pair -/

/-- The second law of `P2`, `1 = 11`, distinct from the migrated certificate
(which is about `P2`'s first law). -/
def n3pVTask2J : Judgement :=
  .tmEq [r15DescSort] (n3pWord ([1] : List (Fin 2))) (n3pWord ([1, 1] : List (Fin 2))) r15DescSort

theorem n3pVTask2_P2 : check n3pKP2 n3pVTask2J (r15DescAxD 4) = true := by decide +kernel
theorem n3pVTask2_P2_wrong : check n3pKP2 n3pVTask2J (r15DescAxD 3) = false := by decide +kernel

def n3pVPay2a : Tree := r15NetProofPair n3pVTask2J (r15DescAxD 4)
def n3pVPay2b : Tree := r15NetProofPair n3pVTask2J (r15DescAxD 3)

/-- The second-flow payloads differ from the migrated certificate. -/
theorem n3pVPay2_distinct : n3pVPay2a ≠ n3pIPay2 ∧ n3pVPay2b ≠ n3pIPay2 := by
  constructor <;> decide +kernel

def n3pVU2a : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP2 n3pVTask2J (r15DescAxD 4))
def n3pVU2b : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP2 n3pVTask2J (r15DescAxD 3))

theorem n3pVU2a_eq : n3pVU2a = some (gtBool true, n3pIK n3pVU2a, n3pIW n3pVU2a) := by
  decide +kernel
theorem n3pVU2b_eq : n3pVU2b = some (gtBool false, n3pIK n3pVU2b, n3pIW n3pVU2b) := by
  decide +kernel

/-! ## Concrete gated flows -/

/-- First gated migration with the later `P1` task. -/
theorem n3pVFlow1 :
    Tree.EvalC n3pVFlow (.fork (.fork n3pIS0 n3pIR1) n3pIPayA)
      (.fork (gtBool true) (.fork n3pIS1 (gtBool true)))
      (n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) := by
  have hu := n3pUse_exact n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pITaskJ (r15DescAxD 4) (n3pIGc_trace n3pIUa_eq rfl)
  exact n3pVFlow_ok n3pIStep1_exact hu

/-- Second gated migration, from the state the first returned, with the
distinct `P2` task: accepted (`tt`) and wrong-axiom control (`ff`). -/
theorem n3pVFlow2 :
    Tree.EvalC n3pVFlow (.fork (.fork n3pIS1 n3pIR2) n3pVPay2a)
        (.fork (gtBool true) (.fork n3pIS2 (gtBool true)))
        (n3pIC2 + (1629 + n3pIW n3pVU2a + 18) + 86) ∧
      Tree.EvalC n3pVFlow (.fork (.fork n3pIS1 n3pIR2) n3pVPay2b)
        (.fork (gtBool true) (.fork n3pIS2 (gtBool false)))
        (n3pIC2 + (1629 + n3pIW n3pVU2b + 18) + 86) := by
  have ha := n3pUse_exact n3pUseT (.fork (Tree.num 0) (.fork (gtJ n3pKJ2) (gtDeriv n3pKC2)))
    n3pKP2 n3pVTask2J (r15DescAxD 4) (n3pIGc_trace n3pVU2a_eq rfl)
  have hb := n3pUse_exact n3pUseT (.fork (Tree.num 0) (.fork (gtJ n3pKJ2) (gtDeriv n3pKC2)))
    n3pKP2 n3pVTask2J (r15DescAxD 3) (n3pIGc_trace n3pVU2b_eq rfl)
  exact ⟨n3pVFlow_ok n3pIStep2_exact ha, n3pVFlow_ok n3pIStep2_exact hb⟩

/-- **Both gated migrations in one executed chain**, with the first answer
and both verdicts kept: the distinct `P2` task is accepted, and its
wrong-axiom control is rejected. -/
theorem n3pVChain_concrete :
    Tree.EvalC n3pVChain (.fork (.fork (.fork n3pIS0 n3pIR1) n3pIPayA) (.fork n3pIR2 n3pVPay2a))
        (.fork (.fork (gtBool true) (.fork n3pIS1 (gtBool true)))
          (.fork (gtBool true) (.fork n3pIS2 (gtBool true))))
        ((n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) +
          (n3pIC2 + (1629 + n3pIW n3pVU2a + 18) + 86) + 96) ∧
      Tree.EvalC n3pVChain (.fork (.fork (.fork n3pIS0 n3pIR1) n3pIPayA) (.fork n3pIR2 n3pVPay2b))
        (.fork (.fork (gtBool true) (.fork n3pIS1 (gtBool true)))
          (.fork (gtBool true) (.fork n3pIS2 (gtBool false))))
        ((n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) +
          (n3pIC2 + (1629 + n3pIW n3pVU2b + 18) + 86) + 96) :=
  ⟨n3pVChain_ok n3pVFlow1 n3pVFlow2.1, n3pVChain_ok n3pVFlow1 n3pVFlow2.2⟩

/-! ## Concrete gated refusals -/

/-- A third migration from `S2` is refused at zero allowance, for any request
of the encoded shape and any payload. The output is `fork ff S2`, which is
unique and never success-shaped. -/
theorem n3pVThird_refused (Q : Pres) (F : GmMorph) (ds : List Deriv) (pay : Tree) :
    ∃ n, Tree.EvalC n3pVFlow (.fork (.fork n3pIS2 (n3pIReq Q F ds)) pay)
        (.fork (gtBool false) n3pIS2) n ∧
      ∀ r m, Tree.EvalC n3pVFlow (.fork (.fork n3pIS2 (n3pIReq Q F ds)) pay) r m →
        r = .fork (gtBool false) n3pIS2 ∧ m = n := by
  obtain ⟨_, w, _, he, hu⟩ := n3pVFlow_refuse_run (pay := pay) (n3pIStep3_zero Q F ds)
  exact ⟨w + 18 + 51, he, hu⟩

/-- `S0` carrying a stale proof: `S1`'s evidence `(J1, C1)`, which `P0`
rejects. -/
def n3pVS0stale : Tree := n3pIState n3pUseT n3pKP0 (Tree.num 2) n3pKJ1 n3pKC1

/-- Stale proof: the installer's executed source check refuses it, and the
gated flow keeps the whole state. -/
theorem n3pVStaleProof (pay : Tree) :
    Tree.Run n3pIProg [.fork n3pVS0stale n3pIR1] n3pInstF (.fork (gtBool false) n3pVS0stale) ∧
      ∃ n, Tree.EvalC n3pVFlow (.fork (.fork n3pVS0stale n3pIR1) pay)
        (.fork (gtBool false) n3pVS0stale) n := by
  have h := n3pInst_badSource n3pUseT (Tree.num 1) (Q := n3pKP1) (F := n3pKF1) (ds := n3pKD1)
    n3pIKC1_P0
  obtain ⟨_, w, _, he, _⟩ := n3pVFlow_refuse_run (pay := pay) h
  exact ⟨h, w + 18 + 51, he⟩

/-- A request whose target lacks the image of a source law (Controller's
`n3pK_changedLaw`: missing target law). -/
def n3pVRMissing : Tree := n3pIReq (n3pPres 2 [([0, 0], [])]) n3pKF2 n3pKD2

/-- Missing target law: refused at `S1` by the executed morphism check, with
the whole state kept. -/
theorem n3pVMissingTargetLaw (pay : Tree) :
    Tree.Run n3pIProg [.fork n3pIS1 n3pVRMissing] n3pInstF (.fork (gtBool false) n3pIS1) ∧
      ∃ n, Tree.EvalC n3pVFlow (.fork (.fork n3pIS1 n3pVRMissing) pay)
        (.fork (gtBool false) n3pIS1) n := by
  have h := n3pInst_missingLaw n3pUseT (Tree.num 0) n3pKC1_checked n3pK_changedLaw
  obtain ⟨_, w, _, he, _⟩ := n3pVFlow_refuse_run (pay := pay) h
  exact ⟨h, w + 18 + 51, he⟩

/-- **Chain, second step refused.** `S1 → S2` succeeds with the distinct
`P2` task; the next migration from `S2` is refused at zero. The refusal is
visible as `fork ff S2` in the second place. -/
theorem n3pVChain_secondRefused (Q : Pres) (F : GmMorph) (ds : List Deriv) (p2 : Tree) :
    ∃ n, Tree.EvalC n3pVChain
      (.fork (.fork (.fork n3pIS1 n3pIR2) n3pVPay2a) (.fork (n3pIReq Q F ds) p2))
      (.fork (.fork (gtBool true) (.fork n3pIS2 (gtBool true))) (.fork (gtBool false) n3pIS2)) n := by
  obtain ⟨_, w, _, he, _⟩ := n3pVFlow_refuse_run (pay := p2) (n3pIStep3_zero Q F ds)
  exact ⟨_, n3pVChain_ok n3pVFlow2.1 he⟩

/-- **Chain, first step refused.** Starting at `S2`, the first migration is
refused, and the second flow does not run (`leaf` in second place) for any
second request and payload. -/
theorem n3pVChain_firstRefused (Q : Pres) (F : GmMorph) (ds : List Deriv) (p1 rest2 : Tree) :
    ∃ n, Tree.EvalC n3pVChain (.fork (.fork (.fork n3pIS2 (n3pIReq Q F ds)) p1) rest2)
      (.fork (.fork (gtBool false) n3pIS2) .leaf) n := by
  obtain ⟨_, w, _, he, _⟩ := n3pVFlow_refuse_run (pay := p1) (n3pIStep3_zero Q F ds)
  exact ⟨_, n3pVChain_refused1 he⟩

end TreeCalculus.Gat
