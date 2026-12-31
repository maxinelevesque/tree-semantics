/-
# N3: a composed chain of produced migrations, with classified nested outcomes

`GatDescentPushProducer` composes the executed obligation producer before the
gated flow, but its two concrete migrations were separate derivations: the
second started from the value `S1` (review P-4). This file composes
`produce → n3pVFlow → produce → n3pVFlow` in one tree, `n3pZChain`. The
second producer reads the presentation, evidence and counter from the state
the first flow actually returned. The 16 earlier push files are unchanged.

**Outcome schema of one produced flow** `n3pPFlow`, read in nested order:
- `fork ff s`: production failed; `s` is the input state;
- `fork tt (fork ff s')`: production succeeded and installation was refused;
  `s'` is the installer's returned state (the whole input state, for every
  installer refusal theorem);
- `fork tt (fork tt (fork s' a))`: production and installation succeeded;
  `a` is the answer of the code stored in `s'` on the payload.

**Policy.** The chain continues only when *both* the production verdict and
the installation verdict are `tt`. The task answer `a` is not a gate: a
successful installation whose task answer is `ff` continues. A task-answer
`ff` sits in a different position from an installation `ff` and from a
production `ff`, and the three shapes are distinct trees (`n3pZ_inst_ne`,
`n3pV_ff_ne_tt`).

**Chain** `n3pZChain` on `fork i1 (fork pr2 pay2)`:
- both verdicts `tt`: the output is `fork o1 o2`, where `o2` is the produced
  flow on `fork (fork s1 pr2) pay2` and `s1` is taken from `o1`;
- otherwise the output is `fork o1 leaf`.

`o1`, which contains the first answer and both verdicts, is always kept. The
stop branches are a constant paired with a projection and contain no second
flow (branch construction, not a trace claim).

**Exact EvalC overheads** (reduction-rule applications; distinct from FO
steps and weights, serialized size and physical cost):
- both steps run: `n1 + n2 + 129`;
- produced but installation refused: `n1 + 68`;
- production failed: `n1 + 43`.

Every output and count is unique by `EvalC.det`.

**Termination.** Refusal and stop paths need no run of any stored code. A
success path exists only if the stored code terminates on the exact new state
and payload: the premises `h1`/`h2`, and `hu` in the Producer's
`n3pPFlow_unary_ok`. For an arbitrary stored code no success output is
claimed, and divergent second-step code yields no chain output at all
(Verdict V-3). For `code = n3pUseT` with a proof-pair payload this premise is
discharged from the actual use semantics (`n3pZUnary_use`), and
`n3pZClassify` gives a complete classification on that exact domain.

**Classification domain** (`n3pZClassify`). For each of:
- the unary word family under containment `hE`;
- `gmArgsOK J` (host);
- code `n3pUseT`;
- a numeral allowance `num t`;
- any evidence pair `(J, d)` and any proof-pair payload;

the composite outputs exactly one of:
- installed (`t > 0` and the source check holds), with the answer
  `check Q J2 d2`;
- produced but refused (`t = 0`, or the source check fails).

It is not a raw totality claim, and it makes no claim outside the family.

**Concrete.**
- The chain S0 → S1 → S2 (counters 2 → 1 → 0) with the distinct P1 and P2
  tasks, in one derivation, at exact counts. The P2 wrong-axiom variant gives
  a task-answer `ff` with installation `tt`.
- P-1 control: S0 carrying a stale proof gives `fork tt (fork ff S0stale)`.
- Exhausted control: a self-migration request at S2 is produced and then
  refused at zero.

**Not claimed.**
- No authentication, ledger or replay protection: the counter is
  self-asserted, copies replay and uses are unmetered.
- The code is fixed generic code, copied and not generated.
- The host chooses `Q`/`F`, and their encoding is unpriced.
- No input-size, serialized-size or physical bound, and no axiom audit.
- No producer correctness outside the unary family.
- The old `n3pIFlow`/`n3pIChain` remain non-certifying and are not used.

Status: source draft, not compiled.
-/
import TreeCalculus.GatDescentPushProducer

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Gates and their parts -/

/-- A gate that reads a verdict through any `fetch` tree. -/
def n3pZGate (fetch onTT onFF : Tree) : Tree := .fork (.stem (gfbComp (n3pVSel onTT onFF) fetch)) gtiI

theorem n3pZGate_tt {fetch onTT onFF m r : Tree} {f n : Nat}
    (hf : Tree.EvalC fetch m (gtBool true) f) (h : Tree.EvalC onTT m r n) :
    Tree.EvalC (n3pZGate fetch onTT onFF) m r (n + f + 9) :=
  (Tree.EvalC.s (r15NetCompose_cost hf (n3pVSel_tt onTT onFF)) (gtiI_run _) h).cast (by omega)

theorem n3pZGate_ff {fetch onTT onFF m r : Tree} {f n : Nat}
    (hf : Tree.EvalC fetch m (gtBool false) f) (h : Tree.EvalC onFF m r n) :
    Tree.EvalC (n3pZGate fetch onTT onFF) m r (n + f + 8) :=
  (Tree.EvalC.s (r15NetCompose_cost hf (n3pVSel_ff onTT onFF)) (gtiI_run _) h).cast (by omega)

/-- The installation verdict of `o1` in `m1 = fork o1 rest`, where
`o1 = fork bP (fork bI W)`. -/
def n3pZFetchI : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT)

theorem n3pZFetchI_exec (bP bI W rest : Tree) :
    Tree.EvalC n3pZFetchI (.fork (.fork bP (.fork bI W)) rest) bI 16 :=
  (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _)).cast
    (by omega)

/-- Stop: keep `o1`, put `leaf` in second place. -/
def n3pZKeep : Tree := n3pIPair Tree.fstT (.fork .leaf .leaf)

theorem n3pZKeep_exec (o rest : Tree) : Tree.EvalC n3pZKeep (.fork o rest) (.fork o .leaf) 9 :=
  (n3pIPair_exec (Tree.gcFst _ _) (Tree.EvalC.k Tree.leaf _)).cast (by omega)

/-- `fork (fork bP (fork bI (fork s1 a1))) (fork pr2 pay2) ↦ fork (fork s1 pr2) pay2`:
the second input, built from the state the first flow returned. -/
def n3pZBuild2 : Tree :=
  n3pIPair
    (n3pIPair (gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.sndT Tree.fstT)))
      (gfbComp Tree.fstT Tree.sndT))
    (gfbComp Tree.sndT Tree.sndT)

theorem n3pZBuild2_exec (bP bI s1 a1 pr2 pay2 : Tree) :
    Tree.EvalC n3pZBuild2 (.fork (.fork bP (.fork bI (.fork s1 a1))) (.fork pr2 pay2))
      (.fork (.fork s1 pr2) pay2) 59 :=
  (n3pIPair_exec
    (n3pIPair_exec
      (r15NetCompose_cost
        (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _)) (Tree.gcSnd _ _))
        (Tree.gcFst _ _))
      (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)))
    (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))).cast (by omega)

/-- Continue: keep `o1` and run the second produced flow. -/
def n3pZContinue : Tree := n3pIPair Tree.fstT (gfbComp n3pPFlow n3pZBuild2)

def n3pZGate2 : Tree := n3pZGate n3pZFetchI n3pZContinue n3pZKeep

/-- `fork i1 rest ↦ fork (first produced flow on i1) rest`. -/
def n3pZPre : Tree := n3pIPair (gfbComp n3pPFlow Tree.fstT) Tree.sndT

theorem n3pZPre_exec {i1 rest o1 : Tree} {n1 : Nat} (h1 : Tree.EvalC n3pPFlow i1 o1 n1) :
    Tree.EvalC n3pZPre (.fork i1 rest) (.fork o1 rest) (n1 + 16) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) h1) (Tree.gcSnd _ _)).cast (by omega)

/-- **The composed produced chain.** Gate 1 reads the production verdict,
gate 2 the installation verdict. -/
def n3pZChain : Tree := gfbComp (n3pVGate n3pZGate2 n3pZKeep) n3pZPre

/-! ## Chain theorems -/

/-- Both verdicts of the first step are `tt`: the second produced flow runs on
the returned state `s1`. Its outcome, of any shape, is kept with `o1`. -/
theorem n3pZChain_ok {i1 s1 a1 pr2 pay2 o2 : Tree} {n1 n2 : Nat}
    (h1 : Tree.EvalC n3pPFlow i1 (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) n1)
    (h2 : Tree.EvalC n3pPFlow (.fork (.fork s1 pr2) pay2) o2 n2) :
    Tree.EvalC n3pZChain (.fork i1 (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n1 + n2 + 129) := by
  have hc : Tree.EvalC n3pZContinue
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n2 + 69) :=
    (n3pIPair_exec (Tree.gcFst _ _)
      (r15NetCompose_cost (n3pZBuild2_exec (gtBool true) (gtBool true) s1 a1 pr2 pay2) h2)).cast
      (by omega)
  have hg2 : Tree.EvalC n3pZGate2
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n2 + 94) :=
    (n3pZGate_tt (n3pZFetchI_exec (gtBool true) (gtBool true) (.fork s1 a1) (.fork pr2 pay2)) hc).cast
      (by omega)
  exact (r15NetCompose_cost (n3pZPre_exec h1) (n3pVGate_tt hg2)).cast (by omega)

/-- Produced, installation refused: the step stops, keeping `o1`. Nothing is
assumed about the second request or payload, or about any stored code. -/
theorem n3pZChain_instRefused {i1 X rest2 : Tree} {n1 : Nat}
    (h1 : Tree.EvalC n3pPFlow i1 (.fork (gtBool true) (.fork (gtBool false) X)) n1) :
    Tree.EvalC n3pZChain (.fork i1 rest2)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) (n1 + 68) := by
  have hg2 : Tree.EvalC n3pZGate2 (.fork (.fork (gtBool true) (.fork (gtBool false) X)) rest2)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) 33 :=
    (n3pZGate_ff (n3pZFetchI_exec (gtBool true) (gtBool false) X rest2) (n3pZKeep_exec _ _)).cast
      (by omega)
  exact (r15NetCompose_cost (n3pZPre_exec h1) (n3pVGate_tt hg2)).cast (by omega)

/-- Production failed: the step stops, keeping `o1`. -/
theorem n3pZChain_prodFailed {i1 X rest2 : Tree} {n1 : Nat}
    (h1 : Tree.EvalC n3pPFlow i1 (.fork (gtBool false) X) n1) :
    Tree.EvalC n3pZChain (.fork i1 rest2) (.fork (.fork (gtBool false) X) .leaf) (n1 + 43) :=
  (r15NetCompose_cost (n3pZPre_exec h1) (n3pVGate_ff (n3pZKeep_exec _ _))).cast (by omega)

/-- Output and count of the chain are unique. -/
theorem n3pZChain_det {x r r' : Tree} {k k' : Nat} (h : Tree.EvalC n3pZChain x r k)
    (h' : Tree.EvalC n3pZChain x r' k') : r = r' ∧ k = k' :=
  h.det h'

/-- Output and count of a produced flow are unique (P-6). -/
theorem n3pZPFlow_det {x r r' : Tree} {k k' : Nat} (h : Tree.EvalC n3pPFlow x r k)
    (h' : Tree.EvalC n3pPFlow x r' k') : r = r' ∧ k = k' :=
  h.det h'

/-- The installed shape and the produced-but-refused shape are distinct trees. -/
theorem n3pZ_inst_ne (X Y : Tree) :
    Tree.fork (gtBool true) (Tree.fork (gtBool true) X) ≠
      Tree.fork (gtBool true) (Tree.fork (gtBool false) Y) := by
  intro h
  injection h with h1 h2
  exact n3pV_ff_ne_tt Y X h2.symm

/-! ## Produced, then refused by the installer (P-1) -/

/-- **Generic produced-then-refused.** From the actual producer run and any
refusing installer Run on the produced request: the composite outputs
`fork tt (fork ff s')` at an exact count on the same installer trace, and
uniquely. There is no premise about the stored code. -/
theorem n3pZPFlow_instRefused {s pr pay q s' : Tree} {np : Nat}
    (hp : Tree.EvalC n3pProdT (.fork s pr) (.stem q) np)
    (h : Tree.Run n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s')) :
    ∃ k w, Tree.gcRunC n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s') k w ∧
      Tree.EvalC n3pPFlow (.fork (.fork s pr) pay) (.fork (gtBool true) (.fork (gtBool false) s'))
        (np + (w + 18 + 51) + 86) ∧
      ∀ r m, Tree.EvalC n3pPFlow (.fork (.fork s pr) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) s') ∧ m = np + (w + 18 + 51) + 86 := by
  obtain ⟨k, w, hw, hv, -⟩ := n3pVFlow_refuse_run (pay := pay) h
  have hf := n3pPFlow_produced hp hv
  exact ⟨k, w, hw, hf, fun r m hm => hm.det hf⟩

/-- The producer accepts the stale `S0` (its presentation `P0` is unchanged)
and returns the hand-written request `n3pIR1`. -/
theorem n3pZStaleProd : Tree.Run n3pPProg [.fork n3pVS0stale n3pPR1] n3pPProdF (.stem n3pIR1) := by
  have h := n3pPProd_run n3pUseT (n3pPres 1 n3pKLaws0) (Tree.num 2) n3pKJ1 n3pKC1
    (n3pPres 2 n3pKLaws1) (n3pMorph n3pKSig1 n3pKLaws0)
  rw [n3pPLoopS_unary n3pKSig1 n3pKLaws0 n3pKLaws1 n3pPCont1, n3pPKD1_eq] at h
  exact h

/-- **P-1 control.** The outer verdict is `tt` (produced), the inner one `ff`
(the installer's executed source check refuses the stale proof). The whole
stale state is kept. -/
theorem n3pZStaleControl (pay : Tree) :
    ∃ n, Tree.EvalC n3pPFlow (.fork (.fork n3pVS0stale n3pPR1) pay)
        (.fork (gtBool true) (.fork (gtBool false) n3pVS0stale)) n ∧
      ∀ r m, Tree.EvalC n3pPFlow (.fork (.fork n3pVS0stale n3pPR1) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) n3pVS0stale) ∧ m = n := by
  obtain ⟨_, _, _, hp, _⟩ := n3pProdT_exec n3pZStaleProd
  obtain ⟨_, _, _, hf, hu⟩ := n3pZPFlow_instRefused (pay := pay) hp (n3pVStaleProof pay).1
  exact ⟨_, hf, hu⟩

/-- In a chain, the stale first step stops before any second production. -/
theorem n3pZChain_stale (pay1 rest2 : Tree) :
    ∃ n, Tree.EvalC n3pZChain (.fork (.fork (.fork n3pVS0stale n3pPR1) pay1) rest2)
      (.fork (.fork (gtBool true) (.fork (gtBool false) n3pVS0stale)) .leaf) n := by
  obtain ⟨_, hf, _⟩ := n3pZStaleControl pay1
  exact ⟨_, n3pZChain_instRefused hf⟩

/-! ## `code = n3pUseT`: the stored-code premise discharged -/

/-- **Unary family, with the stored code the fixed use program.** The success
run's `hu` comes from the actual use semantics (`n3pUse_run`), not from a
premise. Still premises: containment `hE`, the source check `hc`, and
`gmArgsOK J`. -/
theorem n3pZUnary_use {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') (a : Tree)
    {J : Judgement} {d : Deriv} (hc : check (n3pPres n E) J d = true) (hJ : gmArgsOK J)
    (J2 : Judgement) (d2 : Deriv) :
    ∃ N, Tree.EvalC n3pPFlow
        (.fork (.fork (n3pIState n3pUseT (n3pPres n E) (.stem a) J d)
          (n3pPReq (n3pPres m E') (n3pMorph σ E))) (r15NetProofPair J2 d2))
        (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pPres m E') a
          (gmJ (n3pMorph σ E) J)
          (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d))
          (gtBool (check (n3pPres m E') J2 d2))))) N ∧
      ∀ r k, Tree.EvalC n3pPFlow
          (.fork (.fork (n3pIState n3pUseT (n3pPres n E) (.stem a) J d)
            (n3pPReq (n3pPres m E') (n3pMorph σ E))) (r15NetProofPair J2 d2)) r k →
        r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pPres m E') a
          (gmJ (n3pMorph σ E) J)
          (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d))
          (gtBool (check (n3pPres m E') J2 d2)))) ∧ k = N := by
  have hrun := n3pUse_run n3pUseT
    (.fork a (.fork (gtJ (gmJ (n3pMorph σ E) J))
      (gtDeriv (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d))))
    (n3pPres m E') J2 d2
  obtain ⟨_, _, _, hu, _⟩ := n3pUseT_exec hrun
  obtain ⟨N, hN⟩ := n3pPFlow_unary_ok σ E E' hE n3pUseT a hc hJ hu
  exact ⟨N, hN, fun r k hm => hm.det hN⟩

/-! ## Classification on an exact encoded domain (part of V-1) -/

/-- **Classification.** The domain:
- the unary word family under containment;
- host `gmArgsOK J`;
- stored code `n3pUseT`;
- a numeral allowance `num t`;
- any evidence pair `(J, d)` and any proof-pair payload `(J2, d2)`.

On it, the produced flow has exactly one output and count. That output is
either installed, when `t > 0` and the source check holds, with the use answer
`check Q J2 d2` on the returned state; or produced and refused, keeping the
whole state, when `t = 0` or the source check fails. Production always
succeeds on this domain. -/
theorem n3pZClassify {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') (t : Nat)
    {J : Judgement} {d : Deriv} (hJ : gmArgsOK J) (J2 : Judgement) (d2 : Deriv) :
    ∃ o N, Tree.EvalC n3pPFlow
        (.fork (.fork (n3pIState n3pUseT (n3pPres n E) (Tree.num t) J d)
          (n3pPReq (n3pPres m E') (n3pMorph σ E))) (r15NetProofPair J2 d2)) o N ∧
      (∀ r k, Tree.EvalC n3pPFlow
          (.fork (.fork (n3pIState n3pUseT (n3pPres n E) (Tree.num t) J d)
            (n3pPReq (n3pPres m E') (n3pMorph σ E))) (r15NetProofPair J2 d2)) r k →
        r = o ∧ k = N) ∧
      ((∃ t', t = t' + 1 ∧ check (n3pPres n E) J d = true ∧
          o = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pPres m E')
            (Tree.num t') (gmJ (n3pMorph σ E) J)
            (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d))
            (gtBool (check (n3pPres m E') J2 d2))))) ∨
        ((t = 0 ∨ check (n3pPres n E) J d = false) ∧
          o = .fork (gtBool true) (.fork (gtBool false)
            (n3pIState n3pUseT (n3pPres n E) (Tree.num t) J d)))) := by
  have hrun := n3pPProd_run n3pUseT (n3pPres n E) (Tree.num t) J d (n3pPres m E') (n3pMorph σ E)
  rw [n3pPLoopS_unary σ E E' hE] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pProdT_exec hrun
  cases t with
  | zero =>
    have hz := n3pInst_zero n3pUseT (gtPres (n3pPres n E)) (gtJ J) (gtDeriv d)
      (gtPres (n3pPres m E')) (guMorph (n3pMorph σ E)) (gtDerivs (n3pOblD n m σ E E'))
    obtain ⟨_, _, _, hf, hu⟩ := n3pZPFlow_instRefused (pay := r15NetProofPair J2 d2) hp hz
    exact ⟨_, _, hf, hu, Or.inr ⟨Or.inl rfl, rfl⟩⟩
  | succ t =>
    cases hc : check (n3pPres n E) J d with
    | false =>
      have hb := n3pInst_badSource n3pUseT (Tree.num t) (Q := n3pPres m E') (F := n3pMorph σ E)
        (ds := n3pOblD n m σ E E') hc
      obtain ⟨_, _, _, hf, hu⟩ := n3pZPFlow_instRefused (pay := r15NetProofPair J2 d2) hp hb
      exact ⟨_, _, hf, hu, Or.inr ⟨Or.inr rfl, rfl⟩⟩
    | true =>
      have hacc := n3pOblD_accepted σ E E' hE
      have hi := n3pInst_ok n3pUseT (Tree.num t) (Pres.scoped_of_WF (n3pPres_WF n E))
        (Pres.scoped_of_WF (n3pPres_WF m E')) hc hacc.1 hacc.2 hJ
      obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
      have hrunU := n3pUse_run n3pUseT
        (.fork (Tree.num t) (.fork (gtJ (gmJ (n3pMorph σ E) J))
          (gtDeriv (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d))))
        (n3pPres m E') J2 d2
      obtain ⟨_, _, _, hu, _⟩ := n3pUseT_exec hrunU
      have hf := n3pPFlow_produced hp (n3pVFlow_ok hie hu)
      exact ⟨_, _, hf, fun r k hm => hm.det hf, Or.inl ⟨t, rfl, rfl, rfl⟩⟩

/-! ## Concrete: S0 → S1 → S2 in one chain, distinct tasks, counters 2 → 1 → 0 -/

/-- The second produced migration with the P2 wrong-axiom control: installed
(`tt`), task answer `ff`. -/
theorem n3pZPFlow2b :
    Tree.EvalC n3pPFlow (.fork (.fork n3pIS1 n3pPR2) n3pVPay2b)
      (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS2 (gtBool false))))
      (n3pIW n3pPGc2 + 18 + (n3pIC2 + (1629 + n3pIW n3pVU2b + 18) + 86) + 86) :=
  n3pPFlow_produced n3pPHp2 n3pVFlow2.2

/-- **Both produced migrations in one executed chain.** The second producer
reads `P1`, the evidence `(J1, C1)` and the counter `num 1` from the state the
first flow returned. The P1 task answers `tt`. The P2 task answers `tt`, and
its wrong-axiom variant answers `ff` while installation still reports `tt`.
Counts are exact (kernel-evaluated weights, not quoted). -/
theorem n3pZChain_concrete :
    Tree.EvalC n3pZChain
        (.fork (.fork (.fork n3pIS0 n3pPR1) n3pIPayA) (.fork n3pPR2 n3pVPay2a))
        (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS1 (gtBool true))))
          (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS2 (gtBool true)))))
        ((n3pIW n3pPGc1 + 18 + (n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) + 86) +
          (n3pIW n3pPGc2 + 18 + (n3pIC2 + (1629 + n3pIW n3pVU2a + 18) + 86) + 86) + 129) ∧
      Tree.EvalC n3pZChain
        (.fork (.fork (.fork n3pIS0 n3pPR1) n3pIPayA) (.fork n3pPR2 n3pVPay2b))
        (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS1 (gtBool true))))
          (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS2 (gtBool false)))))
        ((n3pIW n3pPGc1 + 18 + (n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) + 86) +
          (n3pIW n3pPGc2 + 18 + (n3pIC2 + (1629 + n3pIW n3pVU2b + 18) + 86) + 86) + 129) :=
  ⟨n3pZChain_ok n3pPFlow1 n3pPFlow2, n3pZChain_ok n3pPFlow1 n3pZPFlow2b⟩

/-! ## Exhausted control: produced at `S2`, refused at zero -/

def n3pZSigId : Fin 2 → Fin 2 := fun i => i

/-- A self-migration request for `P2` (identity symbol map). -/
def n3pZPRself : Tree := n3pPReq n3pKP2 (n3pMorph n3pZSigId n3pKLaws2)

theorem n3pZContSelf : ∀ q ∈ n3pKLaws2, r15DescMapEq n3pZSigId q ∈ n3pKLaws2 := by decide

/-- Production succeeds at `S2`, and the installer refuses the produced
request because the allowance is zero. -/
theorem n3pZSelfProd :
    ∃ q, Tree.Run n3pPProg [.fork n3pIS2 n3pZPRself] n3pPProdF (.stem q) ∧
      Tree.Run n3pIProg [.fork n3pIS2 q] n3pInstF (.fork (gtBool false) n3pIS2) := by
  have h := n3pPProd_run n3pUseT (n3pPres 2 n3pKLaws2) (Tree.num 0) n3pKJ2 n3pKC2
    (n3pPres 2 n3pKLaws2) (n3pMorph n3pZSigId n3pKLaws2)
  rw [n3pPLoopS_unary n3pZSigId n3pKLaws2 n3pKLaws2 n3pZContSelf] at h
  exact ⟨_, h, n3pIStep3_zero (n3pPres 2 n3pKLaws2) (n3pMorph n3pZSigId n3pKLaws2)
    (n3pOblD 2 2 n3pZSigId n3pKLaws2 n3pKLaws2)⟩

/-- **Exhausted**: outer `tt`, inner `ff`, the state `S2` kept, unique. -/
theorem n3pZExhausted (pay : Tree) :
    ∃ n, Tree.EvalC n3pPFlow (.fork (.fork n3pIS2 n3pZPRself) pay)
        (.fork (gtBool true) (.fork (gtBool false) n3pIS2)) n ∧
      ∀ r m, Tree.EvalC n3pPFlow (.fork (.fork n3pIS2 n3pZPRself) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) n3pIS2) ∧ m = n := by
  obtain ⟨_, hp, hi⟩ := n3pZSelfProd
  obtain ⟨_, _, _, hpe, _⟩ := n3pProdT_exec hp
  obtain ⟨_, _, _, hf, hu⟩ := n3pZPFlow_instRefused (pay := pay) hpe hi
  exact ⟨_, hf, hu⟩

/-- In a chain from `S1`: the first step installs `S2` (counter `0`), and the
next produced step is refused at zero. Both outcomes are kept. -/
theorem n3pZChain_exhausted (pay2 : Tree) :
    ∃ n, Tree.EvalC n3pZChain
      (.fork (.fork (.fork n3pIS1 n3pPR2) n3pVPay2a) (.fork n3pZPRself pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS2 (gtBool true))))
        (.fork (gtBool true) (.fork (gtBool false) n3pIS2))) n := by
  obtain ⟨_, he, _⟩ := n3pZExhausted pay2
  exact ⟨_, n3pZChain_ok n3pPFlow2 he⟩

end TreeCalculus.Gat
