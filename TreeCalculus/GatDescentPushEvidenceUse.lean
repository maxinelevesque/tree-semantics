/-
# N3, an evidence-consuming stored code for the installed state

In every earlier flow the stored code is `n3pUseT`. It reads only the
presentation field of the state and checks a payload certificate, so the
later answer never depends on the carried judgement or derivation (TCR-1).
This file adds one new stored code, `n3pECUseT`. Its answer is computed from
the carried evidence of the actual state it is run on. All 20 compiled push
files are unchanged; the new table `n3pECProg` extends the frozen
`n3pIProg` by one function.

**The program** (`n3pECUseF`, index 98 of `n3pECProg`). Its input is
`fork state pay`, with `state = fork code (fork Pt (fork al (fork Jt dt)))`
(the layout of `n3pIState`) and `pay = gtJ J2`, a requested judgement only
and no certificate. It destructures the state, then:
- compares `pay` with the carried judgement tree `Jt` (function 0, tree
  equality). If they differ the answer is `ff`;
- otherwise it runs the original checker (function 5) on the state's own
  presentation `Pt`, the carried judgement `Jt` and the carried derivation
  `dt`.

`n3pECUse_run`/`n3pECUse_exact` give the answer
`gtBool (decide (gtJ J2 = gtJ J) && check Q J d)` on every state
`n3pIState code Q al J d`, with a unique count `w + 18`.

**What this is, exactly.** The stored code **re-checks the carried evidence**
under the carried presentation, and answers whether that evidence proves the
requested judgement. It is not a distinct later proof task. It does not use
the carried proof as a premise to derive anything else, and it is not
arbitrary downstream proof use. On an installed state the re-check
necessarily succeeds: the installer has already target-checked the same
evidence (`gmD_ok`, returned as `hT` in `n3pECFlow_family`). On the family
the answer therefore reduces to "is the requested judgement the carried
one". What changes the answer is the content of the evidence fields of the
state the code is run on.

**Composition through the actual flow** (`n3pECFlow_family`). The source
state stores `n3pECUseT` as its code. The steps are:
- the TI producer produces `ds`;
- the unchanged installer checks and returns
  `n3pIState n3pECUseT Q a (gmJ F J) (gmD P Q F ds J d)`;
- the gate `n3pVFlow_ok` runs the code **fetched from that returned state**
  on it, with the payload.

No host certificate takes part: the payload is a judgement tree. The answer
is unique, and so is the count.

**Concretes** (the law-bearing migration of `GatDescentPushTIControls`).
- `n3pECFlow_migrate`: requesting `J2 = gmJ F J0` from the returned state
  answers `tt`.
- `n3pECOld`: the same code and payload on the old state answers `ff`. The
  old state's carried judgement is the source law, not `J2`.
- `n3pECAltered`, the matched altered-evidence control: the returned-state
  shape with the same code, presentation `Q`, allowance `num 0` and carried
  judgement, but the carried derivation replaced by `n3pMVAxD 1 2`. That
  derivation fails `check` (kernel), so the answer is `ff`.
- Refusals keep the existing gates:
  - `n3pECFlow_missing`: missing translated declaration with the new code
    gives `fork ff state`;
  - `n3pECFlow_zero`: a zero allowance with the classification's `n3pUseT`
    and a proof-pair payload is produced, then refused at the allowance gate,
    giving `fork tt (fork ff state)`. This is an in-domain outcome-(b)
    witness for `n3pTCClassify` (TCR-3).
- `n3pECQneP`: `Q ≠ P`, as a corollary of the two certificate checks.

**Not claimed.**
- No chain, cost or size layer, axiom audit or strictness generalization.
- No count formula beyond `w + 18` for the stored code itself.
- Encoded inputs only; no raw totality.
- `Q` and `F` are host-chosen, and encoding is unpriced.
- The code is fixed and copied; the counter is per lineage and forgeable;
  uses are unmetered; copies can be replayed. No authentication.
- No non-derivability claim.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushTIControls

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## The program -/

/-- The evidence-consuming use body; argument `fork state (gtJ J2)`. After the
five destructurings the environment is
`[dt, Jt, r3, al, r2, Pt, r1, code, pay, s, x]`. -/
def n3pECUseF : Tree.FO :=
  .case (.var 0) .leaf .leaf                            -- x = fork s pay
    (.case (.var 1) .leaf .leaf                         -- s = fork code r1
      (.case (.var 0) .leaf .leaf                       -- r1 = fork Pt r2
        (.case (.var 0) .leaf .leaf                     -- r2 = fork al r3
          (.case (.var 0) .leaf .leaf                   -- r3 = fork Jt dt
            (.case (.call 0 (.fork (.var 8) (.var 1)))  -- pay = Jt ?
              .leaf
              (.call 5 (.fork (.var 6) (.fork (.var 2) (.var 1))))  -- check Pt Jt dt
              .leaf)))))

/-- The frozen installer table, then the new use body at index 98. -/
def n3pECProg : List Tree.FO := n3pIProg ++ [n3pECUseF]

def n3pECUseT : Tree := Tree.fxEntry n3pECProg 98

theorem n3pECILen : n3pIProg.length = 98 := by decide +kernel

theorem n3pECUse_index : n3pECProg[98]? = some n3pECUseF := by
  unfold n3pECProg
  rw [List.getElem?_append_right (Nat.le_of_eq n3pECILen), n3pECILen]
  all_goals rfl

theorem n3pECLift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run n3pIProg env e r) :
    Tree.Run n3pECProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold n3pECProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-! ## Exact input/state/output contract -/

/-- **On every state of the installer's layout**, the answer is the
requested-judgement match conjoined with the original checker on the state's
own presentation, carried judgement and carried derivation. -/
theorem n3pECUse_run (code al : Tree) (Q : Pres) (J : Judgement) (d : Deriv) (J2 : Judgement) :
    Tree.Run n3pECProg [.fork (n3pIState code Q al J d) (gtJ J2)] n3pECUseF
      (gtBool (decide (gtJ J2 = gtJ J) && check Q J d)) := by
  have he := n3pECLift (n3pILift (gu_lift (gtEq_run (gtJ J2) (gtJ J))))
  have hc := n3pECLift (n3pILift (guChk_run Q J d))
  unfold n3pECUseF n3pIState
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  cases h : decide (gtJ J2 = gtJ J) with
  | false =>
    rw [h] at he
    exact Tree.Run.caseLeaf
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he) Tree.Run.leaf
  | true =>
    rw [h] at he
    exact Tree.Run.caseStem
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he)
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc)

theorem n3pECUseF_vars : Tree.gcVarsLe n3pCV n3pECUseF = true := by decide +kernel

theorem n3pECProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pECProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pECProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hm
    exact n3pIProg_vars g body hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact n3pECUseF_vars

theorem n3pECProg_length : n3pECProg.length + 162 ≤ n3pCW := by decide +kernel

theorem n3pECUseT_exec {y r : Tree} (h : Tree.Run n3pECProg [y] n3pECUseF r) :
    ∃ k w, Tree.gcRunC n3pECProg [y] n3pECUseF r k w ∧
      Tree.EvalC n3pECUseT y r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pECUseT y r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pECUseT y r (w + 18) := gcEntry_sim n3pECUse_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pECProg_length n3pECProg_vars hw n3pECUseF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-- The compiled stored code on any installer-layout state: unique answer and count. -/
theorem n3pECUse_exact (code al : Tree) (Q : Pres) (J : Judgement) (d : Deriv) (J2 : Judgement) :
    ∃ m, Tree.EvalC n3pECUseT (.fork (n3pIState code Q al J d) (gtJ J2))
        (gtBool (decide (gtJ J2 = gtJ J) && check Q J d)) m ∧
      ∀ r m', Tree.EvalC n3pECUseT (.fork (n3pIState code Q al J d) (gtJ J2)) r m' →
        r = gtBool (decide (gtJ J2 = gtJ J) && check Q J d) ∧ m' = m := by
  obtain ⟨_, w, _, he, _, _, hu⟩ := n3pECUseT_exec (n3pECUse_run code al Q J d J2)
  exact ⟨w + 18, he, hu⟩

/-! ## Through the actual flow, with the code fetched from the returned state -/

/-- **Family, end to end, with the stored code `n3pECUseT`.** The installer's
returned state stores `n3pECUseT`; the gate runs that stored code on that
state. `hT` is the installer's own target verdict on the carried evidence
(`gmD_ok`). The answer is unique, and so is the count. -/
theorem n3pECFlow_family {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hok : n3pTIFamOK τu τb E E') (a : Tree)
    {J : Judgement} {d : Deriv} (hc : check (n3pBPres nu nb n E) J d = true) (hJ : gmArgsOK J)
    (J2 : Judgement) :
    ∃ ds, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
        (n3pTIMorph τu τb E) = some ds ∧
      check (n3pBPres mu mb n E') (gmJ (n3pTIMorph τu τb E) J)
        (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d) = true ∧
      ∃ N, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pECUseT (n3pBPres nu nb n E) (.stem a) J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pECUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (decide (gtJ J2 = gtJ (gmJ (n3pTIMorph τu τb E) J)) &&
              check (n3pBPres mu mb n E') (gmJ (n3pTIMorph τu τb E) J)
                (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d)))))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow
            (.fork (.fork (n3pIState n3pECUseT (n3pBPres nu nb n E) (.stem a) J d)
              (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pECUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (decide (gtJ J2 = gtJ (gmJ (n3pTIMorph τu τb E) J)) &&
              check (n3pBPres mu mb n E') (gmJ (n3pTIMorph τu τb E) J)
                (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))))) ∧
            k = N := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ((n3pTIFamily_iff τu τb E E').2 hok)
  have hrun := n3pTIProd_run n3pECUseT (n3pBPres nu nb n E) (.stem a) J d (n3pBPres mu mb n E')
    (n3pTIMorph τu τb E)
  rw [hds] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  have hacc := n3pTIFamily_accepted τu τb E E' hds
  have hP := Pres.scoped_of_WF (n3pBPres_WF nu nb n E)
  have hQ := Pres.scoped_of_WF (n3pBPres_WF mu mb n E')
  have hT := gmD_ok hP hQ hacc.1 hacc.2 d hc hJ
  have hi := n3pInst_ok n3pECUseT a hP hQ hc hacc.1 hacc.2 hJ
  obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
  obtain ⟨_, _, _, hu, _⟩ := n3pECUseT_exec (n3pECUse_run n3pECUseT a (n3pBPres mu mb n E')
    (gmJ (n3pTIMorph τu τb E) J)
    (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d) J2)
  have hf := n3pTIFlow_produced hp (n3pVFlow_ok hie hu)
  exact ⟨ds, hds, hT, _, hf, fun r k hm => hm.det hf⟩

/-! ## Concrete: the law-bearing migration of `GatDescentPushTIControls` -/

/-- The source state with the evidence-consuming stored code. -/
def n3pECS0 : Tree := n3pIState n3pECUseT n3pTCP (Tree.num 1) n3pTCJ0 n3pTCD0

/-- **Requested from the returned state: `tt`.** The payload is the judgement
`J2` only; the answer comes from the carried evidence of the returned state. -/
theorem n3pECFlow_migrate :
    ∃ ds, n3pTILoopS n3pTCQ n3pTCF n3pTCP n3pTCF = some ds ∧
      ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork n3pECS0 (n3pPReq n3pTCQ n3pTCF)) (gtJ n3pTCJ2))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pECUseT n3pTCQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pTCQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtBool true)))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow (.fork (.fork n3pECS0 (n3pPReq n3pTCQ n3pTCF)) (gtJ n3pTCJ2)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pECUseT n3pTCQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pTCQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtBool true))) ∧
            k = N := by
  obtain ⟨ds, hds, hT, N, hN, hu⟩ := n3pECFlow_family (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL'] n3pTCok (Tree.num 0) n3pTCJ0_checked trivial n3pTCJ2
  have hb : decide (gtJ n3pTCJ2 = gtJ (gmJ (n3pTIMorph n3pTI0 n3pTCimg [n3pTCL]) n3pTCJ0)) = true :=
    decide_eq_true (congrArg gtJ n3pTCcarried).symm
  rw [hT, Bool.and_true, hb] at hN hu
  exact ⟨ds, hds, N, hN, hu⟩

theorem n3pECOld_ne : decide (gtJ n3pTCJ2 = gtJ n3pTCJ0) = false := by decide +kernel

/-- **The same code and payload on the old state: `ff`.** The old carried
judgement is the source law, not the requested one. -/
theorem n3pECOld :
    ∃ m, Tree.EvalC n3pECUseT (.fork n3pECS0 (gtJ n3pTCJ2)) (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pECUseT (.fork n3pECS0 (gtJ n3pTCJ2)) r m' →
        r = gtBool false ∧ m' = m := by
  obtain ⟨m, hm, hu⟩ := n3pECUse_exact n3pECUseT (Tree.num 1) n3pTCP n3pTCJ0 n3pTCD0 n3pTCJ2
  rw [n3pECOld_ne] at hm hu
  exact ⟨m, hm, hu⟩

/-- An altered carried derivation: the axiom instance at index 1 (an
operation declaration in `Q`). -/
def n3pECDbad : Deriv := n3pMVAxD 1 2

theorem n3pECDbad_check : check n3pTCQ (gmJ n3pTCF n3pTCJ0) n3pECDbad = false := by
  decide +kernel

/-- **Matched altered-evidence control.** The same code, presentation,
allowance and carried judgement as the returned state, with only the carried
derivation replaced: the answer flips to `ff`. -/
theorem n3pECAltered :
    ∃ m, Tree.EvalC n3pECUseT
        (.fork (n3pIState n3pECUseT n3pTCQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0) n3pECDbad) (gtJ n3pTCJ2))
        (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pECUseT
          (.fork (n3pIState n3pECUseT n3pTCQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0) n3pECDbad)
            (gtJ n3pTCJ2)) r m' →
        r = gtBool false ∧ m' = m := by
  obtain ⟨m, hm, hu⟩ := n3pECUse_exact n3pECUseT (Tree.num 0) n3pTCQ (gmJ n3pTCF n3pTCJ0)
    n3pECDbad n3pTCJ2
  rw [n3pECDbad_check, Bool.and_false] at hm hu
  exact ⟨m, hm, hu⟩

/-! ## Refusal behavior through the existing gates -/

/-- Missing translated declaration, with the new stored code: `fork ff state`. -/
theorem n3pECFlow_missing :
    ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork n3pECS0 (n3pPReq n3pTCP n3pTCF)) (gtJ n3pTCJ2))
        (.fork (gtBool false) n3pECS0) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow (.fork (.fork n3pECS0 (n3pPReq n3pTCP n3pTCF)) (gtJ n3pTCJ2)) r k →
        r = .fork (gtBool false) n3pECS0 ∧ k = N :=
  n3pTIFlow_family_none (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL] n3pTCmiss_notOK
    n3pECUseT (Tree.num 1) n3pTCJ0 n3pTCD0 (gtJ n3pTCJ2)

/-- **Classification outcome (b), in domain** (`n3pUseT`, numeral allowance
0, proof-pair payload): produced, then refused at the allowance gate. -/
theorem n3pECFlow_zero :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState n3pUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0) (n3pPReq n3pTCQ n3pTCF))
          (r15NetProofPair n3pTCJ2 n3pTCD2))
        (.fork (gtBool true) (.fork (gtBool false) (n3pIState n3pUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0)))
        N ∧
      ∀ r m, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0) (n3pPReq n3pTCQ n3pTCF))
            (r15NetProofPair n3pTCJ2 n3pTCD2)) r m →
        r = .fork (gtBool true) (.fork (gtBool false)
          (n3pIState n3pUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0)) ∧ m = N := by
  obtain ⟨ds, _, _, hp, _⟩ := n3pTIProd_family_exec (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL]
    [n3pTCL'] n3pTCok n3pUseT (Tree.num 0) n3pTCJ0 n3pTCD0
  have hz := n3pInst_zero n3pUseT (gtPres n3pTCP) (gtJ n3pTCJ0) (gtDeriv n3pTCD0) (gtPres n3pTCQ)
    (guMorph n3pTCF) (gtDerivs ds)
  exact n3pTCFlow_instRefused (pay := r15NetProofPair n3pTCJ2 n3pTCD2) hp hz

/-! ## `Q ≠ P` -/

theorem n3pECQneP : n3pTCQ ≠ n3pTCP := by
  intro h
  have h1 := n3pTCJ2_Q
  rw [h, n3pTCJ2_P] at h1
  exact Bool.false_ne_true h1

end TreeCalculus.Gat
