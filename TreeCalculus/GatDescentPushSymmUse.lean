/-
# N3, a downstream judgement checked with a derivation built from the carried proof

The stored code of `GatDescentPushEvidenceUse` only re-checks the carried
evidence. On every reachable installed state that re-check is constant
(ECR-1), and its only derivation-sensitivity control is a malformed,
hand-built state (ECR-2). This file adds one new stored code, `n3pSYUseT`.
It answers a judgement that is **different** from the carried one, using a
**new** derivation that it constructs at runtime from the carried
derivation. All 21 compiled push files are unchanged; the new table
`n3pSYProg` extends the frozen `n3pIProg` by one function.

**The program** (`n3pSYUseF`, index 98 of `n3pSYProg`). Its input is
`fork state pay`, with `state = fork code (fork Pt (fork al (fork Jt dt)))`
(the installer layout) and `pay = gtJ J2`, a judgement only. It:
- reads the presentation `Pt` and the carried derivation `dt` from the state;
- builds the tree `fork (num 7) dt`, which is `gtDeriv (.symm d)`
  (`n3pSYwrap`);
- runs the **original** checker (function 5) on `(Pt, pay, fork (num 7) dt)`.

There is no judgement-equality test. The constructed derivation itself is
what gets checked. `n3pSYUse_run`/`n3pSYUse_exact`: on every state
`n3pIState code Q al J d` the answer is `gtBool (check Q J2 (.symm d))`, with
a unique count.

**What this is, exactly.** It applies **one object rule**: the symmetry
rule of the unchanged `check`, `symm d : Γ ⊢ u = t : A` from
`d : Γ ⊢ t = u : A` (`n3pSYcheck_symm`, `rfl`). It is applied to the carried
derivation in order to answer the reversed equation. It is not theorem
search, not arbitrary downstream proof use, and adds no new logical power:
the reversed equation is derivable from the carried one by that single rule.
Two valid proofs of the same premise are not expected to be distinguished
(the checker is proof-irrelevant).

**Through the actual flow** (`n3pSYFlow_family`, `n3pSYFlow_family_swap`).
The stored code is `n3pSYUseT`. The steps are:
- the TI producer produces `ds`;
- the unchanged installer (target verdict by `gmD_ok`) returns
  `n3pIState n3pSYUseT Q a (gmJ F J) (gmD P Q F ds J d)`;
- the gate runs the code fetched from that state.

For a source equation `J = tmEq Γ l r A`, requesting the reversed translated
equation answers `tt` on the returned state (`n3pSYFlow_family_swap`). The
premises are `n3pTIFamOK`, source acceptance and `gmArgsOK J`.

**Concrete with a stale-evidence discrimination.**
- Source and morphism are TIControls' `P` (law `b(x,y) = x` at index 2) and
  `F` (`b ↦ b(y, b(x,y))`).
- The new target `n3pSYQ` puts a distinct law `b(x,x) = x` **before** the
  translated law, so the translated law sits at index 3, not 2.
- `n3pSYok` proves `n3pTIFamOK`.
- The carried judgement is `b(y,b(x,y)) = x`. The downstream payload
  `n3pSYJ3` is the reversed `x = b(y,b(x,y))`, which is distinct
  (`n3pSYdistinct`).
- `n3pSYFlow_migrate`: through `n3pTIFlow` the answer is `tt`.
  `n3pSYTranslated`: the same code on the returned state with the
  translated derivation answers `tt`.
- `n3pSYStale`: the same presentation, code, counter, carried judgement and
  payload, with only the carried derivation replaced by the **untranslated
  source derivation** `D0` (`ax 2`, which in `n3pSYQ` names the wrong law),
  answers `ff` (`n3pSYD0_fails`, `n3pSYD0_symm_fails`, kernel). That state is a **hand-built
  counterfactual**, not a successfully installed state.
- Refusal kept: `n3pSYFlow_zero` (new code, zero allowance) gives a unique
  `fork tt (fork ff state)`.

**Not claimed.**
- No chain, strictness, non-derivability, raw totality, priced size layer,
  audit of axioms, authentication, replay or metering.
- Encoded inputs only.
- The source `J`/`d`, `Q`, `F`, the payload judgement and all encodings are
  host inputs. Only the derived certificate is built at runtime.
- Counts are unique and existential.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushEvidenceUse

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## The program -/

/-- The symmetry-use body; argument `fork state (gtJ J2)`. After five
destructurings the environment is `[dt, Jt, r3, al, r2, Pt, r1, code, pay, s, x]`. -/
def n3pSYUseF : Tree.FO :=
  .case (.var 0) .leaf .leaf                            -- x = fork s pay
    (.case (.var 1) .leaf .leaf                         -- s = fork code r1
      (.case (.var 0) .leaf .leaf                       -- r1 = fork Pt r2
        (.case (.var 0) .leaf .leaf                     -- r2 = fork al r3
          (.case (.var 0) .leaf .leaf                   -- r3 = fork Jt dt
            (.call 5 (.fork (.var 5)                    -- check Pt pay (symm dt)
              (.fork (.var 8) (.fork (Tree.quoteFO (Tree.num 7)) (.var 0)))))))))

/-- The frozen installer table, then the new use body at index 98. -/
def n3pSYProg : List Tree.FO := n3pIProg ++ [n3pSYUseF]

def n3pSYUseT : Tree := Tree.fxEntry n3pSYProg 98

theorem n3pSYUse_index : n3pSYProg[98]? = some n3pSYUseF := by
  unfold n3pSYProg
  rw [List.getElem?_append_right (Nat.le_of_eq n3pECILen), n3pECILen]
  all_goals rfl

theorem n3pSYLift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run n3pIProg env e r) :
    Tree.Run n3pSYProg env e r := by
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
    unfold n3pSYProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-- The tree the program builds is the encoding of the symmetry wrapper. -/
theorem n3pSYwrap (d : Deriv) : gtDeriv (.symm d) = .fork (Tree.num 7) (gtDeriv d) := rfl

/-- The unchanged checker's symmetry rule. -/
theorem n3pSYcheck_symm (Q : Pres) (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) :
    check Q (.tmEq Γ u t A) (.symm d) = check Q (.tmEq Γ t u A) d := rfl

/-! ## Exact input/state/output contract -/

/-- **On every installer-layout state**: the original checker on the payload
judgement and the symmetry wrapper of the carried derivation, under the
state's presentation. -/
theorem n3pSYUse_run (code al : Tree) (Q : Pres) (J : Judgement) (d : Deriv) (J2 : Judgement) :
    Tree.Run n3pSYProg [.fork (n3pIState code Q al J d) (gtJ J2)] n3pSYUseF
      (gtBool (check Q J2 (.symm d))) := by
  have hc := n3pSYLift (n3pILift (guChk_run Q J2 (.symm d)))
  unfold n3pSYUseF n3pIState
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))))
    rfl hc

theorem n3pSYUseF_vars : Tree.gcVarsLe n3pCV n3pSYUseF = true := by decide +kernel

theorem n3pSYProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pSYProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pSYProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hm
    exact n3pIProg_vars g body hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact n3pSYUseF_vars

theorem n3pSYProg_length : n3pSYProg.length + 162 ≤ n3pCW := by decide +kernel

theorem n3pSYUseT_exec {y r : Tree} (h : Tree.Run n3pSYProg [y] n3pSYUseF r) :
    ∃ k w, Tree.gcRunC n3pSYProg [y] n3pSYUseF r k w ∧
      Tree.EvalC n3pSYUseT y r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pSYUseT y r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pSYUseT y r (w + 18) := gcEntry_sim n3pSYUse_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pSYProg_length n3pSYProg_vars hw n3pSYUseF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-- The compiled stored code on any installer-layout state: unique answer and count. -/
theorem n3pSYUse_exact (code al : Tree) (Q : Pres) (J : Judgement) (d : Deriv) (J2 : Judgement) :
    ∃ m, Tree.EvalC n3pSYUseT (.fork (n3pIState code Q al J d) (gtJ J2))
        (gtBool (check Q J2 (.symm d))) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT (.fork (n3pIState code Q al J d) (gtJ J2)) r m' →
        r = gtBool (check Q J2 (.symm d)) ∧ m' = m := by
  obtain ⟨_, w, _, he, _, _, hu⟩ := n3pSYUseT_exec (n3pSYUse_run code al Q J d J2)
  exact ⟨w + 18, he, hu⟩

/-! ## Through the actual flow, with the code fetched from the returned state -/

/-- **Family, end to end, with the stored code `n3pSYUseT`.** Premises:
`n3pTIFamOK`, source acceptance and `gmArgsOK J`. `hT` is the installer's own
target verdict (`gmD_ok`). The answer is unique, and so is the count. -/
theorem n3pSYFlow_family {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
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
          (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (.stem a) J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 (.symm
              (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))))))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow
            (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (.stem a) J d)
              (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 (.symm
              (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d)))))) ∧
            k = N := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ((n3pTIFamily_iff τu τb E E').2 hok)
  have hrun := n3pTIProd_run n3pSYUseT (n3pBPres nu nb n E) (.stem a) J d (n3pBPres mu mb n E')
    (n3pTIMorph τu τb E)
  rw [hds] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  have hacc := n3pTIFamily_accepted τu τb E E' hds
  have hP := Pres.scoped_of_WF (n3pBPres_WF nu nb n E)
  have hQ := Pres.scoped_of_WF (n3pBPres_WF mu mb n E')
  have hT := gmD_ok hP hQ hacc.1 hacc.2 d hc hJ
  have hi := n3pInst_ok n3pSYUseT a hP hQ hc hacc.1 hacc.2 hJ
  obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
  obtain ⟨_, _, _, hu, _⟩ := n3pSYUseT_exec (n3pSYUse_run n3pSYUseT a (n3pBPres mu mb n E')
    (gmJ (n3pTIMorph τu τb E) J)
    (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d) J2)
  have hf := n3pTIFlow_produced hp (n3pVFlow_ok hie hu)
  exact ⟨ds, hds, hT, _, hf, fun r k hm => hm.det hf⟩

/-- **The reversed translated equation is answered `tt`** on the returned
state, for a source equation `tmEq Γ l r A`: the symmetry wrapper of the
carried translated derivation checks it. -/
theorem n3pSYFlow_family_swap {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hok : n3pTIFamOK τu τb E E') (a : Tree) (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true) :
    ∃ ds, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
        (n3pTIMorph τu τb E) = some ds ∧
      ∃ N, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (.stem a) (.tmEq Γ l r A) d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E)))
            (gtJ (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r)
              (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A))))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds
              (.tmEq Γ l r A) d)) (gtBool true)))) N ∧
        ∀ r' k, Tree.EvalC n3pTIFlow
            (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (.stem a) (.tmEq Γ l r A) d)
              (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E)))
              (gtJ (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r)
                (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A)))) r' k →
          r' = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT
            (n3pBPres mu mb n E') a (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds
              (.tmEq Γ l r A) d)) (gtBool true))) ∧ k = N := by
  obtain ⟨ds, hds, hT, N, hN, hu⟩ := n3pSYFlow_family τu τb E E' hok a hc trivial
    (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r)
      (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A))
  have e : check (n3pBPres mu mb n E')
      (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r)
        (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A))
      (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds
        (.tmEq Γ l r A) d)) = true := by
    rw [n3pSYcheck_symm]
    exact hT
  rw [e] at hN hu
  exact ⟨ds, hds, N, hN, hu⟩

/-- On any installer-layout state carrying a checked equation, requesting the
reversed equation answers `tt`: the symmetry wrapper of the carried
derivation checks it. -/
theorem n3pSYReturned_swap (code al : Tree) (Q : Pres) (Γ : Ctx) (t u : Tm) (A : Srt) (X : Deriv)
    (hX : check Q (.tmEq Γ t u A) X = true) :
    ∃ m, Tree.EvalC n3pSYUseT (.fork (n3pIState code Q al (.tmEq Γ t u A) X) (gtJ (.tmEq Γ u t A)))
        (gtBool true) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT
          (.fork (n3pIState code Q al (.tmEq Γ t u A) X) (gtJ (.tmEq Γ u t A))) r m' →
        r = gtBool true ∧ m' = m := by
  obtain ⟨m, hm, hu⟩ := n3pSYUse_exact code al Q (.tmEq Γ t u A) X (.tmEq Γ u t A)
  rw [n3pSYcheck_symm, hX] at hm hu
  exact ⟨m, hm, hu⟩

/-! ## Concrete: the translated law at a different target position -/

/-- A distinct target law `b(x, x) = x`, placed before the translated law. -/
def n3pSYLx : r15DescBinaryTerm (Fin 0) (Fin 1) 2 × r15DescBinaryTerm (Fin 0) (Fin 1) 2 :=
  (.binary 0 (.var 0) (.var 0), .var 0)

/-- Target: `b(x,x) = x` at index 2, the translated law `b(y, b(x,y)) = x` at index 3. -/
def n3pSYQ : Pres := n3pBPres 0 1 2 [n3pSYLx, n3pTCL']

theorem n3pSYok : n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  decide +kernel

/-- The downstream judgement: the reversed translated law, `x = b(y, b(x,y))`. -/
def n3pSYJ3 : Judgement := .tmEq (n3pBCtx 2) (n3pBEnc n3pTCL'.2) (n3pBEnc n3pTCL'.1) r15DescSort

/-- The downstream judgement is not the carried judgement. -/
theorem n3pSYdistinct : n3pSYJ3 ≠ gmJ n3pTCF n3pTCJ0 :=
  fun h => absurd (congrArg gtJ h) (by decide +kernel)

/-- The stale source derivation `D0 = ax 2` fails for the translated judgement
in `n3pSYQ` (index 2 holds `b(x,x) = x`). -/
theorem n3pSYD0_fails : check n3pSYQ (gmJ n3pTCF n3pTCJ0) n3pTCD0 = false := by decide +kernel

/-- Hence its symmetry wrapper fails for the downstream judgement. -/
theorem n3pSYD0_symm_fails : check n3pSYQ n3pSYJ3 (.symm n3pTCD0) = false := by decide +kernel

def n3pSYS0 : Tree := n3pIState n3pSYUseT n3pTCP (Tree.num 1) n3pTCJ0 n3pTCD0

/-- **Through the actual flow**: the downstream judgement is answered `tt`
from the returned state, with the symmetry wrapper of the carried translated
derivation. -/
theorem n3pSYFlow_migrate :
    ∃ ds, n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds ∧
      ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork n3pSYS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ n3pSYJ3))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pSYQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtBool true)))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow (.fork (.fork n3pSYS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ n3pSYJ3)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pSYQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtBool true))) ∧
            k = N :=
  n3pSYFlow_family_swap (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2) n3pTI0 n3pTCimg [n3pTCL]
    [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 0) (n3pBCtx 2) (n3pBEnc n3pTCL.1) (n3pBEnc n3pTCL.2)
    r15DescSort n3pTCJ0_checked

/-- **The matched pair.** For the producer's own `ds`, the same code on the
returned state answers `tt`. -/
theorem n3pSYTranslated :
    ∃ ds, n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds ∧
      ∃ m, Tree.EvalC n3pSYUseT
          (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0)
            (gmD n3pTCP n3pSYQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtJ n3pSYJ3)) (gtBool true) m ∧
        ∀ r m', Tree.EvalC n3pSYUseT
            (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0)
              (gmD n3pTCP n3pSYQ n3pTCF ds n3pTCJ0 n3pTCD0)) (gtJ n3pSYJ3)) r m' →
          r = gtBool true ∧ m' = m := by
  obtain ⟨ds, hds, hT, -⟩ := n3pSYFlow_family (nu := 0) (nb := 1) (mu := 0) (mb := 1) (n := 2)
    n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 0) n3pTCJ0_checked trivial n3pSYJ3
  obtain ⟨m, hm, hu⟩ := n3pSYReturned_swap n3pSYUseT (Tree.num 0) n3pSYQ (n3pBCtx 2)
    (n3pBEnc n3pTCL'.1) (n3pBEnc n3pTCL'.2) r15DescSort
    (gmD n3pTCP n3pSYQ n3pTCF ds n3pTCJ0 n3pTCD0) hT
  exact ⟨ds, hds, m, hm, hu⟩

/-- **The stale counterfactual.** The same code, presentation, counter,
carried judgement and payload, with only the carried derivation replaced by
the untranslated source derivation `D0`: `ff`. This state is hand-built; it is
not a successfully installed state. -/
theorem n3pSYStale :
    ∃ m, Tree.EvalC n3pSYUseT
        (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0) n3pTCD0) (gtJ n3pSYJ3))
        (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT
          (.fork (n3pIState n3pSYUseT n3pSYQ (Tree.num 0) (gmJ n3pTCF n3pTCJ0) n3pTCD0)
            (gtJ n3pSYJ3)) r m' →
        r = gtBool false ∧ m' = m := by
  obtain ⟨m, hm, hu⟩ := n3pSYUse_exact n3pSYUseT (Tree.num 0) n3pSYQ (gmJ n3pTCF n3pTCJ0)
    n3pTCD0 n3pSYJ3
  rw [n3pSYD0_symm_fails] at hm hu
  exact ⟨m, hm, hu⟩

/-! ## Refusal with the new code -/

/-- New code, zero allowance: produced, then refused at the allowance gate. -/
theorem n3pSYFlow_zero :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState n3pSYUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0) (n3pPReq n3pSYQ n3pTCF))
          (gtJ n3pSYJ3))
        (.fork (gtBool true) (.fork (gtBool false)
          (n3pIState n3pSYUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0))) N ∧
      ∀ r m, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pSYUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0)
            (n3pPReq n3pSYQ n3pTCF)) (gtJ n3pSYJ3)) r m →
        r = .fork (gtBool true) (.fork (gtBool false)
          (n3pIState n3pSYUseT n3pTCP (Tree.num 0) n3pTCJ0 n3pTCD0)) ∧ m = N := by
  obtain ⟨ds, _, _, hp, _⟩ := n3pTIProd_family_exec (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL]
    [n3pSYLx, n3pTCL'] n3pSYok n3pSYUseT (Tree.num 0) n3pTCJ0 n3pTCD0
  have hz := n3pInst_zero n3pSYUseT (gtPres n3pTCP) (gtJ n3pTCJ0) (gtDeriv n3pTCD0) (gtPres n3pSYQ)
    (guMorph n3pTCF) (gtDerivs ds)
  exact n3pTCFlow_instRefused (pay := gtJ n3pSYJ3) hp hz

end TreeCalculus.Gat
