/-
# N3, two image-inspecting migrations in one composed tree

`GatDescentPushChain` composes two produced flows, but its tree `n3pZChain`
is built from the unary-word flow `n3pPFlow`. It cannot be cited as running
the image-inspecting flow `n3pTIFlow`. This file defines a new composite
`n3pSCChain`:

`n3pTIFlow → gates → n3pTIFlow`

Gates and projections are reused from the frozen Chain module
(`n3pZGate`, `n3pZFetchI`, `n3pZKeep`, `n3pZBuild2`). No frozen bytes are
edited. Importing Chain together with SymmUse is the first joint closure of
those two modules; collisions were checked statically only.

**Composition** `n3pSCChain` on `fork i1 (fork pr2 pay2)`:
- the first `n3pTIFlow` runs on `i1`, giving `o1`;
- gate 1 reads the production verdict of `o1`, gate 2 its installation
  verdict. The first task answer is **not** a gate;
- if both verdicts are `tt`, `n3pZBuild2` projects the **actual returned
  state `s1`** out of `o1`. The second `n3pTIFlow` runs on
  `fork (fork s1 pr2) pay2`, and the output is `fork o1 o2`;
- otherwise the output is `fork o1 leaf`. The stop branches contain no
  second flow (branch construction, not a trace claim).

Exact EvalC overheads, unique, derived for this tree:
- both steps: `n1 + n2 + 129`;
- installation refused: `n1 + 68`;
- production failed: `n1 + 43`.

**Concrete chain** (`n3pSCChain_concrete`), counters `num 2 → num 1 → num 0`,
stored code `n3pSYUseT` at every step:
- **Step 1.** The source is TIControls' `P` (law `b(x,y) = x`) with
  allowance `num 2`. The target is SymmUse's `n3pSYQ` (translated law at
  index 3) along `b ↦ b(y, b(x,y))`. The first answer, to the reversed
  translated equation `x = b(y,b(x,y))`, is `tt`.
- **Step 2.** The second producer reads the presentation `n3pSYQ` from the
  **actual returned `S1`**. The second installer consumes `S1`'s carried
  judgement and its carried derivation `gmD …` (the once-translated
  derivation).
  - The target `n3pSCQ2` inserts another distinct law `b(y,y) = y` in front,
    so the laws move again: `b(x,x) = x` to index 3, the image law to 4.
  - The morphism `n3pSCF2` is the **identity symbol morphism** (`b ↦ b(x,y)`)
    into this presentation extension. This is stated explicitly.
  - The second answer, to the same reversed equation, is `tt`. It is
    computed by the code fetched from `S2`, from the doubly translated
    derivation.
- Both `ds` are produced by the TI producer, not supplied by the host. Each
  is pinned by its production equation.

**Controls.**
- `n3pSCStale2`: under `n3pSCQ2`, in the state matched to `S2`, only the
  carried derivation is replaced, by the **once-translated** derivation of
  `S1`. The answer is `ff`, while the doubly translated one gives `tt`
  (`n3pSCTranslated2`). The stale state is a hand-built counterfactual, not
  reachable by a successful installation.
- The once-translated derivation is computed exactly: the first production is
  pinned (`n3pSCprod1`), and the failure is kernel-decided
  (`n3pSCd1_fails`, `n3pSCstale_fails`).
- `n3pSCThird`: a third migration at `S2` with a canonical identity request
  is produced, then refused at the zero allowance. The output is
  `fork tt (fork ff S2)` with the whole `S2` kept.

**Not claimed.**
- No new classification, general strictness, non-derivability,
  authentication, replay, funding, auditing of axioms, size or pricing.
- `Q`/`F`, the source evidence, the payloads and all encodings are host
  inputs. The code is fixed and copied; uses are unmetered; the counter is
  forgeable.
- Concrete counts are existential.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushSymmUse
import TreeCalculus.GatDescentPushChain

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## The composite of two image-inspecting flows -/

/-- `fork i1 rest ↦ fork (n3pTIFlow on i1) rest`. -/
def n3pSCPre : Tree := n3pIPair (gfbComp n3pTIFlow Tree.fstT) Tree.sndT

theorem n3pSCPre_exec {i1 rest o1 : Tree} {n1 : Nat} (h1 : Tree.EvalC n3pTIFlow i1 o1 n1) :
    Tree.EvalC n3pSCPre (.fork i1 rest) (.fork o1 rest) (n1 + 16) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) h1) (Tree.gcSnd _ _)).cast (by omega)

/-- Continue: keep `o1`, run the second `n3pTIFlow` on the state projected
from `o1`. -/
def n3pSCContinue : Tree := n3pIPair Tree.fstT (gfbComp n3pTIFlow n3pZBuild2)

def n3pSCGate2 : Tree := n3pZGate n3pZFetchI n3pSCContinue n3pZKeep

/-- **The composed chain of two `n3pTIFlow` migrations.** -/
def n3pSCChain : Tree := gfbComp (n3pVGate n3pSCGate2 n3pZKeep) n3pSCPre

/-- Both verdicts of step 1 are `tt`: step 2 runs on the returned state `s1`. -/
theorem n3pSCChain_ok {i1 s1 a1 pr2 pay2 o2 : Tree} {n1 n2 : Nat}
    (h1 : Tree.EvalC n3pTIFlow i1 (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) n1)
    (h2 : Tree.EvalC n3pTIFlow (.fork (.fork s1 pr2) pay2) o2 n2) :
    Tree.EvalC n3pSCChain (.fork i1 (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n1 + n2 + 129) := by
  have hc : Tree.EvalC n3pSCContinue
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n2 + 69) :=
    (n3pIPair_exec (Tree.gcFst _ _)
      (r15NetCompose_cost (n3pZBuild2_exec (gtBool true) (gtBool true) s1 a1 pr2 pay2) h2)).cast
      (by omega)
  have hg2 : Tree.EvalC n3pSCGate2
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) (.fork pr2 pay2))
      (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork s1 a1))) o2) (n2 + 94) :=
    (n3pZGate_tt (n3pZFetchI_exec (gtBool true) (gtBool true) (.fork s1 a1) (.fork pr2 pay2)) hc).cast
      (by omega)
  exact (r15NetCompose_cost (n3pSCPre_exec h1) (n3pVGate_tt hg2)).cast (by omega)

/-- Produced, installation refused: stop, keeping `o1`. There is no premise
about a second run. -/
theorem n3pSCChain_instRefused {i1 X rest2 : Tree} {n1 : Nat}
    (h1 : Tree.EvalC n3pTIFlow i1 (.fork (gtBool true) (.fork (gtBool false) X)) n1) :
    Tree.EvalC n3pSCChain (.fork i1 rest2)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) (n1 + 68) := by
  have hg2 : Tree.EvalC n3pSCGate2 (.fork (.fork (gtBool true) (.fork (gtBool false) X)) rest2)
      (.fork (.fork (gtBool true) (.fork (gtBool false) X)) .leaf) 33 :=
    (n3pZGate_ff (n3pZFetchI_exec (gtBool true) (gtBool false) X rest2) (n3pZKeep_exec _ _)).cast
      (by omega)
  exact (r15NetCompose_cost (n3pSCPre_exec h1) (n3pVGate_tt hg2)).cast (by omega)

/-- Production failed: stop, keeping `o1`. -/
theorem n3pSCChain_prodFailed {i1 X rest2 : Tree} {n1 : Nat}
    (h1 : Tree.EvalC n3pTIFlow i1 (.fork (gtBool false) X) n1) :
    Tree.EvalC n3pSCChain (.fork i1 rest2) (.fork (.fork (gtBool false) X) .leaf) (n1 + 43) :=
  (r15NetCompose_cost (n3pSCPre_exec h1) (n3pVGate_ff (n3pZKeep_exec _ _))).cast (by omega)

/-! ## Concrete data -/

/-- A further distinct law `b(y, y) = y`. -/
def n3pSCLy : r15DescBinaryTerm (Fin 0) (Fin 1) 2 × r15DescBinaryTerm (Fin 0) (Fin 1) 2 :=
  (.binary 0 (.var 1) (.var 1), .var 1)

/-- Second target: `b(y,y) = y` at 2, `b(x,x) = x` at 3, `b(y,b(x,y)) = x` at 4. -/
def n3pSCQ2 : Pres := n3pBPres 0 1 2 [n3pSCLy, n3pSYLx, n3pTCL']

/-- The identity image `b ↦ b(x, y)`. -/
def n3pSCimg2 : Fin 1 → Tm := fun _ => .op 1 [.var 0, .var 1]

/-- Step-2 morphism: the identity symbol morphism from `n3pSYQ` into `n3pSCQ2`. -/
def n3pSCF2 : GmMorph := n3pTIMorph n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL']

/-- Third request: the identity morphism of `n3pSCQ2`. -/
def n3pSCF3 : GmMorph := n3pTIMorph n3pTI0 n3pSCimg2 [n3pSCLy, n3pSYLx, n3pTCL']

theorem n3pSCok2 :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pTCL'] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

theorem n3pSCok3 :
    n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pSCimg2 [n3pSCLy, n3pSYLx, n3pTCL']
      [n3pSCLy, n3pSYLx, n3pTCL'] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide +kernel

/-- The initial state: allowance `num 2`, stored code `n3pSYUseT`. -/
def n3pSCS0 : Tree := n3pIState n3pSYUseT n3pTCP (Tree.num 2) n3pTCJ0 n3pTCD0

/-- The once-translated derivation carried by `S1`. -/
def n3pSCd1 (ds1 : List Deriv) : Deriv := gmD n3pTCP n3pSYQ n3pTCF ds1 n3pTCJ0 n3pTCD0

def n3pSCS1 (ds1 : List Deriv) : Tree :=
  n3pIState n3pSYUseT n3pSYQ (Tree.num 1) (gmJ n3pTCF n3pTCJ0) (n3pSCd1 ds1)

/-- The doubly translated derivation carried by `S2`. -/
def n3pSCd2 (ds1 ds2 : List Deriv) : Deriv :=
  gmD n3pSYQ n3pSCQ2 n3pSCF2 ds2 (gmJ n3pTCF n3pTCJ0) (n3pSCd1 ds1)

def n3pSCS2 (ds1 ds2 : List Deriv) : Tree :=
  n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0)) (n3pSCd2 ds1 ds2)

/-- The first production, computed exactly. -/
def n3pSCds1 : List Deriv :=
  [n3pPSortD, .op (.argsCons (.var (n3pMVCtxD 2)) (.argsCons (n3pMVOpD 2) (.argsNil (n3pMVCtxD 2)))),
    n3pMVAxD 3 2]

theorem n3pSCprod1 : n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some n3pSCds1 := rfl

/-! ## The concrete chain in one derivation -/

/-- **Two `n3pTIFlow` migrations in one composed tree.** `S0 (num 2) → S1
(num 1) → S2 (num 0)`. Both productions are the TI producer's own outputs;
the second step runs on the actual returned `S1`; both answers are `tt`;
the answer and count are unique. -/
theorem n3pSCChain_concrete :
    ∃ ds1 ds2, n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds1 ∧
      n3pTILoopS n3pSCQ2 n3pSCF2 n3pSYQ n3pSCF2 = some ds2 ∧
      ∃ N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ n3pSYJ3))
            (.fork (n3pPReq n3pSCQ2 n3pSCF2) (gtJ n3pSYJ3)))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 ds1) (gtBool true))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS2 ds1 ds2) (gtBool true))))) N ∧
        ∀ r k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork n3pSCS0 (n3pPReq n3pSYQ n3pTCF)) (gtJ n3pSYJ3))
              (.fork (n3pPReq n3pSCQ2 n3pSCF2) (gtJ n3pSYJ3))) r k →
          r = .fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS1 ds1) (gtBool true))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pSCS2 ds1 ds2) (gtBool true)))) ∧
            k = N := by
  obtain ⟨ds1, hds1, _, h1, -⟩ := n3pSYFlow_family_swap (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 1) (n3pBCtx 2)
    (n3pBEnc n3pTCL.1) (n3pBEnc n3pTCL.2) r15DescSort n3pTCJ0_checked
  obtain ⟨ds1', hds1', hT1, -⟩ := n3pSYFlow_family (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 1) n3pTCJ0_checked trivial
    n3pSYJ3
  have e1 : ds1' = ds1 := Option.some.inj (hds1'.symm.trans hds1)
  rw [e1] at hT1
  obtain ⟨ds2, hds2, _, h2, -⟩ := n3pSYFlow_family_swap (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pTCL'] n3pSCok2 (Tree.num 0)
    (gmCtx n3pTCF (n3pBCtx 2)) (gmTm n3pTCF (n3pBEnc n3pTCL.1)) (gmTm n3pTCF (n3pBEnc n3pTCL.2))
    (gmSrt n3pTCF r15DescSort) (d := n3pSCd1 ds1) hT1
  have hc := n3pSCChain_ok h1 h2
  exact ⟨ds1, ds2, hds1, hds2, _, hc, fun r k hm => hm.det hc⟩

/-! ## Step-2 matched pair: doubly translated versus once-translated -/

/-- **Doubly translated: `tt`.** For the productions pinned by their
equations, the code on `S2` answers the reversed equation `tt`. -/
theorem n3pSCTranslated2 (ds1 ds2 : List Deriv)
    (h1 : n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds1)
    (h2 : n3pTILoopS n3pSCQ2 n3pSCF2 n3pSYQ n3pSCF2 = some ds2) :
    ∃ m, Tree.EvalC n3pSYUseT (.fork (n3pSCS2 ds1 ds2) (gtJ n3pSYJ3)) (gtBool true) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT (.fork (n3pSCS2 ds1 ds2) (gtJ n3pSYJ3)) r m' →
        r = gtBool true ∧ m' = m := by
  obtain ⟨ds1', hds1', hT1, -⟩ := n3pSYFlow_family (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pTCimg [n3pTCL] [n3pSYLx, n3pTCL'] n3pSYok (Tree.num 1) n3pTCJ0_checked trivial
    n3pSYJ3
  have e1 : ds1' = ds1 := Option.some.inj (hds1'.symm.trans h1)
  rw [e1] at hT1
  obtain ⟨ds2', hds2', hT2, -⟩ := n3pSYFlow_family (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pSCimg2 [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pTCL'] n3pSCok2 (Tree.num 0)
    hT1 trivial n3pSYJ3
  have e2 : ds2' = ds2 := Option.some.inj (hds2'.symm.trans h2)
  rw [e2] at hT2
  exact n3pSYReturned_swap n3pSYUseT (Tree.num 0) n3pSCQ2 (n3pBCtx 2) (n3pBEnc n3pTCL'.1)
    (n3pBEnc n3pTCL'.2) r15DescSort (n3pSCd2 ds1 ds2) hT2

/-- The once-translated derivation fails for the doubly translated judgement
in `n3pSCQ2` (its axiom index 3 now holds `b(x,x) = x`). -/
theorem n3pSCd1_fails :
    check n3pSCQ2 (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0)) (n3pSCd1 n3pSCds1) = false := by
  decide +kernel

theorem n3pSCstale_fails : check n3pSCQ2 n3pSYJ3 (.symm (n3pSCd1 n3pSCds1)) = false := by
  decide +kernel

/-- **Once-translated (stale) under the second target: `ff`.** This is the
state matched to `S2` (same code, presentation, allowance, carried
judgement and payload), with only the carried derivation replaced by `S1`'s.
It is a hand-built counterfactual. -/
theorem n3pSCStale2 (ds1 : List Deriv) (h1 : n3pTILoopS n3pSYQ n3pTCF n3pTCP n3pTCF = some ds1) :
    ∃ m, Tree.EvalC n3pSYUseT
        (.fork (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0))
          (n3pSCd1 ds1)) (gtJ n3pSYJ3)) (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pSYUseT
          (.fork (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0))
            (n3pSCd1 ds1)) (gtJ n3pSYJ3)) r m' →
        r = gtBool false ∧ m' = m := by
  have e : ds1 = n3pSCds1 := Option.some.inj (h1.symm.trans n3pSCprod1)
  subst e
  obtain ⟨m, hm, hu⟩ := n3pSYUse_exact n3pSYUseT (Tree.num 0) n3pSCQ2
    (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0)) (n3pSCd1 n3pSCds1) n3pSYJ3
  rw [n3pSCstale_fails] at hm hu
  exact ⟨m, hm, hu⟩

/-! ## Third migration at the returned state: produced, then refused -/

/-- At allowance `num 0`, with the canonical identity request on `n3pSCQ2`,
any carried evidence: produced, then refused at the allowance gate; the whole
state is kept. -/
theorem n3pSCThird (J : Judgement) (d : Deriv) (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) J d) (n3pPReq n3pSCQ2 n3pSCF3)) pay)
        (.fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) J d))) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) J d) (n3pPReq n3pSCQ2 n3pSCF3)) pay)
          r k →
        r = .fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT n3pSCQ2 (Tree.num 0) J d)) ∧
          k = N := by
  obtain ⟨ds, _, _, hp, _⟩ := n3pTIProd_family_exec (mu := 0) (mb := 1) n3pTI0 n3pSCimg2
    [n3pSCLy, n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pTCL'] n3pSCok3 n3pSYUseT (Tree.num 0) J d
  have hz := n3pInst_zero n3pSYUseT (gtPres n3pSCQ2) (gtJ J) (gtDeriv d) (gtPres n3pSCQ2)
    (guMorph n3pSCF3) (gtDerivs ds)
  exact n3pTCFlow_instRefused (pay := pay) hp hz

/-- **At the actual returned `S2`**: the third migration is refused and `S2`
is kept whole. -/
theorem n3pSCThird_S2 (ds1 ds2 : List Deriv) (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS2 ds1 ds2) (n3pPReq n3pSCQ2 n3pSCF3)) pay)
        (.fork (gtBool true) (.fork (gtBool false) (n3pSCS2 ds1 ds2))) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow (.fork (.fork (n3pSCS2 ds1 ds2) (n3pPReq n3pSCQ2 n3pSCF3)) pay) r k →
        r = .fork (gtBool true) (.fork (gtBool false) (n3pSCS2 ds1 ds2)) ∧ k = N :=
  n3pSCThird (gmJ n3pSCF2 (gmJ n3pTCF n3pTCJ0)) (n3pSCd2 ds1 ds2) pay

end TreeCalculus.Gat
