/-
# N3, the two-step TI chain at family level

`GatDescentPushSymmChain` composes two `n3pTIFlow` migrations in one tree,
`n3pSCChain`, but proves the two-step run only for one concrete chain. This
file proves it for the whole binary term-image family, along
`E → E' → E''`. The unary and binary symbol counts may change at each step
(`nu nb → mu mb → ku kb`); the variable count `n` stays fixed. All 23
compiled push files are unchanged, and the chain tree is SymmChain's.

**Domain** (every theorem). It consists of:
- the first success condition `n3pTIFamOK τu τb E E'`;
- a source equation `tmEq Γ l r A` accepted in `P` by `d`;
- the stored code `n3pSYUseT`;
- judgement payloads;
- the requests `n3pPReq Q1 F1` and `n3pPReq Q2 F2` (host);
- a canonical numeral allowance.

**How step 2 consumes step 1.**
- The second producer and installer run on the actual returned state `S1`,
  which `n3pZBuild2` projects inside the tree. They read its presentation
  `Q1`, its judgement `gmJ F1 J` and its derivation
  `d1 = gmD P Q1 F1 ds1 J d`.
- Step 2's source check is step 1's own `gmD_ok` verdict on `d1`.
  `gmArgsOK` holds for `tmEq` by definition.
- `ds1` and `ds2` are the TI producer's outputs. Their production equations
  are exported. In `n3pSFChain_swap`, `ds1` is pinned across two theorem
  calls by its production equation.

**Theorems.**
- `n3pSFChain_family` (both success conditions, allowance `num (t+2)`): a
  unique `fork o1 o2` with both verdicts `tt`. `S1` and `S2` carry
  `gmD … d` and `gmD … (gmD … d)`, and the counter goes `t+2 → t+1 → t`.
  The answers are the original checker on the symmetry wrapper of each
  carried derivation.
- `n3pSFChain_swap`: the same, with the reversed translated and reversed
  doubly translated equations as payloads. Both answers are `tt`.
- `n3pSFChain_zero2` (companion, allowance `num 1`): step 2 is produced,
  then refused at zero, keeping the actual `S1`.
- `n3pSFChain_noFam2` (companion, the second success condition fails): step 2
  production fails, keeping the actual `S1`.
- `n3pSFClassify`: on the exact partition domain (first success condition,
  accepted source `tmEq`, positive allowance `num (t+1)`), exactly one of the
  three step-2 outcomes. It is a disjunction with a unique EvalC answer and
  count. An initial zero allowance, a rejected source certificate and a
  failing first success condition are **not** covered.

**Not claimed.**
- No functoriality of sequential `gmD`/`gmJ` against a composite morphism.
- No global unreachability of stale states: initial states are host inputs.
- No arbitrary-code termination or raw totality.
- No input bound; counts are existential (the generic overhead `+129` is
  SymmChain's `n3pSCChain_ok`).
- No strictness, non-derivability, authentication, replay, metering, axiom
  audit or aggregate claim.
- The stored code is fixed and copied, the counter is forgeable, uses are
  unmetered, and `Q`/`F` and the encodings are host inputs.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/

import TreeCalculus.GatDescentPushSymmChain

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Two-step family chain, general payloads -/

/-- **Family two-step chain, both steps installed.** From a source `tmEq`
judgement accepted in `P` with allowance `num (t+2)` and stored code
`n3pSYUseT`, with both success conditions: one unique `n3pSCChain` output.
Step 2 runs on the actual returned `S1`; its source check is step 1's
`gmD_ok` verdict; counters go `t+2 → t+1 → t`; both production equations are
exported. Answers are the original checker on the symmetry wrapper of each
carried derivation. -/
theorem n3pSFChain_family {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (hok1 : n3pTIFamOK τu τb E E')
    (hok2 : n3pTIFamOK τu' τb' E' E'')
    (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true)
    (t : Nat) (J2a J2b : Judgement) :
    ∃ ds1 ds2, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
      n3pTILoopS (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') (n3pBPres mu mb n E') (n3pTIMorph τu' τb' E') = some ds2 ∧
      ∃ N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 2)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b)))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num (t + 1)) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t) (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool (check (n3pBPres ku kb n E'') J2b (.symm (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))))) N ∧
        ∀ res k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 2)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b))) res k →
          res = (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num (t + 1)) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t) (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool (check (n3pBPres ku kb n E'') J2b (.symm (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))))) ∧ k = N := by
  obtain ⟨ds1, hds1, hT1, _, h1, -⟩ := n3pSYFlow_family τu τb E E' hok1 (Tree.num (t + 1)) hc trivial J2a
  obtain ⟨ds2, hds2, -, _, h2, -⟩ := n3pSYFlow_family τu' τb' E' E'' hok2 (Tree.num t) hT1 trivial J2b
  have hcomp := n3pSCChain_ok h1 h2
  exact ⟨ds1, ds2, hds1, hds2, _, hcomp, fun res k hm => hm.det hcomp⟩

/-- **Family two-step chain on the reversed translated equations: both
answers `tt`.** The second payload is the reversed doubly translated
equation. -/
theorem n3pSFChain_swap {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (hok1 : n3pTIFamOK τu τb E E')
    (hok2 : n3pTIFamOK τu' τb' E' E'')
    (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true)
    (t : Nat) :
    ∃ ds1 ds2, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
      n3pTILoopS (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') (n3pBPres mu mb n E') (n3pTIMorph τu' τb' E') = some ds2 ∧
      ∃ N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 2)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r) (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A))))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ (.tmEq (gmCtx (n3pTIMorph τu' τb' E') (gmCtx (n3pTIMorph τu τb E) Γ)) (gmTm (n3pTIMorph τu' τb' E') (gmTm (n3pTIMorph τu τb E) r)) (gmTm (n3pTIMorph τu' τb' E') (gmTm (n3pTIMorph τu τb E) l)) (gmSrt (n3pTIMorph τu' τb' E') (gmSrt (n3pTIMorph τu τb E) A))))))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num (t + 1)) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool true))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t) (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool true))))) N ∧
        ∀ res k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 2)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ (.tmEq (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) r) (gmTm (n3pTIMorph τu τb E) l) (gmSrt (n3pTIMorph τu τb E) A))))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ (.tmEq (gmCtx (n3pTIMorph τu' τb' E') (gmCtx (n3pTIMorph τu τb E) Γ)) (gmTm (n3pTIMorph τu' τb' E') (gmTm (n3pTIMorph τu τb E) r)) (gmTm (n3pTIMorph τu' τb' E') (gmTm (n3pTIMorph τu τb E) l)) (gmSrt (n3pTIMorph τu' τb' E') (gmSrt (n3pTIMorph τu τb E) A)))))) res k →
          res = (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num (t + 1)) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool true))))
            (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t) (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool true))))) ∧ k = N := by
  obtain ⟨ds1, hds1, _, h1, -⟩ := n3pSYFlow_family_swap τu τb E E' hok1 (Tree.num (t + 1)) Γ l r A hc
  obtain ⟨ds1', hds1', hT1, -⟩ := n3pSYFlow_family τu τb E E' hok1 (Tree.num (t + 1)) hc trivial (.tmEq Γ l r A)
  have e1 : ds1' = ds1 := Option.some.inj (hds1'.symm.trans hds1)
  rw [e1] at hT1
  obtain ⟨ds2, hds2, _, h2, -⟩ := n3pSYFlow_family_swap τu' τb' E' E'' hok2 (Tree.num t)
    (gmCtx (n3pTIMorph τu τb E) Γ) (gmTm (n3pTIMorph τu τb E) l) (gmTm (n3pTIMorph τu τb E) r) (gmSrt (n3pTIMorph τu τb E) A)
    (d := (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) hT1
  have hcomp := n3pSCChain_ok h1 h2
  exact ⟨ds1, ds2, hds1, hds2, _, hcomp, fun res k hm => hm.det hcomp⟩

/-- **Companion: no allowance left for step 2.** From `num 1`, step 1 is
installed; step 2 is produced (second success condition) and then refused at
the zero allowance, keeping the actual `S1` whole. -/
theorem n3pSFChain_zero2 {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (hok1 : n3pTIFamOK τu τb E E')
    (hok2 : n3pTIFamOK τu' τb' E' E'')
    (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true)
    (J2a : Judgement) (pay2 : Tree) :
    ∃ ds1 ds2, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
      n3pTILoopS (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') (n3pBPres mu mb n E') (n3pTIMorph τu' τb' E') = some ds2 ∧
      ∃ N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num 1) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) pay2))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num 0) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num 0) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))) N ∧
        ∀ res k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num 1) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) pay2)) res k →
          res = (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num 0) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num 0) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))) ∧ k = N := by
  obtain ⟨ds1, hds1, -, _, h1, -⟩ := n3pSYFlow_family τu τb E E' hok1 (Tree.num 0) hc trivial J2a
  obtain ⟨ds2, hds2, _, hp, _⟩ := n3pTIProd_family_exec τu' τb' E' E'' hok2 n3pSYUseT (Tree.num 0)
    (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)
  have hz := n3pInst_zero n3pSYUseT (gtPres (n3pBPres mu mb n E')) (gtJ (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gtDeriv (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtPres (n3pBPres ku kb n E''))
    (guMorph (n3pTIMorph τu' τb' E')) (gtDerivs ds2)
  obtain ⟨_, h2, -⟩ := n3pTCFlow_instRefused (pay := pay2) hp hz
  have hcomp := n3pSCChain_ok h1 h2
  exact ⟨ds1, ds2, hds1, hds2, _, hcomp, fun res k hm => hm.det hcomp⟩

/-- **Companion: the second success condition fails.** Step 1 is
installed; step-2 production fails, keeping the actual `S1` whole. -/
theorem n3pSFChain_noFam2 {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (hok1 : n3pTIFamOK τu τb E E')
    (hn2 : ¬ n3pTIFamOK τu' τb' E' E'')
    (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true)
    (t : Nat) (J2a : Judgement) (pay2 : Tree) :
    ∃ ds1, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
      ∃ N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 1)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) pay2))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))) N ∧
        ∀ res k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 1)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) pay2)) res k →
          res = (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))))))
            (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))) ∧ k = N := by
  obtain ⟨ds1, hds1, -, _, h1, -⟩ := n3pSYFlow_family τu τb E E' hok1 (Tree.num t) hc trivial J2a
  obtain ⟨_, h2, -⟩ := n3pTIFlow_family_none τu' τb' E' E'' hn2 n3pSYUseT (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d) pay2
  have hcomp := n3pSCChain_ok h1 h2
  exact ⟨ds1, hds1, _, hcomp, fun res k hm => hm.det hcomp⟩

/-- **Classification on the exact partition domain**: first success
condition, accepted source `tmEq`, positive allowance `num (t+1)`, stored
`n3pSYUseT`, judgement payloads. Step 1 is always installed; step 2 is split
by its success condition and the remaining counter. Unique answer and count.
Initial zero allowance, a rejected source certificate and a failing first
success condition are **outside** this domain. -/
theorem n3pSFClassify {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (hok1 : n3pTIFamOK τu τb E E')
    (Γ : Ctx) (l r : Tm) (A : Srt) {d : Deriv}
    (hc : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true)
    (t : Nat) (J2a J2b : Judgement) :
    ∃ ds1 o2 N, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
      Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 1)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b)))
          (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))) o2) N ∧
      (∀ res k, Tree.EvalC n3pSCChain
            (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num (t + 1)) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b))) res k →
          res = (.fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))) o2) ∧ k = N) ∧
      ((¬ n3pTIFamOK τu' τb' E' E'' ∧ o2 = .fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) ∨
        (n3pTIFamOK τu' τb' E' E'' ∧ t = 0 ∧
          o2 = .fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))) ∨
        (n3pTIFamOK τu' τb' E' E'' ∧ ∃ t' ds2, t = t' + 1 ∧ n3pTILoopS (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') (n3pBPres mu mb n E') (n3pTIMorph τu' τb' E') = some ds2 ∧
          o2 = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t') (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool (check (n3pBPres ku kb n E'') J2b (.symm (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))))) := by
  cases n3pTIFamDec τu' τb' E' E'' with
  | isFalse hn =>
    obtain ⟨ds1, hds1, N, hN, hu⟩ := n3pSFChain_noFam2 τu τb E E' τu' τb' E'' hok1 hn Γ l r A hc t
      J2a (gtJ J2b)
    exact ⟨ds1, _, N, hds1, hN, hu, Or.inl ⟨hn, rfl⟩⟩
  | isTrue hok2 =>
    cases t with
    | zero =>
      obtain ⟨ds1, _, hds1, _, N, hN, hu⟩ := n3pSFChain_zero2 τu τb E E' τu' τb' E'' hok1 hok2
        Γ l r A hc J2a (gtJ J2b)
      exact ⟨ds1, _, N, hds1, hN, hu, Or.inr (Or.inl ⟨hok2, rfl, rfl⟩)⟩
    | succ t' =>
      obtain ⟨ds1, ds2, hds1, hds2, N, hN, hu⟩ := n3pSFChain_family τu τb E E' τu' τb' E'' hok1
        hok2 Γ l r A hc t' J2a J2b
      exact ⟨ds1, _, N, hds1, hN, hu, Or.inr (Or.inr ⟨hok2, t', ds2, rfl, hds2, rfl⟩)⟩

end TreeCalculus.Gat
