/-
# N3, classification of the image-inspecting flow and its two-step chain

`GatDescentPushSymmFamily` classifies the second step of `n3pSCChain` only,
and only after an installed first step. This file classifies:
- **(a)** one migration `n3pTIFlow` with the stored code `n3pSYUseT`
  (`n3pSKStep`);
- **(b)** the whole two-step chain `n3pSCChain` (`n3pSKChain`), over every
  numeral allowance and either source-check result.

All 24 compiled push files are unchanged, and there is no new program: both
statements are about the existing `n3pTIFlow` and `n3pSCChain`.

**Exact domain (a).**
- The term-image family: source `n3pBPres nu nb n E`, target
  `n3pBPres mu mb n E'`, and the matched request
  `n3pPReq Q (n3pTIMorph τu τb E)`.
- The state `n3pIState n3pSYUseT P (num t) J d`, for any judgement `J` with
  host premise `gmArgsOK J`, any derivation `d` and any `t`.
- A judgement payload `gtJ J2`.

Decided inside the proof: the success condition (via `n3pTIFamDec`), the
allowance, and the source check `check P J d`.

**Exact domain (b).**
- The family `E → E' → E''` with the matched requests.
- A source equation `tmEq Γ l r A`, so `gmArgsOK` holds by definition.
- Any derivation `d`, any `t`, and judgement payloads `gtJ J2a`, `gtJ J2b`.

Decided inside the proof: both success conditions, the allowance and the
source check.

**Outcomes.**
- (a):
  - production failed: `fork ff S0`;
  - produced, then refused (allowance `0` or rejected source):
    `fork tt (fork ff S0)`;
  - installed: `fork tt (fork tt (fork S1 a1))`, where `a1` is the original
    checker on the payload and the symmetry wrapper of the translated
    evidence.
- (b): two step-1 stops (`fork (fork ff S0) leaf` and
  `fork (fork tt (fork ff S0)) leaf`), and three step-2 outcomes after an
  installed step 1. The latter come from `n3pSFClassify` on the actual
  returned `S1`; the second source check is step 1's `gmD_ok`.

Every outcome has a unique output and a unique EvalC count. Each produced
`ds` is the producer's output, with its equation exported.

**Packaging.** Each theorem is a disjunction plus a unique EvalC answer and
count. The guards are mutually exclusive statically; **no separate
exclusivity theorem is proved.** `N` is existential, with no exported count
relation.

**Not claimed.** "Classification" here means this exact encoded domain only.
- No raw inputs.
- No arbitrary stored code, proof-pair payloads or non-numeral allowances.
- No unmatched requests.
- For (b), no non-`tmEq` sources.
- No `gmArgsOK` preservation for `args`/`argsEq`.
- No functoriality, stale-state unreachability, strictness or
  non-derivability.
- No authentication, replay, metering, pricing or axiom audit.
- `Q`/`F`, the evidence, the payloads and the encodings are host inputs; the
  code is fixed and copied; the counter is forgeable.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/

import TreeCalculus.GatDescentPushSymmFamily

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## (a) One image-inspecting migration with the stored code `n3pSYUseT` -/

/-- **Single-step classification.** On the term-image family with the
matched request `n3pPReq Q F`, stored code `n3pSYUseT`, numeral allowance
`num t`, any source judgement `J` with host `gmArgsOK J`, any carried
derivation `d` and a judgement payload: one unique `n3pTIFlow` answer and
count, and one of three shapes. The success condition, the allowance and the
source check are all decided, not assumed. -/
theorem n3pSKStep {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (t : Nat) {J : Judgement} {d : Deriv} (hJ : gmArgsOK J) (J2 : Judgement) :
    ∃ o N, Tree.EvalC n3pTIFlow (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) J d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2)) o N ∧
      (∀ res k, Tree.EvalC n3pTIFlow (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) J d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2)) res k → res = o ∧ k = N) ∧
      ((¬ n3pTIFamOK τu τb E E' ∧ o = .fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) J d)) ∨
        (n3pTIFamOK τu τb E E' ∧ (t = 0 ∨ check (n3pBPres nu nb n E) J d = false) ∧
          ∃ ds, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds ∧
            o = .fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) J d))) ∨
        (n3pTIFamOK τu τb E E' ∧ ∃ t' ds, t = t' + 1 ∧ check (n3pBPres nu nb n E) J d = true ∧
          n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds ∧
          o = .fork (gtBool true) (.fork (gtBool true) (.fork
            (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t') (gmJ (n3pTIMorph τu τb E) J) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d)))))))) := by
  cases n3pTIFamDec τu τb E E' with
  | isFalse hn =>
    obtain ⟨N, hN, hu⟩ := n3pTIFlow_family_none τu τb E E' hn n3pSYUseT (Tree.num t) J d (gtJ J2)
    exact ⟨_, N, hN, hu, Or.inl ⟨hn, rfl⟩⟩
  | isTrue hok =>
    cases t with
    | zero =>
      obtain ⟨ds, hds, _, hp, _⟩ := n3pTIProd_family_exec τu τb E E' hok n3pSYUseT (Tree.num 0) J d
      have hz := n3pInst_zero n3pSYUseT (gtPres (n3pBPres nu nb n E)) (gtJ J) (gtDeriv d) (gtPres (n3pBPres mu mb n E'))
        (guMorph (n3pTIMorph τu τb E)) (gtDerivs ds)
      obtain ⟨N, hN, hu⟩ := n3pTCFlow_instRefused (pay := gtJ J2) hp hz
      exact ⟨_, N, hN, hu, Or.inr (Or.inl ⟨hok, Or.inl rfl, ds, hds, rfl⟩)⟩
    | succ t' =>
      cases hck : check (n3pBPres nu nb n E) J d with
      | false =>
        obtain ⟨ds, hds, _, hp, _⟩ := n3pTIProd_family_exec τu τb E E' hok n3pSYUseT
          (Tree.num (t' + 1)) J d
        have hb := n3pInst_badSource n3pSYUseT (Tree.num t') (Q := (n3pBPres mu mb n E')) (F := (n3pTIMorph τu τb E)) (ds := ds) hck
        obtain ⟨N, hN, hu⟩ := n3pTCFlow_instRefused (pay := gtJ J2) hp hb
        exact ⟨_, N, hN, hu, Or.inr (Or.inl ⟨hok, Or.inr rfl, ds, hds, rfl⟩)⟩
      | true =>
        obtain ⟨ds, hds, -, N, hN, hu⟩ := n3pSYFlow_family τu τb E E' hok (Tree.num t') hck hJ J2
        exact ⟨_, N, hN, hu, Or.inr (Or.inr ⟨hok, t', ds, rfl, rfl, hds, rfl⟩)⟩

/-! ## (b) The two-step chain over every numeral allowance and source verdict -/

/-- **Chain classification.** For a source `tmEq` judgement with any
carried derivation `d` (its acceptance decided), every numeral allowance
`num t`, stored code `n3pSYUseT`, judgement payloads and the matched family
requests: one unique `n3pSCChain` answer and count, and one of five shapes.
Two are step-1 stops; three are step-2 outcomes after an installed step 1,
whose second source check is step 1's `gmD_ok` (via `n3pSFClassify`). Both
success conditions, the allowance and the source check are decided. -/
theorem n3pSKChain {nu nb mu mb ku kb n : Nat}
    (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (τu' : Fin mu → Tm) (τb' : Fin mb → Tm)
    (E'' : List (r15DescBinaryTerm (Fin ku) (Fin kb) n × r15DescBinaryTerm (Fin ku) (Fin kb) n))
    (Γ : Ctx) (l r : Tm) (A : Srt) (d : Deriv) (t : Nat) (J2a J2b : Judgement) :
    ∃ o N, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b))) o N ∧
      (∀ res k, Tree.EvalC n3pSCChain
          (.fork (.fork (.fork (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) (.tmEq Γ l r A) d) (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (gtJ J2a))
          (.fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b))) res k → res = o ∧ k = N) ∧
      ((¬ n3pTIFamOK τu τb E E' ∧ o = .fork (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) (.tmEq Γ l r A) d)) .leaf) ∨
        (n3pTIFamOK τu τb E E' ∧ (t = 0 ∨ check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = false) ∧
          ∃ ds1, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
            o = .fork (.fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres nu nb n E) (Tree.num t) (.tmEq Γ l r A) d))) .leaf) ∨
        (n3pTIFamOK τu τb E E' ∧ ∃ t1 ds1 o2, t = t1 + 1 ∧ check (n3pBPres nu nb n E) (.tmEq Γ l r A) d = true ∧
          n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = some ds1 ∧
          o = .fork (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t1) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)) (gtBool (check (n3pBPres mu mb n E') J2a (.symm (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))) o2 ∧
          ((¬ n3pTIFamOK τu' τb' E' E'' ∧ o2 = .fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t1) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) ∨
            (n3pTIFamOK τu' τb' E' E'' ∧ t1 = 0 ∧
              o2 = .fork (gtBool true) (.fork (gtBool false) (n3pIState n3pSYUseT (n3pBPres mu mb n E') (Tree.num t1) (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d)))) ∨
            (n3pTIFamOK τu' τb' E' E'' ∧ ∃ t' ds2, t1 = t' + 1 ∧ n3pTILoopS (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') (n3pBPres mu mb n E') (n3pTIMorph τu' τb' E') = some ds2 ∧
              o2 = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pSYUseT (n3pBPres ku kb n E'') (Tree.num t') (gmJ (n3pTIMorph τu' τb' E') (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A))) (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))) (gtBool (check (n3pBPres ku kb n E'') J2b (.symm (gmD (n3pBPres mu mb n E') (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E') ds2 (gmJ (n3pTIMorph τu τb E) (.tmEq Γ l r A)) (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds1 (.tmEq Γ l r A) d))))))))))) := by
  cases n3pTIFamDec τu τb E E' with
  | isFalse hn =>
    obtain ⟨_, h1, -⟩ := n3pTIFlow_family_none τu τb E E' hn n3pSYUseT (Tree.num t) (.tmEq Γ l r A) d (gtJ J2a)
    have hcomp := n3pSCChain_prodFailed (rest2 := .fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b)) h1
    exact ⟨_, _, hcomp, fun res k hm => hm.det hcomp, Or.inl ⟨hn, rfl⟩⟩
  | isTrue hok1 =>
    cases t with
    | zero =>
      obtain ⟨ds1, hds1, _, hp, _⟩ := n3pTIProd_family_exec τu τb E E' hok1 n3pSYUseT (Tree.num 0)
        (.tmEq Γ l r A) d
      have hz := n3pInst_zero n3pSYUseT (gtPres (n3pBPres nu nb n E)) (gtJ (.tmEq Γ l r A)) (gtDeriv d) (gtPres (n3pBPres mu mb n E'))
        (guMorph (n3pTIMorph τu τb E)) (gtDerivs ds1)
      obtain ⟨_, h1, -⟩ := n3pTCFlow_instRefused (pay := gtJ J2a) hp hz
      have hcomp := n3pSCChain_instRefused (rest2 := .fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b)) h1
      exact ⟨_, _, hcomp, fun res k hm => hm.det hcomp,
        Or.inr (Or.inl ⟨hok1, Or.inl rfl, ds1, hds1, rfl⟩)⟩
    | succ t1 =>
      cases hck : check (n3pBPres nu nb n E) (.tmEq Γ l r A) d with
      | false =>
        obtain ⟨ds1, hds1, _, hp, _⟩ := n3pTIProd_family_exec τu τb E E' hok1 n3pSYUseT
          (Tree.num (t1 + 1)) (.tmEq Γ l r A) d
        have hb := n3pInst_badSource n3pSYUseT (Tree.num t1) (Q := (n3pBPres mu mb n E')) (F := (n3pTIMorph τu τb E)) (ds := ds1) hck
        obtain ⟨_, h1, -⟩ := n3pTCFlow_instRefused (pay := gtJ J2a) hp hb
        have hcomp := n3pSCChain_instRefused (rest2 := .fork (n3pPReq (n3pBPres ku kb n E'') (n3pTIMorph τu' τb' E')) (gtJ J2b)) h1
        exact ⟨_, _, hcomp, fun res k hm => hm.det hcomp,
          Or.inr (Or.inl ⟨hok1, Or.inr rfl, ds1, hds1, rfl⟩)⟩
      | true =>
        obtain ⟨ds1, o2, N, hds1, hN, hu, hdisj⟩ := n3pSFClassify τu τb E E' τu' τb' E'' hok1
          Γ l r A hck t1 J2a J2b
        exact ⟨_, N, hN, hu, Or.inr (Or.inr ⟨hok1, t1, ds1, o2, rfl, rfl, hds1, rfl, hdisj⟩)⟩

end TreeCalculus.Gat
