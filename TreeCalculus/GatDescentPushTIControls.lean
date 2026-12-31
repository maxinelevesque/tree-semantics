/-
# N3, controls and family classification for the image-inspecting producer

`GatDescentPushProducerTI` (frozen, reviewed PASS WITH LIMITS) proves its
flow theorems for the unary/binary term-image family, but its only positive
concrete is a lawless endomorphism (`E = []`, `Q = P`). This file adds
controls through the actual composite `n3pTIFlow`, and the family
classification of that flow. All 19 earlier push files are unchanged.

**A law crossing a nested, swapped binary image into a different target.**
- Source `P = n3pTCP`: one binary symbol `b` and the law `b(x, y) = x`.
- Morphism `n3pTCF`: `b ↦ b(y, b(x, y))`, a non-variable image whose
  arguments are swapped and nested.
- Target `Q = n3pTCQ`: the same signature, with the single law
  `b(y, b(x, y)) = x`. So `Q ≠ P`.
- The translated source law is literally `Q`'s law, so `n3pTIFamOK` holds
  (`n3pTCok`). The image is checked by the executed builder; the axiom
  branch finds the law in `Q`.
- `n3pTCFlow_migrate`: production, installation and use on the source state
  `n3pTCS0`, in one unique EvalC derivation. The installed state carries
  `gmJ F J0`, which is exactly the later task's judgement `n3pTCJ2`
  (`n3pTCcarried`). The use answer on the returned state is `tt`.
- `n3pTCOld`: the same proof-pair payload, run by the stored code `n3pUseT`
  on the old state, gives a unique `ff`.

**What the later task shows.**
- It is **checker acceptance** of one fixed certificate `n3pTCD2`, an axiom
  instance at index 2. Under `P` that index holds the source law, so
  `check P J2 D2 = false` (`n3pTCJ2_P`, kernel). Under `Q` it holds the
  target law, so `check Q J2 D2 = true` (`n3pTCJ2_Q`). It is **not**
  non-derivability: nothing here proves that `J2` is underivable in `P`.
- The answer does **not** depend on the carried evidence. `n3pUseT` checks
  the payload against the presentation in the state, and never reads the
  carried judgement or derivation. The payload's judgement coincides with
  the carried judgement, but its derivation is a host-supplied axiom
  instance, not the carried `gmD` derivation.
- `n3pTCidArgs_refused` (kernel): the identity-argument list
  `[sortD, n3pMVOpD 2, n3pMVAxD 2 2]` fails the original `gmCheck` on this
  input, because the nested image needs a nested derivation.

**Refusal controls through the composite.**
- Missing translated declaration (`n3pTCFlow_missing`): the same source
  state and morphism, with the target equal to the source. The target
  contains the source law but not its translation. The result is a unique
  `fork ff state`.
- The ill-scoped image `f ↦ f (var 1)` of ProducerTI (`n3pTCFlow_bad`): a
  unique `fork ff state`. `n3pTCbad_eq` states that `n3pTIFbad` is a family
  instance.
- Produced, then refused by the installer (`n3pTCFlow_long`). The morphism
  `f ↦ f∘f` with one extra `none` image lies outside `gmShape`. The producer
  ignores the extra image and produces (`n3pTClong_prod`). The installer's
  unchanged executed `gmCheck` rejects the obligations (`n3pTClong_refused`:
  the shape conjunct fails, `n3pTClong_shape`). The result is a unique
  `fork tt (fork ff state)`. Soundness stays with the installer.

**Family classification** (`n3pTCClassify`). Exact domain: the term-image
family `n3pBPres nu nb n E → n3pBPres mu mb n E'` along `n3pTIMorph τu τb E`,
on the state `n3pIState n3pUseT P (num t) J d` (canonical numeral allowance,
fixed use code), with a proof-pair payload. Premise: `gmArgsOK J` only. The
flow has a unique answer and count, and exactly one of these holds:
- `¬ n3pTIFamOK` and `fork ff state`;
- `n3pTIFamOK`, `t = 0 ∨ check P J d = false`, and `fork tt (fork ff state)`;
- `n3pTIFamOK`, `t = t' + 1`, `check P J d = true`, production of `ds`, and
  `fork tt (fork tt (fork S' (check Q J2 d2)))`.

**Not claimed.**
- No chain, no size or priced layer, no axiom audit, and no strictness
  generalization (only ProducerTI's matched-index `n3pTIFo_notB` is Lean).
- Encoded inputs only, and no raw totality.
- `Q` and `F` are host-chosen, and encoding is unpriced.
- The code is fixed and copied; the counter is per lineage and forgeable;
  uses are unmetered; copies can be replayed. No authentication, size, work
  or aggregate claims.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushProducerTI

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Produced, then refused by the installer: the generic composite step -/

theorem n3pTCFlow_instRefused {s pr pay q s' : Tree} {np : Nat}
    (hp : Tree.EvalC n3pTIProdT (.fork s pr) (.stem q) np)
    (h : Tree.Run n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s')) :
    ∃ n, Tree.EvalC n3pTIFlow (.fork (.fork s pr) pay)
        (.fork (gtBool true) (.fork (gtBool false) s')) n ∧
      ∀ r m, Tree.EvalC n3pTIFlow (.fork (.fork s pr) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) s') ∧ m = n := by
  obtain ⟨_, _, _, hv, _⟩ := n3pVFlow_refuse_run (pay := pay) h
  have hf := n3pTIFlow_produced hp hv
  exact ⟨_, hf, fun r m hm => hm.det hf⟩

/-! ## Family classification of `n3pTIFlow` -/

/-- **Classification on the term-image family**, with the canonical numeral
allowance, the fixed use code `n3pUseT` and a proof-pair payload. Premise:
`gmArgsOK J` only. Unique answer and count; exactly one of three outcomes. -/
theorem n3pTCClassify {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (t : Nat) {J : Judgement} {d : Deriv} (hJ : gmArgsOK J) (J2 : Judgement) (d2 : Deriv) :
    ∃ o N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (Tree.num t) J d)
          (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (r15NetProofPair J2 d2)) o N ∧
      (∀ r k, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (Tree.num t) J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (r15NetProofPair J2 d2)) r k →
        r = o ∧ k = N) ∧
      ((¬ n3pTIFamOK τu τb E E' ∧
          o = .fork (gtBool false) (n3pIState n3pUseT (n3pBPres nu nb n E) (Tree.num t) J d)) ∨
        (n3pTIFamOK τu τb E E' ∧ (t = 0 ∨ check (n3pBPres nu nb n E) J d = false) ∧
          o = .fork (gtBool true) (.fork (gtBool false)
            (n3pIState n3pUseT (n3pBPres nu nb n E) (Tree.num t) J d))) ∨
        (n3pTIFamOK τu τb E E' ∧ ∃ t' ds, t = t' + 1 ∧ check (n3pBPres nu nb n E) J d = true ∧
          n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
            (n3pTIMorph τu τb E) = some ds ∧
          o = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT
            (n3pBPres mu mb n E') (Tree.num t') (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 d2)))))) := by
  cases n3pTIFamDec τu τb E E' with
  | isFalse hn =>
    obtain ⟨N, hN, hu⟩ := n3pTIFlow_family_none τu τb E E' hn n3pUseT (Tree.num t) J d
      (r15NetProofPair J2 d2)
    exact ⟨_, N, hN, hu, Or.inl ⟨hn, rfl⟩⟩
  | isTrue hok =>
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ((n3pTIFamily_iff τu τb E E').2 hok)
    have hrun := n3pTIProd_run n3pUseT (n3pBPres nu nb n E) (Tree.num t) J d (n3pBPres mu mb n E')
      (n3pTIMorph τu τb E)
    rw [hds] at hrun
    obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
    cases t with
    | zero =>
      have hz := n3pInst_zero n3pUseT (gtPres (n3pBPres nu nb n E)) (gtJ J) (gtDeriv d)
        (gtPres (n3pBPres mu mb n E')) (guMorph (n3pTIMorph τu τb E)) (gtDerivs ds)
      obtain ⟨N, hN, hu⟩ := n3pTCFlow_instRefused (pay := r15NetProofPair J2 d2) hp hz
      exact ⟨_, N, hN, hu, Or.inr (Or.inl ⟨hok, Or.inl rfl, rfl⟩)⟩
    | succ t =>
      cases hc : check (n3pBPres nu nb n E) J d with
      | false =>
        have hb := n3pInst_badSource n3pUseT (Tree.num t) (Q := n3pBPres mu mb n E')
          (F := n3pTIMorph τu τb E) (ds := ds) hc
        obtain ⟨N, hN, hu⟩ := n3pTCFlow_instRefused (pay := r15NetProofPair J2 d2) hp hb
        exact ⟨_, N, hN, hu, Or.inr (Or.inl ⟨hok, Or.inr rfl, rfl⟩)⟩
      | true =>
        have hacc := n3pTIFamily_accepted τu τb E E' hds
        have hi := n3pInst_ok n3pUseT (Tree.num t) (Pres.scoped_of_WF (n3pBPres_WF nu nb n E))
          (Pres.scoped_of_WF (n3pBPres_WF mu mb n E')) hc hacc.1 hacc.2 hJ
        obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
        have hrunU := n3pUse_run n3pUseT
          (.fork (Tree.num t) (.fork (gtJ (gmJ (n3pTIMorph τu τb E) J))
            (gtDeriv (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))))
          (n3pBPres mu mb n E') J2 d2
        obtain ⟨_, _, _, hu, _⟩ := n3pUseT_exec hrunU
        have hf := n3pTIFlow_produced hp (n3pVFlow_ok hie hu)
        exact ⟨_, _, hf, fun r k hm => hm.det hf,
          Or.inr (Or.inr ⟨hok, t, ds, rfl, rfl, hds, rfl⟩)⟩

/-! ## A law crossing a nested, swapped binary image into `Q ≠ P` -/

/-- Source law `b(x, y) = x`. -/
def n3pTCL : r15DescBinaryTerm (Fin 0) (Fin 1) 2 × r15DescBinaryTerm (Fin 0) (Fin 1) 2 :=
  (.binary 0 (.var 0) (.var 1), .var 0)

/-- Target law `b(y, b(x, y)) = x`. -/
def n3pTCL' : r15DescBinaryTerm (Fin 0) (Fin 1) 2 × r15DescBinaryTerm (Fin 0) (Fin 1) 2 :=
  (.binary 0 (.var 1) (.binary 0 (.var 0) (.var 1)), .var 0)

def n3pTCP : Pres := n3pBPres 0 1 2 [n3pTCL]
def n3pTCQ : Pres := n3pBPres 0 1 2 [n3pTCL']

/-- The image of `b`: `b(y, b(x, y))`, swapped and nested. -/
def n3pTCimg : Fin 1 → Tm := fun _ => .op 1 [.var 1, .op 1 [.var 0, .var 1]]

def n3pTCF : GmMorph := n3pTIMorph n3pTI0 n3pTCimg [n3pTCL]

/-- The exact success condition holds: the image is well-typed at length 2,
and the translated law is literally `Q`'s law. -/
theorem n3pTCok : n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL'] := by
  unfold n3pTIFamOK
  refine ⟨fun o => o.elim0, fun _ => rfl, ?_⟩
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  decide +kernel

/-- Source evidence: the source law, by its axiom instance. -/
def n3pTCJ0 : Judgement := .tmEq (n3pBCtx 2) (n3pBEnc n3pTCL.1) (n3pBEnc n3pTCL.2) r15DescSort
def n3pTCD0 : Deriv := n3pMVAxD 2 2

theorem n3pTCJ0_checked : check n3pTCP n3pTCJ0 n3pTCD0 = true :=
  n3pMVAxD_check (n3pBPres_sort _) (n3pMVPres_ax [n3pTCL] (j := 0) (q := n3pTCL) rfl)
    (n3pBEnc_scoped _) (n3pBEnc_scoped _)

/-- The later task: the target law, with the axiom-instance certificate at index 2. -/
def n3pTCJ2 : Judgement := .tmEq (n3pBCtx 2) (n3pBEnc n3pTCL'.1) (n3pBEnc n3pTCL'.2) r15DescSort
def n3pTCD2 : Deriv := n3pMVAxD 2 2

theorem n3pTCJ2_Q : check n3pTCQ n3pTCJ2 n3pTCD2 = true :=
  n3pMVAxD_check (n3pBPres_sort _) (n3pMVPres_ax [n3pTCL'] (j := 0) (q := n3pTCL') rfl)
    (n3pBEnc_scoped _) (n3pBEnc_scoped _)

/-- Checker rejection of the same certificate under the source (not
non-derivability). -/
theorem n3pTCJ2_P : check n3pTCP n3pTCJ2 n3pTCD2 = false := by decide +kernel

/-- The carried judgement is the later task's judgement. -/
theorem n3pTCcarried : gmJ n3pTCF n3pTCJ0 = n3pTCJ2 := rfl

/-- The identity-argument obligation list is refused on this input. -/
theorem n3pTCidArgs_refused :
    gmCheck n3pTCP n3pTCQ n3pTCF [n3pPSortD, n3pMVOpD 2, n3pMVAxD 2 2] = false := by
  decide +kernel

def n3pTCS0 : Tree := n3pIState n3pUseT n3pTCP (Tree.num 1) n3pTCJ0 n3pTCD0

/-- **Migration through the actual composite**: produced, accepted,
installed into `Q`, and the later payload answered `tt` on the returned
state; unique answer and count. -/
theorem n3pTCFlow_migrate :
    ∃ ds, n3pTILoopS n3pTCQ n3pTCF n3pTCP n3pTCF = some ds ∧
      ∃ N, Tree.EvalC n3pTIFlow
          (.fork (.fork n3pTCS0 (n3pPReq n3pTCQ n3pTCF)) (r15NetProofPair n3pTCJ2 n3pTCD2))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT n3pTCQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pTCQ n3pTCF ds n3pTCJ0 n3pTCD0))
            (gtBool true)))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow
            (.fork (.fork n3pTCS0 (n3pPReq n3pTCQ n3pTCF)) (r15NetProofPair n3pTCJ2 n3pTCD2)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT n3pTCQ (Tree.num 0)
            (gmJ n3pTCF n3pTCJ0) (gmD n3pTCP n3pTCQ n3pTCF ds n3pTCJ0 n3pTCD0))
            (gtBool true))) ∧ k = N := by
  obtain ⟨ds, hds, N, hN, hu⟩ := n3pTIFlow_family_use (nu := 0) (nb := 1) (mu := 0) (mb := 1)
    (n := 2) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL'] n3pTCok (Tree.num 0) n3pTCJ0_checked trivial
    n3pTCJ2 n3pTCD2
  rw [show check (n3pBPres 0 1 2 [n3pTCL']) n3pTCJ2 n3pTCD2 = true from n3pTCJ2_Q] at hN hu
  exact ⟨ds, hds, N, hN, hu⟩

/-- **The same payload on the old state**: the stored code answers `ff`,
unique answer and count. -/
theorem n3pTCOld :
    ∃ m, Tree.EvalC n3pUseT (.fork n3pTCS0 (r15NetProofPair n3pTCJ2 n3pTCD2)) (gtBool false) m ∧
      ∀ r m', Tree.EvalC n3pUseT (.fork n3pTCS0 (r15NetProofPair n3pTCJ2 n3pTCD2)) r m' →
        r = gtBool false ∧ m' = m := by
  have h := n3pUse_run n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pTCJ0) (gtDeriv n3pTCD0)))
    n3pTCP n3pTCJ2 n3pTCD2
  rw [n3pTCJ2_P] at h
  obtain ⟨_, w, _, he, _, _, hu⟩ := n3pUseT_exec h
  exact ⟨w + 18, he, hu⟩

/-! ## Missing translated declaration, through the composite -/

/-- With the target equal to the source, the translated law is absent. -/
theorem n3pTCmiss_notOK : ¬ n3pTIFamOK (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL] := by
  unfold n3pTIFamOK
  intro h
  exact absurd (h.2.2 _ (List.mem_singleton.2 rfl)) (by decide +kernel)

theorem n3pTCFlow_missing :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork n3pTCS0 (n3pPReq n3pTCP n3pTCF)) (r15NetProofPair n3pTCJ2 n3pTCD2))
        (.fork (gtBool false) n3pTCS0) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow
          (.fork (.fork n3pTCS0 (n3pPReq n3pTCP n3pTCF)) (r15NetProofPair n3pTCJ2 n3pTCD2)) r k →
        r = .fork (gtBool false) n3pTCS0 ∧ k = N :=
  n3pTIFlow_family_none (mu := 0) (mb := 1) n3pTI0 n3pTCimg [n3pTCL] [n3pTCL] n3pTCmiss_notOK
    n3pUseT (Tree.num 1) n3pTCJ0 n3pTCD0 (r15NetProofPair n3pTCJ2 n3pTCD2)

/-! ## The ill-scoped image, through the composite -/

def n3pTCbadImg : Fin 1 → Tm := fun _ => .op 1 [.var 1]

theorem n3pTCbad_eq : n3pTIMorph (n := 1) n3pTCbadImg n3pTI0 [] = n3pTIFbad := rfl

theorem n3pTCbad_notOK :
    ¬ n3pTIFamOK (mu := 1) (mb := 0) (n := 1) n3pTCbadImg n3pTI0 [] [] := by
  unfold n3pTIFamOK
  intro h
  exact absurd (h.1 0) (by decide +kernel)

theorem n3pTCFlow_bad (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pTIFbad)) pay)
        (.fork (gtBool false) n3pMVSo) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pTIFbad)) pay) r k →
        r = .fork (gtBool false) n3pMVSo ∧ k = N :=
  n3pTIFlow_family_none (mu := 1) (mb := 0) (n := 1) n3pTCbadImg n3pTI0 [] [] n3pTCbad_notOK
    n3pUseT (Tree.num 1) n3pMVJo (n3pMVOpD 1) pay

/-! ## Produced, then refused: an extra image outside `gmShape` -/

/-- `f ↦ f ∘ f` with one extra `none` image: one image more than declarations. -/
def n3pTCFlong : GmMorph := [.sort r15DescSort, .op (.op 1 [.op 1 [.var 0]]), .none]

/-- The producer ignores the extra image. -/
theorem n3pTClong_prod : n3pTILoopS n3pMVPo n3pTCFlong n3pMVPo n3pTCFlong = some n3pTIoDs := rfl

theorem n3pTClong_shape : gmShape n3pMVPo n3pTCFlong = false := by decide +kernel

/-- The unchanged checker rejects the produced obligations (the shape conjunct). -/
theorem n3pTClong_refused : gmCheck n3pMVPo n3pMVPo n3pTCFlong n3pTIoDs = false := by
  decide +kernel

/-- **Produced, then installer-refused**: `fork tt (fork ff state)`, unique. -/
theorem n3pTCFlow_long (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pTCFlong)) pay)
        (.fork (gtBool true) (.fork (gtBool false) n3pMVSo)) N ∧
      ∀ r m, Tree.EvalC n3pTIFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pTCFlong)) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) n3pMVSo) ∧ m = N := by
  have hrun := n3pTIProd_run n3pUseT n3pMVPo (Tree.num 1) n3pMVJo (n3pMVOpD 1) n3pMVPo n3pTCFlong
  rw [n3pTClong_prod] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  exact n3pTCFlow_instRefused (pay := pay) hp
    (n3pInst_missingLaw n3pUseT (Tree.num 0) n3pMVJo_checked n3pTClong_refused)

end TreeCalculus.Gat
