/-
# Two executable linear bounds for a fixed equation system

The relay rebuilds its literals. The installer receives the request as data,
checks the translated proof and returns the residual state. We account for
the programs separately, using the very same five weighted subruns.
-/
import TreeCalculus.GatDescentPushTranslationFamily

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem n3pTFLift (P Q : Pres) (F : GmMorph) (ds : List Deriv) {env : List Tree} {e : Tree.FO} {r : Tree} {k n : Nat}
    (h : Tree.gcRunC guProg env e r k n) : Tree.gcRunC (r15NetTransferProg P Q F ds) env e r k n := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.gcRunC.call ia _ ib
    unfold r15NetTransferProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

def n3pTFQuote (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Nat :=
  r15NetQuoteW (gtPres P) + 2 * r15NetQuoteW (guEncM P Q F ds) +
    r15NetQuoteW (guEncR P ds) + r15NetQuoteW (guMorph F)

theorem n3pTF_exact (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) {ks km kr kj kd ws wm wr wj wd : Nat}
    (hs : Tree.gcRunC guProg [gtEnc P J d] gtChkF (gtBool true) ks ws)
    (hm : Tree.gcRunC guProg [guEncM P Q F ds] guCheckF (gtBool true) km wm)
    (hr : Tree.gcRunC guProg [guEncR P ds] guRegF (gtBool true) kr wr)
    (hj : Tree.gcRunC guProg [guEncJ F J] guJF (gtJ (gmJ F J)) kj wj)
    (hd : Tree.gcRunC guProg [guArgD P Q F ds J (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds J d)) kd wd) :
    Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))
      (ws + wm + wr + wj + wd + n3pTFQuote P Q F ds + 2233) := by
  let R := r15NetTransferProg P Q F ds
  let env := [gtDeriv d, gtJ J, r15NetProofPair J d]
  obtain ⟨_, hq1⟩ := r15NetQuote_run R env (gtPres P)
  obtain ⟨_, hq2⟩ := r15NetQuote_run R (.leaf :: env) (guEncM P Q F ds)
  obtain ⟨_, hq3⟩ := r15NetQuote_run R (.leaf :: .leaf :: env) (guEncR P ds)
  let last := Tree.leaf :: Tree.leaf :: Tree.leaf :: env
  obtain ⟨_, hq4⟩ := r15NetQuote_run R last (guMorph F)
  obtain ⟨_, hq5⟩ := r15NetQuote_run R last (guEncM P Q F ds)
  have h : Tree.gcRunC R [r15NetProofPair J d] (r15NetTranslateF P Q F ds)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) _ _ :=
    garCVF rfl (garCCS (n3pTFLift P Q F ds hs) rfl (.fork hq1 (.fork (.var rfl) (.var rfl)))
      (garCCS (n3pTFLift P Q F ds hm) rfl hq2
        (garCCS (n3pTFLift P Q F ds hr) rfl hq3
          (.fork (.call (.fork hq4 (.var rfl)) rfl (n3pTFLift P Q F ds hj))
            (.call (.fork hq5 (.fork (.var rfl) (.var rfl))) rfl (n3pTFLift P Q F ds hd))))))
  exact (r15NetTranslate_cost P Q F ds J d h).cast (by unfold n3pTFQuote; omega)

def n3pLinearRuns (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) (a b : Nat) : Prop :=
  ∃ m n, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) m ∧
    (∀ code fuel : Tree, Tree.EvalC n3pInstT
      (.fork (n3pIState code P (.stem fuel) J d) (n3pIReq Q F ds))
      (.fork (gtBool true) (n3pIState code Q fuel (gmJ F J) (gmD P Q F ds J d))) n) ∧
    m ≤ a * (gtDeriv d).size + b ∧ n ≤ a * (gtDeriv d).size + b

theorem n3pTranslation_linear {v : Nat} {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    (hp : P.scoped = true) (hq : Q.scoped = true)
    (hf : gmCheck P Q F ds = true) (hr : gmRegular P ds = true) (E : n3pEquations v) :
    ∃ a b, ∀ i j d, n3pGenerated P E i j d → n3pLinearRuns P Q F ds (E.goal i j) d a b := by
  obtain ⟨B, cap⟩ := n3pSeed_cap hp hq hf hr E
  obtain ⟨_, wm, hm⟩ := Tree.gcRunC_of_run (guCheck_run P Q F ds)
  obtain ⟨_, wr, hreg⟩ := Tree.gcRunC_of_run (guReg_run P ds)
  rw [hf] at hm
  rw [hr] at hreg
  refine ⟨B + 40000, wm + wr + B + n3pTFQuote P Q F ds + 8695, ?_⟩
  intro i j d gen
  obtain ⟨_, hb, _, _, _, _, hj, _, hjB, _, _⟩ := cap i j
  obtain ⟨_, _, _, _, _, _, hs, hd, ht, hw⟩ := n3pWork_linear cap gen
  have hx := n3pTF_exact P Q F ds (E.goal i j) d hs hm hreg hj hd
  have hi := fun code fuel => n3pInst_exact code fuel P Q F ds (E.goal i j) d
    (n3pIGcLift hs) (n3pIGcLift hm) (n3pIGcLift hreg) (n3pIGcLift hj)
    (n3pIGcLift hd) (n3pIGcLift ht)
  exact ⟨_, _, hx, hi, by omega, by unfold n3pIInstW; omega⟩

end TreeCalculus.Gat
