/-
# Where the measured swap weight goes as the proof grows

Every level adds two middle-term translations, two transitivity frames
and one symmetry frame. Neither endpoint nor the request changes.
-/
import TreeCalculus.GatDescentPushSwapFamily

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def n3pSwapWeight (l r : Nat) : Nat → Nat
  | 0 => 775323
  | k + 1 => 3 * n3pSwapWeight l r k + l + r + 32995

def n3pSwapTermRun (i : Fin 2) (w : Nat) : Prop :=
  ∃ n, Tree.gcRunC guProg [.fork (guMorph n3pSwapF) (gtTm (n3pSwapEquations.term i))]
    guTmF (gtTm (gmTm n3pSwapF (n3pSwapEquations.term i))) n w

def n3pSwapTranslateRun (k w : Nat) : Prop :=
  let J := gmJ n3pTCF n3pTCJ0
  let d := n3pSwapTower k
  ∃ n, Tree.gcRunC guProg [guArgD n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs J (gtDeriv d)]
    guDF (gtDeriv (gmD n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs J d)) n w

theorem n3pSwap_recursion :
    ∃ l r, n3pSwapTermRun 0 l ∧ n3pSwapTermRun 1 r ∧
      ∀ k, n3pSwapTranslateRun k (n3pSwapWeight l r k) := by
  let E := n3pSwapEquations
  obtain ⟨_, l, hl⟩ := Tree.gcRunC_of_run (guTm_run n3pSwapF (E.term 0))
  obtain ⟨_, r, hr⟩ := Tree.gcRunC_of_run (guTm_run n3pSwapF (E.term 1))
  refine ⟨l, r, ⟨_, hl⟩, ⟨_, hr⟩, ?_⟩
  intro k
  induction k with
  | zero =>
    have h : Tree.gcFOW guProg n3pCFuel [n3pSwapDIn] guDF =
        some (gtDeriv (n3pSwapD n3pSCds1 n3pSwapDs), 7106, 775323) := by decide +kernel
    exact ⟨_, Tree.gcFOW_sound _ _ _ _ _ _ _ h⟩
  | succ k ih =>
    obtain ⟨_, h⟩ := ih
    let d := n3pSwapTower k
    obtain ⟨_, hs⟩ := n3pFrame_translate_symm n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs
      E.ctx (E.term 1) (E.term 0) E.sort d h
    obtain ⟨_, hi⟩ := n3pFrame_translate_trans n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs
      E.ctx (E.term 1) (E.term 0) (E.term 1) E.sort (.symm d) d hs h hl
    obtain ⟨_, ho⟩ := n3pFrame_translate_trans n3pSYQ n3pSwapQ n3pSwapF n3pSwapDs
      E.ctx (E.term 0) (E.term 1) (E.term 1) E.sort d
      (.trans (E.term 0) (.symm d) d) h hi hr
    exact ⟨_, n3pIgcW ho (by rw [n3pSwapWeight]; omega)⟩

/-- The two measured contributions occur in the same successful installation.
The remaining four weights are witnessed separately at each level. -/
theorem n3pSwap_recursion_install :
    let P := n3pSYQ
    let Q := n3pSwapQ
    let F := n3pSwapF
    let ds := n3pSwapDs
    let J := gmJ n3pTCF n3pTCJ0
    ∃ l r, n3pSwapTermRun 0 l ∧ n3pSwapTermRun 1 r ∧
      ∀ k, let d := n3pSwapTower k
           ∃ ks km kr kt ws wm wr wt,
             Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool true) ks ws ∧
             Tree.gcRunC n3pIProg [guEncM P Q F ds] guCheckF (gtBool true) km wm ∧
             Tree.gcRunC n3pIProg [guEncR P ds] guRegF (gtBool true) kr wr ∧
             Tree.gcRunC n3pIProg [gtEnc Q (gmJ F J) (gmD P Q F ds J d)] gtChkF (gtBool true) kt wt ∧
             ∀ code fuel, Tree.EvalC n3pInstT (.fork (n3pIState code P (.stem fuel) J d) (n3pIReq Q F ds))
               (.fork (gtBool true) (n3pIState code Q fuel (gmJ F J) (gmD P Q F ds J d)))
               (ws + wm + wr + wt + n3pSwapWeight l r k + 76861) := by
  intro P Q F ds J
  obtain ⟨l, r, hl, hr, runs⟩ := n3pSwap_recursion
  obtain ⟨_, _, _, _, _, _, _, _, _, hm, hreg, _, _⟩ := n3pSwap_install_cost
  have hacc : gmCheck P Q F ds = true ∧ gmRegular P ds = true :=
    n3pTIFamily_accepted (mu := 0) (mb := 1) n3pTI0 n3pSwapImage
      [n3pSYLx, n3pTCL'] [n3pSCLy, n3pSYLx, n3pSwapLaw] n3pSwap_prod
  have hp : P.scoped = true := Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSYLx, n3pTCL'])
  have hq : Q.scoped = true :=
    Pres.scoped_of_WF (n3pBPres_WF 0 1 2 [n3pSCLy, n3pSYLx, n3pSwapLaw])
  obtain ⟨_, cap⟩ := n3pSeed_cap hp hq hacc.1 hacc.2 n3pSwapEquations
  refine ⟨l, r, hl, hr, ?_⟩
  intro k d
  obtain ⟨_, _, _, _, _, _, hs, _, ht, _⟩ := n3pWork_linear cap (n3pSwapTower_generated k)
  obtain ⟨_, hd⟩ := runs k
  refine ⟨_, _, _, _, _, _, _, _, n3pIGcLift hs, hm, hreg, n3pIGcLift ht, ?_⟩
  intro code fuel
  have hi := n3pInst_exact code fuel P Q F ds J d (n3pIGcLift hs) hm hreg
    (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pSwap_jcount) (n3pIGcLift hd) (n3pIGcLift ht)
  exact hi.cast (by unfold n3pIInstW; omega)

end TreeCalculus.Gat
