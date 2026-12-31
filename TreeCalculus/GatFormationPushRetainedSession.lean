/-
# Two paid signals, one current checker and a distinguishable saved checker

The first packet and answer are discarded by the continuation. The first
installation itself remains available at depth one. Both uses debit the
replacement's balance, even when the saved version answers negatively.
-/
import TreeCalculus.GatFormationPushResignal

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6Output (m n : Nat) (ea eb : gfpxData) (old new cur saved : Bool) :=
  Tree.fork (.fork (gtBool cur) (.fork (gtBool saved)
    (gfp6State m (gfpsOf ea new) (gfp6Save (gfpsOf ea old) .leaf)))) (gfpxCode n eb)

def gfp6Continue (F : Tree) :=
  gfbComp gfp6Again (gnpPairPrograms (gfbComp F Tree.fstT) Tree.sndT)

theorem gfp6_continue {F I : Tree} {r : Nat} (m n : Nat) (ea eb : gfpxData)
    (ha : gfpxInvariant ea) (hb : gfpxInvariant eb) (old ans : Bool)
    (firstRun : Tree.EvalC F I (gfp5Result (m+3) (n+1) ea eb old ans) r)
    (K : Judgement) (e : Deriv) (J : Judgement) (d : Deriv) :
    let b := check (gfptExt eb.choice eb.fresh) K e
    let P := r15NetProofPair K e
    let Q := r15NetProofPair J d
    let A := gfpsOf ea old
    let N := gfpsOf ea b
    let H := gfp6Save A .leaf
    let cur := check (gfpsExt2 ea.choice ea.fresh b) J d
    let saved := check (gfpsExt2 ea.choice ea.fresh old) J d
    ∃ s i v w,
      Tree.EvalC gfpxUse (.fork (gfpxCode (n+1) eb) P) (.fork (gtBool b) (gfpxCode n eb)) s ∧
      Tree.EvalC gfp6Change (.fork (gfp6State (m+3) A .leaf) (gfp5Wire b))
        (gfp6State (m+2) N H) i ∧
      Tree.EvalC (gfp6Use 0) (.fork (gfp6State (m+2) N H) Q)
        (.fork (gtBool cur) (gfp6State (m+1) N H)) v ∧
      Tree.EvalC (gfp6Use 1) (.fork (gfp6State (m+1) N H) Q)
        (.fork (gtBool saved) (gfp6State m N H)) w ∧
      Tree.EvalC (gfp6Continue F) (.fork I (.fork P Q)) (gfp6Output m n ea eb old b cur saved)
        (r + s + gfp5TableCost b + i + v + w + 351) := by
  intro b P Q A N H cur saved
  obtain ⟨_, hs⟩ := gfpx_use_served n eb hb K e
  have hA := gfps_of_invariant ea ha old
  have hN := gfps_of_invariant ea ha b
  obtain ⟨_, hi⟩ := gfp6_push (m+2) A hA .leaf b
  obtain ⟨_, hv⟩ := gfp6_use (j := 0) (k := m+1) (t := m+2) (H := H) hN hN rfl J d
  obtain ⟨_, hw⟩ := gfp6_use (j := 1) (k := m) (t := 0) (H := H) hN hA rfl J d
  have again := gfp6_again_cost (A := gfpiCode (m+2) N) (H := H) hs hi hv hw
    (gtBool ans) (gfp5Wire old)
  have keep := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst I (.fork P Q)) firstRun)
    (Tree.gcSnd I (.fork P Q))
  exact ⟨_, _, _, _, hs, hi, hv, hw, (r15NetCompose_cost keep again).cast (by dsimp only [b]; omega)⟩

theorem gfp6_reprobe {F I : Tree} {r : Nat} (m n : Nat) (ea eb : gfpxData)
    (ha : gfpxInvariant ea) (hb : gfpxInvariant eb) (old ans : Bool)
    (firstRun : Tree.EvalC F I (gfp5Result (m+3) (n+1) ea eb old ans) r) :
    ∃ k, Tree.EvalC (gfp6Continue F) (.fork I
      (.fork (r15NetProofPair (gfptFreshJ eb.fresh) (gfptFreshD false eb.fresh)) gfpsQ6))
      (gfp6Output m n ea eb old true false (!old)) k := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := gfp6_continue m n ea eb ha hb old ans firstRun
    (gfptFreshJ eb.fresh) (gfptFreshD false eb.fresh) gfpsJ6 gfpsD6
  have hx : check (gfptExt eb.choice eb.fresh) (gfptFreshJ eb.fresh)
      (gfptFreshD false eb.fresh) = true := by rw [gfps_fresh_cross]; simp
  have hy : check (gfpsExt2 ea.choice ea.fresh old) gfpsJ6 gfpsD6 = (!old) := by
    cases old
    · exact gfps_op6_nullary _ _
    · exact gfps_op6_unary _ _
  rw [hx, gfps_op6_unary, hy] at h
  exact ⟨_, h⟩

/-- Only the first sender derivation changes. After the identical second
probe even the live receiver records agree. The saved answers still differ. -/
theorem gfp6_counterfactual (p q : gnpSignalPeer) (hp : gnpSignalPeerValid p) (hq : gnpSignalPeerValid q)
    (a b : Bool) (rs : List (Bool × Bool)) (x y : Bool) (m n : Nat) :
    let I := gfpxDrvIn p q a b rs (m+3+2) (n+1+1)
    let f := gfpSessionFinal p q a b rs
    let ea := gfpxOf f.1 x
    let eb := gfpxOf f.2 y
    let probe := fun e => r15NetProofPair (gfptFreshJ y) e
    let F := gfp6Continue (gfp5Session x y)
    let next := Tree.fork (probe (gfptFreshD false y)) gfpsQ6
    gfpiCode 0 (gfpsOf ea false) ≠ gfpiCode 0 (gfpsOf ea true) ∧
    (∃ k, Tree.EvalC F (.fork (.fork I (.fork (probe .teleNil) gfpsQ6)) next)
      (gfp6Output m n ea eb false true false true) k) ∧
    (∃ k, Tree.EvalC F (.fork (.fork I (.fork (probe (gfptFreshD false y)) gfpsQ6)) next)
      (gfp6Output m n ea eb true true false false) k) := by
  intro I f ea eb probe F next
  obtain ⟨_, _, _, _, _, hl, hr⟩ := gfp_driver_exec p q hp hq a b rs (m+3+2) (n+1+1)
  have ha := gfpx_of_invariant _ hl x
  have hb := gfpx_of_invariant _ hr y
  obtain ⟨_, _, ⟨_, hf⟩, ⟨_, ht⟩⟩ := gfp5_counterfactual p q hp hq a b rs x y (m+3) (n+1)
  exact ⟨gfp5_result_ne ea 0, gfp6_reprobe m n ea eb ha hb false true hf,
    gfp6_reprobe m n ea eb ha hb true false ht⟩

/-- Neither extracting the frozen entry nor selecting it from an exhausted
stack supplies a token. Both refusals preserve the exact request. -/
theorem gfp6_exhausted (ea : gfpxData) (ha : gfpxInvariant ea) (old new : Bool)
    (J : Judgement) (d : Deriv) :
    let A := gfpsOf ea old
    let Q := r15NetProofPair J d
    let I := Tree.fork (gfpiCode 0 A) Q
    let S := Tree.fork (gfp6State 0 (gfpsOf ea new) (gfp6Save A .leaf)) Q
    (∃ n, Tree.EvalC gfpiUse I (.stem I) n) ∧ (∃ n, Tree.EvalC (gfp6Use 1) S (.stem S) n) := by
  intro A Q I S
  exact ⟨gfph_use_zero _ (gfps_of_invariant ea ha old) J d,
    gfp6_empty 1 _ (gfps_of_invariant ea ha new) _ Q⟩

end TreeCalculus.Gat
