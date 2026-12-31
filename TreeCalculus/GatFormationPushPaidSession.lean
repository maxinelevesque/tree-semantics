/-
# From recurrent formation to a sender-selected second installation

Run the driver once. Extend both of its returned records in place, then
fund the probe with B's residual and installation and use with A's.
The first extension tags are fixed parameters of the program.
-/
import TreeCalculus.GatFormationPushPaidRuns

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp5Prepare (x y : Bool) :=
  gfbComp (gnpPairPrograms (gfbComp (gfpxInstall x) Tree.fstT)
    (gfbComp (gfpxInstall y) Tree.sndT)) gfpDriver

def gfp5Arrange : Tree :=
  let A := gfbComp Tree.fstT Tree.fstT
  let B := gfbComp Tree.sndT Tree.fstT
  let P := gfbComp Tree.fstT Tree.sndT
  let Q := gfbComp Tree.sndT Tree.sndT
  gnpPairPrograms (gnpPairPrograms B P) (gnpPairPrograms A Q)

def gfp5Session (x y : Bool) :=
  gfbComp (gfbComp gfp5Paid gfp5Arrange)
    (gnpPairPrograms (gfbComp (gfp5Prepare x y) Tree.fstT) Tree.sndT)

theorem gfp5_arrange (A B P Q : Tree) :
    Tree.EvalC gfp5Arrange (.fork (.fork A B) (.fork P Q)) (gfp5Input A B P Q) 59 := by
  have l := Tree.gcFst (.fork A B) (.fork P Q)
  have r := Tree.gcSnd (.fork A B) (.fork P Q)
  exact gnpPairPrograms_exec
    (gnpPairPrograms_exec (r15NetCompose_cost l (Tree.gcSnd _ _)) (r15NetCompose_cost r (Tree.gcFst _ _)))
    (gnpPairPrograms_exec (r15NetCompose_cost l (Tree.gcFst _ _)) (r15NetCompose_cost r (Tree.gcSnd _ _)))

theorem gfp5_session_cost {x y : Bool} {I L R A B P Q O : Tree} {v a b w : Nat}
    (hd : Tree.EvalC gfpDriver I (.fork L R) v)
    (ha : Tree.EvalC (gfpxInstall x) L A a)
    (hb : Tree.EvalC (gfpxInstall y) R B b)
    (h : Tree.EvalC gfp5Paid (gfp5Input A B P Q) O w) :
    Tree.EvalC (gfp5Session x y) (.fork I (.fork P Q)) O (v + a + b + w + 99) := by
  have init := r15NetCompose_cost hd (gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst L R) ha) (r15NetCompose_cost (Tree.gcSnd L R) hb))
  have keep := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst I (.fork P Q)) init)
    (Tree.gcSnd I (.fork P Q))
  exact (r15NetCompose_cost keep (r15NetCompose_cost (gfp5_arrange A B P Q) h)).cast (by omega)

/-- No prebuilt extended states or separately supplied counters enter the
second stage. Both requests are independent inputs to the compiled tree. -/
theorem gfp5_session (p q : gnpSignalPeer) (hp : gnpSignalPeerValid p) (hq : gnpSignalPeerValid q)
    (a b : Bool) (rs : List (Bool × Bool)) (x y : Bool) (m n : Nat)
    (K : Judgement) (e : Deriv) (J : Judgement) (d : Deriv) :
    let I := gfpxDrvIn p q a b rs (m+2) (n+1)
    let f := gfpSessionFinal p q a b rs
    let L := gnpSignalDataCode (m+2) f.1
    let R := gnpSignalDataCode (n+1) f.2
    let ea := gfpxOf f.1 x
    let eb := gfpxOf f.2 y
    let A := gfpxCode (m+2) ea
    let B := gfpxCode (n+1) eb
    let B' := gfpxCode n eb
    let bit := check (gfptExt eb.choice eb.fresh) K e
    let D := gfpiCode (m+1) (gfpsOf ea bit)
    let answer := check (gfpsExt2 ea.choice ea.fresh bit) J d
    let P := r15NetProofPair K e
    let Q := r15NetProofPair J d
    let O := gfp5Result m n ea eb bit answer
    ∃ v l r s i u,
      Tree.EvalC gfpDriver I (.fork L R) v ∧
      Tree.EvalC (gfpxInstall x) L A l ∧ Tree.EvalC (gfpxInstall y) R B r ∧
      Tree.EvalC gfpxUse (.fork B P) (.fork (gtBool bit) B') s ∧
      Tree.EvalC gfpiInstall (.fork (.fork A (gfp5Wire bit)) B') (.fork (.fork D (gfp5Wire bit)) B') i ∧
      Tree.EvalC gfpiUse (.fork D Q) (.fork (gtBool answer) (gfpiCode m (gfpsOf ea bit))) u ∧
      Tree.EvalC (gfp5Session x y) (.fork I (.fork P Q)) O
        (v + l + r + s + gfp5TableCost bit + i + u + 307) := by
  intro I f L R ea eb A B B' bit D answer P Q O
  obtain ⟨_, _, _, _, hd, hl, hr⟩ := gfp_driver_exec p q hp hq a b rs (m+2) (n+1)
  obtain ⟨_, hx⟩ := gfpx_install_code (m+2) _ hl x
  obtain ⟨_, hy⟩ := gfpx_install_code (n+1) _ hr y
  obtain ⟨_, _, _, hs, hi, hu, hw⟩ := gfp5_served m n ea eb
    (gfpx_of_invariant _ hl x) (gfpx_of_invariant _ hr y) K e J d
  have h := gfp5_session_cost hd hx hy hw
  exact ⟨_, _, _, _, _, _, hd, hx, hy, hs, hi, hu, h.cast (by dsimp only [bit]; omega)⟩

theorem gfp5_result_ne (ea : gfpxData) (m : Nat) :
    gfpiCode m (gfpsOf ea false) ≠ gfpiCode m (gfpsOf ea true) := by
  intro h
  exact gfpi_meta_ne ea.choice ea.fresh (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj h).1).1).1

/-- Change only the derivation at the sender. Even the judgement stays
fixed. The same task at the receiver now distinguishes the installed keys. -/
theorem gfp5_counterfactual (p q : gnpSignalPeer) (hp : gnpSignalPeerValid p) (hq : gnpSignalPeerValid q)
    (a b : Bool) (rs : List (Bool × Bool)) (x y : Bool) (m n : Nat) :
    let I := gfpxDrvIn p q a b rs (m+2) (n+1)
    let f := gfpSessionFinal p q a b rs
    let ea := gfpxOf f.1 x
    let eb := gfpxOf f.2 y
    let probe := fun e => r15NetProofPair (gfptFreshJ y) e
    check (gfptExt ea.choice ea.fresh) gfpsJ6 gfpsD6 = false ∧
    gfpiCode m (gfpsOf ea false) ≠ gfpiCode m (gfpsOf ea true) ∧
    (∃ k, Tree.EvalC (gfp5Session x y) (.fork I (.fork (probe .teleNil) gfpsQ6))
      (gfp5Result m n ea eb false true) k) ∧
    (∃ k, Tree.EvalC (gfp5Session x y) (.fork I (.fork (probe (gfptFreshD false y)) gfpsQ6))
      (gfp5Result m n ea eb true false) k) := by
  intro I f ea eb probe
  refine ⟨gfps_op6_absent _ _, gfp5_result_ne ea m, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
      gfp5_session p q hp hq a b rs x y m n (gfptFreshJ y) .teleNil gfpsJ6 gfpsD6
    have hx := gfps_op6_nullary ea.choice ea.fresh
    rw [← hx] -- replace the task answer only
    exact ⟨_, h⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
      gfp5_session p q hp hq a b rs x y m n (gfptFreshJ y) (gfptFreshD false y) gfpsJ6 gfpsD6
    have hv : check (gfptExt eb.choice eb.fresh) (gfptFreshJ y) (gfptFreshD false y) = true := by
      rw [gfps_fresh_cross]
      change decide (y = y) = true
      simp
    have hh : ∃ k, Tree.EvalC (gfp5Session x y) (.fork I (.fork (probe (gfptFreshD false y)) gfpsQ6))
        (gfp5Result m n ea eb (check (gfptExt eb.choice eb.fresh) (gfptFreshJ y) (gfptFreshD false y))
          (check (gfpsExt2 ea.choice ea.fresh (check (gfptExt eb.choice eb.fresh) (gfptFreshJ y)
            (gfptFreshD false y))) gfpsJ6 gfpsD6)) k := ⟨_, h⟩
    rw [hv, gfps_op6_unary] at hh
    exact hh

end TreeCalculus.Gat
