import TreeCalculus.GatFormationPushRecheck
import TreeCalculus.GatAdaptivePushPinned

namespace TreeCalculus.Gat
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def gfpPeer (B : Tree) :=
  gfbComp (gapMatch B) (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT))

def gfpSecond (P : Pres) :=
  gfbComp gxCheckT (gnpPairPrograms (.fork .leaf (gtPres P)) (gfbComp Tree.fstT Tree.sndT))

/-- The trusted starting sender includes its balance. Both proofs are
checked before either paid signal. No saved record is supplied by the caller. -/
def gfpPrecheck (B : Tree) (P : Pres) (worker : Tree) :=
  gfpcIf (gfpPeer B) (gfpcIf (gfbComp (gfpRecheck P) Tree.fstT)
    (gfpcIf (gfpSecond P) worker))

def gfpSessionIn (B p R q S : Tree) := Tree.fork (.fork (.fork B p) R) (.fork q S)

theorem gfpPeer_run (expected B p R q S : Tree) :
    ∃ k, Tree.EvalC (gfpPeer expected) (gfpSessionIn B p R q S)
      (gtBool (decide (expected = B))) k := by
  obtain ⟨_,h,_⟩ := gapMatch_run expected B
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost
    (r15NetCompose_cost (Tree.gcFst (.fork (.fork B p) R) (.fork q S))
      (Tree.gcFst (.fork B p) R)) (Tree.gcFst B p)) h⟩

theorem gfpPrecheck_wrong_peer (expected B p R q S worker : Tree) (P : Pres)
    (hne : expected ≠ B) :
    let i := gfpSessionIn B p R q S
    ∃ k, Tree.EvalC (gfpPrecheck expected P worker) i (.stem i) k := by
  obtain ⟨_,h⟩ := gfpPeer_run expected B p R q S
  rw [decide_eq_false hne] at h
  exact ⟨_, gfpc_if_refuse h⟩

theorem gfpPrecheck_proofs (B R S worker : Tree) (P : Pres)
    (K L : Judgement) (e f : Deriv) :
    let i := gfpSessionIn B (r15NetProofPair K e) R (r15NetProofPair L f) S
    let run := gfpPrecheck B P worker
    (check P K e = true → check P L f = true →
      ∃ a b c, Tree.EvalC (gfpPeer B) i Tree.tt a ∧
        Tree.EvalC (gfbComp (gfpRecheck P) Tree.fstT) i Tree.tt b ∧
        Tree.EvalC (gfpSecond P) i Tree.tt c ∧
        ∀ y j, Tree.EvalC worker i y j → Tree.EvalC run i y (a+b+c+j+27)) ∧
    (check P K e = false ∨ check P L f = false →
      ∃ k, Tree.EvalC run i (.stem i) k) := by
  intro i run
  let p := r15NetProofPair K e
  let q := r15NetProofPair L f
  let I := Tree.fork (.fork B p) R
  obtain ⟨_,ha⟩ := gfpPeer_run B B p R q S
  rw [decide_eq_true (Eq.refl B)] at ha
  obtain ⟨_,h⟩ := gfpRecheck_run P B K e R
  have hb := r15NetCompose_cost (Tree.gcFst I (.fork q S)) h
  obtain ⟨_,hx,_⟩ := gcCheckT_upper P L f
  have hc : Tree.EvalC (gfpSecond P) i (gtBool (check P L f)) _ :=
    r15NetCompose_cost (gnpPairPrograms_exec (Tree.EvalC.k (gtPres P) i)
      (r15NetCompose_cost (Tree.gcSnd I (.fork q S)) (Tree.gcFst q S))) hx
  constructor
  · intro hk hl
    rw [hk] at hb
    rw [hl] at hc
    refine ⟨_,_,_,ha,hb,hc,fun y j hy => ?_⟩
    exact (gfpc_if_pass ha (gfpc_if_pass hb (gfpc_if_pass hc hy))).cast (by omega)
  · intro bad
    cases hk : check P K e with
    | false =>
      rw [hk] at hb
      exact ⟨_, gfpc_if_pass ha (gfpc_if_refuse hb)⟩
    | true =>
      have hl := bad.resolve_left (by simp [hk])
      rw [hk] at hb
      rw [hl] at hc
      exact ⟨_, gfpc_if_pass ha (gfpc_if_pass hb (gfpc_if_refuse hc))⟩

theorem gfpVerified_session (m n : Nat) (ea eb : gfpxData)
    (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (K L J T : Judgement) (e f d t : Deriv)
    (hk : check (gfptExt eb.choice eb.fresh) K e = true)
    (hl : check (gfptExt eb.choice eb.fresh) L f = true) :
    let B := gfpxCode (n+2) eb
    let R := Tree.fork (gfpxCode (m+5) ea) (r15NetProofPair J d)
    let i := gfpSessionIn B (r15NetProofPair K e) R (r15NetProofPair L f) (r15NetProofPair T t)
    let ans := check (gfpsExt2 ea.choice ea.fresh true) T t
    let out := gfp6Output m n ea eb true true ans ans
    let P := gfptExt eb.choice eb.fresh
    ∃ a b c j, Tree.EvalC (gfpPeer B) i Tree.tt a ∧
      Tree.EvalC (gfbComp (gfpRecheck P) Tree.fstT) i Tree.tt b ∧
      Tree.EvalC (gfpSecond P) i Tree.tt c ∧
      Tree.EvalC (gfp6Continue gfp5Paid) i out j ∧
      Tree.EvalC (gfpPrecheck B P (gfp6Continue gfp5Paid)) i out (a+b+c+j+27) := by
  intro B R i ans out P
  obtain ⟨_,_,_,_,_,_,first⟩ := gfp5_served (m+3) (n+1) ea eb ha hb K e J d
  rw [hk] at first
  obtain ⟨_,_,_,_,_,_,_,_,session⟩ :=
    gfp6_continue m n ea eb ha hb true _ first L f T t
  rw [hl] at session
  obtain ⟨_,_,_,h1,h2,h3,h4⟩ := (gfpPrecheck_proofs B R (r15NetProofPair T t)
    (gfp6Continue gfp5Paid) P K L e f).1 hk hl
  exact ⟨_,_,_,_,h1,h2,h3,session,h4 _ _ session⟩

end TreeCalculus.Gat
