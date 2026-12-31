/-
The approval policy pins the entire post-probe record. Substituting a key,
previous state or payload fails before receipt. This presupposes a trusted
reference record and makes no claim about the identity of the opponent.
-/
import TreeCalculus.GatAdaptivePushRecovery
import TreeCalculus.GatFormationPushCertGate
import TreeCalculus.GatAffinePushVerify

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def gapObserve := gfbComp gapCodePost
  (gapPair Tree.idT (gfbComp (r15LoopCompile gapProbeSpec) gapCodePrepare))
def gapMatch (ref : Tree) := gfbComp (Tree.fxEntry garProg 0) (.stem ref)
def gapPinned (ref : Tree) :=
  gfbComp (gfpcIf (gapMatch ref) (gfbComp (gapPair Tree.idT irpQuery) gapGenReceive)) gapObserve

theorem gapMatch_run (ref actual : Tree) :
    ∃ c, Tree.EvalC (gapMatch ref) actual (gtBool (decide (ref = actual))) c ∧
      c ≤ 3000 * r15APSize actual + 21 := by
  obtain ⟨_, _, h, _, le⟩ := r15APEq_run [] ref actual
  have cmp := gcEntry_sim (show garProg[0]? = some garEqF from rfl) h
  exact ⟨_, r15LoopCompose (Tree.EvalC.stem ref actual) cmp, by omega⟩

theorem gapPinned_refuse {I actual ref : Tree} {n : Nat}
    (obs : Tree.EvalC gapObserve I actual n) (ne : ref ≠ actual) :
    ∃ c, Tree.EvalC (gapPinned ref) I (.stem actual) (n+c+11) ∧
      c ≤ 3000 * r15APSize actual + 21 ∧
      ∀ y k, Tree.EvalC (gapPinned ref) I y k → y = .stem actual ∧ k = n+c+11 := by
  obtain ⟨c, h, le⟩ := gapMatch_run ref actual
  rw [decide_eq_false ne] at h
  have run : Tree.EvalC (gapPinned ref) I (.stem actual) (n+c+11) :=
    (r15LoopCompose obs (gfpc_if_refuse h)).cast (by omega)
  exact ⟨c, run, le, fun _ _ g => g.det run⟩

theorem gapPinned_components (n : Nat) (anchor history oldAst oldExe context : Tree)
    (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) (fuel : Nat) :
    let payload := gapCodePayload ns e
    let Y := Tree.fork .leaf payload
    let old := gapGenState (n+1) anchor history oldAst oldExe
    let I := gapCodeInput (n+1) anchor history oldAst oldExe Y context (fuel+1)
    let pre := r15LoopInput Y (fuel+1) (.fork (Tree.num (n+1+1)) .leaf)
    let obs := r15LoopAnswerCode (gapProbeAnswer (n+1+1) payload)
    let key := gapCodeKey (n+1) oldExe Y context payload
    let actual := Tree.fork old (.fork key payload)
    let S := gapCodeAfter n anchor history oldExe context ns e
    let val := Tree.num (irpNatValue (irpCloseValues ns (fun _ => 0)) e)
    ∃ p q t c R E,
      Tree.EvalC gapCodePrepare I pre p ∧
      Tree.EvalC (r15LoopCompile gapProbeSpec) pre obs q ∧
      Tree.EvalC gapCodePost (.fork I obs) actual t ∧
      Tree.EvalC gapObserve I actual (p+q+t+13) ∧
      Tree.EvalC (gapMatch actual) actual Tree.tt c ∧
      Tree.EvalC gapGenReceive actual S R ∧ Tree.EvalC irpQuery S val (E+22) ∧
      Tree.EvalC gapCodeEpisode I (.fork S val) (p+q+t+R+E+48) ∧
      Tree.EvalC (gapPinned actual) I (.fork S val) (p+q+t+R+E+48+c+9) ∧
      ∀ other, other ≠ key → ∃ j, Tree.EvalC (gapPinned (.fork old (.fork other payload)))
        I (.stem actual) j := by
  intro payload Y old I pre obs key actual S val
  obtain ⟨p,hp⟩ := gapCodePrepare_run (n+1) anchor history oldAst oldExe Y context (fuel+1)
  have hq := r15LoopForward gapProbeSpec (.fork .leaf payload) (fuel+1)
    (.fork (Tree.num (n+1+1)) .leaf)
  rw [gapProbe_source payload _ (n+1+1) fuel (by omega)] at hq
  obtain ⟨t,ht⟩ := gapCodePost_run (n+1) anchor history oldAst oldExe Y context payload (fuel+1)
  obtain ⟨R,hR⟩ := gapGen_accept n anchor history oldAst oldExe key ns e hd
  obtain ⟨E,hE⟩ := gapGen_use n anchor _ ns e hd
  obtain ⟨c,hc,_⟩ := gapMatch_run actual actual
  rw [decide_eq_true rfl] at hc
  have first := r15LoopCompose (gapPair_run (gapId_run _) (r15LoopCompose hp hq)) ht
  have last := gapPair_run (gapId_run _) hE
  let q := r15LoopW gapProbeSpec Y (r15LoopCompile gapProbeSpec) (fuel+1)
    (.fork (Tree.num (n+1+1)) .leaf) + 1942
  have start : Tree.EvalC gapObserve I actual (p+q+t+13) := first.cast (by unfold q Y; omega)
  refine ⟨p,q,t,c,R,E,hp,hq,ht,start,hc,hR,hE,
    (r15LoopCompose (r15LoopCompose start hR) last).cast (by omega),
    (r15LoopCompose start (gfpc_if_pass hc (r15LoopCompose hR last))).cast (by omega), ?_⟩
  intro other ne
  have diff : Tree.fork old (.fork other payload) ≠ actual := by
    intro eq
    exact ne (Tree.fork.inj (Tree.fork.inj eq).2).1
  obtain ⟨_, h, _⟩ := gapPinned_refuse start diff
  exact ⟨_, h⟩

end TreeCalculus.Gat
