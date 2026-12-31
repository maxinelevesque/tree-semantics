/-
# A closed three-leg schedule on two persistent native peers

A sender executes its CURRENT installed program, turns that actual result
into code/J/d bytes, and builds the probed signal program from those bytes.
The recipient runs the same native adaptive episode and returns its debited
state. The reply is emitted from that actual new state. The third leg then
updates the first recipient again, using its actual first returned state.

This uses the Item2 native Boolean presentation/checker interface and a NEW
finite replacement grammar. It does not call the once-install SignalCycle
installer twice or assert a missing returned-state migration bridge.

Not proved here. No N2/N3 routing/holonomy, three-context compatibility,
cooperation, equilibrium, arbitrary scheduler or infinite resources theorem.
The schedule, code channel and each peer's installation allowance are explicit.
-/
import TreeCalculus.GatAdaptivePushHistory

namespace TreeCalculus
namespace Gat

def gapReply (flip bit : Bool) : Bool := if bit then !flip else flip

def gapEmitF (flip : Bool) : Tree.FO :=
  .case (.var 0) (Tree.quoteFO (gapPayload flip))
    (Tree.quoteFO (gapPayload (!flip))) .leaf

def gapEmit (flip : Bool) : Tree := Tree.fxEntry [gapEmitF flip] 0

def gapWrapSignalF : Tree.FO := .fork .leaf (.var 0)
def gapWrapSignal : Tree := Tree.fxEntry [gapWrapSignalF] 0

theorem gapWrapSignal_run (payload : Tree) :
    Tree.EvalC gapWrapSignal payload (.fork .leaf payload) 53 :=
  gcEntry_sim (f := 0) rfl (Tree.gcRunC.fork Tree.gcRunC.leaf (Tree.gcRunC.var rfl))

theorem gapEmit_run (flip bit : Bool) :
    ∃ n, Tree.EvalC (gapEmit flip) (gtBool bit) (gapPayload (gapReply flip bit)) n := by
  have h : Tree.Run [gapEmitF flip] [gtBool bit] (gapEmitF flip)
      (gapPayload (gapReply flip bit)) := by
    cases bit with
    | false => exact .caseLeaf (.var rfl) (Tree.quoteFO_run _ _ _)
    | true => exact .caseStem (.var rfl) (Tree.quoteFO_run _ _ _)
  obtain ⟨k,n,hr⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hr⟩

def gapPeerSignal (flip : Bool) : Tree :=
  gfbComp gapWrapSignal (gfbComp (gapEmit flip) gapUse)

/-- The packet comes from actual installed execution, not a host-provided
private bit or a success annotation on a peer record. -/
theorem gapPeerSignal_run (flip bit : Bool) (s : gapState) (hs : s.installed = some bit) :
    ∃ n, Tree.EvalC (gapPeerSignal flip) (gapStateCode s) (gapSignal (gapReply flip bit)) n := by
  obtain ⟨n,he⟩ := gapEmit_run flip bit
  exact ⟨_,r15LoopCompose (r15LoopCompose (gapUse_run s bit hs) he) (gapWrapSignal_run _)⟩

def gapPeerPrepareF (context : Tree) : Tree.FO :=
  .fork (gapFst (.var 0)) (.fork (gapSnd (.var 0))
    (.fork (Tree.quoteFO context) (.stem .leaf)))

def gapPeerPrepare (context : Tree) : Tree := Tree.fxEntry [gapPeerPrepareF context] 0

theorem gapPeerPrepare_run (s : gapState) (Y context : Tree) :
    ∃ n, Tree.EvalC (gapPeerPrepare context) (.fork (gapStateCode s) Y)
      (gapEpisodeInput s Y context 1) n := by
  have hx : Tree.Run [gapPeerPrepareF context] [.fork (gapStateCode s) Y] (.var 0)
      (.fork (gapStateCode s) Y) := .var rfl
  have h : Tree.Run [gapPeerPrepareF context] [.fork (gapStateCode s) Y] (gapPeerPrepareF context)
      (gapEpisodeInput s Y context 1) :=
    .fork (gapFst_run hx) (.fork (gapSnd_run hx) (.fork (Tree.quoteFO_run _ _ _) (.stem .leaf)))
  obtain ⟨k,n,hr⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hr⟩

def gapRightLeg (flip : Bool) (context : Tree) : Tree :=
  gapPair Tree.fstT
    (gfbComp gapEpisodeDriver (gfbComp (gapPeerPrepare context)
      (gapPair Tree.sndT (gfbComp (gapPeerSignal flip) Tree.fstT))))

theorem gapRightLeg_run (flip bit : Bool) (a b : gapState) (context : Tree)
    (ha : a.installed = some bit) (hb : 0 < b.allowance) :
    ∃ n, Tree.EvalC (gapRightLeg flip context) (.fork (gapStateCode a) (gapStateCode b))
      (.fork (gapStateCode a) (gapStateCode (gapEpisodeState b context (gapReply flip bit)))) n := by
  obtain ⟨ne,he⟩ := gapPeerSignal_run flip bit a ha
  have hp := gapPair_run (Tree.gcSnd (gapStateCode a) (gapStateCode b))
    (r15LoopCompose (Tree.gcFst (gapStateCode a) (gapStateCode b)) he)
  obtain ⟨np,hprep⟩ := gapPeerPrepare_run b (gapSignal (gapReply flip bit)) context
  obtain ⟨p,q,t,ad,_,_,hdriver,_⟩ := gapEpisode_exec b context (gapReply flip bit) 0 hb
  exact ⟨_,gapPair_run (Tree.gcFst (gapStateCode a) (gapStateCode b))
    (r15LoopCompose (r15LoopCompose hp hprep) hdriver)⟩

def gapSwap : Tree := gapPair Tree.sndT Tree.fstT

theorem gapSwap_run (a b : Tree) : Tree.EvalC gapSwap (.fork a b) (.fork b a) 14 :=
  gapPair_run (Tree.gcSnd a b) (Tree.gcFst a b)

def gapLeftLeg (flip : Bool) (context : Tree) : Tree :=
  gfbComp gapSwap (gfbComp (gapRightLeg flip context) gapSwap)

theorem gapLeftLeg_run (flip bit : Bool) (a b : gapState) (context : Tree)
    (hb : b.installed = some bit) (ha : 0 < a.allowance) :
    ∃ n, Tree.EvalC (gapLeftLeg flip context) (.fork (gapStateCode a) (gapStateCode b))
      (.fork (gapStateCode (gapEpisodeState a context (gapReply flip bit))) (gapStateCode b)) n := by
  obtain ⟨n,hn⟩ := gapRightLeg_run flip bit b a context hb ha
  exact ⟨_,r15LoopCompose (r15LoopCompose (gapSwap_run _ _) hn) (gapSwap_run _ _)⟩

def gapReciprocal3 (context : Tree) : Tree :=
  gfbComp (gapRightLeg false context) (gfbComp (gapLeftLeg true context) (gapRightLeg false context))

theorem gapReply_identity (bit : Bool) : gapReply false bit = bit := by cases bit <;> rfl
theorem gapReply_opposite (bit : Bool) : gapReply true bit = !bit := by cases bit <;> rfl

/-- Three real local changes. B is updated twice without reinitialization;
the second B installation has the opposite task to its first installation. -/
theorem gapReciprocal3_run (a b : gapState) (bit : Bool) (context : Tree)
    (hi : a.installed = some bit) (ha : 1 ≤ a.allowance) (hb : 2 ≤ b.allowance) :
    let b1 := gapEpisodeState b context bit
    let a1 := gapEpisodeState a context (!bit)
    let b2 := gapEpisodeState b1 context (!bit)
    ∃ n m k,
      Tree.EvalC (gapRightLeg false context) (.fork (gapStateCode a) (gapStateCode b))
        (.fork (gapStateCode a) (gapStateCode b1)) n ∧
      Tree.EvalC (gapLeftLeg true context) (.fork (gapStateCode a) (gapStateCode b1))
        (.fork (gapStateCode a1) (gapStateCode b1)) m ∧
      Tree.EvalC (gapRightLeg false context) (.fork (gapStateCode a1) (gapStateCode b1))
        (.fork (gapStateCode a1) (gapStateCode b2)) k ∧
      Tree.EvalC (gapReciprocal3 context) (.fork (gapStateCode a) (gapStateCode b))
        (.fork (gapStateCode a1) (gapStateCode b2)) (n+m+k+4) ∧
      b2.allowance = b.allowance-2 ∧ b2.epoch = b.epoch+2 ∧
      Tree.EvalC (gapInstalled b1) r15LoopTarget (gtBool bit) 2 ∧
      Tree.EvalC (gapInstalled b2) r15LoopTarget (gtBool (!bit)) 2 ∧
      Tree.EvalC (gapInstalled a1) .leaf r15LoopAnchor 1 ∧
      Tree.EvalC (gapInstalled b2) .leaf r15LoopAnchor 1 := by
  obtain ⟨n,hn⟩ := gapRightLeg_run false bit a b context hi (by omega)
  rw [gapReply_identity] at hn
  obtain ⟨m,hm⟩ := gapLeftLeg_run true bit a (gapEpisodeState b context bit) context rfl (by omega)
  rw [gapReply_opposite] at hm
  obtain ⟨k,hk⟩ := gapRightLeg_run false (!bit) (gapEpisodeState a context (!bit))
    (gapEpisodeState b context bit) context rfl (by
      change 0 < b.allowance-1
      omega)
  rw [gapReply_identity] at hk
  refine ⟨n,m,k,hn,hm,hk,(r15LoopCompose (r15LoopCompose hn hm) hk).cast (by omega),?_,?_,
    gapAfter_task _ _ _,gapAfter_task _ _ _,gapAfter_anchor _ _ _,gapAfter_anchor _ _ _⟩
  · change b.allowance-1-1 = b.allowance-2
    omega
  · change b.epoch+1+1 = b.epoch+2
    omega

end Gat
end TreeCalculus
