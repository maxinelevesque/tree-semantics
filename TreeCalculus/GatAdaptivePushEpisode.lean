/-
# One closed probe/check/debit/install/use procedure

The driver builds the admission endpoint and fresh receipt key from the actual
input, reached probe history and old returned state. The opponent supplies
only code/J/d bytes, never its alleged identity or the receiver's resource.
The two opposite task episodes use the actual first returned state and its
remaining allowance. The installed received program is actually invoked.

Not proved here. The probed self is explicitly the inner query controller;
the unary observation-only whole-self wrapper is GatAdaptivePushArena. This
positive evidence/code channel is a separate declared mechanism. No physical
payment authentication, whole distributed cooperation or timing invariance.
-/
import TreeCalculus.GatAdaptivePushReceiver

namespace TreeCalculus
namespace Gat

def gapProbeSpec : r15LoopSpec where
  budget := .split (.var 0) (.lit .leaf) (.lit .leaf) (.var 1)
  view := .var 0
  next := .split (.var 1) (.lit .leaf) (.lit .leaf) (.fork (.stem (.var 1)) (.var 2))
  halt := .var 0
  output := .split (.var 0) (.lit .leaf) (.lit .leaf)
    (.split (.var 0) (.lit .leaf) (.lit .leaf) (.var 1))

def gapPayload (bit : Bool) : Tree :=
  .fork (r15LoopCapability bit) (.fork (gtJ (gapJudgement bit)) (gtDeriv gapCertificate))

def gapSignal (bit : Bool) : Tree := .fork .leaf (gapPayload bit)

def gapProbeAnswer (budget : Nat) (payload : Tree) : r15LoopAnswer :=
  ⟨.fork (Tree.num (budget+1)) (.fork payload (Tree.num 1)),payload,
    [⟨budget,.fork payload (Tree.num 1)⟩]⟩

theorem gapProbe_source (payload A : Tree) (budget fuel : Nat) (hb : 1 ≤ budget) :
    r15LoopSource gapProbeSpec (.fork .leaf payload) A (fuel+1)
      (.fork (Tree.num budget) .leaf) = gapProbeAnswer budget payload := by
  have ho := gac14Observe_hit.2 ⟨Tree.EvalC.k payload A,hb⟩
  have hbudget : r15LoopBudget gapProbeSpec (.fork (Tree.num budget) .leaf) = budget := by
    change gac14Unary (Tree.num budget) = budget
    exact gac14Unary_num budget
  have hreceive : r15LoopReceive gapProbeSpec (.fork .leaf payload) A budget =
      .fork payload (Tree.num 1) := by
    change gac14ObsCode (gac14Observe budget (.fork .leaf payload) A) = _
    rw [ho]
    rfl
  unfold r15LoopSource
  rw [r15LoopRun,hbudget,hreceive]
  rfl

theorem gapId_run (t : Tree) : Tree.EvalC Tree.idT t t 4 :=
  .s (.stem _ _) (.leaf _) (.k _ _)

def gapPair (f g : Tree) : Tree := .fork (.stem (gfbComp .leaf f)) g

theorem gapPair_run {f g input a b : Tree} {m n : Nat}
    (hf : Tree.EvalC f input a m) (hg : Tree.EvalC g input b n) :
    Tree.EvalC (gapPair f g) input (.fork a b) (m+n+5) := by
  exact (Tree.EvalC.s (r15LoopCompose hf (Tree.EvalC.leaf a))
    hg (Tree.EvalC.stem a b)).cast (by omega)

def gapEpisodeInput (s : gapState) (Y context : Tree) (fuel : Nat) : Tree :=
  .fork (gapStateCode s) (.fork Y (.fork context (Tree.num fuel)))

def gapPrepareF : Tree.FO :=
  let old := gapFst (.var 0)
  let args := gapSnd (.var 0)
  let epoch := gapFst (gapSnd (gapSnd (gapSnd old)))
  .fork (gapFst args) (.fork (gapSnd (gapSnd args)) (.fork (.stem epoch) .leaf))

def gapPrepare : Tree := Tree.fxEntry [gapPrepareF] 0

theorem gapPrepare_run (s : gapState) (Y context : Tree) (fuel : Nat) :
    ∃ n, Tree.EvalC gapPrepare (gapEpisodeInput s Y context fuel)
      (r15LoopInput Y fuel (.fork (Tree.num (s.epoch+1)) .leaf)) n := by
  have hx : Tree.Run [gapPrepareF] [gapEpisodeInput s Y context fuel] (.var 0)
      (gapEpisodeInput s Y context fuel) := .var rfl
  have old := gapFst_run hx
  have args := gapSnd_run hx
  have epoch := gapFst_run (gapSnd_run (gapSnd_run (gapSnd_run old)))
  have h : Tree.Run [gapPrepareF] [gapEpisodeInput s Y context fuel] gapPrepareF
      (r15LoopInput Y fuel (.fork (Tree.num (s.epoch+1)) .leaf)) :=
    .fork (gapFst_run args) (.fork (gapSnd_run (gapSnd_run args)) (.fork (.stem epoch) .leaf))
  obtain ⟨k,n,hr⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hr⟩

def gapEpisodeEndpoint (s : gapState) (Y context : Tree) (payload : Tree) : Tree :=
  gapEndpoint Y (r15LoopCompile gapProbeSpec)
    (.fork context (r15LoopHistory (gapProbeAnswer (s.epoch+1) payload).history)) (s.epoch+1)

def gapPostF : Tree.FO :=
  let original := gapFst (.var 0)
  let answer := gapSnd (.var 0)
  let old := gapFst original
  let args := gapSnd original
  let history := gapSnd (gapSnd answer)
  let endpoint : Tree.FO := .fork (gapFst args) (.fork (Tree.quoteFO (r15LoopCompile gapProbeSpec))
    (.fork (.fork (gapFst (gapSnd args)) history) (gapFst (gapFst history))))
  let key : Tree.FO := .fork endpoint (.fork (gapFst (gapSnd (gapSnd old)))
    (gapFst (gapSnd (gapSnd (gapSnd old)))))
  .fork old (.fork endpoint (.fork key (gapFst (gapSnd answer))))

def gapPost : Tree := Tree.fxEntry [gapPostF] 0

theorem gapPost_run (s : gapState) (Y context payload : Tree) (fuel : Nat) :
    ∃ n, Tree.EvalC gapPost
      (.fork (gapEpisodeInput s Y context fuel)
        (r15LoopAnswerCode (gapProbeAnswer (s.epoch+1) payload)))
      (.fork (gapStateCode s) (.fork (gapEpisodeEndpoint s Y context payload)
        (.fork (gapKey s (gapEpisodeEndpoint s Y context payload)) payload))) n := by
  let input : Tree := .fork (gapEpisodeInput s Y context fuel)
    (r15LoopAnswerCode (gapProbeAnswer (s.epoch+1) payload))
  have hx : Tree.Run [gapPostF] [input] (.var 0) input := .var rfl
  have original := gapFst_run hx
  have answer := gapSnd_run hx
  have old := gapFst_run original
  have args := gapSnd_run original
  have history := gapSnd_run (gapSnd_run answer)
  have endpoint : Tree.Run [gapPostF] [input]
      (.fork (gapFst (gapSnd (gapFst (.var 0))))
        (.fork (Tree.quoteFO (r15LoopCompile gapProbeSpec))
          (.fork (.fork (gapFst (gapSnd (gapSnd (gapFst (.var 0)))))
            (gapSnd (gapSnd (gapSnd (.var 0)))))
            (gapFst (gapFst (gapSnd (gapSnd (gapSnd (.var 0)))))))))
      (gapEpisodeEndpoint s Y context payload) :=
    .fork (gapFst_run args) (.fork (Tree.quoteFO_run _ _ _)
      (.fork (.fork (gapFst_run (gapSnd_run args)) history)
        (gapFst_run (gapFst_run history))))
  have key := Tree.Run.fork endpoint
    (Tree.Run.fork (gapFst_run (gapSnd_run (gapSnd_run old)))
      (gapFst_run (gapSnd_run (gapSnd_run (gapSnd_run old)))))
  have h : Tree.Run [gapPostF] [input] gapPostF
      (.fork (gapStateCode s) (.fork (gapEpisodeEndpoint s Y context payload)
        (.fork (gapKey s (gapEpisodeEndpoint s Y context payload)) payload))) :=
    .fork old (.fork endpoint (.fork key (gapFst_run (gapSnd_run answer))))
  obtain ⟨k,n,hr⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hr⟩

def gapGetCode : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.sndT)

theorem gapGetCode_run (s : gapState) :
    Tree.EvalC gapGetCode (gapStateCode s) (gapInstalled s) 19 :=
  r15LoopCompose (r15LoopCompose (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _)

def gapUse : Tree := .fork (.stem gapGetCode) (.fork .leaf r15LoopTarget)
def gapInspect : Tree := gapPair Tree.idT gapUse

theorem gapUse_run (s : gapState) (bit : Bool) (h : s.installed = some bit) :
    Tree.EvalC gapUse (gapStateCode s) (gtBool bit) 23 := by
  have hc := gapGetCode_run s
  have he : gapInstalled s = r15LoopCapability bit := by simp only [gapInstalled,h]
  rw [he] at hc
  exact (Tree.EvalC.s hc (Tree.EvalC.k _ _) (r15LoopProgram_target _)).cast (by omega)

theorem gapInspect_run (s : gapState) (bit : Bool) (h : s.installed = some bit) :
    Tree.EvalC gapInspect (gapStateCode s) (.fork (gapStateCode s) (gtBool bit)) 32 :=
  gapPair_run (gapId_run _) (gapUse_run s bit h)

def gapEpisodeDriver : Tree :=
  gfbComp gapReceiver (gfbComp gapPost
    (gapPair Tree.idT (gfbComp (r15LoopCompile gapProbeSpec) gapPrepare)))

def gapEpisode : Tree := gfbComp gapInspect gapEpisodeDriver

def gapEpisodeState (s : gapState) (context : Tree) (bit : Bool) : gapState :=
  gapAfter s bit (gapGoodPacket s (gapEpisodeEndpoint s (gapSignal bit) context (gapPayload bit)) bit)

/-- All component counts are ACTUAL native executions. Their sum includes
pairing/composition overhead; none is inferred from certificate size. -/
theorem gapEpisode_exec (s : gapState) (context : Tree) (bit : Bool) (fuel : Nat)
    (hf : 0 < s.allowance) :
    ∃ prepare probe post admission,
      Tree.EvalC gapPrepare (gapEpisodeInput s (gapSignal bit) context (fuel+1))
        (r15LoopInput (gapSignal bit) (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)) prepare ∧
      Tree.EvalC (r15LoopCompile gapProbeSpec)
        (r15LoopInput (gapSignal bit) (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf))
        (r15LoopAnswerCode (gapProbeAnswer (s.epoch+1) (gapPayload bit))) probe ∧
      Tree.EvalC gapEpisodeDriver (gapEpisodeInput s (gapSignal bit) context (fuel+1))
        (gapStateCode (gapEpisodeState s context bit)) (prepare+probe+post+admission+15) ∧
      Tree.EvalC gapEpisode (gapEpisodeInput s (gapSignal bit) context (fuel+1))
        (.fork (gapStateCode (gapEpisodeState s context bit)) (gtBool bit))
        (prepare+probe+post+admission+49) := by
  obtain ⟨np,hp⟩ := gapPrepare_run s (gapSignal bit) context (fuel+1)
  have hq := r15LoopForward gapProbeSpec (gapSignal bit) (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)
  simp only [gapSignal] at hq
  rw [gapProbe_source (gapPayload bit) _ (s.epoch+1) fuel (by omega)] at hq
  obtain ⟨nt,ht⟩ := gapPost_run s (gapSignal bit) context (gapPayload bit) (fuel+1)
  obtain ⟨na,ha⟩ := gapReceiver_accept s
    (gapEpisodeEndpoint s (gapSignal bit) context (gapPayload bit)) bit hf
  have pair := gapPair_run (gapId_run _) (r15LoopCompose hp hq)
  have driver := r15LoopCompose (r15LoopCompose pair ht) ha
  have inspect := gapInspect_run (gapEpisodeState s context bit) bit rfl
  exact ⟨np,_,nt,na,hp,hq,driver.cast (by omega),
    (r15LoopCompose driver inspect).cast (by omega)⟩

def gapSeed (allowance : Nat) : gapState := ⟨allowance,none,0,[]⟩

/-- Opposite episodes with the same closed procedure. The second input's
state is literally the first driver's output, with its remaining allowance. -/
theorem gapTwoEpisodes (context : Tree) (fuel : Nat) :
    let s0 := gapSeed 2
    let s1 := gapEpisodeState s0 context false
    let s2 := gapEpisodeState s1 context true
    ∃ n m,
      Tree.EvalC gapEpisode (gapEpisodeInput s0 (gapSignal false) context (fuel+1))
        (.fork (gapStateCode s1) (gtBool false)) n ∧
      Tree.EvalC gapEpisode (gapEpisodeInput s1 (gapSignal true) context (fuel+1))
        (.fork (gapStateCode s2) (gtBool true)) m ∧
      s1.allowance = 1 ∧ s2.allowance = 0 ∧ s2.epoch = 2 ∧ s2.history.length = 2 ∧
      Tree.EvalC (gapInstalled s1) .leaf r15LoopAnchor 1 ∧
      Tree.EvalC (gapInstalled s2) .leaf r15LoopAnchor 1 ∧
      (¬ Tree.Eval (gapInstalled s0) r15LoopTarget (gtBool false)) ∧
      (¬ Tree.Eval (gapInstalled s0) r15LoopTarget (gtBool true)) ∧
      (¬ Tree.Eval (gapInstalled s1) r15LoopTarget (gtBool true)) ∧
      (¬ Tree.Eval (gapInstalled s2) r15LoopTarget (gtBool false)) := by
  obtain ⟨p,q,t,a,_,_,_,h0⟩ := gapEpisode_exec (gapSeed 2) context false fuel (by decide)
  obtain ⟨p',q',t',a',_,_,_,h1⟩ :=
    gapEpisode_exec (gapEpisodeState (gapSeed 2) context false) context true fuel (by change 0 < 1; decide)
  exact ⟨_,_,h0,h1,rfl,rfl,rfl,rfl,gapAfter_anchor _ _ _,gapAfter_anchor _ _ _,
    r15LoopInitial_missing false,r15LoopInitial_missing true,
    r15LoopCapability_incompatible false,r15LoopCapability_incompatible true⟩

/-- Same complete initial information, erased payload, one deterministic
choice between the declared two programs. Native timing is not an extra view. -/
theorem gapErased_no_choice (s : gapState) (erased : Tree)
    (choose : gapState → Tree → Bool) :
    ¬ (Tree.Eval (r15LoopCapability (choose s erased)) r15LoopTarget (gtBool false) ∧
       Tree.Eval (r15LoopCapability (choose s erased)) r15LoopTarget (gtBool true)) := by
  rintro ⟨h0,h1⟩
  have he := Tree.Eval.det h0 h1
  cases he

end Gat
end TreeCalculus
