/-
# Adaptive probing composed with the accepted generated-code receiver

One closed driver probes the actual supplied opponent, receives environment
and source-AST bytes, constructs provenance from that probe's literal inner
self and reached budget/history, then runs original Item6 admission, native
debit, installation and actual generated-code use. Its next episode receives
the whole prior returned state, including its remaining allowance/archive.

The source AST/environment gate is an explicit extra code channel. Literal
queried self is the inner query controller; the observation-only unary whole
self theorem is separate. This cannot be renamed as escaping gad_not_both.

Not proved here. No Item7 internal universal certificate, authenticated peer
identity, arbitrary GAT migration, physical ledger linearity, shared/parallel
simulation, heap refinement or cooperation/equilibrium theorem.
-/
import TreeCalculus.GatAdaptivePushGenerated

namespace TreeCalculus
namespace Gat

def gapCodePayload (ns : List Nat) (e : irpNat) : Tree :=
  .fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e))

def gapCodeInput (allowance : Nat) (anchor history oldAst oldExe Y context : Tree) (fuel : Nat) : Tree :=
  .fork (gapGenState allowance anchor history oldAst oldExe) (.fork Y (.fork context (Tree.num fuel)))

def gapCodePrepareF : Tree.FO :=
  let old := gapFst (.var 0)
  let args := gapSnd (.var 0)
  .fork (gapFst args) (.fork (gapSnd (gapSnd args))
    (.fork (.stem (gapFst (gapFst old))) .leaf))

def gapCodePrepare : Tree := Tree.fxEntry [gapCodePrepareF] 0

theorem gapCodePrepare_run (allowance : Nat) (anchor history oldAst oldExe Y context : Tree) (fuel : Nat) :
    ∃ n, Tree.EvalC gapCodePrepare (gapCodeInput allowance anchor history oldAst oldExe Y context fuel)
      (r15LoopInput Y fuel (.fork (Tree.num (allowance+1)) .leaf)) n := by
  let input := gapCodeInput allowance anchor history oldAst oldExe Y context fuel
  have hx : Tree.Run [gapCodePrepareF] [input] (.var 0) input := .var rfl
  have old := gapFst_run hx
  have args := gapSnd_run hx
  have h : Tree.Run [gapCodePrepareF] [input] gapCodePrepareF
      (r15LoopInput Y fuel (.fork (Tree.num (allowance+1)) .leaf)) :=
    .fork (gapFst_run args) (.fork (gapSnd_run (gapSnd_run args))
      (.fork (.stem (gapFst_run (gapFst_run old))) .leaf))
  obtain ⟨k,n,hn⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hn⟩

def gapCodeKey (allowance : Nat) (oldExe Y context payload : Tree) : Tree :=
  .fork (gapEndpoint Y (r15LoopCompile gapProbeSpec)
    (.fork context (r15LoopHistory (gapProbeAnswer (allowance+1) payload).history)) (allowance+1)) oldExe

def gapCodePostF : Tree.FO :=
  let original := gapFst (.var 0)
  let answer := gapSnd (.var 0)
  let old := gapFst original
  let args := gapSnd original
  let history := gapSnd (gapSnd answer)
  let endpoint : Tree.FO := .fork (gapFst args) (.fork (Tree.quoteFO (r15LoopCompile gapProbeSpec))
    (.fork (.fork (gapFst (gapSnd args)) history) (gapFst (gapFst history))))
  .fork old (.fork (.fork endpoint (gapSnd (gapSnd old))) (gapFst (gapSnd answer)))

def gapCodePost : Tree := Tree.fxEntry [gapCodePostF] 0

theorem gapCodePost_run (allowance : Nat) (anchor history oldAst oldExe Y context payload : Tree) (fuel : Nat) :
    ∃ n, Tree.EvalC gapCodePost
      (.fork (gapCodeInput allowance anchor history oldAst oldExe Y context fuel)
        (r15LoopAnswerCode (gapProbeAnswer (allowance+1) payload)))
      (.fork (gapGenState allowance anchor history oldAst oldExe)
        (.fork (gapCodeKey allowance oldExe Y context payload) payload)) n := by
  let input : Tree := .fork (gapCodeInput allowance anchor history oldAst oldExe Y context fuel)
    (r15LoopAnswerCode (gapProbeAnswer (allowance+1) payload))
  have hx : Tree.Run [gapCodePostF] [input] (.var 0) input := .var rfl
  have original := gapFst_run hx
  have answer := gapSnd_run hx
  have old := gapFst_run original
  have args := gapSnd_run original
  have hh := gapSnd_run (gapSnd_run answer)
  have he := Tree.Run.fork (gapFst_run args)
    (Tree.Run.fork (Tree.quoteFO_run [gapCodePostF] [input] (r15LoopCompile gapProbeSpec))
      (Tree.Run.fork (Tree.Run.fork (gapFst_run (gapSnd_run args)) hh)
        (gapFst_run (gapFst_run hh))))
  have h : Tree.Run [gapCodePostF] [input] gapCodePostF
      (.fork (gapGenState allowance anchor history oldAst oldExe)
        (.fork (gapCodeKey allowance oldExe Y context payload) payload)) :=
    .fork old (.fork (.fork he (gapSnd_run (gapSnd_run old))) (gapFst_run (gapSnd_run answer)))
  obtain ⟨k,n,hn⟩ := Tree.gcRunC_of_run h
  exact ⟨n+18,gcEntry_sim (f := 0) rfl hn⟩

def gapCodeDriver : Tree :=
  gfbComp gapGenReceive (gfbComp gapCodePost
    (gapPair Tree.idT (gfbComp (r15LoopCompile gapProbeSpec) gapCodePrepare)))

def gapCodeEpisode : Tree := gfbComp (gapPair Tree.idT irpQuery) gapCodeDriver

def gapCodeAfter (n : Nat) (anchor history oldExe context : Tree) (ns : List Nat) (e : irpNat) : Tree :=
  gapGenState n anchor
    (.fork (.fork (gapCodeKey (n+1) oldExe (.fork .leaf (gapCodePayload ns e)) context (gapCodePayload ns e))
      (gapCodePayload ns e)) history) (gapGenAst ns e) (gapGenExe ns e)

/-- p/q/t/R/E count actual prepare, probe, provenance, native admission/debit,
and installed execution components. Fixed composition adds 48 native rules. -/
theorem gapCodeEpisode_exec (n : Nat) (anchor history oldAst oldExe context : Tree)
    (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) (fuel : Nat) :
    ∃ p q t R E,
      Tree.EvalC gapCodeDriver
        (gapCodeInput (n+1) anchor history oldAst oldExe (.fork .leaf (gapCodePayload ns e)) context (fuel+1))
        (gapCodeAfter n anchor history oldExe context ns e) (p+q+t+R+15) ∧
      Tree.EvalC gapCodeEpisode
        (gapCodeInput (n+1) anchor history oldAst oldExe (.fork .leaf (gapCodePayload ns e)) context (fuel+1))
        (.fork (gapCodeAfter n anchor history oldExe context ns e)
          (Tree.num (irpNatValue (irpCloseValues ns (fun _ => 0)) e))) (p+q+t+R+E+48) := by
  obtain ⟨p,hp⟩ := gapCodePrepare_run (n+1) anchor history oldAst oldExe
    (.fork .leaf (gapCodePayload ns e)) context (fuel+1)
  have hq := r15LoopForward gapProbeSpec (.fork .leaf (gapCodePayload ns e)) (fuel+1)
    (.fork (Tree.num (n+1+1)) .leaf)
  rw [gapProbe_source (gapCodePayload ns e) _ (n+1+1) fuel (by omega)] at hq
  obtain ⟨t,ht⟩ := gapCodePost_run (n+1) anchor history oldAst oldExe
    (.fork .leaf (gapCodePayload ns e)) context (gapCodePayload ns e) (fuel+1)
  obtain ⟨R,hR⟩ := gapGen_accept n anchor history oldAst oldExe
    (gapCodeKey (n+1) oldExe (.fork .leaf (gapCodePayload ns e)) context (gapCodePayload ns e)) ns e hd
  obtain ⟨E,hE⟩ := gapGen_use n anchor _ ns e hd
  have pair := gapPair_run (gapId_run _) (r15LoopCompose hp hq)
  have driver := r15LoopCompose (r15LoopCompose pair ht) hR
  let q := r15LoopW gapProbeSpec (.fork .leaf (gapCodePayload ns e))
    (r15LoopCompile gapProbeSpec) (fuel+1) (.fork (Tree.num (n+1+1)) .leaf) + 1942
  exact ⟨p,q,t,R,E,driver.cast (by omega),
    (r15LoopCompose driver (gapPair_run (gapId_run _) hE)).cast (by omega)⟩

/-- Preserve the first result and assemble the second input from its state
and the remaining arguments. There is no second host-supplied state. -/
def gapCodeTwice : Tree :=
  let pre := gapPair (gfbComp gapCodeEpisode Tree.fstT) Tree.sndT
  let next := gapPair (gfbComp Tree.fstT Tree.fstT) Tree.sndT
  gfbComp (gapPair Tree.fstT (gfbComp gapCodeEpisode next)) pre

theorem gapCodeTwice_run {i args s a out : Tree} {m n : Nat}
    (first : Tree.EvalC gapCodeEpisode i (.fork s a) m)
    (second : Tree.EvalC gapCodeEpisode (.fork s args) out n) :
    Tree.EvalC gapCodeTwice (.fork i args) (.fork (.fork s a) out) (m+n+47) := by
  have pre := gapPair_run (r15LoopCompose (Tree.gcFst i args) first) (Tree.gcSnd i args)
  have keep := Tree.gcFst (.fork s a) args
  have next := gapPair_run (r15LoopCompose keep (Tree.gcFst s a)) (Tree.gcSnd _ args)
  exact (r15LoopCompose pre (gapPair_run keep (r15LoopCompose next second))).cast (by omega)

/-- The opponent returns code and an environment on each probe. The two
keys retain the actual old executable, queried self, context and history.
The state constructors expose both admissions and the debit 2 → 1 → 0. -/
theorem gapCodeTwice_concrete (anchor ctx₁ ctx₂ : Tree) :
    let e := irpNatFamily 4
    let y₁ := Tree.fork .leaf (gapCodePayload [2] e)
    let y₂ := Tree.fork .leaf (gapCodePayload [8] e)
    let key₁ := gapCodeKey 2 (.fork .leaf .leaf) y₁ ctx₁ (gapCodePayload [2] e)
    let key₂ := gapCodeKey 1 (gapGenExe [2] e) y₂ ctx₂ (gapCodePayload [8] e)
    let i := gapCodeInput 2 anchor .leaf .leaf (.fork .leaf .leaf) y₁ ctx₁ 1
    let args := Tree.fork y₂ (.fork ctx₂ (Tree.num 1))
    let a := Tree.fork (gapGenFirst anchor key₁) (Tree.num 4)
    let b := Tree.fork (gapGenSecond anchor key₁ key₂) (Tree.num 10)
    ∃ m n, Tree.EvalC gapCodeEpisode i a m ∧
      Tree.EvalC gapCodeEpisode (.fork (gapGenFirst anchor key₁) args) b n ∧
      Tree.EvalC gapCodeTwice (.fork i args) (.fork a b) (m+n+47) := by
  intro e y₁ y₂ key₁ key₂ i args a b
  obtain ⟨_, _, _, _, _, _, h₁⟩ :=
    gapCodeEpisode_exec 1 anchor .leaf .leaf (.fork .leaf .leaf) ctx₁ [2] e (by unfold e; decide) 0
  obtain ⟨_, _, _, _, _, _, h₂⟩ := gapCodeEpisode_exec 0 anchor (gapGenHistory1 key₁)
    (gapGenAst [2] e) (gapGenExe [2] e) ctx₂ [8] e (by unfold e; decide) 0
  exact ⟨_, _, h₁, h₂, gapCodeTwice_run h₁ h₂⟩

end Gat
end TreeCalculus
