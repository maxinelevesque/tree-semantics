/-
# A rejected observation still costs work and preserves the installed answer

The probe succeeds. Its environment and source bytes reach the ordinary
admission checker, which rejects them. The query then runs on the unchanged
state. The rejected request spends evaluation work but no admission allowance.
-/
import TreeCalculus.GatAdaptivePushCodeLoop

set_option autoImplicit false

namespace TreeCalculus.Gat

/-- Expose the actual probe, admission and query counts as well as the
complete cost. No validity requirement is placed on the incoming bytes. -/
theorem gapCodeEpisode_reject (n : Nat) (anchor history context env raw : Tree)
    (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) (fuel : Nat)
    (bad : irpAdmissionResult env raw = .leaf) :
    let payload := Tree.fork env raw
    let Y := Tree.fork .leaf payload
    let old := gapGenState n anchor history (gapGenAst ns e) (gapGenExe ns e)
    let input := gapCodeInput n anchor history (gapGenAst ns e) (gapGenExe ns e) Y context (fuel+1)
    let key := gapCodeKey n (gapGenExe ns e) Y context payload
    let pre := r15LoopInput Y (fuel+1) (.fork (Tree.num (n+1)) .leaf)
    let obs := r15LoopAnswerCode (gapProbeAnswer (n+1) payload)
    let val := Tree.num (irpNatValue (irpCloseValues ns (fun _ => 0)) e)
    ∃ p q t R E,
      Tree.EvalC gapCodePrepare input pre p ∧
      Tree.EvalC (r15LoopCompile gapProbeSpec) pre obs q ∧
      Tree.EvalC gapCodePost (.fork input obs) (.fork old (.fork key payload)) t ∧
      Tree.EvalC gapGenReceive (.fork old (.fork key payload)) old R ∧
      Tree.EvalC irpQuery old val (E+22) ∧
      Tree.EvalC gapCodeDriver input old (p+q+t+R+15) ∧
      Tree.EvalC gapCodeEpisode input (.fork old val) (p+q+t+R+E+48) := by
  intro payload Y old input key pre obs val
  obtain ⟨p,hp⟩ := gapCodePrepare_run n anchor history (gapGenAst ns e) (gapGenExe ns e)
    Y context (fuel+1)
  have hq := r15LoopForward gapProbeSpec (.fork .leaf payload) (fuel+1)
    (.fork (Tree.num (n+1)) .leaf)
  rw [gapProbe_source payload _ (n+1) fuel (by omega)] at hq
  obtain ⟨t,ht⟩ := gapCodePost_run n anchor history (gapGenAst ns e) (gapGenExe ns e)
    Y context payload (fuel+1)
  obtain ⟨R,hR⟩ := gapGen_reject n anchor history (gapGenAst ns e) (gapGenExe ns e)
    key env raw bad
  obtain ⟨E,hE⟩ := gapGen_use n anchor history ns e hd
  have pair := gapPair_run (gapId_run _) (r15LoopCompose hp hq)
  have driver := r15LoopCompose (r15LoopCompose pair ht) hR
  exact ⟨p,_,t,R,E,hp,hq,ht,hR,hE,driver.cast (by omega),
    (r15LoopCompose driver (gapPair_run (gapId_run _) hE)).cast (by omega)⟩

/-- Run once, project the returned state and feed it to the two-episode
driver. The remaining arguments contain no replacement state. -/
def gapCodeThree : Tree :=
  let pre := gapPair (gfbComp gapCodeEpisode Tree.fstT) Tree.sndT
  let next := gapPair (gapPair (gfbComp Tree.fstT Tree.fstT) (gfbComp Tree.fstT Tree.sndT))
    (gfbComp Tree.sndT Tree.sndT)
  gfbComp (gapPair Tree.fstT (gfbComp gapCodeTwice next)) pre

theorem gapCodeThree_run {i args retry s a t b out : Tree} {m n k : Nat}
    (first : Tree.EvalC gapCodeEpisode i (.fork s a) m)
    (second : Tree.EvalC gapCodeEpisode (.fork s args) (.fork t b) n)
    (third : Tree.EvalC gapCodeEpisode (.fork t retry) out k) :
    Tree.EvalC gapCodeThree (.fork i (.fork args retry))
      (.fork (.fork s a) (.fork (.fork t b) out)) (m+n+k+118) := by
  have pre := gapPair_run (r15LoopCompose (Tree.gcFst i (.fork args retry)) first) (Tree.gcSnd _ _)
  have keep := Tree.gcFst (.fork s a) (.fork args retry)
  have rest := Tree.gcSnd (.fork s a) (.fork args retry)
  have next := gapPair_run (gapPair_run (r15LoopCompose keep (Tree.gcFst s a))
    (r15LoopCompose rest (Tree.gcFst args retry))) (r15LoopCompose rest (Tree.gcSnd args retry))
  have both := r15LoopCompose next (gapCodeTwice_run second third)
  exact (r15LoopCompose pre (gapPair_run keep both)).cast (by omega)

/-- Replace just the second source in the successful example with a leaf.
The same environment [8] now leaves the answer at 4. A valid retry spends
the surviving unit and returns 10, using the state after rejection. -/
theorem gapCodeTwice_recovery (anchor ctx₁ ctx₂ : Tree) :
    let e := irpNatFamily 4
    let y₁ := Tree.fork .leaf (gapCodePayload [2] e)
    let y₂ := Tree.fork .leaf (gapCodePayload [8] e)
    let bad := Tree.fork .leaf (.fork (irpEnvBytes [8]) .leaf)
    let key₁ := gapCodeKey 2 (.fork .leaf .leaf) y₁ ctx₁ (gapCodePayload [2] e)
    let key₂ := gapCodeKey 1 (gapGenExe [2] e) y₂ ctx₂ (gapCodePayload [8] e)
    let i := gapCodeInput 2 anchor .leaf .leaf (.fork .leaf .leaf) y₁ ctx₁ 1
    let args := Tree.fork bad (.fork ctx₂ (Tree.num 1))
    let retry := Tree.fork y₂ (.fork ctx₂ (Tree.num 1))
    let s := gapGenFirst anchor key₁
    let a := Tree.fork s (Tree.num 4)
    let b := Tree.fork (gapGenSecond anchor key₁ key₂) (Tree.num 10)
    irpAdmissionResult (irpEnvBytes [8]) .leaf = .leaf ∧
    ∃ m n k, Tree.EvalC gapCodeEpisode i a m ∧
      Tree.EvalC gapCodeEpisode (.fork s args) a n ∧
      Tree.EvalC gapCodeTwice (.fork i args) (.fork a a) (m+n+47) ∧
      Tree.EvalC gapCodeEpisode (.fork s retry) b k ∧
      Tree.EvalC gapCodeTwice (.fork (.fork s args) retry) (.fork a b) (n+k+47) ∧
      Tree.EvalC gapCodeThree (.fork i (.fork args retry)) (.fork a (.fork a b)) (m+n+k+118) := by
  intro e y₁ y₂ bad key₁ key₂ i args retry s a b
  have hbad : irpAdmissionResult (irpEnvBytes [8]) .leaf = .leaf := rfl
  obtain ⟨m,k,h₁,h₃,_⟩ := gapCodeTwice_concrete anchor ctx₁ ctx₂
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₂⟩ :=
    gapCodeEpisode_reject 1 anchor (gapGenHistory1 key₁) ctx₂ (irpEnvBytes [8]) .leaf
      [2] e (by unfold e; decide) 0 hbad
  exact ⟨hbad,m,_,k,h₁,h₂,gapCodeTwice_run h₁ h₂,h₃,gapCodeTwice_run h₂ h₃,
    gapCodeThree_run h₁ h₂ h₃⟩

end TreeCalculus.Gat
