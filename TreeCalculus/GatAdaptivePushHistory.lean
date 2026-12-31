/-
# Actual returned-state sessions of arbitrary finite length

The session relation composes actual invocations of the one closed episode
procedure. Each next call consumes the exact previous returned state. A
rejected underfunded episode still probes and checks; it returns the same
state and executes its existing installed program. No host replenishment or
cached observation is used. Installation allowance and EvalC charges differ.

Not proved here. This is an explicitly scheduled finite session semantics,
not one unary arena tree for an unbounded external schedule. No physical
resource linearity, infinite funding, shared simulation or heap refinement.
-/
import TreeCalculus.GatAdaptivePushEpisode

namespace TreeCalculus
namespace Gat

def gapTaskValue (s : gapState) : Tree :=
  match s.installed with
  | none => r15LoopAnchor
  | some bit => gtBool bit

theorem gapUse_total (s : gapState) :
    Tree.EvalC gapUse (gapStateCode s) (gapTaskValue s) 23 := by
  have ht : Tree.EvalC (gapInstalled s) r15LoopTarget (gapTaskValue s) 2 := by
    cases h : s.installed <;>
      simpa only [gapInstalled,gapTaskValue,h,r15LoopInitial,r15LoopCapability]
        using r15LoopProgram_target _
  exact (Tree.EvalC.s (gapGetCode_run s) (Tree.EvalC.k _ _) ht).cast (by omega)

theorem gapInspect_total (s : gapState) :
    Tree.EvalC gapInspect (gapStateCode s) (.fork (gapStateCode s) (gapTaskValue s)) 32 :=
  gapPair_run (gapId_run _) (gapUse_total s)

def gapAdvance (s : gapState) (context : Tree) (bit : Bool) : gapState :=
  if 0 < s.allowance then gapEpisodeState s context bit else s

theorem gapEpisode_total (s : gapState) (context : Tree) (bit : Bool) (fuel : Nat) :
    ∃ n, Tree.EvalC gapEpisode (gapEpisodeInput s (gapSignal bit) context (fuel+1))
      (.fork (gapStateCode (gapAdvance s context bit)) (gapTaskValue (gapAdvance s context bit))) n := by
  by_cases hf : 0 < s.allowance
  · obtain ⟨p,q,t,a,_,_,_,he⟩ := gapEpisode_exec s context bit fuel hf
    exact ⟨_,by simpa only [gapAdvance,hf,ite_true,gapTaskValue,gapEpisodeState,gapAfter] using he⟩
  · obtain ⟨np,hp⟩ := gapPrepare_run s (gapSignal bit) context (fuel+1)
    have hq := r15LoopForward gapProbeSpec (gapSignal bit) (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)
    simp only [gapSignal] at hq
    rw [gapProbe_source (gapPayload bit) _ (s.epoch+1) fuel (by omega)] at hq
    obtain ⟨nt,ht⟩ := gapPost_run s (gapSignal bit) context (gapPayload bit) (fuel+1)
    obtain ⟨na,ha⟩ := gapReceiver_underfunded s
      (gapEpisodeEndpoint s (gapSignal bit) context (gapPayload bit)) bit (by omega)
    have pair := gapPair_run (gapId_run _) (r15LoopCompose hp hq)
    have driver := r15LoopCompose (r15LoopCompose pair ht) ha
    exact ⟨_,by simpa only [gapAdvance,hf,ite_false,gapEpisode,gapEpisodeDriver] using
      r15LoopCompose driver (gapInspect_total s)⟩

def gapSession (context : Tree) : gapState → List Bool → gapState
  | s, [] => s
  | s, bit::bits => gapSession context (gapAdvance s context bit) bits

/-- This relation contains ONLY actual operational steps, including costs.
It has no assumed success, invariant, endpoint or resource conclusion field. -/
inductive gapSessionExec (context : Tree) (fuel : Nat) : gapState → List Bool → gapState → Nat → Prop where
  | nil (s : gapState) : gapSessionExec context fuel s [] s 0
  | cons {s middle final : gapState} {bit : Bool} {bits : List Bool} {n m : Nat}
      (step : Tree.EvalC gapEpisode (gapEpisodeInput s (gapSignal bit) context (fuel+1))
        (.fork (gapStateCode middle) (gapTaskValue middle)) n)
      (rest : gapSessionExec context fuel middle bits final m) :
      gapSessionExec context fuel s (bit::bits) final (n+m)

theorem gapSession_total (context : Tree) (fuel : Nat) (bits : List Bool) :
    ∀ s, ∃ n, gapSessionExec context fuel s bits (gapSession context s bits) n := by
  induction bits with
  | nil => intro s; exact ⟨0,.nil s⟩
  | cons bit bits ih =>
    intro s
    obtain ⟨n,hn⟩ := gapEpisode_total s context bit fuel
    obtain ⟨m,hm⟩ := ih (gapAdvance s context bit)
    exact ⟨n+m,.cons hn hm⟩

theorem gapSession_append (context : Tree) (xs ys : List Bool) : ∀ s,
    gapSession context s (xs++ys) = gapSession context (gapSession context s xs) ys := by
  induction xs with
  | nil => intro s; rfl
  | cons bit bits ih => intro s; exact ih (gapAdvance s context bit)

theorem gapSessionExec_append {context : Tree} {fuel : Nat} {s middle final : gapState}
    {xs ys : List Bool} {n m : Nat}
    (hx : gapSessionExec context fuel s xs middle n)
    (hy : gapSessionExec context fuel middle ys final m) :
    gapSessionExec context fuel s (xs++ys) final (n+m) := by
  induction hx with
  | nil => simpa only [List.nil_append,Nat.zero_add] using hy
  | cons step rest ih => simpa only [List.cons_append,Nat.add_assoc] using
      gapSessionExec.cons step (ih hy)

theorem gapState_anchor (s : gapState) :
    Tree.EvalC (gapInstalled s) .leaf r15LoopAnchor 1 := by
  cases h : s.installed <;>
    simpa only [gapInstalled,h,r15LoopInitial,r15LoopCapability] using r15LoopProgram_anchor _

/-- Conservation is a property of transitions, not a resource field assumed
correct in the endpoint record. Even underfunded histories are included. -/
theorem gapAdvance_conserves (s : gapState) (context : Tree) (bit : Bool) :
    (gapAdvance s context bit).allowance + (gapAdvance s context bit).epoch =
      s.allowance+s.epoch := by
  by_cases h : 0 < s.allowance
  · simp only [gapAdvance,h,ite_true,gapEpisodeState,gapAfter]
    omega
  · simp only [gapAdvance,h,ite_false]

theorem gapSession_conserves (context : Tree) (bits : List Bool) : ∀ s,
    (gapSession context s bits).allowance + (gapSession context s bits).epoch =
      s.allowance+s.epoch := by
  induction bits with
  | nil => intro s; rfl
  | cons bit bits ih =>
    intro s
    exact (ih (gapAdvance s context bit)).trans (gapAdvance_conserves s context bit)

theorem gapSession_funded (context : Tree) (bits : List Bool) : ∀ s,
    bits.length ≤ s.allowance →
      (gapSession context s bits).allowance = s.allowance-bits.length ∧
      (gapSession context s bits).epoch = s.epoch+bits.length ∧
      (gapSession context s bits).history.length = s.history.length+bits.length := by
  induction bits with
  | nil => intro s _; simp [gapSession]
  | cons bit bits ih =>
    intro s hf
    have hp : 0 < s.allowance := by simp only [List.length_cons] at hf; omega
    have hb : bits.length ≤ (gapAdvance s context bit).allowance := by
      simp only [gapAdvance,hp,ite_true,gapEpisodeState,gapAfter]
      simp only [List.length_cons] at hf
      omega
    obtain ⟨ha,he,hh⟩ := ih (gapAdvance s context bit) hb
    simp only [gapSession,gapAdvance,hp,ite_true,gapEpisodeState,gapAfter,List.length_cons]
      at ha he hh ⊢
    exact ⟨by omega,by omega,by omega⟩

theorem gapSession_exhausted (context : Tree) (bits : List Bool) : ∀ s,
    s.allowance = 0 → gapSession context s bits = s := by
  induction bits with
  | nil => intro s _; rfl
  | cons bit bits ih =>
    intro s hs
    simpa only [gapSession,gapAdvance,hs,Nat.lt_irrefl,ite_false] using ih s hs

def gapArchiveOK (s : gapState) : Prop :=
  ∀ packet ∈ s.history, ∃ old endpoint bit, packet = gapGoodPacket old endpoint bit

theorem gapArchiveOK_advance (s : gapState) (context : Tree) (bit : Bool) (hs : gapArchiveOK s) :
    gapArchiveOK (gapAdvance s context bit) := by
  by_cases hf : 0 < s.allowance
  · intro packet hp
    change packet ∈ (gapAdvance s context bit).history at hp
    simp only [gapAdvance,hf,ite_true,gapEpisodeState,gapAfter,List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨s,_,bit,rfl⟩
    · exact hs packet hp
  · simpa only [gapAdvance,hf,ite_false] using hs

theorem gapArchiveOK_session (context : Tree) (bits : List Bool) : ∀ s,
    gapArchiveOK s → gapArchiveOK (gapSession context s bits) := by
  induction bits with
  | nil => intro s h; exact h
  | cons bit bits ih => intro s h; exact ih _ (gapArchiveOK_advance s context bit h)

/-- Every funded finite list has an inhabited actual session, conserved
allowance, protected installed code and an archive of checked original bytes. -/
theorem gapFinite_benchmark (context : Tree) (bits : List Bool) (fuel : Nat) :
    ∃ n, gapSessionExec context fuel (gapSeed bits.length) bits
      (gapSession context (gapSeed bits.length) bits) n ∧
      (gapSession context (gapSeed bits.length) bits).allowance = 0 ∧
      (gapSession context (gapSeed bits.length) bits).epoch = bits.length ∧
      (gapSession context (gapSeed bits.length) bits).history.length = bits.length ∧
      gapArchiveOK (gapSession context (gapSeed bits.length) bits) ∧
      Tree.EvalC (gapInstalled (gapSession context (gapSeed bits.length) bits)) .leaf r15LoopAnchor 1 := by
  obtain ⟨n,hn⟩ := gapSession_total context fuel bits (gapSeed bits.length)
  obtain ⟨ha,he,hh⟩ := gapSession_funded context bits (gapSeed bits.length) (Nat.le_refl _)
  refine ⟨n,hn,by simpa [gapSeed] using ha,by simpa [gapSeed] using he,
    by simpa [gapSeed] using hh,gapArchiveOK_session context bits _ ?_,gapState_anchor _⟩
  intro packet hp
  cases hp

end Gat
end TreeCalculus
