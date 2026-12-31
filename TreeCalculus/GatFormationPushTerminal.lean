/-
# N5 push C (review R1, F1/F2): independent last-request terminal theorem

`gfpLastPair p rs` is defined from the INPUT request history alone: the last
element of `p :: rs`. It never reads a returned state. For every finite
runtime request history (initial request `p = (a1,b1)` and any later list
`rs`, so the history is never empty), the frozen compiled driver `gfpDriver`
ends at returned states whose ACTUAL stored checkers accept the partner's
input-defined last private request and reject the other one; the remaining
allowances are exactly `m` and `n`; the independently specified derivability
task holds at the returned presentations; and the executed inspection reports
the last requests as protected values.

F2 counterpart: `gfp_swap_history_eq` shows that the hypothesis of the frozen
`gfp_cut_independent` forces equal request histories, so only A's start state
varies (`gfp_cut_start_state_only`). Independence from adaptive or own-history
choices is NOT claimed and would need a different interface.

Imports only the frozen, targeted-compiled Necessity/Session. This module is
outside the Bridge/Compose closures. New source; UNCOMPILED.
-/
import TreeCalculus.GatFormationPushNecessity

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-- The last element of the nonempty history `p :: rs`, from inputs only. -/
def gfpLastPair : Bool × Bool → List (Bool × Bool) → Bool × Bool
  | p, [] => p
  | _, r :: rs => gfpLastPair r rs

theorem gfp_last_pair_nil (p : Bool × Bool) : gfpLastPair p [] = p := rfl

/-- Independent characterization: appending a request makes it the last. -/
theorem gfp_last_pair_append (rs : List (Bool × Bool)) :
    ∀ (p r : Bool × Bool), gfpLastPair p (rs ++ [r]) = r := by
  induction rs with
  | nil => intro p r; rfl
  | cons q rs ih => intro p r; exact ih q r

/-- The returned choices and protected values are the partner's last input
request, for any start states whose current choices/bits equal `p`. -/
theorem gfp_fold_last (rs : List (Bool × Bool)) :
    ∀ (sA sB : gnpSignalData) (p : Bool × Bool),
      sA.choice = p.2 → sA.bit = p.2 → sB.choice = p.1 → sB.bit = p.1 →
      (gfpFold (sA, sB) rs).1.choice = (gfpLastPair p rs).2 ∧
      (gfpFold (sA, sB) rs).1.bit = (gfpLastPair p rs).2 ∧
      (gfpFold (sA, sB) rs).2.choice = (gfpLastPair p rs).1 ∧
      (gfpFold (sA, sB) rs).2.bit = (gfpLastPair p rs).1 := by
  induction rs with
  | nil =>
    intro sA sB p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  | cons r rs ih =>
    intro sA sB p _ _ _ _
    exact ih (gfpAdvance sA r.1 r.2) (gfpAdvance sB r.2 r.1) r rfl rfl rfl rfl

theorem gfp_session_last (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) :
    (gfpSessionFinal pA pB a1 b1 rs).1.choice = (gfpLastPair (a1, b1) rs).2 ∧
    (gfpSessionFinal pA pB a1 b1 rs).1.bit = (gfpLastPair (a1, b1) rs).2 ∧
    (gfpSessionFinal pA pB a1 b1 rs).2.choice = (gfpLastPair (a1, b1) rs).1 ∧
    (gfpSessionFinal pA pB a1 b1 rs).2.bit = (gfpLastPair (a1, b1) rs).1 :=
  gfp_fold_last rs (gfpFirstResult pA a1 b1) (gfpFirstResult pB b1 a1) (a1, b1) rfl rfl rfl rfl

/-- Composed terminal theorem for the runtime-length driver. The task is the
partner's input-defined last request, not the returned state's choice. -/
theorem gfp_driver_last_request_terminal (pA pB : gnpSignalPeer)
    (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) :
    ∃ k w,
      Tree.EvalC gfpDriver
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
        (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) k ∧
      Tree.EvalC gfpSessionObserved
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
        (.fork (gnpSignalAnswer (gfpLastPair (a1, b1) rs).2)
          (gnpSignalAnswer (gfpLastPair (a1, b1) rs).1)) (k + w + 2) ∧
      (∃ j, Tree.EvalC (gnpSignalRequest (gfpLastPair (a1, b1) rs).2)
        (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1) Tree.tt j) ∧
      (∃ j, Tree.EvalC (gnpSignalRequest (gfpLastPair (a1, b1) rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) Tree.tt j) ∧
      (¬ ∃ j, Tree.EvalC (gnpSignalRequest (!(gfpLastPair (a1, b1) rs).2))
        (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1) Tree.tt j) ∧
      (¬ ∃ j, Tree.EvalC (gnpSignalRequest (!(gfpLastPair (a1, b1) rs).1))
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) Tree.tt j) ∧
      Derivable (gnpSignalPres (gfpSessionFinal pA pB a1 b1 rs).1.choice)
        (gnpSignalPrivateJ (gfpLastPair (a1, b1) rs).2) ∧
      Derivable (gnpSignalPres (gfpSessionFinal pA pB a1 b1 rs).2.choice)
        (gnpSignalPrivateJ (gfpLastPair (a1, b1) rs).1) ∧
      gnpSignalInvariant (gfpSessionFinal pA pB a1 b1 rs).1 ∧
      gnpSignalInvariant (gfpSessionFinal pA pB a1 b1 rs).2 := by
  obtain ⟨cA, bA, cB, bB⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨r1, s, _, _, hd, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨w, hw⟩ := gnpSignal_inspect_both _ _ m n hfA hfB
  rw [cA, bA, cB, bB] at hw
  refine ⟨r1 + s + 45, w, hd, r15NetCompose_cost hd hw,
    (gnpSignal_request_iff _ m _).2 cA, (gnpSignal_request_iff _ n _).2 cB, ?_, ?_,
    (gnpSignal_private_derivable_iff _ _).2 cA, (gnpSignal_private_derivable_iff _ _).2 cB, hfA, hfB⟩
  · intro h
    have he := (gnpSignal_request_iff _ m _).1 h
    rw [cA] at he
    cases hx : (gfpLastPair (a1, b1) rs).2 <;> rw [hx] at he <;> cases he
  · intro h
    have he := (gnpSignal_request_iff _ n _).1 h
    rw [cB] at he
    cases hx : (gfpLastPair (a1, b1) rs).1 <;> rw [hx] at he <;> cases he

/-! ## F2 counterpart -/

def gfpSwapReq (r : Bool × Bool) : Bool × Bool := (r.2, r.1)

theorem gfp_swap_history_eq :
    ∀ rs rs' : List (Bool × Bool), rs.map gfpSwapReq = rs'.map gfpSwapReq → rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' h
    cases rs' with
    | nil => rfl
    | cons q qs => exact absurd h (by simp)
  | cons r rs ih =>
    intro rs' h
    cases rs' with
    | nil => exact absurd h (by simp)
    | cons q qs =>
      simp only [List.map_cons] at h
      injection h with h1 h2
      have hr : r = q := by
        obtain ⟨r1, r2⟩ := r
        obtain ⟨q1, q2⟩ := q
        have h1' : (r2, r1) = (q2, q1) := h1
        injection h1' with e2 e1
        change r2 = q2 at e2
        change r1 = q1 at e1
        subst e1
        subst e2
        rfl
      rw [hr, ih qs h2]

/-- The frozen `gfp_cut_independent` hypothesis (stated with the same swap
function) forces identical request histories. -/
theorem gfp_cut_independent_hyp_forces (rs rs' : List (Bool × Bool))
    (h : rs.map (fun r => (r.2, r.1)) = rs'.map (fun r => (r.2, r.1))) : rs = rs' :=
  gfp_swap_history_eq rs rs' h

/-- What the cut independence actually says: only A's start state varies. -/
theorem gfp_cut_start_state_only (pA pA' pB : gnpSignalPeer) (a1 b1 : Bool)
    (rs : List (Bool × Bool)) (own : Bool) (n : Nat) :
    gfpReceiverCut (gfpSessionFinal pA pB a1 b1 rs).2 own n =
      gfpReceiverCut (gfpSessionFinal pA' pB a1 b1 rs).2 own n :=
  gfp_cut_independent pA pA' pB a1 b1 rs rs rfl own n

end Gat
end TreeCalculus
