/-
# Paid signalling on the original state and budget

The proof-pair requests may be rejected. A rejected proof gives a Boolean
answer. Failure of admission or funding gives a separate refusal.
-/
import TreeCalculus.GatFormationPushPaidSignal

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp5Input (A B P Q : Tree) : Tree := .fork (.fork B P) (.fork A Q)
def gfp5Result (m n : Nat) (ea eb : gfpxData) (b answer : Bool) : Tree :=
  .fork (.fork (gtBool answer) (gfpiCode m (gfpsOf ea b))) (.fork (gfp5Wire b) (gfpxCode n eb))

/-- Termination on arbitrary records with encoded judgement/derivation
requests. Neither admission nor positive balances are assumed. -/
theorem gfp5_total (A B : Tree) (K J : Judgement) (e d : Deriv) :
    let I := gfp5Input A B (r15NetProofPair K e) (r15NetProofPair J d)
    ∃ O k, Tree.EvalC gfp5Paid I O k ∧ ∀ Y n, Tree.EvalC gfp5Paid I Y n → Y = O ∧ n = k := by
  intro I
  suffices ∃ O k, Tree.EvalC gfp5Paid I O k by
    obtain ⟨O, k, h⟩ := this
    exact ⟨O, k, h, fun _ _ h' => h'.det h⟩
  let Q := r15NetProofPair J d
  obtain ⟨_, _, hs, out⟩ := gfpx_use_allraw B K e
  rcases out with ⟨n, eb, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
  · let b := check (gfptExt eb.choice eb.fresh) K e
    obtain ⟨_, _, hi, _, stop, shape⟩ := gfp5_classify false A (gfp5Wire b) (gfpxCode n eb)
    by_cases h : gfp5Ready false A (gfp5Wire b)
    · obtain ⟨D, ho⟩ := shape.mpr h
      rw [ho] at hi
      obtain ⟨_, _, hu, _⟩ := gfpi_use_allraw D J d
      exact ⟨_, _, gfp5_cost hs hi hu⟩
    · rw [stop.mpr h] at hi
      exact ⟨_, _, gfp5_stop_install (Q := Q) hs hi⟩
  · exact ⟨_, _, gfp5_stop_send hs A Q⟩
  · exact ⟨_, _, gfp5_stop_send hs A Q⟩

/-- All three component executions and the table charge refer to the
message returned on this very run. -/
theorem gfp5_served (m n : Nat) (ea eb : gfpxData) (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (K : Judgement) (e : Deriv) (J : Judgement) (d : Deriv) :
    let b := check (gfptExt eb.choice eb.fresh) K e
    let A := gfpxCode (m+2) ea
    let B := gfpxCode (n+1) eb
    let B' := gfpxCode n eb
    let D := gfpiCode (m+1) (gfpsOf ea b)
    let answer := check (gfpsExt2 ea.choice ea.fresh b) J d
    let P := r15NetProofPair K e
    let Q := r15NetProofPair J d
    ∃ s i u, Tree.EvalC gfpxUse (.fork B P) (.fork (gtBool b) B') s ∧
      Tree.EvalC gfpiInstall (.fork (.fork A (gfp5Wire b)) B') (.fork (.fork D (gfp5Wire b)) B') i ∧
      Tree.EvalC gfpiUse (.fork D Q) (.fork (gtBool answer) (gfpiCode m (gfpsOf ea b))) u ∧
      Tree.EvalC gfp5Paid (gfp5Input A B P Q) (gfp5Result m n ea eb b answer)
        (s + gfp5TableCost b + i + u + 208) := by
  intro b A B B' D answer P Q
  obtain ⟨_, hs⟩ := gfpx_use_served n eb hb K e
  have hw := gfp5_packet_ok b
  obtain ⟨_, hi⟩ := gfpi_install_served (m+1) 0 ea (gfp5Packet b) ha hw
    (gfp5_current ea _ hw) B'
  obtain ⟨_, hu⟩ := gfpi_use_served m (gfpsOf ea b) (gfps_of_invariant ea ha b) J d
  exact ⟨_, _, _, hs, hi, hu, gfp5_cost hs hi hu⟩

theorem gfp5_no_sender (eb : gfpxData) (hb : gfpxInvariant eb) (A Q : Tree) (K : Judgement) (e : Deriv) :
    let I := Tree.fork (gfpxCode 0 eb) (r15NetProofPair K e)
    ∃ s, Tree.EvalC gfpxUse I (.stem I) s ∧
      Tree.EvalC gfp5Paid (.fork I (.fork A Q)) (.stem (.fork (.stem I) (.fork A Q))) (s + 40) := by
  intro I
  obtain ⟨_, ha⟩ := gfpx_admit_ok 0 eb hb
  have g := r15NetCompose_cost (Tree.gcFst (gfpxCode 0 eb) (r15NetProofPair K e)) ha
  have t := r15NetCompose_cost (gfpx_tok 0 eb (r15NetProofPair K e)) gfpk_pos_zero
  have h : Tree.EvalC gfpxUse I (.stem I) _ := gfpc_if_pass g (gfpc_if_refuse t)
  exact ⟨_, h, gfp5_stop_send h A Q⟩

theorem gfp5_no_install (n : Nat) (ea eb : gfpxData) (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (K : Judgement) (e : Deriv) (Q : Tree) :
    let b := check (gfptExt eb.choice eb.fresh) K e
    let X := Tree.fork (.fork (gfpxCode 0 ea) (gfp5Wire b)) (gfpxCode n eb)
    ∃ k, Tree.EvalC gfp5Paid
      (gfp5Input (gfpxCode 0 ea) (gfpxCode (n+1) eb) (r15NetProofPair K e) Q)
      (.stem (.fork (.stem X) Q)) k := by
  intro b X
  obtain ⟨_, hs⟩ := gfpx_use_served n eb hb K e
  have hw := gfp5_packet_ok b
  obtain ⟨_, hi⟩ := gfpi_install_zero ea ha 0 _ hw (gfp5_current ea _ hw) (gfpxCode n eb)
  exact ⟨_, gfp5_stop_install (Q := Q) hs hi⟩

theorem gfp5_no_use (n : Nat) (ea eb : gfpxData) (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (K : Judgement) (e : Deriv) (J : Judgement) (d : Deriv) :
    let b := check (gfptExt eb.choice eb.fresh) K e
    let Q := r15NetProofPair J d
    ∃ k, Tree.EvalC gfp5Paid
      (gfp5Input (gfpxCode 1 ea) (gfpxCode (n+1) eb) (r15NetProofPair K e) Q)
      (.fork (.stem (.fork (gfpiCode 0 (gfpsOf ea b)) Q)) (.fork (gfp5Wire b) (gfpxCode n eb))) k := by
  intro b Q
  obtain ⟨_, hs⟩ := gfpx_use_served n eb hb K e
  have hw := gfp5_packet_ok b
  obtain ⟨_, hi⟩ := gfpi_install_served 0 0 ea _ ha hw (gfp5_current ea _ hw) (gfpxCode n eb)
  obtain ⟨_, hu⟩ := gfph_use_zero _ (gfps_of_invariant ea ha b) J d
  exact ⟨_, gfp5_cost hs hi hu⟩

end TreeCalculus.Gat
