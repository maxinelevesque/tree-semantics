/-
# N5 lane 2 extension: every canonical start admitted by the permitted grammar

This imports the uncompiled (queued) `GatFormationPushRealize` and is one
further unchecked layer. It does not modify Realize.

DERIVED GENERAL THEOREMS (quantified over all flip patterns, all token
counts, every valid peer pair and every finite request history):

* `gfp_realize_general`: on EVERY canonical network state (all eight flip
  patterns), `gfpRealize` executes the returned codes on the probe, consumes
  the readouts through the executed table, runs all three stored edge codes,
  and returns `(profile, tt, tt, gtBool (!parity))`. The last test is
  executed, not assumed: it accepts exactly when the stored instance has
  even cycle parity. Exact count with explicit subrun terms.
* `gfpSelChange` is the change selected by a message bit, defined from the
  grammar. `gfp_sel_change_sound` and `gfp_sel_change_complete`: it is exactly
  the declared `gfpPermitted` relation (each permitted change is selected by
  one bit). `gfp_repair_out_of_sel`: the frozen receiver's specified outcome
  is that change (with one token debited) or a refusal.
* `gfp_form_repair_family`: for ANY canonical start `(f0,f1,f2)` with a funded
  network token, if B's input-defined last request selects an admitted change
  `(g0,g1,g2)`, ONE run of the fixed `gfpFormRepair` performs the session, the
  returned-checker query, the paid repair to `(g0,g1,g2)` and the realization.
  The cost is exactly `q+qu+j+r+78`. The change is `gfpPermitted`, the middle
  rule is preserved, and if the start was obstructed the realization's three
  executed tests all accept.
* `gfp_form_repair_refused`: if the selected change is not admitted, the paid
  repair stage is refused (`leaf`).

FINITE FIXTURES (explicit instances, separately labelled):
* exactly four obstructed starts exist; the grammar admits repairs of three;
* (F,F,T) admits both bits;
* (F,T,F) admits only `true`;
* (T,T,T) admits only `false`;
* (T,F,F) is a genuine dead end: no bit is admitted
  (`gfp_family_fixtures`).

Limits are as in Realize: one central realizer; canonical network states
only; the selection query is fixed to `true`; the composite's behaviour after
a refused repair is NOT characterized (only the repair stage); tokens are not
authentication; counts other than the stated constants are existential
witnesses. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushRealize

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Realization on every canonical network state -/

theorem gfp_profile_lookup_general (f0 f1 f2 : Bool) :
    r15NetLookup gfpProfileRows (gfpReadoutCode f0 f1 f2) = r15NetProfileCode (gfpRecon f0 f1) := by
  cases f0 <;> cases f1 <;> cases f2 <;> rfl

theorem gfp_test_run (f a b : Bool) :
    Tree.EvalC (r15NetTest f) (r15NetTestInput a b (gtBool a))
      (r15NetLookup (r15NetTestRows f) (r15NetTestInput a b (gtBool a))) (r15NetTestCost f a b (gtBool a)) :=
  r15NetTable_evalC (r15NetTestRows f) (r15NetTestInput a b (gtBool a))

theorem gfp_edge0_lookup (f0 f1 : Bool) :
    r15NetLookup (r15NetTestRows f0)
      (r15NetTestInput (gfpRecon f0 f1).1 (gfpRecon f0 f1).2.1 (gtBool (gfpRecon f0 f1).1)) = Tree.tt := by
  cases f0 <;> cases f1 <;> rfl

theorem gfp_edge1_lookup (f0 f1 : Bool) :
    r15NetLookup (r15NetTestRows f1)
      (r15NetTestInput (gfpRecon f0 f1).2.1 (gfpRecon f0 f1).2.2 (gtBool (gfpRecon f0 f1).2.1)) = Tree.tt := by
  cases f0 <;> cases f1 <;> rfl

/-- The closing test accepts exactly at even cycle parity. -/
theorem gfp_edge2_lookup (f0 f1 f2 : Bool) :
    r15NetLookup (r15NetTestRows f2)
      (r15NetTestInput (gfpRecon f0 f1).2.2 (gfpRecon f0 f1).1 (gtBool (gfpRecon f0 f1).2.2)) =
      gtBool (!gfpParityOf (f0, f1, f2)) := by
  cases f0 <;> cases f1 <;> cases f2 <;> rfl

def gfpRealizeOut (f0 f1 f2 : Bool) : Tree :=
  .fork (r15NetProfileCode (gfpRecon f0 f1))
    (.fork Tree.tt (.fork Tree.tt (gtBool (!gfpParityOf (f0, f1, f2)))))

/-- Derived general theorem over all eight flip patterns and all token counts. -/
theorem gfp_realize_general (f0 f1 f2 : Bool) (k : Nat) :
    ∃ ro,
      Tree.EvalC gfpReadOffset (gfpNetCode f0 f1 f2 k) (gfpReadoutCode f0 f1 f2) ro ∧
      Tree.EvalC gfpRealize (gfpNetCode f0 f1 f2 k) (gfpRealizeOut f0 f1 f2)
        (ro + (r15NetTableW gfpProfileRows (gfpReadoutCode f0 f1 f2) + 18) +
          r15NetTestCost f0 (gfpRecon f0 f1).1 (gfpRecon f0 f1).2.1 (gtBool (gfpRecon f0 f1).1) +
          r15NetTestCost f1 (gfpRecon f0 f1).2.1 (gfpRecon f0 f1).2.2 (gtBool (gfpRecon f0 f1).2.1) +
          r15NetTestCost f2 (gfpRecon f0 f1).2.2 (gfpRecon f0 f1).1 (gtBool (gfpRecon f0 f1).2.2) + 249) := by
  obtain ⟨ro, hro⟩ := gfp_read_offset f0 f1 f2 k
  have hro' : Tree.EvalC gfpReadOffset (gfpNetCode f0 f1 f2 k) (gfpReadoutCode f0 f1 f2) ro := hro
  have htb := r15NetTable_evalC gfpProfileRows (gfpReadoutCode f0 f1 f2)
  rw [gfp_profile_lookup_general] at htb
  have t01 := gfp_test_run f0 (gfpRecon f0 f1).1 (gfpRecon f0 f1).2.1
  rw [gfp_edge0_lookup] at t01
  have t12 := gfp_test_run f1 (gfpRecon f0 f1).2.1 (gfpRecon f0 f1).2.2
  rw [gfp_edge1_lookup] at t12
  have t20 := gfp_test_run f2 (gfpRecon f0 f1).2.2 (gfpRecon f0 f1).1
  rw [gfp_edge2_lookup] at t20
  obtain ⟨g0, g1, g2⟩ := gfp_get_codes f0 f1 f2 k
  obtain ⟨e01, e12, e20⟩ := gfp_edge_inputs (gfpRecon f0 f1)
  have hA := gnpPairPrograms_exec (gtiI_run (gfpNetCode f0 f1 f2 k)) hro'
  have hB := gnpPairPrograms_exec
    (Tree.gcFst (gfpNetCode f0 f1 f2 k) (gfpReadoutCode f0 f1 f2))
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode f0 f1 f2 k) (gfpReadoutCode f0 f1 f2)) htb)
  have h0 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) g0)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) e01) t01
  have h1 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) g1)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) e12) t12
  have h2 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) g2)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1))) e20) t20
  have hC := gnpPairPrograms_exec
    (Tree.gcSnd (gfpNetCode f0 f1 f2 k) (r15NetProfileCode (gfpRecon f0 f1)))
    (gnpPairPrograms_exec h0 (gnpPairPrograms_exec h1 h2))
  exact ⟨ro, hro', (r15NetCompose_cost (r15NetCompose_cost hA hB) hC).cast (by omega)⟩

/-! ## The selected change is exactly the declared grammar -/

def gfpSelChange : gfpFlips → Bool → Option gfpFlips
  | (f0, f1, true), false => some (f0, f1, false)
  | (false, f1, f2), true => some (true, f1, f2)
  | _, _ => none

def gfpSelOutcome (f : gfpFlips) (c : Bool) (t : Nat) : Tree :=
  match gfpSelChange f c with
  | some g => gfpNetCode g.1 g.2.1 g.2.2 t
  | none => .leaf

theorem gfp_repair_out_of_sel (f0 f1 f2 c : Bool) (t : Nat) :
    gfpRepairOut (f0, f1, f2) (t + 1) c = gfpSelOutcome (f0, f1, f2) c t := by
  cases c <;> cases f0 <;> cases f2 <;> rfl

theorem gfp_sel_change_sound_aux (f0 f1 f2 c : Bool) :
    match gfpSelChange (f0, f1, f2) c with
    | some g => gfpPermitted (f0, f1, f2) g
    | none => True := by
  cases c <;> cases f0 <;> cases f2
  · exact trivial
  · exact Or.inl ⟨rfl, rfl⟩
  · exact trivial
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact trivial
  · exact trivial

theorem gfp_sel_change_sound (f0 f1 f2 c : Bool) (g : gfpFlips)
    (h : gfpSelChange (f0, f1, f2) c = some g) : gfpPermitted (f0, f1, f2) g := by
  have ha := gfp_sel_change_sound_aux f0 f1 f2 c
  rw [h] at ha
  exact ha

theorem gfp_sel_change_complete (f0 f1 f2 : Bool) (g : gfpFlips)
    (h : gfpPermitted (f0, f1, f2) g) : ∃ c, gfpSelChange (f0, f1, f2) c = some g := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · change f2 = true at h1
    subst h1
    exact ⟨false, by cases f0 <;> rfl⟩
  · change f0 = false at h1
    subst h1
    exact ⟨true, by cases f2 <;> rfl⟩

/-! ## The composed run for every admitted canonical start -/

/-- For ANY canonical start and any finite request history whose
input-defined last B request selects an admitted change, one run of the
fixed `gfpFormRepair` performs session, query, paid repair and realization. -/
theorem gfp_form_repair_family (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2)) :
    (∃ q qu j r,
      Tree.EvalC gfpDriver (gfpFRInput pA pB a1 b1 rs m n) (gfpFRSession pA pB a1 b1 rs m n) q ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpLastPair (a1, b1) rs).2) qu ∧
      Tree.EvalC gfpRepair
        (.fork (gfpNetCode f0 f1 f2 (t + 1)) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        (gfpNetCode g0 g1 g2 t) j ∧
      Tree.EvalC gfpRealize (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2) r ∧
      Tree.EvalC gfpFormRepair
        (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
        (.fork (gfpFRSession pA pB a1 b1 rs m n)
          (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2)))
        (q + qu + j + r + 78)) ∧
    gfpPermitted (f0, f1, f2) (g0, g1, g2) ∧ g1 = f1 ∧
    (gfpParityOf (f0, f1, f2) = true →
      gfpParityOf (g0, g1, g2) = false ∧ gfpRealizeOut g0 g1 g2 =
        .fork (r15NetProfileCode (gfpRecon g0 g1)) (.fork Tree.tt (.fork Tree.tt Tree.tt))) := by
  have hperm := gfp_sel_change_sound f0 f1 f2 _ (g0, g1, g2) hsel
  refine ⟨?_, hperm, gfp_permitted_middle _ _ hperm, ?_⟩
  · obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
    obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
    obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
    rw [cA, gfp_fr_msg_of_query] at hu
    obtain ⟨j, hj⟩ := gfp_repair_canonical_exec f0 f1 f2 (t + 1) (gfpLastPair (a1, b1) rs).2
    rw [gfp_repair_out_of_sel] at hj
    have hj' : Tree.EvalC gfpRepair
        (.fork (gfpNetCode f0 f1 f2 (t + 1)) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        (gfpNetCode g0 g1 g2 t) j := by
      unfold gfpSelOutcome at hj
      rw [hsel] at hj
      exact hj
    obtain ⟨ro, _, hr⟩ := gfp_realize_general g0 g1 g2 t
    have hS := gnpPairPrograms_exec
      (r15NetCompose_cost (Tree.gcFst (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1))) hd)
      (Tree.gcSnd (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
    have hsel' := r15NetCompose_cost
      (r15NetCompose_cost
        (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
        (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
      hu
    have hR := gnpPairPrograms_exec
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (r15NetCompose_cost
        (gnpPairPrograms_exec
          (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1))) hsel')
        hj')
    have hT := gnpPairPrograms_exec
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode g0 g1 g2 t))
      (gnpPairPrograms_exec
        (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode g0 g1 g2 t))
        (r15NetCompose_cost (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode g0 g1 g2 t)) hr))
    exact ⟨r1 + s + 45, u + 31, j, _, hd, hu, hj', hr,
      (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)⟩
  · intro hodd
    have hp := gfp_permitted_toggles _ _ hperm
    rw [hodd] at hp
    refine ⟨hp, ?_⟩
    unfold gfpRealizeOut
    rw [hp]
    try rfl

/-- If the selected change is not admitted, the paid repair stage refuses. -/
theorem gfp_form_repair_refused (f0 f1 f2 c : Bool) (t : Nat) (hsel : gfpSelChange (f0, f1, f2) c = none) :
    ∃ j, Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 (t + 1)) (gfpRepairMsg c)) .leaf j := by
  obtain ⟨j, hj⟩ := gfp_repair_canonical_exec f0 f1 f2 (t + 1) c
  rw [gfp_repair_out_of_sel] at hj
  unfold gfpSelOutcome at hj
  rw [hsel] at hj
  exact ⟨j, hj⟩

/-! ## Finite fixtures (explicit instances, not the general theorem) -/

/-- The four obstructed canonical starts and exactly which bits the declared
grammar admits for each. -/
theorem gfp_family_fixtures :
    gfpParityOf (false, false, true) = true ∧ gfpParityOf (false, true, false) = true ∧
    gfpParityOf (true, false, false) = true ∧ gfpParityOf (true, true, true) = true ∧
    gfpSelChange (false, false, true) false = some (false, false, false) ∧
    gfpSelChange (false, false, true) true = some (true, false, true) ∧
    gfpSelChange (false, true, false) false = none ∧
    gfpSelChange (false, true, false) true = some (true, true, false) ∧
    gfpSelChange (true, true, true) false = some (true, true, false) ∧
    gfpSelChange (true, true, true) true = none ∧
    gfpSelChange (true, false, false) false = none ∧
    gfpSelChange (true, false, false) true = none := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exactly four flip patterns are obstructed; the other four are even. -/
theorem gfp_obstructed_iff (f0 f1 f2 : Bool) :
    gfpParityOf (f0, f1, f2) = true ↔
      (f0, f1, f2) = (false, false, true) ∨ (f0, f1, f2) = (false, true, false) ∨
      (f0, f1, f2) = (true, false, false) ∨ (f0, f1, f2) = (true, true, true) := by
  cases f0 <;> cases f1 <;> cases f2 <;> decide

/-- The dead end admits no permitted change at all. -/
theorem gfp_dead_end_no_permitted (g : gfpFlips) : ¬ gfpPermitted (true, false, false) g := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end Gat
end TreeCalculus
