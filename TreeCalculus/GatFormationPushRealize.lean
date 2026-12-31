/-
# N5 lane 2: one executed formation → permitted repair → realization run

A single fixed tree `gfpFormRepair` takes the recurrent Signal session input
`X` and the accepted obstructed N2 triangle network `N0` (actual executable
tests `r15NetTest` with flips (false,false,true), one network token). It
executes, in ONE counted run:

1. the frozen paid session `gfpDriver` on the received request messages,
   returning both peers' actual installed states;
2. A's ACTUAL returned stored checker, queried with private request `true`.
   Its executed output is literally the repair message `gfpRepairMsg c`, and
   `c` is B's input-defined last request (`gfpLastPair`, compiled Terminal);
3. the frozen paid repair receiver `gfpRepair`. It debits the network token,
   checks the actual installed rule and installs the permitted new code;
4. `gfpRealize` on the RETURNED network:
   - it executes every returned code on a probe, deriving the new flips;
   - an executed table turns those readouts (not the selection parameter)
     into a profile;
   - each returned edge code is executed on that profile's edge inputs.

Independent specification. `gfpPermitted` is the declared permitted-change
grammar, stated without reference to any program: close C–A (only from a
flip) or open A–B (only from an equality). The middle B–C rule and the
triangle topology are protected. `gfp_repair_canonical_sound` proves that every
outcome of the executed repair on canonical network states is either a
refusal or a permitted change with exactly one token debited.

Connections. The original instance is obstructed. Every permitted change
flips the cycle parity, so it is not a gauge relabeling
(`gfp_permitted_not_gauge`). The updated instance has zero class, and its
returned codes accept the realized profile. The original unchanged equations
remain unsolvable, and no edge is deleted. The middle protected equality holds
in the realization.

Controls:
- the realized profile is rejected by the other repair's actual code;
- a fixed realizer tree that does not receive the update fails in one world
  (`gfp_realization_needs_update`);
- exhausted, malformed and repeated repair messages are refused by the frozen
  receiver (see Repair).

Costs: EvalC rules only. The composed count exposes every subrun term
(`q` session, `qu` query, `j` repair, `ro` readout, the table count and the
three exact test counts) plus a proved constant. Token debits are separate
(Signal `m+2L+1 → m`, network `k+1 → k`). No physical cost, heap or
serialized-size bound is claimed.

Limits:
- the realizer is one central program, not a distributed protocol;
- selection uses a fixed private query (`true`);
- the network family here is the single obstructed triangle;
- canonical-input soundness only; no authentication.
Imports only compiled frozen modules (Terminal, Repair); one uncompiled layer.
-/
import TreeCalculus.GatFormationPushTerminal
import TreeCalculus.GatFormationPushRepair

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Declared permitted-change grammar (independent of any program) -/

abbrev gfpFlips : Type := Bool × Bool × Bool

/-- Close C–A (only from a flip), or open A–B (only from an equality). The
middle B–C rule is never changed; topology is fixed by the triple. -/
def gfpPermitted (before after : gfpFlips) : Prop :=
  (before.2.2 = true ∧ after = (before.1, before.2.1, false)) ∨
  (before.1 = false ∧ after = (true, before.2.1, before.2.2))

def gfpParityOf (f : gfpFlips) : Bool := r15AffineTriangleParity (r15AffineTriple f.1 f.2.1 f.2.2)

theorem gfp_permitted_middle (before after : gfpFlips) (h : gfpPermitted before after) :
    after.2.1 = before.2.1 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem gfp_permitted_toggles (before after : gfpFlips) (h : gfpPermitted before after) :
    gfpParityOf after = !gfpParityOf before := by
  obtain ⟨a, b, c⟩ := before
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · change c = true at h1
    subst h1
    cases a <;> cases b <;> decide
  · change a = false at h1
    subst h1
    cases b <;> cases c <;> decide

/-- Every permitted change changes the obstruction class. -/
theorem gfp_permitted_class_changes (before after : gfpFlips) (h : gfpPermitted before after) :
    r15AffineClass r15AffineTriangle (r15AffineTriple after.1 after.2.1 after.2.2) ≠
      r15AffineClass r15AffineTriangle (r15AffineTriple before.1 before.2.1 before.2.2) := by
  intro he
  have hp := (r15AffineTriangle_class_eq_iff _ _).1 he
  have hp' : gfpParityOf after = gfpParityOf before := hp
  rw [gfp_permitted_toggles before after h] at hp'
  cases hb : gfpParityOf before <;> rw [hb] at hp' <;> cases hp'

/-- No permitted change is an invertible relabeling (gauge transform). -/
theorem gfp_permitted_not_gauge (before after : gfpFlips) (h : gfpPermitted before after) :
    ¬ ∃ a, r15AffineGauge r15AffineTriangle a (r15AffineTriple before.1 before.2.1 before.2.2) =
      r15AffineTriple after.1 after.2.1 after.2.2 := by
  rintro ⟨a, ha⟩
  apply gfp_permitted_class_changes before after h
  rw [← ha, r15AffineClass_gauge]

/-! ## Canonical soundness of the executed repair receiver -/

/-- Specified outcome of the frozen receiver on canonical network states. -/
def gfpRepairOut : gfpFlips → Nat → Bool → Tree
  | (f0, f1, true), n + 1, false => gfpNetCode f0 f1 false n
  | (false, f1, f2), n + 1, true => gfpNetCode true f1 f2 n
  | _, _, _ => .leaf

theorem gfp_repair_canonical_exec (f0 f1 f2 : Bool) (t : Nat) (sel : Bool) :
    ∃ k, Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 t) (gfpRepairMsg sel))
      (gfpRepairOut (f0, f1, f2) t sel) k := by
  cases t with
  | zero =>
    cases f0 <;> cases f2 <;> cases sel <;> exact gfp_repair_no_allowance _ _ f1 _
  | succ n =>
    cases sel with
    | false =>
      cases f2 with
      | true =>
        cases f0 <;> exact gnpEntry_exec gfp_repair_dispatch_slot
          (gfp_repair_dispatch_close _ (gfp_repair_close_run _ f1 n (gtBool false)))
      | false =>
        cases f0 <;> exact gnpEntry_exec gfp_repair_dispatch_slot
          (gfp_repair_dispatch_close _ (gfp_repair_close_refused_run _ f1 n (gtBool false)))
    | true =>
      cases f0 with
      | false =>
        cases f2 <;> exact gnpEntry_exec gfp_repair_dispatch_slot
          (gfp_repair_dispatch_open _ (gfp_repair_open_run f1 _ n (gtBool true)))
      | true =>
        cases f2 <;> exact gnpEntry_exec gfp_repair_dispatch_slot
          (gfp_repair_dispatch_open _ (gfp_repair_open_refused_run f1 _ n (gtBool true)))

/-- Every executed outcome on a canonical network state is a refusal or a
declared permitted change with exactly one token debited. -/
theorem gfp_repair_canonical_sound (f0 f1 f2 : Bool) (t : Nat) (sel : Bool) (r : Tree)
    (h : Tree.Eval gfpRepair (.fork (gfpNetCode f0 f1 f2 t) (gfpRepairMsg sel)) r) :
    r = .leaf ∨ ∃ (f' : gfpFlips) (t' : Nat),
      r = gfpNetCode f'.1 f'.2.1 f'.2.2 t' ∧ gfpPermitted (f0, f1, f2) f' ∧ t' + 1 = t := by
  obtain ⟨k, hk⟩ := gfp_repair_canonical_exec f0 f1 f2 t sel
  have he := h.det hk.eval
  subst he
  cases t with
  | zero => cases f0 <;> cases f2 <;> cases sel <;> exact Or.inl rfl
  | succ n =>
    cases sel with
    | false =>
      cases f2 with
      | true =>
        cases f0
        · exact Or.inr ⟨(false, f1, false), n, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact Or.inr ⟨(true, f1, false), n, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
      | false => cases f0 <;> exact Or.inl rfl
    | true =>
      cases f0 with
      | false =>
        cases f2
        · exact Or.inr ⟨(true, f1, false), n, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩
        · exact Or.inr ⟨(true, f1, true), n, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩
      | true => cases f2 <;> exact Or.inl rfl

/-! ## Executed realization from the RETURNED network codes -/

def gfpReadoutCode (f0 f1 f2 : Bool) : Tree :=
  .fork (gtBool (!f0)) (.fork (gtBool (!f1)) (gtBool (!f2)))

/-- Seeded reconstruction (seed `false`) from the first two flips. -/
def gfpRecon (f0 f1 : Bool) : r15NetProfile := (false, f0, if f0 then !f1 else f1)

def gfpProfileRow (f0 f1 f2 : Bool) : Tree × Tree :=
  (gfpReadoutCode f0 f1 f2, r15NetProfileCode (gfpRecon f0 f1))

/-- Keyed by EXECUTED readouts of the returned codes. -/
def gfpProfileRows : List (Tree × Tree) :=
  [gfpProfileRow false false false, gfpProfileRow false false true,
   gfpProfileRow false true false, gfpProfileRow false true true,
   gfpProfileRow true false false, gfpProfileRow true false true,
   gfpProfileRow true true false, gfpProfileRow true true true]

def gfpProfileTable : Tree := r15NetTableCode gfpProfileRows

theorem gfp_profile_lookup (sel : Bool) :
    r15NetLookup gfpProfileRows (gfpReadoutCode sel false sel) = r15NetProfileCode (false, sel, sel) := by
  cases sel <;> rfl

def gfpPA : Tree := Tree.fstT
def gfpPB : Tree := gfbComp Tree.fstT Tree.sndT
def gfpPC : Tree := gfbComp Tree.sndT Tree.sndT

def gfpEdgeIn01 : Tree := gnpPairPrograms (gnpPairPrograms gfpPA gfpPB) gfpPA
def gfpEdgeIn12 : Tree := gnpPairPrograms (gnpPairPrograms gfpPB gfpPC) gfpPB
def gfpEdgeIn20 : Tree := gnpPairPrograms (gnpPairPrograms gfpPC gfpPA) gfpPC

theorem gfp_edge_inputs (x : r15NetProfile) :
    Tree.EvalC gfpEdgeIn01 (r15NetProfileCode x) (r15NetTestInput x.1 x.2.1 (gtBool x.1)) 27 ∧
    Tree.EvalC gfpEdgeIn12 (r15NetProfileCode x) (r15NetTestInput x.2.1 x.2.2 (gtBool x.2.1)) 46 ∧
    Tree.EvalC gfpEdgeIn20 (r15NetProfileCode x) (r15NetTestInput x.2.2 x.1 (gtBool x.2.2)) 41 := by
  have hA : Tree.EvalC gfpPA (r15NetProfileCode x) (gtBool x.1) 3 :=
    Tree.gcFst (gtBool x.1) (.fork (gtBool x.2.1) (gtBool x.2.2))
  have hB : Tree.EvalC gfpPB (r15NetProfileCode x) (gtBool x.2.1) 11 :=
    r15NetCompose_cost (Tree.gcSnd (gtBool x.1) (.fork (gtBool x.2.1) (gtBool x.2.2)))
      (Tree.gcFst (gtBool x.2.1) (gtBool x.2.2))
  have hC : Tree.EvalC gfpPC (r15NetProfileCode x) (gtBool x.2.2) 14 :=
    r15NetCompose_cost (Tree.gcSnd (gtBool x.1) (.fork (gtBool x.2.1) (gtBool x.2.2)))
      (Tree.gcSnd (gtBool x.2.1) (gtBool x.2.2))
  exact ⟨gnpPairPrograms_exec (gnpPairPrograms_exec hA hB) hA,
    gnpPairPrograms_exec (gnpPairPrograms_exec hB hC) hB,
    gnpPairPrograms_exec (gnpPairPrograms_exec hC hA) hC⟩

/-- Input `fork network profile`: run the stored edge code on the profile's
edge input. -/
def gfpCheckEdge (getT edgeIn : Tree) : Tree :=
  .fork (.stem (gfbComp getT Tree.fstT)) (gfbComp edgeIn Tree.sndT)

def gfpRealizeA : Tree := gnpPairPrograms Tree.idT gfpReadOffset
def gfpRealizeB : Tree := gnpPairPrograms Tree.fstT (gfbComp gfpProfileTable Tree.sndT)
def gfpRealizeC : Tree :=
  gnpPairPrograms Tree.sndT
    (gnpPairPrograms (gfpCheckEdge gfpGetT0 gfpEdgeIn01)
      (gnpPairPrograms (gfpCheckEdge gfpGetT1 gfpEdgeIn12) (gfpCheckEdge gfpGetT2 gfpEdgeIn20)))

/-- Network ↦ `fork profile (fork r01 (fork r12 r20))`. -/
def gfpRealize : Tree := gfbComp gfpRealizeC (gfbComp gfpRealizeB gfpRealizeA)

theorem gfp_test_accepts (f a b : Bool)
    (h : r15NetLookup (r15NetTestRows f) (r15NetTestInput a b (gtBool a)) = Tree.tt) :
    Tree.EvalC (r15NetTest f) (r15NetTestInput a b (gtBool a)) Tree.tt (r15NetTestCost f a b (gtBool a)) := by
  have he := r15NetTable_evalC (r15NetTestRows f) (r15NetTestInput a b (gtBool a))
  rw [h] at he
  exact he

/-- Realization on the returned repaired network, with every subrun explicit. -/
theorem gfp_realize_exec (sel : Bool) (k : Nat) :
    ∃ ro,
      Tree.EvalC gfpReadOffset (gfpNetCode sel false sel k) (gfpReadoutCode sel false sel) ro ∧
      Tree.EvalC gfpRealize (gfpNetCode sel false sel k)
        (.fork (r15NetProfileCode (false, sel, sel)) (.fork Tree.tt (.fork Tree.tt Tree.tt)))
        (ro + (r15NetTableW gfpProfileRows (gfpReadoutCode sel false sel) + 18) +
          r15NetTestCost sel false sel (gtBool false) + r15NetTestCost false sel sel (gtBool sel) +
          r15NetTestCost sel sel false (gtBool sel) + 249) := by
  obtain ⟨ro, hro⟩ := gfp_read_offset sel false sel k
  have hro' : Tree.EvalC gfpReadOffset (gfpNetCode sel false sel k) (gfpReadoutCode sel false sel) ro := hro
  have htb := r15NetTable_evalC gfpProfileRows (gfpReadoutCode sel false sel)
  rw [gfp_profile_lookup] at htb
  have t01 := gfp_test_accepts sel false sel (by cases sel <;> rfl)
  have t12 := gfp_test_accepts false sel sel (by cases sel <;> rfl)
  have t20 := gfp_test_accepts sel sel false (by cases sel <;> rfl)
  obtain ⟨g0, g1, g2⟩ := gfp_get_codes sel false sel k
  obtain ⟨e01, e12, e20⟩ := gfp_edge_inputs (false, sel, sel)
  have hA := gnpPairPrograms_exec (gtiI_run (gfpNetCode sel false sel k)) hro'
  have hB := gnpPairPrograms_exec
    (Tree.gcFst (gfpNetCode sel false sel k) (gfpReadoutCode sel false sel))
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode sel false sel k) (gfpReadoutCode sel false sel)) htb)
  have h0 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) g0)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) e01) t01
  have h1 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) g1)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) e12) t12
  have h2 := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) g2)
    (r15NetCompose_cost (Tree.gcSnd (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel))) e20) t20
  have hC := gnpPairPrograms_exec
    (Tree.gcSnd (gfpNetCode sel false sel k) (r15NetProfileCode (false, sel, sel)))
    (gnpPairPrograms_exec h0 (gnpPairPrograms_exec h1 h2))
  exact ⟨ro, hro', (r15NetCompose_cost (r15NetCompose_cost hA hB) hC).cast (by omega)⟩

/-! ## One composed run: session → returned-checker selection → repair → realization -/

def gfpFRStage1 : Tree := gnpPairPrograms (gfbComp gfpDriver Tree.fstT) Tree.sndT
def gfpFRSelect : Tree := gfbComp (gnpSignalRequest true) (gfbComp Tree.fstT Tree.fstT)
def gfpFRStage2 : Tree := gnpPairPrograms Tree.fstT (gfbComp gfpRepair (gnpPairPrograms Tree.sndT gfpFRSelect))
def gfpFRStage3 : Tree := gnpPairPrograms Tree.fstT (gnpPairPrograms Tree.sndT (gfbComp gfpRealize Tree.sndT))

def gfpFormRepair : Tree := gfbComp gfpFRStage3 (gfbComp gfpFRStage2 gfpFRStage1)

def gfpFRInput (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) : Tree :=
  .fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))

def gfpFRSession (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) : Tree :=
  .fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
    (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)

def gfpFRObserve (c : Bool) : Tree :=
  .fork (r15NetProfileCode (false, c, c)) (.fork Tree.tt (.fork Tree.tt Tree.tt))

theorem gfp_fr_msg_of_query (c : Bool) : gtBool (decide (c = true)) = gfpRepairMsg c := by
  cases c <;> rfl

/-- The composed run. `c` is B's INPUT-defined last request; every subrun is an
actual execution in the same run, and the total count is their sum plus 78. -/
theorem gfp_form_repair_exec (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n k : Nat) :
    ∃ q qu j r,
      Tree.EvalC gfpDriver (gfpFRInput pA pB a1 b1 rs m n) (gfpFRSession pA pB a1 b1 rs m n) q ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpLastPair (a1, b1) rs).2) qu ∧
      Tree.EvalC gfpRepair
        (.fork (gfpNetCode false false true (k + 1)) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k) j ∧
      Tree.EvalC gfpRealize (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k)
        (gfpFRObserve (gfpLastPair (a1, b1) rs).2) r ∧
      Tree.EvalC gfpFormRepair
        (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
        (.fork (gfpFRSession pA pB a1 b1 rs m n)
          (.fork (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k)
            (gfpFRObserve (gfpLastPair (a1, b1) rs).2)))
        (q + qu + j + r + 78) := by
  obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
  rw [cA, gfp_fr_msg_of_query] at hu
  obtain ⟨j, hj⟩ := gfp_repair_exec (gfpLastPair (a1, b1) rs).2 k
  obtain ⟨ro, _, hr⟩ := gfp_realize_exec (gfpLastPair (a1, b1) rs).2 k
  have hS := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1))) hd)
    (Tree.gcSnd (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
  have hsel := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
      (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)))
    hu
  have hR := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1)))
    (r15NetCompose_cost
      (gnpPairPrograms_exec
        (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n) (gfpNetCode false false true (k + 1))) hsel)
      hj)
  have hT := gnpPairPrograms_exec
    (Tree.gcFst (gfpFRSession pA pB a1 b1 rs m n)
      (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k))
    (gnpPairPrograms_exec
      (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n)
        (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k))
      (r15NetCompose_cost
        (Tree.gcSnd (gfpFRSession pA pB a1 b1 rs m n)
          (gfpNetCode (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2 k)) hr))
  exact ⟨r1 + s + 45, u + 31, j, _, hd, hu, hj, hr,
    (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)⟩

/-- The obstruction/grammar/realization connection for the composed run. -/
theorem gfp_form_repair_connection (a1 b1 : Bool) (rs : List (Bool × Bool)) :
    r15AffineClass r15AffineTriangle (r15AffineTriple false false true) ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ∧
    (¬ ∃ x, gfpNetExtract false false true x) ∧
    gfpPermitted (false, false, true)
      ((gfpLastPair (a1, b1) rs).2, false, (gfpLastPair (a1, b1) rs).2) ∧
    (¬ ∃ a, r15AffineGauge r15AffineTriangle a (r15AffineTriple false false true) =
      r15AffineTriple (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2) ∧
    r15AffineClass r15AffineTriangle
        (r15AffineTriple (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ∧
    gfpNetExtract (gfpLastPair (a1, b1) rs).2 false (gfpLastPair (a1, b1) rs).2
      (false, (gfpLastPair (a1, b1) rs).2, (gfpLastPair (a1, b1) rs).2) := by
  have hperm : gfpPermitted (false, false, true)
      ((gfpLastPair (a1, b1) rs).2, false, (gfpLastPair (a1, b1) rs).2) := by
    cases (gfpLastPair (a1, b1) rs).2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨gfp_original_obstructed.1, gfp_original_obstructed.2, hperm,
    gfp_permitted_not_gauge _ _ hperm, gfp_repaired_class _, ?_⟩
  cases (gfpLastPair (a1, b1) rs).2
  · exact ⟨(r15NetTest_funded false false false).2 rfl, (r15NetTest_funded false false false).2 rfl,
      (r15NetTest_funded false false false).2 rfl⟩
  · exact ⟨(r15NetTest_funded true false true).2 (by simp [r15NetRelation]),
      (r15NetTest_funded false true true).2 rfl,
      (r15NetTest_funded true true false).2 (by simp [r15NetRelation])⟩

/-! ## Controls -/

/-- Nonconstant terminal observation: it depends on B's last request. -/
theorem gfp_fr_observe_nonconstant : gfpFRObserve false ≠ gfpFRObserve true := by
  intro h
  have h1 : gtBool false = gtBool true :=
    congrArg (fun t => match t with | .fork (.fork _ (.fork b _)) _ => b | _ => .leaf) h
  have h2 : (Tree.leaf : Tree) = Tree.stem Tree.leaf := h1
  cases h2

/-- Wrong selection: the realized profile is rejected by the OTHER repair's
actual installed A–B code (exact count). -/
theorem gfp_fr_wrong_selection (c : Bool) :
    Tree.EvalC (r15NetTest (!c)) (r15NetTestInput false c (gtBool false)) .leaf
      (r15NetTestCost (!c) false c (gtBool false)) ∧
    ¬ gfpNetExtract (!c) false (!c) (false, c, c) := by
  constructor
  · have he := r15NetTable_evalC (r15NetTestRows (!c)) (r15NetTestInput false c (gtBool false))
    have hl : r15NetLookup (r15NetTestRows (!c)) (r15NetTestInput false c (gtBool false)) = .leaf := by
      cases c <;> rfl
    rw [hl] at he
    exact he
  · rintro ⟨h0, _, _⟩
    have hr := (r15NetTest_funded (!c) false c).1 h0
    cases c
    · exact (show false ≠ false from hr) rfl
    · exact absurd (show false = true from hr) (by decide)

theorem gfp_gtBool_injective (a b : Bool) (h : gtBool a = gtBool b) : a = b := by
  cases a <;> cases b
  · rfl
  · have h' : (Tree.leaf : Tree) = Tree.stem Tree.leaf := h
    cases h'
  · have h' : Tree.stem Tree.leaf = (Tree.leaf : Tree) := h
    cases h'
  · rfl

theorem gfp_profile_code_injective (x y : r15NetProfile)
    (h : r15NetProfileCode x = r15NetProfileCode y) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  simp only [r15NetProfileCode, Tree.fork.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [gfp_gtBool_injective a d h1, gfp_gtBool_injective b e h2, gfp_gtBool_injective c f h3]

/-- Insufficient information: any fixed tree that outputs a profile code
without receiving the update fails in one of the two repaired worlds. -/
theorem gfp_realization_needs_update (pol inp : Tree) :
    ∃ c, ¬ ∃ (x : r15NetProfile) (out : Tree) (k : Nat),
      Tree.EvalC pol inp out k ∧ out = r15NetProfileCode x ∧ gfpNetExtract c false c x := by
  classical
  by_cases h0 : ∃ (x : r15NetProfile) (out : Tree) (k : Nat),
      Tree.EvalC pol inp out k ∧ out = r15NetProfileCode x ∧ gfpNetExtract false false false x
  · refine ⟨true, ?_⟩
    rintro ⟨y, out', k', hy, hoy, hey⟩
    obtain ⟨x, out, k, hx, hox, hex⟩ := h0
    have he := Tree.Eval.det hx.eval hy.eval
    rw [hox, hoy] at he
    have hxy := gfp_profile_code_injective x y he
    subst hxy
    exact gfp_repairs_disjoint x ⟨hex, hey⟩
  · exact ⟨false, h0⟩

/-- Exhaustion and repeated repair are refused by the frozen receiver; the
retaining wrapper keeps the complete network state (compiled Repair). -/
theorem gfp_fr_refusal_controls (sel : Bool) (k : Nat) :
    (∃ j, Tree.EvalC gfpRepair (.fork (gfpNetCode false false true 0) (gfpRepairMsg sel)) .leaf j) ∧
    (∃ j, Tree.EvalC gfpRepair (.fork (gfpNetCode sel false sel (k + 1)) (gfpRepairMsg sel)) .leaf j) ∧
    Tree.Eval (gfpRetain gfpRepair) (.fork (gfpNetCode false false true 0) (gfpRepairMsg sel))
      (.fork (gfpNetCode false false true 0) .leaf) :=
  ⟨gfp_repair_no_allowance sel false false true, gfp_repair_repeat_refused sel k,
    (gfp_repair_retained sel k).2.2⟩

end Gat
end TreeCalculus
