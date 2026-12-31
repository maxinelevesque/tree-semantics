/-
A pinned sender and two checked messages. The receiver dispatches on
the first judgement, never on its proof term or on a failed check.
The existing change and use machines each spend one receiver token.
-/
import TreeCalculus.GatFormationPushVerifiedSession

namespace TreeCalculus.Gat
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def gfpContentJ : Bool → Judgement
  | false => .tele [] []
  | true => gfptFreshJ false

def gfpContentD : Bool → Deriv
  | false => .teleNil
  | true => gfptFreshD false false

def gfpContentP := gfptExt false false

theorem gfpContent_valid (b : Bool) :
    check gfpContentP (gfpContentJ b) (gfpContentD b) = true := by
  cases b
  · rfl
  · exact (gfps_fresh_cross false false false false).trans rfl

def gfpContentIn (e : gfpsData) (k : Nat) (J : Judgement) (d : Deriv) :=
  gfpSessionIn (gfp5Wire false) (r15NetProofPair J d) (gfp6State (k+2) e .leaf)
    (r15NetProofPair (.tele [] []) .teleNil) gfpsQ6

/-- An exact match on the encoded judgement selects the unary policy.
The checked empty telescope selects the nullary policy. -/
def gfpContentWire :=
  let first := gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)
  let tag := gfbComp (gapMatch (gtJ (gfptFreshJ false))) (gfbComp Tree.fstT first)
  gfbComp (r15NetTableCode gfp5Rows) tag

def gfpContentWorker :=
  let install := gfbComp gfp6Change
    (gnpPairPrograms (gfbComp Tree.sndT Tree.fstT) gfpContentWire)
  gfbComp (gfp6Use 0) (gnpPairPrograms install (gfbComp Tree.sndT Tree.sndT))

def gfpContent := gfpPrecheck (gfp5Wire false) gfpContentP gfpContentWorker

theorem gfpContent_wire (e : gfpsData) (k : Nat) (b : Bool) (d : Deriv) :
    ∃ n, Tree.EvalC gfpContentWire (gfpContentIn e k (gfpContentJ b) d) (gfp5Wire b) n := by
  let p := r15NetProofPair (gfpContentJ b) d
  let R := gfp6State (k+2) e .leaf
  let q := r15NetProofPair (.tele [] []) .teleNil
  have first := r15NetCompose_cost (Tree.gcFst (.fork (.fork (gfp5Wire false) p) R)
    (.fork q gfpsQ6)) (Tree.gcFst (.fork (gfp5Wire false) p) R)
  have get := r15NetCompose_cost (r15NetCompose_cost first (Tree.gcSnd (gfp5Wire false) p))
    (Tree.gcFst (gtJ (gfpContentJ b)) (gtDeriv d))
  obtain ⟨_, cmp, _⟩ := gapMatch_run (gtJ (gfptFreshJ false)) (gtJ (gfpContentJ b))
  have bit : decide (gtJ (gfptFreshJ false) = gtJ (gfpContentJ b)) = b := by
    cases b
    · rfl
    · exact decide_eq_true rfl
  rw [bit] at cmp
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost get cmp) (gfp5_encode b)⟩

/-- Proof independence for either supported judgement. A successful
replacement feeds the live checker directly, with no caller-supplied history. -/
theorem gfpContent_run (e : gfpsData) (he : gfpsInvariant e) (k : Nat)
    (b : Bool) (d : Deriv) (hd : check gfpContentP (gfpContentJ b) d = true) :
    ∃ n, Tree.EvalC gfpContent (gfpContentIn e k (gfpContentJ b) d)
      (.fork (gtBool (!b)) (gfp6State k (gfp6Next e b) (gfp6Save e .leaf))) n := by
  let p := r15NetProofPair (gfpContentJ b) d
  let R := gfp6State (k+2) e .leaf
  let q := r15NetProofPair (.tele [] []) .teleNil
  let L := Tree.fork (.fork (gfp5Wire false) p) R
  obtain ⟨_, msg⟩ := gfpContent_wire e k b d
  obtain ⟨_, install⟩ := gfp6_push (k+1) e he .leaf b
  have get := r15NetCompose_cost (Tree.gcFst L (.fork q gfpsQ6))
    (Tree.gcSnd (.fork (gfp5Wire false) p) R)
  have live := r15NetCompose_cost (gnpPairPrograms_exec get msg) install
  have query := r15NetCompose_cost (Tree.gcSnd L (.fork q gfpsQ6)) (Tree.gcSnd q gfpsQ6)
  have ok := gfp6_next_ok he b
  obtain ⟨_, use⟩ := gfp6_use (j := 0) (k := k) (t := k+1) (H := gfp6Save e .leaf)
    ok ok rfl gfpsJ6 gfpsD6
  have answer : gfp6Test (gfp6Next e b) gfpsJ6 gfpsD6 = (!b) := by
    cases b
    · exact gfps_op6_nullary e.choice e.fresh
    · exact gfps_op6_unary e.choice e.fresh
  rw [answer] at use
  have run := r15NetCompose_cost (gnpPairPrograms_exec live query) use
  obtain ⟨_, _, _, _, _, _, pass⟩ := (gfpPrecheck_proofs (gfp5Wire false) R gfpsQ6
    gfpContentWorker gfpContentP (gfpContentJ b) (.tele [] []) d .teleNil).1 hd rfl
  exact ⟨_, pass _ _ run⟩

theorem gfpContent_distinguish (e : gfpsData) (he : gfpsInvariant e) (k : Nat) :
    (∀ b, ∃ n, Tree.EvalC gfpContent (gfpContentIn e k (gfpContentJ b) (gfpContentD b))
      (.fork (gtBool (!b)) (gfp6State k (gfp6Next e b) (gfp6Save e .leaf))) n) ∧
    (let i := gfpContentIn e k (gfpContentJ true) .teleNil
     ∃ n, Tree.EvalC gfpContent i (.stem i) n) :=
  ⟨fun b => gfpContent_run e he k b _ (gfpContent_valid b),
    (gfpPrecheck_proofs (gfp5Wire false) (gfp6State (k+2) e .leaf) gfpsQ6
      gfpContentWorker gfpContentP (gfpContentJ true) (.tele [] []) .teleNil .teleNil).2
        (.inl rfl)⟩

/-- Concrete nonempty starting domain. -/
theorem gfpContent_start : gfpsInvariant (gfpsOf (gfp5Packet false) true) :=
  gfps_of_invariant _ (gfp5_packet_ok false) true

end TreeCalculus.Gat
