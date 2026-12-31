/-
# N5 push C (review R1, F3): raw request elements in the recurrent session

A separate, stronger route that does not modify the green driver. Each LATER
runtime list element is an ARBITRARY raw tree. Before a round, an executed
table (`r15NetTableCode`, total and exact on all raw trees) parses the
element. Canonical elements `gfpReq a b` run the frozen guarded round
`gfpRoundN` unchanged. Every other element is refused and the COMPLETE state
pair is retained byte-for-byte. Underfunded states are still retained by the
frozen guard.

`gfp_raw_session_run`: for every list of raw trees and funded valid states,
the fixed loop `gfpLoop gfpRawRoundN` ends exactly at `gfpRawFold`, which
advances on decoded elements and skips the rest; allowances fall by two per
valid element only. `gfp_raw_fold_canonical`: on canonical lists this is the
existing `gfpFold`, so the successful canonical execution is preserved.

Explicit boundaries kept:
- the FIRST round is not covered here (the frozen `gfpRound1` has no guard
  and no parser);
- the list SPINE must be an `encEnv` list (a stem spine is refused with `leaf`
  by the frozen loop, without retention);
- the refusal returns the retained state, but nothing in the output records
  that a refusal happened, other than the state being unchanged;
- canonical admission is syntactic equality with four trees, not proof
  validity, origin or authentication.
Imports only the frozen, targeted-compiled Session. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushSession

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Native decoding of a raw request element -/

def gfpReqDecode (t : Tree) : Option (Bool × Bool) :=
  if t = gfpReq false false then some (false, false)
  else if t = gfpReq false true then some (false, true)
  else if t = gfpReq true false then some (true, false)
  else if t = gfpReq true true then some (true, true)
  else none

theorem gfp_req_decode_req (a b : Bool) : gfpReqDecode (gfpReq a b) = some (a, b) := by
  cases a <;> cases b <;> rfl

theorem gfp_req_decode_sound (t : Tree) (p : Bool × Bool) (h : gfpReqDecode t = some p) :
    t = gfpReq p.1 p.2 := by
  unfold gfpReqDecode at h
  split at h
  · rename_i ht
    cases h
    exact ht
  · split at h
    · rename_i _ ht
      cases h
      exact ht
    · split at h
      · rename_i _ _ ht
        cases h
        exact ht
      · split at h
        · rename_i _ _ _ ht
          cases h
          exact ht
        · cases h

/-! ## The executed parser table -/

def gfpReqRows : List (Tree × Tree) :=
  [(gfpReq false false, .stem (gfpReq false false)), (gfpReq false true, .stem (gfpReq false true)),
   (gfpReq true false, .stem (gfpReq true false)), (gfpReq true true, .stem (gfpReq true true))]

def gfpReqParse : Tree := r15NetTableCode gfpReqRows

theorem gfp_req_lookup_some (a b : Bool) :
    r15NetLookup gfpReqRows (gfpReq a b) = .stem (gfpReq a b) := by
  cases a <;> cases b <;> rfl

theorem gfp_req_lookup_none (t : Tree) (h : gfpReqDecode t = none) :
    r15NetLookup gfpReqRows t = .leaf := by
  unfold gfpReqDecode at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2 h3 h4
          simp [gfpReqRows, r15NetLookup, h1, h2, h3, h4]

/-- `leaf` (refuse) and fork (unreachable) retain via `fstT`; `stem` runs `R`. -/
def gfpParseSel (R : Tree) : Tree :=
  .fork (.fork Tree.fstT (.fork .leaf R)) (.fork .leaf (.fork .leaf Tree.fstT))

/-- Input `fork state element`. -/
def gfpParsedRound (R : Tree) : Tree :=
  .fork (.stem (gfbComp (gfpParseSel R) (gfbComp gfpReqParse Tree.sndT))) Tree.idT

theorem gfp_parsed_round_ok {R S out : Tree} {k : Nat} (a b : Bool)
    (hR : Tree.EvalC R (.fork S (gfpReq a b)) out k) :
    ∃ c, Tree.EvalC (gfpParsedRound R) (.fork S (gfpReq a b)) out c := by
  have ht := r15NetTable_evalC gfpReqRows (gfpReq a b)
  rw [gfp_req_lookup_some] at ht
  have hp := r15NetCompose_cost (Tree.gcSnd S (gfpReq a b)) ht
  have hs : Tree.EvalC (gfpParseSel R) (.stem (gfpReq a b)) R 2 :=
    Tree.EvalC.tstem (Tree.EvalC.k R (gfpReq a b))
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost hp hs) (gtiI_run (.fork S (gfpReq a b))) hR⟩

theorem gfp_parsed_round_refuse (R S t : Tree) (h : gfpReqDecode t = none) :
    ∃ c, Tree.EvalC (gfpParsedRound R) (.fork S t) S c := by
  have ht := r15NetTable_evalC gfpReqRows t
  rw [gfp_req_lookup_none t h] at ht
  have hp := r15NetCompose_cost (Tree.gcSnd S t) ht
  have hs : Tree.EvalC (gfpParseSel R) .leaf Tree.fstT 1 :=
    Tree.EvalC.tleaf Tree.fstT (.fork .leaf R) (.fork .leaf (.fork .leaf Tree.fstT))
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost hp hs) (gtiI_run (.fork S t)) (Tree.gcFst S t)⟩

def gfpRawRoundN : Tree := gfpParsedRound gfpRoundN

def gfpRawDriverLoop : Tree := gfpLoop gfpRawRoundN

/-! ## Native raw session semantics -/

def gfpRawFold : gnpSignalData × gnpSignalData → List Tree → gnpSignalData × gnpSignalData
  | st, [] => st
  | st, t :: ts =>
    match gfpReqDecode t with
    | none => gfpRawFold st ts
    | some r => gfpRawFold (gfpAdvance st.1 r.1 r.2, gfpAdvance st.2 r.2 r.1) ts

def gfpValidCount : List Tree → Nat
  | [] => 0
  | t :: ts =>
    match gfpReqDecode t with
    | none => gfpValidCount ts
    | some _ => gfpValidCount ts + 1

theorem gfp_raw_session_run (ts : List Tree) :
    ∀ (sA sB : gnpSignalData) (m n : Nat), gnpSignalInvariant sA → gnpSignalInvariant sB →
      ∃ k, gfpSession gfpRawRoundN
          (.fork (gnpSignalDataCode (m + 2 * gfpValidCount ts) sA)
            (gnpSignalDataCode (n + 2 * gfpValidCount ts) sB))
          ts
          (.fork (gnpSignalDataCode m (gfpRawFold (sA, sB) ts).1)
            (gnpSignalDataCode n (gfpRawFold (sA, sB) ts).2)) k ∧
        gnpSignalInvariant (gfpRawFold (sA, sB) ts).1 ∧ gnpSignalInvariant (gfpRawFold (sA, sB) ts).2 := by
  induction ts with
  | nil =>
    intro sA sB m n hA hB
    refine ⟨33, ?_, hA, hB⟩
    simp only [gfpValidCount, Nat.mul_zero, Nat.add_zero]
    exact gfpSession.nil _
  | cons t ts ih =>
    intro sA sB m n hA hB
    cases hd : gfpReqDecode t with
    | none =>
      obtain ⟨k, hk, hiA, hiB⟩ := ih sA sB m n hA hB
      obtain ⟨j, hj⟩ := gfp_parsed_round_refuse gfpRoundN
        (.fork (gnpSignalDataCode (m + 2 * gfpValidCount ts) sA)
          (gnpSignalDataCode (n + 2 * gfpValidCount ts) sB)) t hd
      have e1 : gfpValidCount (t :: ts) = gfpValidCount ts := by simp only [gfpValidCount, hd]
      have e2 : gfpRawFold (sA, sB) (t :: ts) = gfpRawFold (sA, sB) ts := by simp only [gfpRawFold, hd]
      rw [e1, e2]
      exact ⟨j + k + 100, gfpSession.cons hj hk, hiA, hiB⟩
    | some r =>
      obtain ⟨a, b⟩ := r
      have ht : t = gfpReq a b := gfp_req_decode_sound t (a, b) hd
      obtain ⟨k, hk, hiA, hiB⟩ := ih (gfpAdvance sA a b) (gfpAdvance sB b a) m n
        (gfp_advance_valid sA hA a b) (gfp_advance_valid sB hB b a)
      obtain ⟨j0, hj0⟩ := gfp_roundN_exec sA sB (m + 2 * gfpValidCount ts) (n + 2 * gfpValidCount ts)
        a b hA hB
      obtain ⟨j, hj⟩ := gfp_parsed_round_ok a b hj0
      have e1 : gfpValidCount (t :: ts) = gfpValidCount ts + 1 := by simp only [gfpValidCount, hd]
      have e2 : gfpRawFold (sA, sB) (t :: ts) =
          gfpRawFold (gfpAdvance sA a b, gfpAdvance sB b a) ts := by simp only [gfpRawFold, hd]
      have e3 : m + 2 * (gfpValidCount ts + 1) = m + 2 * gfpValidCount ts + 2 := by omega
      have e4 : n + 2 * (gfpValidCount ts + 1) = n + 2 * gfpValidCount ts + 2 := by omega
      rw [e1, e2, e3, e4]
      subst ht
      exact ⟨j + k + 100, gfpSession.cons hj hk, hiA, hiB⟩

theorem gfp_raw_driver_loop_exec (ts : List Tree) (sA sB : gnpSignalData) (m n : Nat)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) :
    ∃ k, Tree.EvalC gfpRawDriverLoop
      (.fork (.fork (gnpSignalDataCode (m + 2 * gfpValidCount ts) sA)
        (gnpSignalDataCode (n + 2 * gfpValidCount ts) sB)) (Tree.encEnv ts))
      (.fork (gnpSignalDataCode m (gfpRawFold (sA, sB) ts).1)
        (gnpSignalDataCode n (gfpRawFold (sA, sB) ts).2)) k := by
  obtain ⟨k, hk, _, _⟩ := gfp_raw_session_run ts sA sB m n hA hB
  exact ⟨k + 3, gfp_loop_exec hk⟩

/-! ## Consistency with the canonical route and controls -/

theorem gfp_raw_fold_canonical (rs : List (Bool × Bool)) :
    ∀ st : gnpSignalData × gnpSignalData, gfpRawFold st (gfpReqs rs) = gfpFold st rs := by
  induction rs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    obtain ⟨a, b⟩ := r
    have e : gfpRawFold st (gfpReqs ((a, b) :: rs)) =
        gfpRawFold (gfpAdvance st.1 a b, gfpAdvance st.2 b a) (gfpReqs rs) := by
      change gfpRawFold st (gfpReq a b :: gfpReqs rs) = _
      simp only [gfpRawFold, gfp_req_decode_req]
    rw [e]
    exact ih (gfpAdvance st.1 a b, gfpAdvance st.2 b a)

theorem gfp_valid_count_canonical (rs : List (Bool × Bool)) :
    gfpValidCount (gfpReqs rs) = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    change gfpValidCount (gfpReq a b :: gfpReqs rs) = rs.length + 1
    simp only [gfpValidCount, gfp_req_decode_req, ih]

/-- A malformed element between two valid ones is skipped and the complete
state retained; the run is otherwise the canonical two-round advance. -/
theorem gfp_raw_skip_example (sA sB : gnpSignalData) (a b c d : Bool) :
    gfpRawFold (sA, sB) [gfpReq a b, .leaf, gfpReq c d] =
      gfpFold (sA, sB) [(a, b), (c, d)] := by
  have hl : gfpReqDecode .leaf = none := by
    unfold gfpReqDecode
    rfl
  simp only [gfpRawFold, gfp_req_decode_req, hl]
  rfl

/-- The refusal retains the COMPLETE state pair, exactly. -/
theorem gfp_raw_round_retains (S : Tree) :
    ∃ c, Tree.EvalC gfpRawRoundN (.fork S .leaf) S c :=
  gfp_parsed_round_refuse gfpRoundN S .leaf (by unfold gfpReqDecode; rfl)

end Gat
end TreeCalculus
