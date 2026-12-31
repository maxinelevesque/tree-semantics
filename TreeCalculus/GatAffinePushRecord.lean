/-
UNCOMPILED N2 push-wave draft (roadmap E, one-hop RECORD communication).
No local Lean/lake was run and no remote check has been granted. This module
imports ONLY accepted modules (`GatArenaProg`, hence `GatCostSim`/`Algebra`);
it does not import any other N2 push draft, and it does not extend or reuse
the excluded possession-bit `GatAffinePushMsg` primitive.

# Actual record messages: encoded state, executed sender and receiver

Records. A held edge record is `⟨key, src, dst, bit⟩`, serialized as
`fork ⌜key⌝ (fork ⌜src⌝ (fork ⌜dst⌝ bit))` with unary numerals and canonical
Booleans (`leaf`/`stem leaf`). A record list is `leaf` or `fork r rest`.

Peer state. `fork ⌜v⌝ R`: the peer's own address and the list `R` of records it
actually holds. Canonical states have strictly increasing keys (`r15APRSorted`).

Message. `fork (fork ⌜u⌝ ⌜dest⌝) R_u`. The carried sender address `u` is NOT
authenticated and is never read by the receiver.

Program (`garProg ++ Q`, functions 4–11, compiled by the existing `fxEntry`):
* F4 `cmp`: unary three-way comparison; F5 `isNum`; F6 `contentOk`;
* F7 `valid`: on `fork lo R`, every record well formed (numeral fields,
  canonical bit) with numeral keys strictly increasing and `≥ lo`;
* F8 `merge`: sorted merge of two record lists; equal key and equal content
  keeps ONE copy; equal key and different content returns `leaf` (conflict);
* F9 `send`: on `fork state ⌜dest⌝` returns `fork (fork ⌜u⌝ ⌜dest⌝) R_u`, i.e.
  the message is built from the sender's own state and the destination only;
* F10 `recv`: on `fork state msg`, uses ONLY its own state and the message:
  compiled equality `dest = v`, then `valid` on the received payload, then
  `merge`. It returns `fork status state'`:
  status `0` not addressed to this peer / malformed header (ENTIRE old state),
  `1` merged (new full state), `2` payload rejected (old state),
  `3` conflicting record at an equal key, whole update refused (old state);
* F11 `recvAll`: folds `recv` over a list of delivered messages, keeping only
  the state component (statuses are not retained).

Proved here (as source; nothing compiled): counted runs of every function;
`valid` on ALL trees, with exact decoding of every accepted payload
(`r15APRValidT_decode`) and exact evaluation on canonical lists; receiver
outcomes for every message tree (misaddressed, malformed, rejected, accepted
merge or conflict); native merge = union without duplicates on sorted inputs
generated from one record function (`r15APRMerge_held`); exact serialized
sizes; `gcRunC` weight bounds from the SAME derivations, and the corresponding
exact EvalC runs of the compiled sender/receiver/fold trees (weight + 18).

Cost notions kept distinct. `gcRunC` weight is the compiler's rule count
(EvalC − 18). The sender's weight is a constant: the FO semantics passes the
record list by reference, so its rule count does not grow with the payload.
That is a property of the rule count, NOT a claim about physical copying,
allocation, network bytes or peak storage. The payload's serialized size is
proved separately (`r15APRSize_list`, `r15APRSize_msg`). Message delivery
between peers (who receives which message) is a host-level schedule, not an
executed tree program; it is not priced here beyond counting messages.

Not proved here: authentication, topology checks on the sender address,
range checks of keys/endpoints against `m`/`n` (the receiver does not know the
instance), asynchronous delivery, or any physical cost.
-/
import TreeCalculus.GatArenaProg

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Records and their serialization -/

structure r15APRRec where
  key : Nat
  src : Nat
  dst : Nat
  bit : Bool
deriving DecidableEq

/-- The content of a record, without its key. -/
def r15APRContent (a : r15APRRec) : Tree :=
  .fork (Tree.num a.src) (.fork (Tree.num a.dst) (gtBool a.bit))

def r15APRCode (a : r15APRRec) : Tree :=
  .fork (Tree.num a.key) (r15APRContent a)

def r15APRList : List r15APRRec → Tree
  | [] => .leaf
  | a :: A => .fork (r15APRCode a) (r15APRList A)

/-- A peer state: own address and the records it holds. -/
def r15APRState (v : Nat) (R : List r15APRRec) : Tree :=
  .fork (Tree.num v) (r15APRList R)

/-- A message from `u` to `dest` carrying `R`. -/
def r15APRMsg (u dest : Nat) (R : List r15APRRec) : Tree :=
  .fork (.fork (Tree.num u) (Tree.num dest)) (r15APRList R)

/-- Generic list of trees (messages delivered to one peer). -/
def r15APRTList : List Tree → Tree
  | [] => .leaf
  | t :: ts => .fork t (r15APRTList ts)

def r15APROpt : Option (List r15APRRec) → Tree
  | none => .leaf
  | some R => .stem (r15APRList R)

/-! ## Native semantics: sortedness and conflict-aware merge -/

/-- Keys strictly increasing and at least `lo`. -/
def r15APRSorted : Nat → List r15APRRec → Bool
  | _, [] => true
  | lo, a :: A => decide (lo ≤ a.key) && r15APRSorted (a.key + 1) A

/-- Inner merge step for a fixed head `a` of the left list. -/
def r15APRMergeAux (a : r15APRRec) (A : List r15APRRec)
    (mA : List r15APRRec → Option (List r15APRRec)) :
    List r15APRRec → Option (List r15APRRec)
  | [] => some (a :: A)
  | b :: B =>
    if a.key < b.key then (mA (b :: B)).map (a :: ·)
    else if a.key = b.key then (if a = b then (mA B).map (a :: ·) else none)
    else (r15APRMergeAux a A mA B).map (b :: ·)

/-- Sorted merge; `none` on a conflicting record at an equal key. -/
def r15APRMerge : List r15APRRec → List r15APRRec → Option (List r15APRRec)
  | [], B => some B
  | a :: A, B => r15APRMergeAux a A (r15APRMerge A) B

/-! ## Tree-level mirrors (same case structure as the FO bodies) -/

def r15APRCmpT : Tree → Tree → Tree
  | .leaf, .leaf => .stem .leaf
  | .leaf, .stem _ => .leaf
  | .leaf, .fork _ _ => .fork .leaf .leaf
  | .stem _, .leaf => .stem (.stem .leaf)
  | .stem a, .stem b => r15APRCmpT a b
  | .stem _, .fork _ _ => .fork .leaf .leaf
  | .fork _ _, _ => .fork .leaf .leaf

def r15APRIsNumT : Tree → Bool
  | .leaf => true
  | .stem u => r15APRIsNumT u
  | .fork _ _ => false

def r15APRBoolOkT : Tree → Bool
  | .leaf => true
  | .stem w =>
    match w with
    | .leaf => true
    | .stem _ => false
    | .fork _ _ => false
  | .fork _ _ => false

def r15APRContentOkT (c : Tree) : Bool :=
  match c with
  | .leaf => false
  | .stem _ => false
  | .fork sT sub =>
    match sub with
    | .leaf => false
    | .stem _ => false
    | .fork dT bit => r15APRIsNumT sT && (r15APRIsNumT dT && r15APRBoolOkT bit)

/-- Payload validation, lower bound `lo` first. -/
def r15APRValidT : Tree → Tree → Bool
  | _, .leaf => true
  | _, .stem _ => false
  | lo, .fork r rest =>
    match r with
    | .leaf => false
    | .stem _ => false
    | .fork kT c =>
      match r15APRIsNumT kT with
      | false => false
      | true =>
        match r15APRCmpT kT lo with
        | .leaf => false
        | .stem _ => r15APRContentOkT c && r15APRValidT (.stem kT) rest
        | .fork _ _ => false

/-! ## First-order functions (indices in `garProg ++ Q`) -/

/-- F4: on `fork a b`, `leaf` if `a < b`, `stem leaf` if equal,
`stem (stem leaf)` if `a > b` (unary numerals); `fork leaf leaf` if malformed. -/
def r15APRCmpF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf (.fork .leaf .leaf))
      (.case (.var 1) (.stem (.stem .leaf)) (.call 4 (.fork (.var 1) (.var 0)))
        (.fork .leaf .leaf))
      (.fork .leaf .leaf))

/-- F5: the argument is a unary numeral. -/
def r15APRIsNumF : Tree.FO :=
  .case (.var 0) (.stem .leaf) (.call 5 (.var 0)) .leaf

/-- F6: on `fork sT (fork dT bit)`: numerals and a canonical bit. -/
def r15APRContentOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 5 (.var 3)) .leaf
        (.case (.call 5 (.var 2)) .leaf
          (.case (.var 2) (.stem .leaf)
            (.case (.var 0) (.stem .leaf) .leaf .leaf)
            .leaf)
          .leaf)
        .leaf))

/-- F7: on `fork lo R`, validate the payload `R` above `lo`. -/
def r15APRValidF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.call 5 (.var 1)) .leaf
          (.case (.call 4 (.fork (.var 2) (.var 6))) .leaf
            (.case (.call 6 (.var 2)) .leaf
              (.call 7 (.fork (.stem (.var 4)) (.var 5)))
              .leaf)
            .leaf)
          .leaf)))

/-- F8: on `fork A B`, `stem merged` or `leaf` on a conflict. -/
def r15APRMergeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.stem (.var 0)) .leaf
      (.case (.var 2) (.stem (.var 3)) .leaf
        (.case (.var 3) .leaf .leaf
          (.case (.var 3) .leaf .leaf
            (.case (.call 4 (.fork (.var 3) (.var 1)))
              (.case (.call 8 (.fork (.var 6) (.var 8))) .leaf
                (.stem (.fork (.var 8) (.var 0))) .leaf)
              (.case (.var 0)
                (.case (.call 0 (.fork (.var 3) (.var 1))) .leaf
                  (.case (.call 8 (.fork (.var 8) (.var 6))) .leaf
                    (.stem (.fork (.var 10) (.var 0))) .leaf)
                  .leaf)
                (.case (.call 8 (.fork (.var 11) (.var 6))) .leaf
                  (.stem (.fork (.var 8) (.var 0))) .leaf)
                .leaf)
              .leaf)))))

/-- F9: on `fork (fork uT R) destT`, the message `fork (fork uT destT) R`. -/
def r15APRSendF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.fork (.fork (.var 1) (.var 2)) (.var 0)))

/-- F10: on `fork state msg`, the receiver (status, full state). -/
def r15APRRecvF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) (.fork .leaf (.var 3)) (.fork .leaf (.var 4))
        (.case (.var 1) (.fork .leaf (.var 5)) (.fork .leaf (.var 6))
          (.case (.call 0 (.fork (.var 0) (.var 5))) (.fork .leaf (.var 7))
            (.case (.call 7 (.fork .leaf (.var 3))) (.fork (.stem (.stem .leaf)) (.var 8))
              (.case (.call 8 (.fork (.var 6) (.var 4)))
                (.fork (.stem (.stem (.stem .leaf))) (.var 9))
                (.fork (.stem .leaf) (.fork (.var 8) (.var 0)))
                .leaf)
              .leaf)
            .leaf))))

/-- F11: on `fork state msgs`, receive every message in order. -/
def r15APRRecvAllF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.var 1) .leaf
      (.case (.call 10 (.fork (.var 3) (.var 1))) .leaf .leaf
        (.call 11 (.fork (.var 0) (.var 2)))))

def r15APRQ : List Tree.FO :=
  [r15APRCmpF, r15APRIsNumF, r15APRContentOkF, r15APRValidF, r15APRMergeF,
    r15APRSendF, r15APRRecvF, r15APRRecvAllF]

def r15APRProg : List Tree.FO := garProg ++ r15APRQ

def r15APRSender : Tree := Tree.fxEntry r15APRProg 9
def r15APRReceiver : Tree := Tree.fxEntry r15APRProg 10
def r15APRPeerRound : Tree := Tree.fxEntry r15APRProg 11

/-! ## Index facts, so later layers may append functions -/

structure r15APRHyp (Q : List Tree.FO) : Prop where
  cmp : (garProg ++ Q)[4]? = some r15APRCmpF
  isNum : (garProg ++ Q)[5]? = some r15APRIsNumF
  contentOk : (garProg ++ Q)[6]? = some r15APRContentOkF
  valid : (garProg ++ Q)[7]? = some r15APRValidF
  merge : (garProg ++ Q)[8]? = some r15APRMergeF
  send : (garProg ++ Q)[9]? = some r15APRSendF
  recv : (garProg ++ Q)[10]? = some r15APRRecvF
  recvAll : (garProg ++ Q)[11]? = some r15APRRecvAllF

theorem r15APRQ_hyp (R : List Tree.FO) : r15APRHyp (r15APRQ ++ R) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APRQ_hyp' : r15APRHyp r15APRQ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APREqIdx (Q : List Tree.FO) : (garProg ++ Q)[0]? = some garEqF := rfl

/-! ## Generic run helpers (re-derived here on accepted definitions only) -/

theorem r15APRSize_pos (t : Tree) : 1 ≤ Tree.size t := by
  cases t <;> simp only [Tree.size] <;> omega

/-- Runs of a program remain runs, with identical counts, after appending functions. -/
theorem r15APRRun_append {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    {k w : Nat} (h : Tree.gcRunC P env e r k w) (Q : List Tree.FO) :
    Tree.gcRunC (P ++ Q) env e r k w := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.gcRunC.call ia _ ib
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem r15APRLe {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N B : Nat}
    (h : Tree.gcRunC P env e r k N) (hN : N ≤ B) :
    ∃ k N, Tree.gcRunC P env e r k N ∧ N ≤ B := ⟨k, N, h, hN⟩

theorem r15APRLe2 {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    {k N B1 B2 : Nat} (h : Tree.gcRunC P env e r k N) (h1 : N ≤ B1) (h2 : N ≤ B2) :
    ∃ k N, Tree.gcRunC P env e r k N ∧ N ≤ B1 ∧ N ≤ B2 := ⟨k, N, h, h1, h2⟩

/-- Size facts followed by linear arithmetic; products of sizes are atoms. -/
macro "r15apr_bound" : tactic =>
  `(tactic| first
    | (simp only [Tree.size, r15APRList, r15APRCode, Nat.add_mul, Nat.one_mul] at * <;> omega)
    | omega)

theorem r15APREqW_le_left : ∀ a b : Tree, garEqW a b ≤ 3000 * Tree.size a
  | .leaf, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .leaf, .stem _ => by simp only [garEqW, Tree.size] <;> omega
  | .leaf, .fork _ _ => by simp only [garEqW, Tree.size] <;> omega
  | .stem _, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .stem a, .stem b => by
    have h := r15APREqW_le_left a b
    simp only [garEqW, Tree.size] <;> omega
  | .stem _, .fork _ _ => by simp only [garEqW, Tree.size] <;> omega
  | .fork _ _, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .fork _ _, .stem _ => by simp only [garEqW, Tree.size] <;> omega
  | .fork a1 a2, .fork b1 b2 => by
    have h1 := r15APREqW_le_left a1 b1
    have h2 := r15APREqW_le_left a2 b2
    simp only [garEqW, Tree.size]
    split <;> omega

theorem r15APREqW_le_right : ∀ a b : Tree, garEqW a b ≤ 3000 * Tree.size b
  | .leaf, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .leaf, .stem _ => by simp only [garEqW, Tree.size] <;> omega
  | .leaf, .fork _ _ => by simp only [garEqW, Tree.size] <;> omega
  | .stem _, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .stem a, .stem b => by
    have h := r15APREqW_le_right a b
    simp only [garEqW, Tree.size] <;> omega
  | .stem _, .fork _ _ => by simp only [garEqW, Tree.size] <;> omega
  | .fork _ _, .leaf => by simp only [garEqW, Tree.size] <;> omega
  | .fork _ _, .stem _ => by simp only [garEqW, Tree.size] <;> omega
  | .fork a1 a2, .fork b1 b2 => by
    have h1 := r15APREqW_le_right a1 b1
    have h2 := r15APREqW_le_right a2 b2
    simp only [garEqW, Tree.size]
    split <;> omega

/-- The arena's compiled equality (function 0), inside any extension. -/
theorem r15APREq_run (Q : List Tree.FO) (a c : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork a c] garEqF (gtBool (decide (a = c))) k N ∧
      N ≤ 3000 * Tree.size a ∧ N ≤ 3000 * Tree.size c := by
  obtain ⟨k, h⟩ := garEq_run a c
  exact ⟨k, _, r15APRRun_append h Q, r15APREqW_le_left a c, r15APREqW_le_right a c⟩

/-! ## Numerals, decoding and sizes -/

theorem r15APRNum_inj : ∀ a b : Nat, Tree.num a = Tree.num b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    have h' : Tree.num a = Tree.num b := Tree.stem.inj h
    rw [r15APRNum_inj a b h']

theorem r15APRGtBool_inj : ∀ a b : Bool, gtBool a = gtBool b → a = b
  | false, false, _ => rfl
  | false, true, h => by cases h
  | true, false, h => by cases h
  | true, true, _ => rfl

theorem r15APRCode_inj {a b : r15APRRec} (h : r15APRCode a = r15APRCode b) : a = b := by
  simp only [r15APRCode, r15APRContent, Tree.fork.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := r15APRNum_inj _ _ h1
  have e2 := r15APRNum_inj _ _ h2
  have e3 := r15APRNum_inj _ _ h3
  have e4 := r15APRGtBool_inj _ _ h4
  cases a
  cases b
  simp only [r15APRRec.mk.injEq]
  exact ⟨e1, e2, e3, e4⟩

theorem r15APRSize_num : ∀ k : Nat, Tree.size (Tree.num k) = k + 1
  | 0 => rfl
  | k + 1 => by
    show Tree.size (Tree.num k) + 1 = k + 1 + 1
    rw [r15APRSize_num k]

/-- Exact serialized size of one record. -/
theorem r15APRSize_code (a : r15APRRec) :
    Tree.size (r15APRCode a) = a.key + a.src + a.dst + 7 + (if a.bit then 1 else 0) := by
  show Tree.size (Tree.num a.key) + (Tree.size (Tree.num a.src) +
    (Tree.size (Tree.num a.dst) + Tree.size (gtBool a.bit) + 1) + 1) + 1 = _
  rw [r15APRSize_num, r15APRSize_num, r15APRSize_num]
  cases hb : a.bit <;> simp [gtBool, Tree.size] <;> omega

theorem r15APRSize_nil : Tree.size (r15APRList []) = 1 := rfl

/-- Exact serialized size of a record list. -/
theorem r15APRSize_list (a : r15APRRec) (A : List r15APRRec) :
    Tree.size (r15APRList (a :: A)) = Tree.size (r15APRCode a) + Tree.size (r15APRList A) + 1 := rfl

/-- Exact serialized size of a message. -/
theorem r15APRSize_msg (u d : Nat) (R : List r15APRRec) :
    Tree.size (r15APRMsg u d R) = u + d + 4 + Tree.size (r15APRList R) := by
  show Tree.size (Tree.num u) + Tree.size (Tree.num d) + 1 + Tree.size (r15APRList R) + 1 = _
  rw [r15APRSize_num, r15APRSize_num]
  omega

theorem r15APRIsNumT_num : ∀ k : Nat, r15APRIsNumT (Tree.num k) = true
  | 0 => rfl
  | k + 1 => r15APRIsNumT_num k

theorem r15APRIsNumT_decode : ∀ t : Tree, r15APRIsNumT t = true → ∃ k, t = Tree.num k
  | .leaf, _ => ⟨0, rfl⟩
  | .stem u, h => by
    obtain ⟨k, hk⟩ := r15APRIsNumT_decode u h
    subst hk
    exact ⟨k + 1, rfl⟩
  | .fork _ _, h => by cases h

theorem r15APRCmpT_lt : ∀ a b : Nat, a < b → r15APRCmpT (Tree.num a) (Tree.num b) = .leaf
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | a + 1, b + 1, h => r15APRCmpT_lt a b (by omega)

theorem r15APRCmpT_eq : ∀ a : Nat, r15APRCmpT (Tree.num a) (Tree.num a) = .stem .leaf
  | 0 => rfl
  | a + 1 => r15APRCmpT_eq a

theorem r15APRCmpT_gt : ∀ a b : Nat, b < a →
    r15APRCmpT (Tree.num a) (Tree.num b) = .stem (.stem .leaf)
  | 0, _, h => absurd h (by omega)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => r15APRCmpT_gt a b (by omega)

theorem r15APRCmpT_ge (a b : Nat) (h : b ≤ a) :
    ∃ u, r15APRCmpT (Tree.num a) (Tree.num b) = .stem u := by
  rcases Nat.lt_or_ge b a with h' | h'
  · exact ⟨_, r15APRCmpT_gt a b h'⟩
  · have e : a = b := by omega
    subst e
    exact ⟨_, r15APRCmpT_eq a⟩

theorem r15APRContentOkT_content (a : r15APRRec) :
    r15APRContentOkT (r15APRContent a) = true := by
  cases hb : a.bit <;>
    simp [r15APRContent, r15APRContentOkT, r15APRIsNumT_num, hb, gtBool, r15APRBoolOkT]

theorem r15APRContentOkT_decode (c : Tree) (h : r15APRContentOkT c = true) :
    ∃ (s d : Nat) (bit : Bool), c = .fork (Tree.num s) (.fork (Tree.num d) (gtBool bit)) := by
  cases c with
  | leaf => cases h
  | stem _ => cases h
  | fork sT sub =>
    cases sub with
    | leaf => cases h
    | stem _ => cases h
    | fork dT bitT =>
      simp only [r15APRContentOkT, Bool.and_eq_true] at h
      obtain ⟨hs, hd, hb⟩ := h
      obtain ⟨s, rfl⟩ := r15APRIsNumT_decode sT hs
      obtain ⟨d, rfl⟩ := r15APRIsNumT_decode dT hd
      cases bitT with
      | leaf => exact ⟨s, d, false, rfl⟩
      | stem w =>
        cases w with
        | leaf => exact ⟨s, d, true, rfl⟩
        | stem _ => cases hb
        | fork _ _ => cases hb
      | fork _ _ => cases hb

/-! ## Validation: exact on canonical lists, and decoding of every accepted tree -/

/-- On canonical lists the validator computes exactly sortedness. -/
theorem r15APRValidT_list : ∀ (L : List r15APRRec) (lo : Nat),
    r15APRValidT (Tree.num lo) (r15APRList L) = r15APRSorted lo L
  | [], _ => rfl
  | a :: L, lo => by
    have ih : r15APRValidT (Tree.stem (Tree.num a.key)) (r15APRList L) =
        r15APRSorted (a.key + 1) L := r15APRValidT_list L (a.key + 1)
    have e : r15APRList (a :: L) =
        .fork (.fork (Tree.num a.key) (r15APRContent a)) (r15APRList L) := rfl
    rw [e]
    rcases Nat.lt_or_ge a.key lo with h | h
    · have hn : ¬ lo ≤ a.key := by omega
      simp [r15APRValidT, r15APRSorted, r15APRIsNumT_num, r15APRCmpT_lt _ _ h, hn]
    · have h2 : lo ≤ a.key := h
      obtain ⟨u, hc⟩ := r15APRCmpT_ge a.key lo h2
      simp [r15APRValidT, r15APRSorted, r15APRIsNumT_num, hc, r15APRContentOkT_content, ih, h2]

/-- Every payload accepted by the validator is a canonical sorted record list. -/
theorem r15APRValidT_decode : ∀ (R : Tree) (lo : Nat), r15APRValidT (Tree.num lo) R = true →
    ∃ L, R = r15APRList L ∧ r15APRSorted lo L = true := by
  intro R
  induction R with
  | leaf => intro lo _; exact ⟨[], rfl, rfl⟩
  | stem u _ => intro lo h; cases h
  | fork r rest _ ihr =>
    intro lo h
    cases r with
    | leaf => cases h
    | stem _ => cases h
    | fork kT c =>
      cases hn : r15APRIsNumT kT with
      | false => simp [r15APRValidT, hn] at h
      | true =>
        obtain ⟨k, rfl⟩ := r15APRIsNumT_decode kT hn
        rcases Nat.lt_or_ge k lo with hlt | hge
        · simp [r15APRValidT, r15APRIsNumT_num, r15APRCmpT_lt _ _ hlt] at h
        · have hge' : lo ≤ k := hge
          obtain ⟨u, hc⟩ := r15APRCmpT_ge k lo hge'
          simp only [r15APRValidT, r15APRIsNumT_num, hc, Bool.and_eq_true] at h
          obtain ⟨hk, hr⟩ := h
          obtain ⟨s, d, bit, rfl⟩ := r15APRContentOkT_decode c hk
          obtain ⟨L, rfl, hL⟩ := ihr (k + 1) hr
          refine ⟨⟨k, s, d, bit⟩ :: L, rfl, ?_⟩
          simp [r15APRSorted, hge', hL]

/-! ## Native merge facts -/

theorem r15APRMerge_nil_right : ∀ A : List r15APRRec, r15APRMerge A [] = some A
  | [] => rfl
  | _ :: _ => rfl

theorem r15APRMerge_lt (a b : r15APRRec) (A B : List r15APRRec) (h : a.key < b.key) :
    r15APRMerge (a :: A) (b :: B) = (r15APRMerge A (b :: B)).map (a :: ·) := by
  show r15APRMergeAux a A (r15APRMerge A) (b :: B) = _
  simp [r15APRMergeAux, h]

theorem r15APRMerge_gt (a b : r15APRRec) (A B : List r15APRRec) (h : b.key < a.key) :
    r15APRMerge (a :: A) (b :: B) = (r15APRMerge (a :: A) B).map (b :: ·) := by
  have h1 : ¬ a.key < b.key := by omega
  have h2 : ¬ a.key = b.key := by omega
  show r15APRMergeAux a A (r15APRMerge A) (b :: B) =
    (r15APRMergeAux a A (r15APRMerge A) B).map (b :: ·)
  simp [r15APRMergeAux, h1, h2]

theorem r15APRMerge_same (a : r15APRRec) (A B : List r15APRRec) :
    r15APRMerge (a :: A) (a :: B) = (r15APRMerge A B).map (a :: ·) := by
  show r15APRMergeAux a A (r15APRMerge A) (a :: B) = _
  simp [r15APRMergeAux]

/-- A conflicting record at an equal key refuses the whole merge. -/
theorem r15APRMerge_conflict (a b : r15APRRec) (A B : List r15APRRec)
    (hk : a.key = b.key) (hab : a ≠ b) : r15APRMerge (a :: A) (b :: B) = none := by
  have h1 : ¬ a.key < b.key := by omega
  show r15APRMergeAux a A (r15APRMerge A) (b :: B) = none
  simp [r15APRMergeAux, hk, hab]

/-- Left head below every key on the right. -/
theorem r15APRMerge_consL (a : r15APRRec) (A : List r15APRRec) :
    ∀ B : List r15APRRec, (∀ y ∈ B, a.key < y.key) →
      r15APRMerge (a :: A) B = (r15APRMerge A B).map (a :: ·)
  | [], _ => by simp [r15APRMerge_nil_right]
  | b :: B, h => r15APRMerge_lt a b A B (h b (List.mem_cons_self ..))

/-- Right head below every key on the left. -/
theorem r15APRMerge_consR (b : r15APRRec) (B : List r15APRRec) :
    ∀ A : List r15APRRec, (∀ x ∈ A, b.key < x.key) →
      r15APRMerge A (b :: B) = (r15APRMerge A B).map (b :: ·)
  | [], _ => rfl
  | a :: A, h => r15APRMerge_gt a b A B (h a (List.mem_cons_self ..))

/-! ## Counted runs: comparison, numerals, contents (all input trees) -/

theorem r15APRIsNum_run (Q : List Tree.FO) (H : r15APRHyp Q) (t : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [t] r15APRIsNumF (gtBool (r15APRIsNumT t)) k N ∧
      N ≤ 1000 * Tree.size t := by
  induction t with
  | leaf => exact r15APRLe (garCVL rfl (.stem .leaf)) (by r15apr_bound)
  | fork _ _ _ _ => exact r15APRLe (garCVF rfl .leaf) (by r15apr_bound)
  | stem u ih =>
    obtain ⟨k, N, hr, hN⟩ := ih
    exact r15APRLe (garCVS rfl (.call (.var rfl) H.isNum hr)) (by r15apr_bound)

/-- Comparison on all trees, bounded by EITHER argument's size. -/
theorem r15APRCmp_run (Q : List Tree.FO) (H : r15APRHyp Q) : ∀ a b : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork a b] r15APRCmpF (r15APRCmpT a b) k N ∧
      N ≤ 2000 * Tree.size a ∧ N ≤ 2000 * Tree.size b
  | .leaf, .leaf =>
    r15APRLe2 (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf))))
      (by r15apr_bound) (by r15apr_bound)
  | .leaf, .stem _ =>
    r15APRLe2 (garCVF rfl (garCVL rfl (garCVS rfl .leaf))) (by r15apr_bound) (by r15apr_bound)
  | .leaf, .fork _ _ =>
    r15APRLe2 (garCVF rfl (garCVL rfl (garCVF rfl (.fork .leaf .leaf))))
      (by r15apr_bound) (by r15apr_bound)
  | .stem _, .leaf =>
    r15APRLe2 (garCVF rfl (garCVS rfl (garCVL rfl (.stem (.stem .leaf)))))
      (by r15apr_bound) (by r15apr_bound)
  | .stem a, .stem b => by
    obtain ⟨k, N, hr, h1, h2⟩ := r15APRCmp_run Q H a b
    exact r15APRLe2 (garCVF rfl (garCVS rfl (garCVS rfl
      (.call (.fork (.var rfl) (.var rfl)) H.cmp hr)))) (by r15apr_bound) (by r15apr_bound)
  | .stem _, .fork _ _ =>
    r15APRLe2 (garCVF rfl (garCVS rfl (garCVF rfl (.fork .leaf .leaf))))
      (by r15apr_bound) (by r15apr_bound)
  | .fork _ _, b => by
    cases b <;> exact r15APRLe2 (garCVF rfl (garCVF rfl (.fork .leaf .leaf)))
      (by r15apr_bound) (by r15apr_bound)

theorem r15APRContentOk_run (Q : List Tree.FO) (H : r15APRHyp Q) (c : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [c] r15APRContentOkF (gtBool (r15APRContentOkT c)) k N ∧
      N ≤ 3000 * Tree.size c := by
  cases c with
  | leaf => exact r15APRLe (garCVL rfl .leaf) (by r15apr_bound)
  | stem _ => exact r15APRLe (garCVS rfl .leaf) (by r15apr_bound)
  | fork sT sub =>
    cases sub with
    | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
    | fork dT bitT =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APRIsNum_run Q H sT
      cases hs : r15APRIsNumT sT with
      | false =>
        rw [hs] at h1
        have hv : r15APRContentOkT (.fork sT (.fork dT bitT)) = false := by
          simp [r15APRContentOkT, hs]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCCL h1 H.isNum (.var rfl) .leaf)))
          (by r15apr_bound)
      | true =>
        rw [hs] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := r15APRIsNum_run Q H dT
        cases hd : r15APRIsNumT dT with
        | false =>
          rw [hd] at h2
          have hv : r15APRContentOkT (.fork sT (.fork dT bitT)) = false := by
            simp [r15APRContentOkT, hs, hd]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
            (garCCL h2 H.isNum (.var rfl) .leaf)))) (by r15apr_bound)
        | true =>
          rw [hd] at h2
          cases bitT with
          | leaf =>
            have hv : r15APRContentOkT (.fork sT (.fork dT .leaf)) = true := by
              simp [r15APRContentOkT, hs, hd, r15APRBoolOkT]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
              (garCCS h2 H.isNum (.var rfl) (garCVL rfl (.stem .leaf)))))) (by r15apr_bound)
          | fork x y =>
            have hv : r15APRContentOkT (.fork sT (.fork dT (.fork x y))) = false := by
              simp [r15APRContentOkT, hs, hd, r15APRBoolOkT]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
              (garCCS h2 H.isNum (.var rfl) (garCVF rfl .leaf))))) (by r15apr_bound)
          | stem w =>
            cases w with
            | leaf =>
              have hv : r15APRContentOkT (.fork sT (.fork dT (.stem .leaf))) = true := by
                simp [r15APRContentOkT, hs, hd, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
                (garCCS h2 H.isNum (.var rfl) (garCVS rfl (garCVL rfl (.stem .leaf)))))))
                (by r15apr_bound)
            | stem x =>
              have hv : r15APRContentOkT (.fork sT (.fork dT (.stem (.stem x)))) = false := by
                simp [r15APRContentOkT, hs, hd, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
                (garCCS h2 H.isNum (.var rfl) (garCVS rfl (garCVS rfl .leaf))))))
                (by r15apr_bound)
            | fork x y =>
              have hv : r15APRContentOkT (.fork sT (.fork dT (.stem (.fork x y)))) = false := by
                simp [r15APRContentOkT, hs, hd, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
                (garCCS h2 H.isNum (.var rfl) (garCVS rfl (garCVF rfl .leaf))))))
                (by r15apr_bound)

/-! ## Payload validation on ALL trees -/

theorem r15APRValid_run (Q : List Tree.FO) (H : r15APRHyp Q) : ∀ (R lo : Tree),
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork lo R] r15APRValidF (gtBool (r15APRValidT lo R)) k N ∧
      N ≤ 7000 * Tree.size R := by
  intro R
  induction R with
  | leaf => intro lo; exact r15APRLe (garCVF rfl (garCVL rfl (.stem .leaf))) (by r15apr_bound)
  | stem u _ => intro lo; exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
  | fork r rest _ ihr =>
    intro lo
    cases r with
    | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15apr_bound)
    | stem w => exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
    | fork kT c =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APRIsNum_run Q H kT
      cases hn : r15APRIsNumT kT with
      | false =>
        rw [hn] at h1
        have hv : r15APRValidT lo (.fork (.fork kT c) rest) = false := by
          simp [r15APRValidT, hn]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 H.isNum (.var rfl) .leaf)))) (by r15apr_bound)
      | true =>
        rw [hn] at h1
        obtain ⟨k2, N2, h2, hN2, _⟩ := r15APRCmp_run Q H kT lo
        cases hc : r15APRCmpT kT lo with
        | leaf =>
          rw [hc] at h2
          have hv : r15APRValidT lo (.fork (.fork kT c) rest) = false := by
            simp [r15APRValidT, hn, hc]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.isNum (.var rfl)
              (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
        | fork x y =>
          rw [hc] at h2
          have hv : r15APRValidT lo (.fork (.fork kT c) rest) = false := by
            simp [r15APRValidT, hn, hc]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.isNum (.var rfl)
              (garCCF h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
        | stem u =>
          rw [hc] at h2
          obtain ⟨k3, N3, h3, hN3⟩ := r15APRContentOk_run Q H c
          cases hk : r15APRContentOkT c with
          | false =>
            rw [hk] at h3
            have hv : r15APRValidT lo (.fork (.fork kT c) rest) = false := by
              simp [r15APRValidT, hn, hc, hk]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 H.isNum (.var rfl)
                (garCCS h2 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCL h3 H.contentOk (.var rfl) .leaf)))))) (by r15apr_bound)
          | true =>
            rw [hk] at h3
            obtain ⟨k4, N4, h4, hN4⟩ := ihr (.stem kT)
            have hv : r15APRValidT lo (.fork (.fork kT c) rest) =
                r15APRValidT (.stem kT) rest := by
              simp [r15APRValidT, hn, hc, hk]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 H.isNum (.var rfl)
                (garCCS h2 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCS h3 H.contentOk (.var rfl)
                    (.call (.fork (.stem (.var rfl)) (.var rfl)) H.valid h4)))))))
              (by r15apr_bound)

/-! ## Merge on canonical record lists -/

/-- One counted run of F8 computes the native conflict-aware merge, for ALL
canonical record lists (sortedness is not needed for the run itself). -/
theorem r15APRMerge_run (Q : List Tree.FO) (H : r15APRHyp Q) :
    ∀ (A B : List r15APRRec), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRList A) (r15APRList B)] r15APRMergeF (r15APROpt (r15APRMerge A B)) k N ∧
      N ≤ 10000 * (Tree.size (r15APRList A) + Tree.size (r15APRList B)) := by
  intro A
  induction A with
  | nil =>
    intro B
    have hp := r15APRSize_pos (r15APRList B)
    exact r15APRLe (garCVF rfl (garCVL rfl (.stem (.var rfl)))) (by r15apr_bound)
  | cons a A ihA =>
    intro B
    induction B with
    | nil =>
      have e : r15APRMerge (a :: A) [] = some (a :: A) := rfl
      rw [e]
      have hp := r15APRSize_pos (r15APRList A)
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl)))))
        (by r15apr_bound)
    | cons b B ihB =>
      obtain ⟨k1, N1, h1, hN1a, hN1b⟩ := r15APRCmp_run Q H (Tree.num a.key) (Tree.num b.key)
      have hpa := r15APRSize_pos (r15APRContent a)
      have hpb := r15APRSize_pos (r15APRContent b)
      have hpA := r15APRSize_pos (r15APRList A)
      have hpB := r15APRSize_pos (r15APRList B)
      rcases Nat.lt_trichotomy a.key b.key with hlt | heq | hgt
      · -- left head first
        rw [r15APRCmpT_lt _ _ hlt] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := ihA (b :: B)
        rw [r15APRMerge_lt a b A B hlt]
        cases hm : r15APRMerge A (b :: B) with
        | none =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf)))))))
            (by r15apr_bound)
        | some R =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
                (.stem (.fork (.var rfl) (.var rfl))))))))))
            (by r15apr_bound)
      · -- equal keys: one copy of an identical record, otherwise conflict
        have hc : r15APRCmpT (Tree.num a.key) (Tree.num b.key) = .stem .leaf := by
          rw [heq]; exact r15APRCmpT_eq b.key
        rw [hc] at h1
        obtain ⟨k3, N3, h3, hN3, _⟩ := r15APREq_run Q (r15APRContent a) (r15APRContent b)
        by_cases hab : a = b
        · have hd : decide (r15APRContent a = r15APRContent b) = true :=
            decide_eq_true (by rw [hab])
          rw [hd] at h3
          obtain ⟨k2, N2, h2, hN2⟩ := ihA B
          have e : r15APRMerge (a :: A) (b :: B) = (r15APRMerge A B).map (a :: ·) := by
            rw [← hab]; exact r15APRMerge_same a A B
          rw [e]
          cases hm : r15APRMerge A B with
          | none =>
            rw [hm] at h2
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
                (garCVL rfl
                  (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                    (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf)))))))))
              (by r15apr_bound)
          | some R =>
            rw [hm] at h2
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
                (garCVL rfl
                  (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                    (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
                      (.stem (.fork (.var rfl) (.var rfl))))))))))))
              (by r15apr_bound)
        · have hne : r15APRContent a ≠ r15APRContent b := by
            intro hcab
            apply hab
            apply r15APRCode_inj
            show Tree.fork (Tree.num a.key) (r15APRContent a) =
              Tree.fork (Tree.num b.key) (r15APRContent b)
            rw [heq, hcab]
          rw [decide_eq_false hne] at h3
          rw [r15APRMerge_conflict a b A B heq hab]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCVL rfl
                (garCCL h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf))))))))
            (by r15apr_bound)
      · -- right head first
        rw [r15APRCmpT_gt _ _ hgt] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := ihB
        rw [r15APRMerge_gt a b A B hgt]
        cases hm : r15APRMerge (a :: A) B with
        | none =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCVS rfl
                (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf))))))))
            (by r15apr_bound)
        | some R =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCVS rfl
                (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
                  (.stem (.fork (.var rfl) (.var rfl)))))))))))
            (by r15apr_bound)

/-! ## Sender -/

/-- F9 on any trees: it reads only the sender's own state and the destination. -/
theorem r15APRSend_run (Q : List Tree.FO) (uT RT dT : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork uT RT) dT] r15APRSendF
      (.fork (.fork uT dT) RT) k N ∧ N ≤ 2000 :=
  r15APRLe (garCVF rfl (garCVF rfl (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)))) (by omega)

theorem r15APRSend_state (Q : List Tree.FO) (u dest : Nat) (R : List r15APRRec) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (r15APRState u R) (Tree.num dest)] r15APRSendF
      (r15APRMsg u dest R) k N ∧ N ≤ 2000 :=
  r15APRSend_run Q (Tree.num u) (r15APRList R) (Tree.num dest)

/-! ## Receiver: every message tree -/

/-- The receiver's returned tree after an addressed, valid payload `L`. -/
def r15APRRecvOut (v : Nat) (Rv : List r15APRRec) : Option (List r15APRRec) → Tree
  | some R' => .fork (Tree.num 1) (r15APRState v R')
  | none => .fork (Tree.num 3) (r15APRState v Rv)

/-- Not addressed to `v` (or malformed header): status 0 and the ENTIRE old state. -/
theorem r15APRRecv_unaddressed (Q : List Tree.FO) (v : Nat) (Rv : List r15APRRec)
    (msg : Tree) (hm : ∀ uT Ru, msg ≠ .fork (.fork uT (Tree.num v)) Ru) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) msg] r15APRRecvF
      (.fork .leaf (r15APRState v Rv)) k N ∧ N ≤ 3000 * (v + 1) + 5000 := by
  cases msg with
  | leaf =>
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.fork .leaf (.var rfl))))) (by omega)
  | stem x =>
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl (.fork .leaf (.var rfl))))) (by omega)
  | fork hdr Ru =>
    cases hdr with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (.fork .leaf (.var rfl))))))
        (by omega)
    | stem y =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (.fork .leaf (.var rfl))))))
        (by omega)
    | fork uT dT =>
      obtain ⟨k1, N1, h1, _, hN1⟩ := r15APREq_run Q dT (Tree.num v)
      have hne : dT ≠ Tree.num v := fun h => hm uT Ru (by rw [h])
      rw [decide_eq_false hne] at h1
      have hs := r15APRSize_num v
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCL h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) (.fork .leaf (.var rfl)))))))
        (by rw [hs] at hN1; omega)

/-- Addressed, payload rejected by the executed validator: status 2, old state. -/
theorem r15APRRecv_rejected (Q : List Tree.FO) (H : r15APRHyp Q) (v : Nat)
    (Rv : List r15APRRec) (uT Ru : Tree) (hr : r15APRValidT .leaf Ru = false) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRState v Rv) (.fork (.fork uT (Tree.num v)) Ru)] r15APRRecvF
      (.fork (Tree.num 2) (r15APRState v Rv)) k N ∧
      N ≤ 3000 * (v + 1) + 7000 * Tree.size Ru + 5000 := by
  obtain ⟨k1, N1, h1, _, hN1⟩ := r15APREq_run Q (Tree.num v) (Tree.num v)
  rw [decide_eq_true rfl] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRValid_run Q H Ru .leaf
  rw [hr] at h2
  have hs := r15APRSize_num v
  exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
      (garCCL h2 H.valid (.fork .leaf (.var rfl)) (.fork (.stem (.stem .leaf)) (.var rfl))))))))
    (by rw [hs] at hN1; omega)

/-- Addressed, canonical sorted payload: executed merge; status 1 with the
new full state, or status 3 (conflict) with the old state. -/
theorem r15APRRecv_accepted (Q : List Tree.FO) (H : r15APRHyp Q) (v : Nat)
    (Rv : List r15APRRec) (uT : Tree) (L : List r15APRRec) (hL : r15APRSorted 0 L = true) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRState v Rv) (.fork (.fork uT (Tree.num v)) (r15APRList L))] r15APRRecvF
      (r15APRRecvOut v Rv (r15APRMerge Rv L)) k N ∧
      N ≤ 3000 * (v + 1) + 17000 * Tree.size (r15APRList L) +
        10000 * Tree.size (r15APRList Rv) + 5000 := by
  obtain ⟨k1, N1, h1, _, hN1⟩ := r15APREq_run Q (Tree.num v) (Tree.num v)
  rw [decide_eq_true rfl] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRValid_run Q H (r15APRList L) .leaf
  have hv : r15APRValidT .leaf (r15APRList L) = true := (r15APRValidT_list L 0).trans hL
  rw [hv] at h2
  obtain ⟨k3, N3, h3, hN3⟩ := r15APRMerge_run Q H Rv L
  have hs := r15APRSize_num v
  cases hm : r15APRMerge Rv L with
  | none =>
    rw [hm] at h3
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
        (garCCS h2 H.valid (.fork .leaf (.var rfl))
          (garCCL h3 H.merge (.fork (.var rfl) (.var rfl))
            (.fork (.stem (.stem (.stem .leaf))) (.var rfl)))))))))
      (by rw [hs] at hN1; omega)
  | some R' =>
    rw [hm] at h3
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
        (garCCS h2 H.valid (.fork .leaf (.var rfl))
          (garCCS h3 H.merge (.fork (.var rfl) (.var rfl))
            (.fork (.stem .leaf) (.fork (.var rfl) (.var rfl))))))))))
      (by rw [hs] at hN1; omega)

theorem r15APRSize_le_payload (uT dT Ru : Tree) :
    Tree.size Ru ≤ Tree.size (.fork (.fork uT dT) Ru) := by
  show Tree.size Ru ≤ Tree.size uT + Tree.size dT + 1 + Tree.size Ru + 1
  omega

theorem r15APRArith_rej {N a r s t : Nat} (h : N ≤ a + 7000 * r + 5000) (hr : r ≤ s) :
    N ≤ a + 17000 * s + 10000 * t + 5000 := by
  omega

/-- **Receiver outcome on EVERY message tree.** One counted run, bounded in the
message's and the own list's serialized sizes, and exactly one of: not
addressed (old state); addressed but rejected payload (old state); addressed
canonical sorted payload, merged or refused as a conflict. -/
theorem r15APRRecv_cases (Q : List Tree.FO) (H : r15APRHyp Q) (v : Nat)
    (Rv : List r15APRRec) (msg : Tree) :
    ∃ k N out, Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) msg] r15APRRecvF out k N ∧
      N ≤ 3000 * (v + 1) + 17000 * Tree.size msg + 10000 * Tree.size (r15APRList Rv) + 5000 ∧
      ((out = .fork .leaf (r15APRState v Rv) ∧
          ∀ uT Ru, msg ≠ .fork (.fork uT (Tree.num v)) Ru) ∨
        (∃ uT Ru, msg = .fork (.fork uT (Tree.num v)) Ru ∧ r15APRValidT .leaf Ru = false ∧
          out = .fork (Tree.num 2) (r15APRState v Rv)) ∨
        (∃ uT L, msg = .fork (.fork uT (Tree.num v)) (r15APRList L) ∧
          r15APRSorted 0 L = true ∧ out = r15APRRecvOut v Rv (r15APRMerge Rv L))) := by
  by_cases hm : ∃ uT Ru, msg = .fork (.fork uT (Tree.num v)) Ru
  · obtain ⟨uT, Ru, rfl⟩ := hm
    cases hr : r15APRValidT .leaf Ru with
    | false =>
      obtain ⟨k, N, h, hN⟩ := r15APRRecv_rejected Q H v Rv uT Ru hr
      exact ⟨k, N, _, h, r15APRArith_rej hN (r15APRSize_le_payload uT (Tree.num v) Ru),
        Or.inr (Or.inl ⟨uT, Ru, rfl, hr, rfl⟩)⟩
    | true =>
      obtain ⟨L, rfl, hL⟩ := r15APRValidT_decode Ru 0 hr
      obtain ⟨k, N, h, hN⟩ := r15APRRecv_accepted Q H v Rv uT L hL
      exact ⟨k, N, _, h, by simp only [Tree.size] at *; omega,
        Or.inr (Or.inr ⟨uT, L, rfl, hL, rfl⟩)⟩
  · have hm' : ∀ uT Ru, msg ≠ .fork (.fork uT (Tree.num v)) Ru :=
      fun uT Ru h => hm ⟨uT, Ru, h⟩
    obtain ⟨k, N, h, hN⟩ := r15APRRecv_unaddressed Q v Rv msg hm'
    exact ⟨k, N, _, h, by omega, Or.inl ⟨rfl, hm'⟩⟩

/-! ## Held-record lists generated from one record function -/

/-- Records `f k` for `lo ≤ k < lo + c` with `p k`, in increasing key order. -/
def r15APRHeld (f : Nat → r15APRRec) (p : Nat → Bool) : Nat → Nat → List r15APRRec
  | _, 0 => []
  | lo, c + 1 => if p lo then f lo :: r15APRHeld f p (lo + 1) c else r15APRHeld f p (lo + 1) c

theorem r15APRHeld_sound (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (p : Nat → Bool) :
    ∀ (c lo : Nat) (r : r15APRRec), r ∈ r15APRHeld f p lo c →
      p r.key = true ∧ r = f r.key ∧ lo ≤ r.key ∧ r.key < lo + c
  | 0, lo, r, h => by simp [r15APRHeld] at h
  | c + 1, lo, r, h => by
    have ih := r15APRHeld_sound f hf p c (lo + 1) r
    cases hp : p lo with
    | false =>
      simp [r15APRHeld, hp] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      exact ⟨h1, h2, by omega, by omega⟩
    | true =>
      simp [r15APRHeld, hp] at h
      rcases h with h | h
      · subst h
        rw [hf]
        exact ⟨hp, rfl, by omega, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih h
        exact ⟨h1, h2, by omega, by omega⟩

theorem r15APRHeld_complete (f : Nat → r15APRRec) (p : Nat → Bool) :
    ∀ (c lo k : Nat), lo ≤ k → k < lo + c → p k = true → f k ∈ r15APRHeld f p lo c
  | 0, _, _, h1, h2, _ => absurd h2 (by omega)
  | c + 1, lo, k, h1, h2, hk => by
    by_cases hkl : k = lo
    · subst hkl
      simp [r15APRHeld, hk]
    · have hm := r15APRHeld_complete f p c (lo + 1) k (by omega) (by omega) hk
      cases hp : p lo <;> simp [r15APRHeld, hp, hm]

theorem r15APRHeld_sorted (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (p : Nat → Bool) :
    ∀ (c lo lo' : Nat), lo' ≤ lo → r15APRSorted lo' (r15APRHeld f p lo c) = true
  | 0, _, _, _ => rfl
  | c + 1, lo, lo', h => by
    cases hp : p lo with
    | false =>
      simpa [r15APRHeld, hp] using r15APRHeld_sorted f hf p c (lo + 1) lo' (by omega)
    | true =>
      have ih := r15APRHeld_sorted f hf p c (lo + 1) (lo + 1) (Nat.le_refl _)
      simp [r15APRHeld, hp, r15APRSorted, hf, ih, h]

theorem r15APRHeld_length (f : Nat → r15APRRec) (p : Nat → Bool) :
    ∀ (c lo : Nat), (r15APRHeld f p lo c).length ≤ c
  | 0, _ => Nat.le_refl _
  | c + 1, lo => by
    have ih := r15APRHeld_length f p c (lo + 1)
    cases hp : p lo <;> simp [r15APRHeld, hp] <;> omega

theorem r15APRHeld_congr (f : Nat → r15APRRec) {p p' : Nat → Bool} (h : ∀ k, p k = p' k)
    (lo c : Nat) : r15APRHeld f p lo c = r15APRHeld f p' lo c := by
  rw [funext h]

/-- **Merge of two held lists from one record function**: never a conflict,
and exactly the held list of the disjunction (union without duplicates). -/
theorem r15APRMerge_held (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (p q : Nat → Bool) :
    ∀ (c lo : Nat), r15APRMerge (r15APRHeld f p lo c) (r15APRHeld f q lo c) =
      some (r15APRHeld f (fun k => p k || q k) lo c)
  | 0, _ => rfl
  | c + 1, lo => by
    have ih := r15APRMerge_held f hf p q c (lo + 1)
    have kp : ∀ x ∈ r15APRHeld f p (lo + 1) c, (f lo).key < x.key := by
      intro x hx
      have := (r15APRHeld_sound f hf p c (lo + 1) x hx).2.2.1
      rw [hf]; omega
    have kq : ∀ x ∈ r15APRHeld f q (lo + 1) c, (f lo).key < x.key := by
      intro x hx
      have := (r15APRHeld_sound f hf q c (lo + 1) x hx).2.2.1
      rw [hf]; omega
    cases hp : p lo <;> cases hq : q lo
    · have e1 : r15APRHeld f p lo (c + 1) = r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      have e2 : r15APRHeld f q lo (c + 1) = r15APRHeld f q (lo + 1) c := by
        simp [r15APRHeld, hq]
      have e3 : r15APRHeld f (fun k => p k || q k) lo (c + 1) =
          r15APRHeld f (fun k => p k || q k) (lo + 1) c := by
        simp [r15APRHeld, hp, hq]
      rw [e1, e2, e3, ih]
    · have e1 : r15APRHeld f p lo (c + 1) = r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      have e2 : r15APRHeld f q lo (c + 1) = f lo :: r15APRHeld f q (lo + 1) c := by
        simp [r15APRHeld, hq]
      have e3 : r15APRHeld f (fun k => p k || q k) lo (c + 1) =
          f lo :: r15APRHeld f (fun k => p k || q k) (lo + 1) c := by
        simp [r15APRHeld, hp, hq]
      rw [e1, e2, e3, r15APRMerge_consR (f lo) _ _ kp, ih] <;> rfl
    · have e1 : r15APRHeld f p lo (c + 1) = f lo :: r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      have e2 : r15APRHeld f q lo (c + 1) = r15APRHeld f q (lo + 1) c := by
        simp [r15APRHeld, hq]
      have e3 : r15APRHeld f (fun k => p k || q k) lo (c + 1) =
          f lo :: r15APRHeld f (fun k => p k || q k) (lo + 1) c := by
        simp [r15APRHeld, hp, hq]
      rw [e1, e2, e3, r15APRMerge_consL (f lo) _ _ kq, ih] <;> rfl
    · have e1 : r15APRHeld f p lo (c + 1) = f lo :: r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      have e2 : r15APRHeld f q lo (c + 1) = f lo :: r15APRHeld f q (lo + 1) c := by
        simp [r15APRHeld, hq]
      have e3 : r15APRHeld f (fun k => p k || q k) lo (c + 1) =
          f lo :: r15APRHeld f (fun k => p k || q k) (lo + 1) c := by
        simp [r15APRHeld, hp, hq]
      rw [e1, e2, e3, r15APRMerge_same, ih] <;> rfl

/-- Dropping records never increases the serialized size. -/
theorem r15APRHeld_size_le (f : Nat → r15APRRec) (p : Nat → Bool) :
    ∀ (c lo : Nat), Tree.size (r15APRList (r15APRHeld f p lo c)) ≤
      Tree.size (r15APRList (r15APRHeld f (fun _ => true) lo c))
  | 0, _ => Nat.le_refl _
  | c + 1, lo => by
    have ih := r15APRHeld_size_le f p c (lo + 1)
    have e' : r15APRHeld f (fun _ => true) lo (c + 1) =
        f lo :: r15APRHeld f (fun _ => true) (lo + 1) c := by simp [r15APRHeld]
    rw [e']
    cases hp : p lo with
    | false =>
      have e : r15APRHeld f p lo (c + 1) = r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      rw [e]
      show _ ≤ Tree.size (r15APRCode (f lo)) +
        Tree.size (r15APRList (r15APRHeld f (fun _ => true) (lo + 1) c)) + 1
      omega
    | true =>
      have e : r15APRHeld f p lo (c + 1) = f lo :: r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      rw [e]
      show Tree.size (r15APRCode (f lo)) + Tree.size (r15APRList (r15APRHeld f p (lo + 1) c)) + 1 ≤
        Tree.size (r15APRCode (f lo)) +
          Tree.size (r15APRList (r15APRHeld f (fun _ => true) (lo + 1) c)) + 1
      omega

/-- Size of the full list when every record below `B` costs at most `W - 1`. -/
theorem r15APRHeld_full_size (f : Nat → r15APRRec) (B W : Nat)
    (hW : ∀ k, k < B → Tree.size (r15APRCode (f k)) + 1 ≤ W) :
    ∀ (c lo : Nat), lo + c ≤ B →
      Tree.size (r15APRList (r15APRHeld f (fun _ => true) lo c)) ≤ 1 + c * W
  | 0, lo, _ => by
    show 1 ≤ 1 + 0 * W
    omega
  | c + 1, lo, hB => by
    have ih := r15APRHeld_full_size f B W hW c (lo + 1) (by omega)
    have h1 := hW lo (by omega)
    have hm : (c + 1) * W = c * W + W := Nat.succ_mul c W
    have e : r15APRHeld f (fun _ => true) lo (c + 1) =
        f lo :: r15APRHeld f (fun _ => true) (lo + 1) c := by simp [r15APRHeld]
    rw [e]
    show Tree.size (r15APRCode (f lo)) +
      Tree.size (r15APRList (r15APRHeld f (fun _ => true) (lo + 1) c)) + 1 ≤ 1 + (c + 1) * W
    omega

/-! ## Executed per-peer fold over delivered messages -/

/-- One receive followed by the rest of the fold. -/
theorem r15APRRecvAll_cons (Q : List Tree.FO) (H : r15APRHyp Q)
    {st msg rest status st' stF : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork st msg] r15APRRecvF (.fork status st') k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork st' rest] r15APRRecvAllF stF k2 N2) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork st (.fork msg rest)] r15APRRecvAllF stF k N ∧
      N ≤ N1 + N2 + 3000 :=
  r15APRLe (garCVF rfl (garCVF rfl
    (garCCF h1 H.recv (.fork (.var rfl) (.var rfl))
      (.call (.fork (.var rfl) (.var rfl)) H.recvAll h2))))
    (by omega)

theorem r15APRSize_msg_gt (u d : Nat) (R : List r15APRRec) :
    Tree.size (r15APRList R) + 1 ≤ Tree.size (r15APRMsg u d R) := by
  rw [r15APRSize_msg]
  omega

theorem r15APRArith_foldStep {N1 a sq sp S X msz : Nat}
    (h1 : N1 ≤ a + 17000 * sq + 10000 * sp + 5000) (hS : sp ≤ S)
    (hX : a + 10000 * S + 8000 ≤ X) (hq : sq + 1 ≤ msz) :
    N1 + 3000 ≤ X + 17000 * msz := by
  omega

theorem r15APRArith_foldEnd {N N1 N2 P X msz r : Nat} (hN : N ≤ N1 + N2 + 3000)
    (hA : N1 + 3000 ≤ X + 17000 * msz) (h2 : N2 ≤ P + 17000 * r) :
    N ≤ P + X + 17000 * (msz + r + 1) := by
  have e : 17000 * (msz + r + 1) = 17000 * msz + 17000 * r + 17000 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [e]
  calc N ≤ N1 + N2 + 3000 := hN
    _ = (N1 + 3000) + N2 := Nat.add_right_comm N1 N2 3000
    _ ≤ (X + 17000 * msz) + (P + 17000 * r) := Nat.add_le_add hA h2
    _ = (X + P) + (17000 * msz + 17000 * r) := Nat.add_add_add_comm _ _ _ _
    _ = P + X + (17000 * msz + 17000 * r) := by rw [Nat.add_comm X P]
    _ ≤ P + X + (17000 * msz + 17000 * r + 17000) :=
      Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem r15APRArith_fold {N N1 N2 L X a sq sp S msz r : Nat}
    (hN : N ≤ N1 + N2 + 3000)
    (h1 : N1 ≤ a + 17000 * sq + 10000 * sp + 5000) (hS : sp ≤ S)
    (hX : a + 10000 * S + 8000 ≤ X)
    (h2 : N2 ≤ (L + 1) * X + 17000 * r)
    (hq : sq + 1 ≤ msz) :
    N ≤ (L + 1 + 1) * X + 17000 * (msz + r + 1) := by
  have hm : (L + 1 + 1) * X = (L + 1) * X + X := Nat.succ_mul (L + 1) X
  rw [hm]
  exact r15APRArith_foldEnd hN (r15APRArith_foldStep h1 hS hX hq) h2

/-- **One executed peer round on held lists.** Starting from the canonical state
holding `p`, F11 receives, in order, the actual messages from senders `ws`
(each carrying its sender's held list for `q w`) and returns the canonical state
holding `p k || ∃ w ∈ ws, q w k`. Each step is the executed receiver: address
check, payload validation and merge. One counted run; `X` is any per-message
allowance covering the receiver's own-state and address terms. -/
theorem r15APRRecvAll_held (Q : List Tree.FO) (H : r15APRHyp Q) (f : Nat → r15APRRec)
    (hf : ∀ k, (f k).key = k) (v c : Nat) (q : Nat → Nat → Bool) (X : Nat)
    (hX : 3000 * (v + 1) +
      10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X) :
    ∀ (ws : List Nat) (p p' : Nat → Bool),
      (∀ k, p' k = (p k || ws.any (fun w => q w k))) →
      ∃ k N, Tree.gcRunC (garProg ++ Q)
        [.fork (r15APRState v (r15APRHeld f p 0 c))
          (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c))))]
        r15APRRecvAllF (r15APRState v (r15APRHeld f p' 0 c)) k N ∧
        N ≤ (ws.length + 1) * X +
          17000 * Tree.size (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c))))
  | [], p, p', hp' => by
    have e : r15APRHeld f p' 0 c = r15APRHeld f p 0 c :=
      r15APRHeld_congr f (fun k => by rw [hp' k]; simp) 0 c
    rw [e]
    exact r15APRLe (garCVF rfl (garCVL rfl (.var rfl)))
      (by simp only [List.length_nil, List.map_nil, r15APRTList, Tree.size, Nat.zero_add,
        Nat.one_mul]; omega)
  | w :: ws, p, p', hp' => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRecv_accepted Q H v (r15APRHeld f p 0 c) (Tree.num w)
      (r15APRHeld f (q w) 0 c) (r15APRHeld_sorted f hf (q w) c 0 0 (Nat.le_refl _))
    rw [r15APRMerge_held f hf p (q w) c 0] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRRecvAll_held Q H f hf v c q X hX ws
      (fun k => p k || q w k) p' (fun k => by rw [hp' k]; simp [List.any_cons, Bool.or_assoc])
    obtain ⟨k, N, h, hN⟩ := r15APRRecvAll_cons Q H h1 h2
    exact ⟨k, N, h, r15APRArith_fold hN hN1 (r15APRHeld_size_le f p c 0) hX hN2
      (r15APRSize_msg_gt w v (r15APRHeld f (q w) 0 c))⟩

/-! ## Compiled trees: exact EvalC runs (weight + 18) -/

theorem r15APRSender_evalC (u dest : Nat) (R : List r15APRRec) :
    ∃ N, Tree.EvalC r15APRSender (.fork (r15APRState u R) (Tree.num dest))
      (r15APRMsg u dest R) (N + 18) ∧ N ≤ 2000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRSend_state r15APRQ u dest R
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.send h, hN⟩

theorem r15APRReceiver_evalC (v : Nat) (Rv : List r15APRRec) (msg : Tree) :
    ∃ N out, Tree.EvalC r15APRReceiver (.fork (r15APRState v Rv) msg) out (N + 18) ∧
      N ≤ 3000 * (v + 1) + 17000 * Tree.size msg + 10000 * Tree.size (r15APRList Rv) + 5000 ∧
      ((out = .fork .leaf (r15APRState v Rv) ∧
          ∀ uT Ru, msg ≠ .fork (.fork uT (Tree.num v)) Ru) ∨
        (∃ uT Ru, msg = .fork (.fork uT (Tree.num v)) Ru ∧ r15APRValidT .leaf Ru = false ∧
          out = .fork (Tree.num 2) (r15APRState v Rv)) ∨
        (∃ uT L, msg = .fork (.fork uT (Tree.num v)) (r15APRList L) ∧
          r15APRSorted 0 L = true ∧ out = r15APRRecvOut v Rv (r15APRMerge Rv L))) := by
  obtain ⟨k, N, out, h, hN, hc⟩ := r15APRRecv_cases r15APRQ r15APRQ_hyp' v Rv msg
  exact ⟨N, out, gcEntry_sim r15APRQ_hyp'.recv h, hN, hc⟩

/-- Every EvalC execution of the receiver on this input is that one. -/
theorem r15APRReceiver_det (v : Nat) (Rv : List r15APRRec) (msg r : Tree) (c : Nat)
    (h : Tree.EvalC r15APRReceiver (.fork (r15APRState v Rv) msg) r c) :
    c ≤ 3000 * (v + 1) + 17000 * Tree.size msg + 10000 * Tree.size (r15APRList Rv) + 5018 := by
  obtain ⟨N, out, h', hN, _⟩ := r15APRReceiver_evalC v Rv msg
  have e := (h.det h').2
  omega

theorem r15APRPeerRound_evalC (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k)
    (v c : Nat) (q : Nat → Nat → Bool) (X : Nat)
    (hX : 3000 * (v + 1) +
      10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X)
    (ws : List Nat) (p p' : Nat → Bool) (hp' : ∀ k, p' k = (p k || ws.any (fun w => q w k))) :
    ∃ N, Tree.EvalC r15APRPeerRound
        (.fork (r15APRState v (r15APRHeld f p 0 c))
          (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c)))))
        (r15APRState v (r15APRHeld f p' 0 c)) (N + 18) ∧
      N ≤ (ws.length + 1) * X +
        17000 * Tree.size (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c)))) := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecvAll_held r15APRQ r15APRQ_hyp' f hf v c q X hX ws p p' hp'
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recvAll h, hN⟩

end Gat
end TreeCalculus
