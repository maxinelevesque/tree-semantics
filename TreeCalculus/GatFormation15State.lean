/-
# Full native-state serialization for paid formation

All four fields, including arbitrary stored code and incoherent native
states, are encoded injectively. Decoding is total and rejects malformed
slot, natural-number and optional-code encodings. No coherence is assumed.

Not proved here: runtime of decoding; the receiver compiler in the next
module separately charges all boundary checks it actually executes.
Uncompiled continuation source; the three predecessor files are unchanged.
-/
import TreeCalculus.GatFormation15Mutual

namespace TreeCalculus
namespace Gat

def r15FormSlotCode : Option Bool → Tree
  | none => .leaf
  | some false => .stem .leaf
  | some true => .stem (.stem .leaf)

def r15FormSlotDecode : Tree → Option (Option Bool)
  | .leaf => some none
  | .stem .leaf => some (some false)
  | .stem (.stem .leaf) => some (some true)
  | _ => none

def r15FormOptionalCode : Option Tree → Tree
  | none => .leaf
  | some t => .stem t

def r15FormOptionalDecode : Tree → Option (Option Tree)
  | .leaf => some none
  | .stem t => some (some t)
  | .fork _ _ => none

def r15FormNatDecode : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (r15FormNatDecode t).map Nat.succ
  | .fork _ _ => none

theorem r15Form_nat_decode_code (n : Nat) :
    r15FormNatDecode (Tree.num n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Tree.num, r15FormNatDecode, ih]

theorem r15Form_nat_decode_sound (t : Tree) (n : Nat)
    (h : r15FormNatDecode t = some n) : Tree.num n = t := by
  induction t generalizing n with
  | leaf => cases h; rfl
  | fork a b => cases h
  | stem t ih =>
    cases ht : r15FormNatDecode t with
    | none => simp [r15FormNatDecode, ht] at h
    | some k =>
      simp only [r15FormNatDecode, ht, Option.map_some, Option.some.injEq] at h
      subst n
      exact congrArg Tree.stem (ih k ht)

def r15FormStateCode (s : r15FormState) : Tree :=
  .fork s.anchor (.fork (r15FormSlotCode s.slot)
    (.fork (Tree.num s.allowance) (r15FormOptionalCode s.code)))

def r15FormStateDecode : Tree → Option r15FormState
  | .fork anchor (.fork slot (.fork allowance code)) => do
      let sl ← r15FormSlotDecode slot
      let n ← r15FormNatDecode allowance
      let c ← r15FormOptionalDecode code
      pure ⟨anchor, sl, n, c⟩
  | _ => none

theorem r15Form_slot_decode_code (slot : Option Bool) :
    r15FormSlotDecode (r15FormSlotCode slot) = some slot := by
  cases slot with
  | none => rfl
  | some b => cases b <;> rfl

theorem r15Form_optional_decode_code (code : Option Tree) :
    r15FormOptionalDecode (r15FormOptionalCode code) = some code := by
  cases code <;> rfl

theorem r15Form_state_decode_code (s : r15FormState) :
    r15FormStateDecode (r15FormStateCode s) = some s := by
  cases s with
  | mk anchor slot allowance code =>
    simp [r15FormStateCode, r15FormStateDecode, r15Form_slot_decode_code,
      r15Form_nat_decode_code, r15Form_optional_decode_code]

theorem r15Form_state_code_injective : Function.Injective r15FormStateCode := by
  intro s t h
  have hh := congrArg r15FormStateDecode h
  simpa only [r15Form_state_decode_code, Option.some.injEq] using hh

theorem r15Form_slot_decode_sound (t : Tree) (slot : Option Bool)
    (h : r15FormSlotDecode t = some slot) : r15FormSlotCode slot = t := by
  rcases t with _ | (_ | (_ | _ | _) | _) | _
  all_goals simp_all [r15FormSlotDecode, r15FormSlotCode]
  all_goals
    subst slot
    rfl

theorem r15Form_optional_decode_sound (t : Tree) (code : Option Tree)
    (h : r15FormOptionalDecode t = some code) : r15FormOptionalCode code = t := by
  cases t <;> simp_all [r15FormOptionalDecode, r15FormOptionalCode]
  all_goals
    subst code
    rfl

theorem r15Form_state_decode_sound (t : Tree) (s : r15FormState)
    (h : r15FormStateDecode t = some s) : r15FormStateCode s = t := by
  rcases t with _ | _ | ⟨a, _ | _ | ⟨sl, _ | _ | ⟨n,c⟩⟩⟩
  all_goals try (simp [r15FormStateDecode] at h)
  cases hs : r15FormSlotDecode sl with
  | none => simp [hs] at h
  | some slot =>
    cases hn : r15FormNatDecode n with
    | none => simp [hs, hn] at h
    | some k =>
      cases hc : r15FormOptionalDecode c with
      | none => simp [hs, hn, hc] at h
      | some code =>
        simp only [hs, hn, hc, Option.bind_some, Option.some.injEq] at h
        subst s
        simp only [r15FormStateCode, r15Form_slot_decode_sound sl slot hs,
          r15Form_nat_decode_sound n k hn, r15Form_optional_decode_sound c code hc]

def r15FormStateValid (t : Tree) : Bool := (r15FormStateDecode t).isSome

theorem r15Form_state_valid_iff (t : Tree) :
    r15FormStateValid t = true ↔ ∃ s, r15FormStateCode s = t := by
  constructor
  · intro h
    cases hd : r15FormStateDecode t with
    | none => simp [r15FormStateValid, hd] at h
    | some s => exact ⟨s, r15Form_state_decode_sound t s hd⟩
  · rintro ⟨s, rfl⟩
    simp [r15FormStateValid, r15Form_state_decode_code]

def r15FormStateResult : Option r15FormState → Tree
  | none => .leaf
  | some s => .stem (r15FormStateCode s)

theorem r15Form_state_result_injective : Function.Injective r15FormStateResult := by
  intro s t h
  cases s with
  | none => cases t <;> simp_all [r15FormStateResult]
  | some s =>
    cases t with
    | none => simp [r15FormStateResult] at h
    | some t =>
      simp only [r15FormStateResult, Tree.stem.injEq] at h
      exact congrArg some (r15Form_state_code_injective h)

/-- Full unary validation, including malformed tails. -/
def r15FormUnary : Tree → Bool
  | .leaf => true
  | .stem t => r15FormUnary t
  | .fork _ _ => false

theorem r15Form_unary_num (n : Nat) : r15FormUnary (Tree.num n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem r15Form_unary_iff (t : Tree) :
    r15FormUnary t = true ↔ ∃ n, r15FormNatDecode t = some n := by
  induction t with
  | leaf => exact ⟨fun _ => ⟨0,rfl⟩, fun _ => rfl⟩
  | fork a b => simp [r15FormUnary, r15FormNatDecode]
  | stem t ih =>
    constructor
    · intro h
      obtain ⟨n, hn⟩ := ih.1 h
      exact ⟨n+1, by simp [r15FormNatDecode, hn]⟩
    · rintro ⟨n, hn⟩
      cases ht : r15FormNatDecode t with
      | none => simp [r15FormNatDecode, ht] at hn
      | some k => exact ih.2 ⟨k,ht⟩

end Gat
end TreeCalculus
