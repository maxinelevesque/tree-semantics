/-
# Faithful ordered-word codes for the restricted monoid soundness route

A word acts on a natural suffix by binary prefixing. The seed is one, so the
leading sentinel retains length, including leading zero letters. This is an
injective encoding of ordered words, rather than just a monoid model.

* **`gsa14WordCode_inj`**: equal seed-one codes imply equality of ordered words.
* **`gsa14WordAct_append`**: concatenation acts by function composition.
* **`gsa14WordAct_faithful`**: equality at seed one is exactly ordered-word equality.

Not proved here. Internal soundness of the numeric fragment decoder/checker;
the faithfulness facts below are metatheory of this concrete word encoding.
-/
import TreeCalculus.GatSelfAcceptMonFrag

namespace TreeCalculus
namespace Gat

/-- One is the empty word's leading sentinel. -/
def gsa14WordCode : List Bool → Nat
  | [] => 1
  | b :: w => cond b (2 * gsa14WordCode w + 1) (2 * gsa14WordCode w)

theorem gsa14WordCode_pos : ∀ w : List Bool, 0 < gsa14WordCode w
  | [] => by decide
  | false :: w => by have := gsa14WordCode_pos w; simp only [gsa14WordCode, Bool.cond_false]; omega
  | true :: w => by have := gsa14WordCode_pos w; simp only [gsa14WordCode, Bool.cond_true]; omega

/-- Length is retained because the leading one is never discarded. -/
theorem gsa14WordCode_cons (b : Bool) (w : List Bool) : 2 ≤ gsa14WordCode (b :: w) := by
  have := gsa14WordCode_pos w
  cases b <;> simp only [gsa14WordCode, Bool.cond_false, Bool.cond_true] <;> omega

/-- Faithfulness of the binary ordered-word representation, including leading zeros. -/
theorem gsa14WordCode_inj : ∀ a b : List Bool, gsa14WordCode a = gsa14WordCode b → a = b
  | [], [], _ => rfl
  | [], c :: b, h => by
    have := gsa14WordCode_cons c b
    change 1 = gsa14WordCode (c :: b) at h
    omega
  | c :: a, [], h => by
    have := gsa14WordCode_cons c a
    change gsa14WordCode (c :: a) = 1 at h
    omega
  | c :: a, d :: b, h => by
    cases c <;> cases d <;> simp only [gsa14WordCode, Bool.cond_false, Bool.cond_true] at h
    · exact congrArg (List.cons false) (gsa14WordCode_inj a b (by omega))
    · omega
    · omega
    · exact congrArg (List.cons true) (gsa14WordCode_inj a b (by omega))

/-- The word's action on an arbitrary suffix, by binary prefixing. -/
def gsa14WordAct : List Bool → Nat → Nat
  | [], n => n
  | b :: w, n => cond b (2 * gsa14WordAct w n + 1) (2 * gsa14WordAct w n)

theorem gsa14WordAct_seed : ∀ w : List Bool, gsa14WordAct w 1 = gsa14WordCode w
  | [] => rfl
  | b :: w => by simp only [gsa14WordAct, gsa14WordCode, gsa14WordAct_seed w]

/-- Function composition is exactly concatenation of ordered words. -/
theorem gsa14WordAct_append : ∀ a b : List Bool, ∀ n : Nat,
    gsa14WordAct (a ++ b) n = gsa14WordAct a (gsa14WordAct b n)
  | [], _, _ => rfl
  | c :: a, b, n => by simp only [List.cons_append, gsa14WordAct, gsa14WordAct_append a b n]

/-- Seed-one equality means equal flattened words, not merely equal model values. -/
theorem gsa14WordAct_faithful (a b : List Bool) :
    gsa14WordAct a 1 = gsa14WordAct b 1 ↔ a = b := by
  rw [gsa14WordAct_seed, gsa14WordAct_seed]
  exact ⟨gsa14WordCode_inj a b, fun h => congrArg gsa14WordCode h⟩

theorem gsa14WordCode_xy : gsa14WordCode [false, true] = 6 := rfl
theorem gsa14WordCode_yx : gsa14WordCode [true, false] = 5 := rfl

end Gat
end TreeCalculus
