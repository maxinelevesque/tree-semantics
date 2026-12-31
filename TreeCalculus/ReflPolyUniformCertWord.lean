/-
# Escaped certificate fields with an affine tree decoder

**`rpu14Field_word_size`** charges the full linear-size escaped field.
**`rpu14Field_neutral`** keeps arbitrary quoted tree data disjoint from the
reserved proof-node marker. **`rpu14Decode_word`** reconstructs the exact
original tree by an independent finite stack machine, consuming every
postfix constructor token and moving completed subtrees without copying.

Not proved here. The fixed FO implementation of this decoder and the full
local certificate validator are separate obligations; the host machine is
not supplied as an unchecked evaluator argument to the final interpreter.
-/
import TreeCalculus.ReflPolyUniformCode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14FieldWord : Tree → List Bool
  | leaf => [false]
  | stem t => rpu14FieldWord t++[true,false]
  | fork u v => (rpu14FieldWord u++rpu14FieldWord v)++[true,true]

def rpu14FieldCode (t : Tree) : Tree := rpcEncode (rpu14FieldWord t) leaf

def rpu14ProofMarker : Tree := stem leaf

theorem rpu14FieldWord_length (t : Tree) : (rpu14FieldWord t).length≤2*t.size := by
  induction t with
  | leaf => decide
  | stem t ih => simp only [rpu14FieldWord,List.length_append,List.length_cons,List.length_nil,size];omega
  | fork u v ihu ihv => simp only [rpu14FieldWord,List.length_append,List.length_cons,List.length_nil,size];omega

theorem rpu14WordCode_size (bits : List Bool) : (rpcEncode bits leaf).size≤2*bits.length+1 := by
  induction bits with
  | nil => exact Nat.le_refl _
  | cons b bits ih => cases b <;> simp only [rpcEncode,size,List.length_cons] <;> omega

theorem rpu14Field_word_size (t : Tree) : (rpu14FieldCode t).size≤4*t.size+1 := by
  have hw := rpu14WordCode_size (rpu14FieldWord t)
  have hl := rpu14FieldWord_length t
  unfold rpu14FieldCode
  omega

theorem rpu14Word_neutral (bits : List Bool) (payload : Tree) :
    rpcEncode bits leaf≠fork rpu14ProofMarker payload := by
  cases bits with
  | nil => intro h;cases h
  | cons b bits => cases b <;> intro h <;> cases h

theorem rpu14Field_neutral (t payload : Tree) : rpu14FieldCode t≠fork rpu14ProofMarker payload :=
  rpu14Word_neutral (rpu14FieldWord t) payload

def rpu14MarkerFree : Tree → Prop
  | leaf => True
  | stem t => rpu14MarkerFree t
  | fork a b => a≠rpu14ProofMarker ∧ rpu14MarkerFree a ∧ rpu14MarkerFree b

theorem rpu14Word_markerFree (bits : List Bool) : rpu14MarkerFree (rpcEncode bits leaf) := by
  induction bits with
  | nil => trivial
  | cons bit bits ih =>
    cases bit with
    | false => exact ih
    | true => exact ⟨(by intro h;cases h),True.intro,ih⟩

theorem rpu14Field_markerFree (t : Tree) : rpu14MarkerFree (rpu14FieldCode t) :=
  rpu14Word_markerFree (rpu14FieldWord t)

def rpu14DecodeReady (stk : Tree) : Tree := fork leaf stk

def rpu14DecodeToken (bit : Bool) : Tree → Tree
  | fork leaf stk => if bit then fork (stem leaf) stk else rpu14DecodeReady (fork leaf stk)
  | fork (stem leaf) (fork u stk) =>
      if bit then
        match stk with
        | fork l rest => rpu14DecodeReady (fork (fork l u) rest)
        | _ => leaf
      else rpu14DecodeReady (fork (stem u) stk)
  | _ => leaf

def rpu14DecodeFeed : List Bool → Tree → Tree
  | [],c => c
  | bit::bits,c => rpu14DecodeFeed bits (rpu14DecodeToken bit c)

theorem rpu14DecodeFeed_append (a b : List Bool) (c : Tree) :
    rpu14DecodeFeed (a++b) c=rpu14DecodeFeed b (rpu14DecodeFeed a c) := by
  induction a generalizing c with
  | nil => rfl
  | cons bit a ih => simpa only [List.cons_append,rpu14DecodeFeed] using ih (rpu14DecodeToken bit c)

theorem rpu14Decode_word (t : Tree) : ∀ stk,
    rpu14DecodeFeed (rpu14FieldWord t) (rpu14DecodeReady stk)=rpu14DecodeReady (fork t stk) := by
  induction t with
  | leaf => intro stk;rfl
  | stem t ih =>
    intro stk
    rw [rpu14FieldWord,rpu14DecodeFeed_append,ih]
    rfl
  | fork u v ihu ihv =>
    intro stk
    rw [rpu14FieldWord,rpu14DecodeFeed_append,rpu14DecodeFeed_append,ihu,ihv]
    rfl

end Tree
end TreeCalculus
