/-
# Charged operational decoding of escaped tree fields

**`rpu14WordDecode_machine`** consumes each encoded constructor bit in one
finite state transition and returns the independent decoder state.
**`rpu14WordDecode_tree`** reconstructs the exact original tree, including
both children of every fork. The word and stack are actual trees, not heap
identifiers or extensional substitutes.

Not proved here. The following fixed FO decoder must still implement this
machine and obtain its checked cost bound; host transitions alone are not
the final runtime certificate frontend.
-/
import TreeCalculus.ReflPolyUniformCertWord

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14WordWork (w c : Tree) : Tree := fork w c

def rpu14WordStep : Tree → Tree
  | fork leaf c => fork leaf c
  | fork (stem rest) c => rpu14WordWork rest (rpu14DecodeToken false c)
  | fork (fork leaf rest) c => rpu14WordWork rest (rpu14DecodeToken true c)
  | _ => leaf

def rpu14WordIter : Nat → Tree → Tree
  | 0,c => c
  | n+1,c => rpu14WordStep (rpu14WordIter n c)

def rpu14WordCount : Tree → Nat
  | leaf => 0
  | stem t => rpu14WordCount t+1
  | fork u v => rpu14WordCount u+rpu14WordCount v+1

theorem rpu14WordIter_add (a b : Nat) (c : Tree) :
    rpu14WordIter (a+b) c=rpu14WordIter b (rpu14WordIter a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change rpu14WordStep (rpu14WordIter (a+b) c)=rpu14WordStep (rpu14WordIter b (rpu14WordIter a c))
    exact congrArg rpu14WordStep ih

theorem rpu14WordCount_code (bits : List Bool) : rpu14WordCount (rpcEncode bits leaf)=bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp only [rpcEncode,rpu14WordCount,List.length_cons,ih,Nat.zero_add]

theorem rpu14WordDecode_machine (bits : List Bool) : ∀ c,
    rpu14WordIter bits.length (rpu14WordWork (rpcEncode bits leaf) c)=
      rpu14WordWork leaf (rpu14DecodeFeed bits c) := by
  induction bits with
  | nil => intro c;rfl
  | cons b bits ih =>
    intro c
    rw [List.length_cons,show bits.length+1=1+bits.length by omega,rpu14WordIter_add]
    cases b <;> exact ih _

theorem rpu14WordDecode_tree (t : Tree) :
    rpu14WordIter (rpu14WordCount (rpu14FieldCode t))
      (rpu14WordWork (rpu14FieldCode t) (rpu14DecodeReady leaf))=
      rpu14WordWork leaf (rpu14DecodeReady (fork t leaf)) := by
  unfold rpu14FieldCode
  rw [rpu14WordCount_code,rpu14WordDecode_machine,rpu14Decode_word]

end Tree
end TreeCalculus
