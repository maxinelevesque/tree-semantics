/-
# A faithful finite register for complete advancing configurations

**qtm14CfgCode_injective** encodes every program pointer, value, execution
bit and lossless frame in one tree. **qtm14CfgBound** bounds the size of this
complete register; **qtm14CfgEnc_injective** gives a finite two-bit encoding.

Not proved here. This is a finite representation of complete configurations,
not a bound on every execution. Steps which exceed it must remain overflow
failures in the endpoint-guarded transition relation.
-/
import TreeCalculus.QTreeMachineBound
import TreeCalculus.QTreeEnc

namespace TreeCalculus
namespace Gat

open Tree

def qtm14FrameCode : qtm14Frame → Tree
  | .rot w => .fork .leaf w
  | .seqA p => .fork (.stem .leaf) p
  | .seqB p => .fork (.stem (.stem .leaf)) p
  | .eval => .leaf
  | .triL a b => .fork (.fork .leaf .leaf) (.fork a b)
  | .triS a b => .fork (.fork .leaf (.stem .leaf)) (.fork a b)
  | .triF a b => .fork (.fork (.stem .leaf) .leaf) (.fork a b)
  | .bw => .stem .leaf

@[simp] theorem qtm14FrameCode_inj (f g : qtm14Frame) :
    qtm14FrameCode f = qtm14FrameCode g ↔ f = g := by
  cases f <;> cases g <;> simp [qtm14FrameCode]

def qtm14FramesCode : List qtm14Frame → Tree
  | [] => .leaf
  | f :: fs => .fork (qtm14FrameCode f) (qtm14FramesCode fs)

@[simp] theorem qtm14FramesCode_inj (fs gs : List qtm14Frame) :
    qtm14FramesCode fs = qtm14FramesCode gs ↔ fs = gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> simp [qtm14FramesCode]
  | cons f fs ih => cases gs <;> simp [qtm14FramesCode, ih]

def qtm14BitCode (b : Bool) : Tree := if b then .stem .leaf else .leaf

def qtm14ModeCode : qtm14Mode → Tree
  | .enter => .leaf
  | .leave => .stem .leaf

def qtm14CfgCode : qtm14Cfg → Tree
  | .entry p x => .fork .leaf (.fork p x)
  | .ret p x => .fork (.stem .leaf) (.fork p x)
  | .run b ⟨m, p, x, fs⟩ => .stem (.fork (qtm14BitCode b)
      (.fork (qtm14ModeCode m) (.fork p (.fork x (qtm14FramesCode fs)))))

theorem qtm14CfgCode_injective {c d : qtm14Cfg} (h : qtm14CfgCode c = qtm14CfgCode d) : c = d := by
  cases c with
  | entry p x => cases d <;> simp_all [qtm14CfgCode]
  | ret p x => cases d <;> simp_all [qtm14CfgCode]
  | run b s =>
    rcases s with ⟨m, p, x, fs⟩
    cases d with
    | entry _ _ => cases h
    | ret _ _ => cases h
    | run b' s' =>
      rcases s' with ⟨m', p', x', fs'⟩
      cases b <;> cases b' <;> cases m <;> cases m' <;>
        simp_all [qtm14CfgCode, qtm14BitCode, qtm14ModeCode]

def qtm14CfgBound (n : Nat) (c : qtm14Cfg) : Prop := (qtm14CfgCode c).size ≤ n

instance (n : Nat) : DecidablePred (qtm14CfgBound n) := fun _ => inferInstanceAs (Decidable (_ ≤ n))

def qtm14CfgEnc (n : Nat) (c : {c // qtm14CfgBound n c}) : Fin (2 * n) → Bool :=
  qtcEnc n ⟨qtm14CfgCode c.val, c.property⟩

theorem qtm14CfgEnc_injective (n : Nat) {c d : {c // qtm14CfgBound n c}}
    (h : qtm14CfgEnc n c = qtm14CfgEnc n d) : c = d := by
  apply Subtype.ext
  apply qtm14CfgCode_injective
  exact congrArg Subtype.val (qtcEnc_injective n
    ⟨qtm14CfgCode c.val, c.property⟩ ⟨qtm14CfgCode d.val, d.property⟩ h)

end Gat
end TreeCalculus
