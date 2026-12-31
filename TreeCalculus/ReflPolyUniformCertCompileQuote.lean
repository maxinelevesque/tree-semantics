/-
# Literal source-body quotation with symbolic foreign indices

**`rpu14PFoCode_value`** proves the exact first-order code produced by a
constructor pattern with authenticated symbolic call indices.
**`rpu14Fold_template`** identifies the fixed four-index fold template
with every original fold body after literal call renaming. This permits a
finite rule for each of the twenty-seven descent-mode combinations.

Not proved here. Program/self-code/entry graph soundness and canonical
generation, numeric resource roots and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14RenameCalls (φ : Nat → Nat) : FO → FO
  | .var i => .var i
  | .leaf => .leaf
  | .stem e => .stem (rpu14RenameCalls φ e)
  | .fork a b => .fork (rpu14RenameCalls φ a) (rpu14RenameCalls φ b)
  | .case e a b c => .case (rpu14RenameCalls φ e) (rpu14RenameCalls φ a)
      (rpu14RenameCalls φ b) (rpu14RenameCalls φ c)
  | .call f e => .call (φ f) (rpu14RenameCalls φ e)

def rpu14PFoCode (φ : Nat → Rpu14Pattern) : FO → Rpu14Pattern
  | .var i => .fork .leaf (rpu14PatternNum i)
  | .leaf => .fork (.stem .leaf) .leaf
  | .stem e => rpu14PFOStem (rpu14PFoCode φ e)
  | .fork a b => rpu14PFOFork (rpu14PFoCode φ a) (rpu14PFoCode φ b)
  | .case e a b c => rpu14PFOCase (rpu14PFoCode φ e) (rpu14PFoCode φ a)
      (rpu14PFoCode φ b) (rpu14PFoCode φ c)
  | .call f e => rpu14PFOCall (φ f) (rpu14PFoCode φ e)

theorem rpu14PFoCode_value (φ : Nat → Rpu14Pattern) (ρ : Nat → Tree) (ψ : Nat → Nat)
    (h : ∀ i, (φ i).value ρ=num (ψ i)) (e : FO) :
    (rpu14PFoCode φ e).value ρ=rpu14FoCode (rpu14RenameCalls ψ e) := by
  induction e <;> simp_all only [rpu14PFoCode,rpu14RenameCalls,rpu14PFOStem,rpu14PFOFork,
    rpu14PFOCase,rpu14PFOCall,Rpu14Pattern.value,rpu14PatternNum_value,rpu14FoCode,num]

def rpu14FourIndices (f g0 g1 g2 : Nat) : Nat → Nat
  | 0 => f
  | 1 => g0
  | 2 => g1
  | 3 => g2
  | _ => f

def rpu14FourPatterns : Nat → Rpu14Pattern
  | 0 => .var 0
  | 1 => .var 1
  | 2 => .var 2
  | 3 => .var 3
  | _ => .var 0

theorem rpu14Fold_template (f g0 g1 g2 : Nat) (ms ml mr : RptMode) :
    rpu14RenameCalls (rpu14FourIndices f g0 g1 g2) (rptFoldBody 0 1 2 3 ms ml mr)=
      rptFoldBody f g0 g1 g2 ms ml mr := by
  cases ms <;> cases ml <;> cases mr <;> rfl

def rpu14ProgramCode (P : List FO) : Tree := rpu14FrameList (P.map rpu14FoCode)
def rpu14ProgramDecode : Tree → Option (List FO) := rpu14TypedListDecode rpu14FoDecode

theorem rpu14ProgramDecode_code (P : List FO) : rpu14ProgramDecode (rpu14ProgramCode P)=some P :=
  rpu14TypedListDecode_code _ _ rpu14FoDecode_code P

def rpu14Modes : List RptMode := [.keep,.fst,.snd]

end Tree
end TreeCalculus
