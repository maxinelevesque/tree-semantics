/-
# One interaction followed by indirections

**`Repair.InteractionPlus`** formalizes the relation written `→+` in
[Sal18, §2], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . It consists of exactly one interaction
followed by zero or more indirections. **`of_interaction_indirection`**
embeds an explicit two-step path into this relation. This differs from
Definition 2 read literally over the textual calculus, where each
interaction or indirection is one primitive step.

Not proved here. No general upward-confluence theorem for `InteractionPlus`
or correspondence with graphical nets is established. The case-2 inference
gap in the proof of Proposition 6 remains; the companion closure modules
settle only their displayed peaks.
-/
import TreeCalculus.IxRevSal

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair

/-- [Sal18, §2] `→+`: one interaction and a finite, possibly empty,
suffix of indirections. The suffix length counts indirections only. -/
def InteractionPlus (T : List (Rule S)) (c d : Configuration S) : Prop :=
  ∃ b n, Interaction T c b ∧ Ars.Run Indirection b n d

/-- An interaction followed by exactly one indirection is a `→+` arm. -/
theorem InteractionPlus.of_interaction_indirection {T : List (Rule S)}
    {c b d : Configuration S} (h : Interaction T c b) (g : Indirection b d) :
    InteractionPlus T c d :=
  ⟨b, 1, h, Ars.Run.single g⟩

end Repair
end TreeCalculus.Ix.Rev.Sal
