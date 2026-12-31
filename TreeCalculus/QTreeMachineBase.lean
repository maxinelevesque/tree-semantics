/-
# Executable classical transitions with lossless reconstruction frames

**qtm14Down**, **qtm14Up** execute the ordinary classical dispatch and
return transitions in opposite directions. **qtm14Down_up** and
**qtm14Up_down** prove their actual option-valued inverse equations,
including push equality checks and tri entry/exit assertions.

Not proved here. Bw boundaries and outer entry/return ports are assembled
separately. A partial inverse on these transitions alone is not a complete
machine path theorem or a parked unitary step.
-/
import TreeCalculus.QTreeMachineState

namespace TreeCalculus
namespace Gat

open Tree RevTC

def qtm14Down : qtm14State → Option qtm14State
  | ⟨.enter, .leaf, .fork c x, fs⟩ => some ⟨.enter, c, x, .eval :: fs⟩
  | ⟨.enter, .fork .leaf .leaf, x, fs⟩ =>
      some ⟨.leave, .fork .leaf .leaf, .stem x, fs⟩
  | ⟨.enter, .fork .leaf (.stem u), x, fs⟩ =>
      some ⟨.leave, .fork .leaf (.stem u), .fork u x, fs⟩
  | ⟨.enter, .fork .leaf (.fork .leaf a), .fork u (.fork v w), fs⟩ =>
      some ⟨.enter, a, .fork u v, .rot w :: fs⟩
  | ⟨.enter, .fork .leaf (.fork (.stem a) b), x, fs⟩ =>
      some ⟨.enter, a, x, .seqA b :: fs⟩
  | ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork .leaf r, fs⟩ =>
      some ⟨.enter, a, .fork .leaf r, .triL b c :: fs⟩
  | ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork (.stem t) r, fs⟩ =>
      some ⟨.enter, b, .fork (.stem t) r, .triS a c :: fs⟩
  | ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork (.fork t u) r, fs⟩ =>
      some ⟨.enter, c, .fork (.fork t u) r, .triF a b :: fs⟩
  | ⟨.leave, a, y, .rot w :: fs⟩ =>
      some ⟨.leave, .fork .leaf (.fork .leaf a), .fork w y, fs⟩
  | ⟨.leave, a, y, .seqA b :: fs⟩ => some ⟨.enter, b, y, .seqB a :: fs⟩
  | ⟨.leave, b, z, .seqB a :: fs⟩ =>
      some ⟨.leave, .fork .leaf (.fork (.stem a) b), z, fs⟩
  | ⟨.leave, c, y, .eval :: fs⟩ =>
      some ⟨.leave, .leaf, .fork (qtm14Rev c) y, fs⟩
  | ⟨.leave, a, .fork .leaf r, .triL b c :: fs⟩ =>
      some ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork .leaf r, fs⟩
  | ⟨.leave, b, .fork (.stem t) r, .triS a c :: fs⟩ =>
      some ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork (.stem t) r, fs⟩
  | ⟨.leave, c, .fork (.fork t u) r, .triF a b :: fs⟩ =>
      some ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork (.fork t u) r, fs⟩
  | _ => none

def qtm14Up : qtm14State → Option qtm14State
  | ⟨.leave, .leaf, .fork c y, fs⟩ =>
      some ⟨.leave, qtm14Rev c, y, .eval :: fs⟩
  | ⟨.leave, .fork .leaf .leaf, .stem x, fs⟩ =>
      some ⟨.enter, .fork .leaf .leaf, x, fs⟩
  | ⟨.leave, .fork .leaf (.stem u), .fork v x, fs⟩ =>
      match decide (v = u) with
      | true => some ⟨.enter, .fork .leaf (.stem u), x, fs⟩
      | false => none
  | ⟨.leave, .fork .leaf (.fork .leaf a), .fork w y, fs⟩ =>
      some ⟨.leave, a, y, .rot w :: fs⟩
  | ⟨.leave, .fork .leaf (.fork (.stem a) b), z, fs⟩ =>
      some ⟨.leave, b, z, .seqB a :: fs⟩
  | ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork .leaf r, fs⟩ =>
      some ⟨.leave, a, .fork .leaf r, .triL b c :: fs⟩
  | ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork (.stem t) r, fs⟩ =>
      some ⟨.leave, b, .fork (.stem t) r, .triS a c :: fs⟩
  | ⟨.leave, .fork .leaf (.fork (.fork a b) c), .fork (.fork t u) r, fs⟩ =>
      some ⟨.leave, c, .fork (.fork t u) r, .triF a b :: fs⟩
  | ⟨.enter, a, .fork u v, .rot w :: fs⟩ =>
      some ⟨.enter, .fork .leaf (.fork .leaf a), .fork u (.fork v w), fs⟩
  | ⟨.enter, a, x, .seqA b :: fs⟩ =>
      some ⟨.enter, .fork .leaf (.fork (.stem a) b), x, fs⟩
  | ⟨.enter, b, y, .seqB a :: fs⟩ => some ⟨.leave, a, y, .seqA b :: fs⟩
  | ⟨.enter, c, x, .eval :: fs⟩ => some ⟨.enter, .leaf, .fork c x, fs⟩
  | ⟨.enter, a, .fork .leaf r, .triL b c :: fs⟩ =>
      some ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork .leaf r, fs⟩
  | ⟨.enter, b, .fork (.stem t) r, .triS a c :: fs⟩ =>
      some ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork (.stem t) r, fs⟩
  | ⟨.enter, c, .fork (.fork t u) r, .triF a b :: fs⟩ =>
      some ⟨.enter, .fork .leaf (.fork (.fork a b) c), .fork (.fork t u) r, fs⟩
  | _ => none

theorem qtm14Down_up {x y : qtm14State} (h : qtm14Down x = some y) :
    qtm14Up y = some x := by
  unfold qtm14Down at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals simp_all [qtm14Up]

theorem qtm14Up_down {x y : qtm14State} (h : qtm14Up y = some x) :
    qtm14Down x = some y := by
  unfold qtm14Up at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals simp_all [qtm14Down]

end Gat
end TreeCalculus
