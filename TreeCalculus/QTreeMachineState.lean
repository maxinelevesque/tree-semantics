/-
# Lossless control states for the advancing tree machine

**qtm14State**, **qtm14Frame**, and **qtm14Cfg** retain the current program,
value, entering/leaving mode, reverse-execution bit and reconstruction frames.
**qtm14Rev_involutive** swaps both classical and quantum polarity markers.

Not proved here. These data are the state interface, not an injectivity or
machine-correctness theorem. Transition inversion, path correspondence and
the bounded parked quantum completion are subsequent obligations.
-/
import TreeCalculus.RevTCCore

namespace TreeCalculus
namespace Gat

open Tree RevTC

inductive qtm14Mode where
  | enter | leave
  deriving DecidableEq

inductive qtm14Frame where
  | rot : Tree → qtm14Frame
  | seqA : Tree → qtm14Frame
  | seqB : Tree → qtm14Frame
  | eval
  | triL : Tree → Tree → qtm14Frame
  | triS : Tree → Tree → qtm14Frame
  | triF : Tree → Tree → qtm14Frame
  | bw
  deriving DecidableEq

structure qtm14State where
  mode : qtm14Mode
  program : Tree
  value : Tree
  frames : List qtm14Frame
  deriving DecidableEq

inductive qtm14Cfg where
  | entry : Tree → Tree → qtm14Cfg
  | run : Bool → qtm14State → qtm14Cfg
  | ret : Tree → Tree → qtm14Cfg
  deriving DecidableEq

def qtm14Parity : List qtm14Frame → Bool
  | [] => false
  | .bw :: fs => !qtm14Parity fs
  | _ :: fs => qtm14Parity fs

def qtm14Marker (quantum backward : Bool) : Tree :=
  if quantum then if backward then .stem (.stem (.stem .leaf)) else .stem (.stem .leaf)
  else if backward then .stem .leaf else .leaf

def qtm14SwapMarker (m : Tree) : Tree :=
  if m = qtm14Marker false false then qtm14Marker false true
  else if m = qtm14Marker false true then qtm14Marker false false
  else if m = qtm14Marker true false then qtm14Marker true true
  else if m = qtm14Marker true true then qtm14Marker true false else m

@[simp] theorem qtm14SwapMarker_marker (q b : Bool) :
    qtm14SwapMarker (qtm14Marker q b) = qtm14Marker q (!b) := by
  cases q <;> cases b <;> simp [qtm14SwapMarker, qtm14Marker]

@[simp] theorem qtm14SwapMarker_involutive (m : Tree) :
    qtm14SwapMarker (qtm14SwapMarker m) = m := by
  by_cases h0 : m = qtm14Marker false false
  · subst m; simp
  by_cases h1 : m = qtm14Marker false true
  · subst m; simp
  by_cases h2 : m = qtm14Marker true false
  · subst m; simp
  by_cases h3 : m = qtm14Marker true true
  · subst m; simp
  simp [qtm14SwapMarker, h0, h1, h2, h3]

def qtm14Rev : Tree → Tree
  | .fork m q => .fork (qtm14SwapMarker m) q
  | x => x

@[simp] theorem qtm14Rev_involutive (p : Tree) : qtm14Rev (qtm14Rev p) = p := by
  cases p <;> simp [qtm14Rev]

@[simp] theorem qtm14Rev_fwd (q : Tree) :
    qtm14Rev (.fork .leaf q) = .fork (.stem .leaf) q := by
  simp [qtm14Rev, qtm14SwapMarker, qtm14Marker]

@[simp] theorem qtm14Rev_bwd (q : Tree) :
    qtm14Rev (.fork (.stem .leaf) q) = .fork .leaf q := by
  simp [qtm14Rev, qtm14SwapMarker, qtm14Marker]

@[simp] theorem qtm14Rev_leaf : qtm14Rev .leaf = .leaf := rfl

end Gat
end TreeCalculus
