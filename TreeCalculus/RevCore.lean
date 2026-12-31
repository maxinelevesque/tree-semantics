/-
# A two-way tree calculus: definitions

A program is a tree. `apply` takes a program and an input and hands back the
reversed program and the output; handing that pair to `apply` again gives the
original pair back. This module fixes one such calculus so that minimality
questions (which pieces are needed, which are definable from the others) can
be asked of something precise.

**Pieces.** Data are `Tree`s. A program is built from eight atoms and four
constructors:

* `swap`   `(u, v) ↦ (v, u)`
* `assoc`  `((u, v), w) ↦ (u, (v, w))`, with inverse `assocInv`
* `stem`   `x ↦ △x`, with inverse `stemInv` (defined only on stems)
* `unit`   `x ↦ (△, x)`, with inverse `unitInv` (defined only on `(△, x)`)
* `eval`   `(c, x) ↦ (c', y)`: run the program coded by `c` on `x`; `c'` is the
           code of the reversed program
* `seq a b`     run `a`, then `b`
* `tri a b c`   on a fork `(t, r)`, run `a`, `b` or `c` as `t` is a leaf, stem or
                fork; the output must again be a fork whose left part has the
                same shape as `t` (the exit assertion that makes branching
                invertible)
* `on a b`      act on the children: `△ ↦ △`, `△u ↦ △(a u)`, `(u, v) ↦ (a u, b v)`
* `loop d a`    a Janus loop: the input must be tagged as a start, `a` is
                iterated, and the loop stops at the first state tagged as an
                end; intermediate states carry neither tag. With `d = false`
                the start tag is `△` and the end tag `△△` (tags are left
                children of forks); `d = true` swaps them.

The pieces are not all independent. Which of them are needed is the subject
of `RevNecessary` and `RevUniversal`.

**Reversal.** `Prog.rev` is computed from the syntax: atoms go to their
inverses, `seq a b` to `seq b.rev a.rev`, and the loop swaps its tags. It is an
involution.

**Fragments.** `Run ok P x y` is execution under atom permissions: every atom
the run executes must have `ok a = true`, while atoms in branches the run never
takes are not checked. `eval` is stricter and runs only coded programs all of
whose atoms are allowed (`Prog.allowed`), and so is `Apply`. A program belongs
to the fragment when `P.allowed ok = true`. Dropping a piece from the language
means running with an `ok` that rejects it (and its inverse); results of the
form "no run of any program does this" then cover the fragment and more.

**Codes.** `code` writes a program as a tree, in the shape of disp's table: a
fork whose left part is a small tag. `decode` reads it back, and the two are
inverse (`decode_code`, `code_decode`). Each atom and its inverse have codes
with the same number of leaves and of stems, so reversing a program does not
change those counts in its code.
-/
import TreeCalculus.Algebra

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Syntax -/

/-- The atoms. -/
inductive Atom where
  | swap | assoc | assocInv | stem | stemInv | unit | unitInv | eval
  deriving DecidableEq, Repr

/-- The inverse of an atom. -/
def Atom.rev : Atom → Atom
  | .swap => .swap
  | .assoc => .assocInv
  | .assocInv => .assoc
  | .stem => .stemInv
  | .stemInv => .stem
  | .unit => .unitInv
  | .unitInv => .unit
  | .eval => .eval

/-- Programs. -/
inductive Prog where
  | atom (a : Atom)
  | seq (a b : Prog)
  | tri (a b c : Prog)
  | on (a b : Prog)
  | loop (d : Bool) (a : Prog)
  deriving DecidableEq, Repr

/-- The reversed program, computed from the syntax. -/
def Prog.rev : Prog → Prog
  | .atom a => .atom a.rev
  | .seq a b => .seq b.rev a.rev
  | .tri a b c => .tri a.rev b.rev c.rev
  | .on a b => .on a.rev b.rev
  | .loop d a => .loop (!d) a.rev

/-- Every atom of `P` is allowed by `ok`. -/
def Prog.allowed (ok : Atom → Bool) : Prog → Bool
  | .atom a => ok a
  | .seq a b => a.allowed ok && b.allowed ok
  | .tri a b c => a.allowed ok && b.allowed ok && c.allowed ok
  | .on a b => a.allowed ok && b.allowed ok
  | .loop _ a => a.allowed ok

/-! ## Codes -/

/-- `stem` applied `n` times to `△`. -/
def tag : Nat → Tree
  | 0 => leaf
  | n + 1 => stem (tag n)

/-- Two trees with one stem and two leaves each, used for the two members of
an inverse pair. -/
def pairF : Tree := fork (stem leaf) leaf
def pairB : Tree := fork leaf (stem leaf)

def atomCode : Atom → Tree
  | .swap => leaf
  | .eval => fork leaf leaf
  | .assoc => pairF
  | .assocInv => pairB
  | .stem => stem pairF
  | .stemInv => stem pairB
  | .unit => stem (stem pairF)
  | .unitInv => stem (stem pairB)

def boolCode : Bool → Tree
  | false => pairF
  | true => pairB

/-- The code of a program: a fork whose left part is the tag of the piece. -/
def code : Prog → Tree
  | .atom a => fork (tag 0) (atomCode a)
  | .seq a b => fork (tag 1) (fork (code a) (code b))
  | .tri a b c => fork (tag 2) (fork (code a) (fork (code b) (code c)))
  | .on a b => fork (tag 3) (fork (code a) (code b))
  | .loop d a => fork (tag 4) (fork (boolCode d) (code a))

def decAtom : Tree → Option Atom
  | leaf => some .swap
  | fork leaf leaf => some .eval
  | fork (stem leaf) leaf => some .assoc
  | fork leaf (stem leaf) => some .assocInv
  | stem (fork (stem leaf) leaf) => some .stem
  | stem (fork leaf (stem leaf)) => some .stemInv
  | stem (stem (fork (stem leaf) leaf)) => some .unit
  | stem (stem (fork leaf (stem leaf))) => some .unitInv
  | _ => none

def decBool : Tree → Option Bool
  | fork (stem leaf) leaf => some false
  | fork leaf (stem leaf) => some true
  | _ => none

/-- Read a code back. -/
def decode : Tree → Option Prog
  | fork leaf t => (decAtom t).map .atom
  | fork (stem leaf) (fork a b) =>
      match decode a, decode b with
      | some p, some q => some (.seq p q)
      | _, _ => none
  | fork (stem (stem leaf)) (fork a (fork b c)) =>
      match decode a, decode b, decode c with
      | some p, some q, some r => some (.tri p q r)
      | _, _, _ => none
  | fork (stem (stem (stem leaf))) (fork a b) =>
      match decode a, decode b with
      | some p, some q => some (.on p q)
      | _, _ => none
  | fork (stem (stem (stem (stem leaf)))) (fork d a) =>
      match decBool d, decode a with
      | some e, some p => some (.loop e p)
      | _, _ => none
  | _ => none

/-! ## Meaning -/

/-- The tags of the loop: start and end, by direction. -/
def startTag : Bool → Tree
  | false => leaf
  | true => stem leaf

def endTag : Bool → Tree
  | false => stem leaf
  | true => leaf

/-- `x` is a fork whose left part is `t`. -/
def Tagged (t : Tree) : Tree → Prop
  | fork l _ => l = t
  | _ => False

mutual
/-- `Run ok P x y`: in the fragment `ok`, program `P` maps input `x` to `y`. -/
inductive Run (ok : Atom → Bool) : Prog → Tree → Tree → Prop where
  | swap (u v) (h : ok .swap = true) : Run ok (.atom .swap) (fork u v) (fork v u)
  | assoc (u v w) (h : ok .assoc = true) :
      Run ok (.atom .assoc) (fork (fork u v) w) (fork u (fork v w))
  | assocInv (u v w) (h : ok .assocInv = true) :
      Run ok (.atom .assocInv) (fork u (fork v w)) (fork (fork u v) w)
  | stem (x) (h : ok .stem = true) : Run ok (.atom .stem) x (stem x)
  | stemInv (x) (h : ok .stemInv = true) : Run ok (.atom .stemInv) (stem x) x
  | unit (x) (h : ok .unit = true) : Run ok (.atom .unit) x (fork leaf x)
  | unitInv (x) (h : ok .unitInv = true) : Run ok (.atom .unitInv) (fork leaf x) x
  | eval {c x y : Tree} {P : Prog} (h : ok .eval = true) (hd : decode c = some P)
      (ha : P.allowed ok = true) (hr : Run ok P x y) :
      Run ok (.atom .eval) (fork c x) (fork (code P.rev) y)
  | seq {a b x y z} : Run ok a x y → Run ok b y z → Run ok (.seq a b) x z
  | triL {a b c r r'} : Run ok a (fork leaf r) (fork leaf r') →
      Run ok (.tri a b c) (fork leaf r) (fork leaf r')
  | triS {a b c t r t' r'} : Run ok b (fork (stem t) r) (fork (stem t') r') →
      Run ok (.tri a b c) (fork (stem t) r) (fork (stem t') r')
  | triF {a b c t₁ t₂ r s₁ s₂ r'} :
      Run ok c (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r') →
      Run ok (.tri a b c) (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r')
  | onL {a b} : Run ok (.on a b) leaf leaf
  | onS {a b u u'} : Run ok a u u' → Run ok (.on a b) (stem u) (stem u')
  | onF {a b u v u' v'} : Run ok a u u' → Run ok b v v' → Run ok (.on a b) (fork u v) (fork u' v')
  | loop {d a x z} : Tagged (startTag d) x → Iter ok d a x z → Run ok (.loop d a) x z

/-- `Iter ok d a x z`: from the state `x`, iterating `a` reaches the end-tagged
state `z`, passing only through states that carry neither tag. -/
inductive Iter (ok : Atom → Bool) : Bool → Prog → Tree → Tree → Prop where
  | done {d a x z} : Run ok a x z → Tagged (endTag d) z → Iter ok d a x z
  | step {d a x y z} : Run ok a x y → ¬ Tagged (endTag d) y → ¬ Tagged (startTag d) y →
      Iter ok d a y z → Iter ok d a x z
end

/-- All atoms allowed. -/
def all : Atom → Bool := fun _ => true

/-! ## `apply` and `flip`

`apply (c, x)` decodes `c`, runs it on `x` and hands back the code of the
reversed program with the output. In this calculus `flip` is the identity:
`apply` already returns the reversed program. -/

/-- `Apply ok (c, x) (c', y)`. -/
def Apply (ok : Atom → Bool) (a b : Tree × Tree) : Prop :=
  ∃ P, decode a.1 = some P ∧ P.allowed ok = true ∧ Run ok P a.2 b.2 ∧ b.1 = code P.rev

end RevCore
end TreeCalculus
