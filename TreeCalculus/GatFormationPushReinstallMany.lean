/-
# Finite sequences of paid changes preserve every earlier version

The program is indexed by the number of messages. The messages themselves
are input data. A funded run spends exactly one token per change. Once a
record is saved, its depth increases by one on every subsequent change.
-/
import TreeCalculus.GatFormationPushVersionUse

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6Tape : List Bool → Tree
  | [] => .leaf
  | b :: bs => .fork (gfp5Wire b) (gfp6Tape bs)

def gfp6Step :=
  gnpPairPrograms (gfbComp gfp6Change (gnpPairPrograms Tree.fstT (gfbComp Tree.fstT Tree.sndT)))
    (gfbComp Tree.sndT Tree.sndT)

def gfp6Many : Nat → Tree
  | 0 => Tree.fstT
  | n+1 => gfbComp (gfp6Many n) gfp6Step

def gfp6Last (e : gfpsData) : List Bool → gfpsData
  | [] => e
  | b :: bs => gfp6Last (gfp6Next e b) bs

def gfp6Past (e : gfpsData) (H : Tree) : List Bool → Tree
  | [] => H
  | b :: bs => gfp6Past (gfp6Next e b) (gfp6Save e H) bs

theorem gfp6_last_valid {e : gfpsData} (he : gfpsInvariant e) (bs : List Bool) :
    gfpsInvariant (gfp6Last e bs) := by
  induction bs generalizing e with
  | nil => exact he
  | cons b bs ih => exact ih (gfp6_next_ok he b)

theorem gfp6_shift (e : gfpsData) (H : Tree) (bs : List Bool) (j : Nat) :
    gfp6At (bs.length + j) (gfp6Past e H bs) = gfp6At j H := by
  induction bs generalizing e H j with
  | nil => simp [gfp6Past]
  | cons b bs ih =>
    rw [gfp6Past, List.length_cons, show bs.length + 1 + j = bs.length + (j+1) by omega]
    exact ih _ _ (j+1)

/-- Sum of the actual reinstallation costs. The stream carries no states. -/
inductive gfp6Changes : Tree → List Bool → Tree → Nat → Prop where
  | done (S : Tree) : gfp6Changes S [] S 0
  | step {S T U : Tree} {b : Bool} {bs : List Bool} {c n : Nat}
      (h : Tree.EvalC gfp6Change (.fork S (gfp5Wire b)) T c)
      (t : gfp6Changes T bs U n) : gfp6Changes S (b :: bs) U (c+n)

theorem gfp6_many_cost {S T : Tree} {bs : List Bool} {n : Nat}
    (h : gfp6Changes S bs T n) :
    Tree.EvalC (gfp6Many bs.length) (.fork S (gfp6Tape bs)) T (n + 42*bs.length + 3) := by
  induction h with
  | done S => exact Tree.gcFst S .leaf
  | @step S T U b bs c n h _ ih =>
    let L := Tree.fork (gfp5Wire b) (gfp6Tape bs)
    have r := Tree.gcSnd S L
    have step := gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec
      (Tree.gcFst S L) (r15NetCompose_cost r (Tree.gcFst _ _))) h)
      (r15NetCompose_cost r (Tree.gcSnd _ _))
    exact (r15NetCompose_cost step ih).cast (by rw [List.length_cons]; omega)

/-- A successful schedule is derived from funding and the initial invariant. -/
theorem gfp6_many (e : gfpsData) (he : gfpsInvariant e) (H : Tree) (bs : List Bool) (k : Nat) :
    let S := gfp6State (k + bs.length) e H
    let T := gfp6State k (gfp6Last e bs) (gfp6Past e H bs)
    ∃ n, gfp6Changes S bs T n ∧
      Tree.EvalC (gfp6Many bs.length) (.fork S (gfp6Tape bs)) T (n + 42*bs.length + 3) := by
  induction bs generalizing e H with
  | nil => exact ⟨0, .done _, gfp6_many_cost (.done _)⟩
  | cons b bs ih =>
    obtain ⟨_, h⟩ := gfp6_push (k + bs.length) e he H b
    obtain ⟨_, t, _⟩ := ih _ (gfp6_next_ok he b) (gfp6Save e H)
    exact ⟨_, .step h t, gfp6_many_cost (.step h t)⟩

/-- The oldest receipt is still executable after any nonempty funded
sequence, even when the same tag occurs more than once. -/
theorem gfp6_oldest (e : gfpsData) (he : gfpsInvariant e) (H : Tree) (b : Bool)
    (bs : List Bool) (k : Nat) (J : Judgement) (d : Deriv) :
    let xs := b :: bs
    let S := gfp6State (k+1 + xs.length) e H
    let f := gfp6Last e xs
    let R := gfp6Past e H xs
    let T := gfp6State (k+1) f R
    let Q := r15NetProofPair J d
    let O := Tree.fork (gtBool (gfp6Test e J d)) (gfp6State k f R)
    ∃ n u, gfp6Changes S xs T n ∧
      Tree.EvalC (gfp6Use xs.length) (.fork T Q) O u ∧
      Tree.EvalC (gfbComp (gfp6Use xs.length)
        (gnpPairPrograms (gfbComp (gfp6Many xs.length) Tree.fstT) Tree.sndT))
        (.fork (.fork S (gfp6Tape xs)) Q) O (n + 42*xs.length + u + 21) := by
  intro xs S f R T Q O
  have h : gfp6At xs.length T = gfpiCode 0 e :=
    gfp6_shift (gfp6Next e b) (gfp6Save e H) bs 0
  obtain ⟨_, t, run⟩ := gfp6_many e he H xs (k+1)
  obtain ⟨_, use⟩ := gfp6_use (gfp6_last_valid he xs) he h J d
  have first := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst (.fork S (gfp6Tape xs)) Q) run)
    (Tree.gcSnd (.fork S (gfp6Tape xs)) Q)
  exact ⟨_, _, t, use, (r15NetCompose_cost first use).cast (by omega)⟩

end TreeCalculus.Gat
