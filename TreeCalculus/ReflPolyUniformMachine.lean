/-
# A strict tree evaluator with charged copying

**`rpu14Full_mach`** simulates every strict evaluation rule, including S,
whenever every copied argument fits the declared normal copy clock.
The continuation stores separate pending application, left-S and right-S
frames. **`rpu14Bounded_evalC`** erases the resource condition to the original
exact cost semantics; the condition is not assumed to follow from degree.

Not proved here. This operational machine alone is not a checked code-taking
interpreter. Descriptor validation must derive its copy bound, and the fixed
FO transition and internally generated clock must be checked separately.
-/
import TreeCalculus.ReflPolyUniformCopy

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14FullActive (f a k : Tree) : Tree := fork (fork f a) k
def rpu14FullApp (v : Tree) : Tree := fork leaf v
def rpu14FullLeft (y z : Tree) : Tree := fork (stem leaf) (fork y z)
def rpu14FullRight (r : Tree) : Tree := fork (stem (stem leaf)) r

def rpu14FullRet (r : Tree) : Tree → Tree
  | leaf => stem r
  | fork (fork leaf v) k => rpu14FullActive r v k
  | fork (fork (stem leaf) (fork y z)) k =>
      rpu14FullActive y z (fork (rpu14FullRight r) k)
  | fork (fork (stem (stem leaf)) f) k => rpu14FullActive f r k
  | _ => leaf

def rpu14CopyValue (m : Nat) (t : Tree) : Tree :=
  match rpu14CopyIter m (rpu14CopyActive t leaf) with
  | stem r => r
  | _ => leaf

theorem rpu14CopyValue_eq (m : Nat) (t : Tree) (hm : 2*t.size≤m) :
    rpu14CopyValue m t=fork t t := by
  unfold rpu14CopyValue
  rw [rpu14Copy_clock m t (Nat.le_trans (rpu14CopyCost_bound t) hm)]

def rpu14FullStep (B : Nat) : Tree → Tree
  | leaf => leaf
  | stem r => stem r
  | fork (fork leaf a) k => rpu14FullRet (stem a) k
  | fork (fork (stem u) a) k => rpu14FullRet (fork u a) k
  | fork (fork (fork leaf y) _) k => rpu14FullRet y k
  | fork (fork (fork (stem x) y) z) k =>
      match rpu14CopyValue B z with
      | fork z1 z2 => rpu14FullActive x z1 (fork (rpu14FullLeft y z2) k)
      | _ => leaf
  | fork (fork (fork (fork w _) _) leaf) k => rpu14FullRet w k
  | fork (fork (fork (fork _ x) _) (stem u)) k => rpu14FullActive x u k
  | fork (fork (fork (fork _ _) y) (fork u v)) k =>
      rpu14FullActive y u (fork (rpu14FullApp v) k)
  | _ => leaf

def rpu14FullIter (B : Nat) : Nat → Tree → Tree
  | 0,c => c
  | n+1,c => rpu14FullStep B (rpu14FullIter B n c)

theorem rpu14FullIter_add (B a b : Nat) (c : Tree) :
    rpu14FullIter B (a+b) c=rpu14FullIter B b (rpu14FullIter B a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change rpu14FullStep B (rpu14FullIter B (a+b) c)=
      rpu14FullStep B (rpu14FullIter B b (rpu14FullIter B a c))
    exact congrArg (rpu14FullStep B) ih

theorem rpu14FullIter_done (B n : Nat) (r : Tree) :
    rpu14FullIter B n (stem r)=stem r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpu14FullIter,ih,rpu14FullStep]

/-- An explicit trace-local copy bound, independently of any source checker. -/
inductive Rpu14Bounded (B : Nat) : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : Rpu14Bounded B leaf z (stem z) 1
  | stem (u z) : Rpu14Bounded B (stem u) z (fork u z) 1
  | k (y z) : Rpu14Bounded B (fork leaf y) z y 1
  | s {x y z xz yz r n1 n2 n3} :
      2*z.size≤B → Rpu14Bounded B x z xz n1 → Rpu14Bounded B y z yz n2 →
      Rpu14Bounded B xz yz r n3 →
      Rpu14Bounded B (fork (stem x) y) z r (n1+n2+n3+1)
  | tleaf (w x y) : Rpu14Bounded B (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : Rpu14Bounded B x u r n →
      Rpu14Bounded B (fork (fork w x) y) (stem u) r (n+1)
  | tfork {w x y u v yu r n1 n2} :
      Rpu14Bounded B y u yu n1 → Rpu14Bounded B yu v r n2 →
      Rpu14Bounded B (fork (fork w x) y) (fork u v) r (n1+n2+1)

theorem rpu14Bounded_evalC {B a b r n} (h : Rpu14Bounded B a b r n) : EvalC a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem rpu14Bounded_mono {B C a b r n} (h : Rpu14Bounded B a b r n) (hBC : B≤C) :
    Rpu14Bounded C a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s hs _ _ _ ih1 ih2 ih3 => exact .s (Nat.le_trans hs hBC) ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- This existence lemma supplies no polynomial majorant. -/
theorem rpu14Bounded_exists {a b r n} (h : EvalC a b r n) : ∃ B, Rpu14Bounded B a b r n := by
  induction h with
  | leaf z => exact ⟨0,.leaf z⟩
  | stem u z => exact ⟨0,.stem u z⟩
  | k y z => exact ⟨0,.k y z⟩
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨B1,h1⟩ := ih1
    obtain ⟨B2,h2⟩ := ih2
    obtain ⟨B3,h3⟩ := ih3
    exact ⟨2*z.size+B1+B2+B3,.s (by omega)
      (rpu14Bounded_mono h1 (by omega)) (rpu14Bounded_mono h2 (by omega))
      (rpu14Bounded_mono h3 (by omega))⟩
  | tleaf w x y => exact ⟨0,.tleaf w x y⟩
  | tstem _ ih => obtain ⟨B,hB⟩ := ih;exact ⟨B,.tstem hB⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨B1,h1⟩ := ih1
    obtain ⟨B2,h2⟩ := ih2
    exact ⟨B1+B2,.tfork (rpu14Bounded_mono h1 (by omega)) (rpu14Bounded_mono h2 (by omega))⟩

theorem rpu14Full_mach {B a b r n} (h : Rpu14Bounded B a b r n) :
    ∀ k, rpu14FullIter B n (rpu14FullActive a b k)=rpu14FullRet r k := by
  induction h with
  | leaf z => intro k;rfl
  | stem u z => intro k;rfl
  | k y z => intro k;rfl
  | @s x y z xz yz r n1 n2 n3 hs h1 h2 h3 ih1 ih2 ih3 =>
    intro k
    rw [show n1+n2+n3+1=1+n1+n2+n3 by omega,
      rpu14FullIter_add,rpu14FullIter_add,rpu14FullIter_add]
    have he : rpu14FullIter B 1 (rpu14FullActive (fork (stem x) y) z k)=
        rpu14FullActive x z (fork (rpu14FullLeft y z) k) := by
      simp only [rpu14FullIter,rpu14FullActive,rpu14FullStep,rpu14CopyValue_eq B z hs]
    rw [he,ih1]
    change rpu14FullIter B n3 (rpu14FullIter B n2
      (rpu14FullActive y z (fork (rpu14FullRight xz) k)))=_
    rw [ih2]
    exact ih3 k
  | tleaf w x y => intro k;rfl
  | @tstem w x y u r n _ ih =>
    intro k
    rw [show n+1=1+n by omega,rpu14FullIter_add]
    exact ih k
  | @tfork w x y u v yu r n1 n2 h1 h2 ih1 ih2 =>
    intro k
    rw [show n1+n2+1=1+n1+n2 by omega,rpu14FullIter_add,rpu14FullIter_add]
    change rpu14FullIter B n2 (rpu14FullIter B n1
      (rpu14FullActive y u (fork (rpu14FullApp v) k)))=_
    rw [ih1]
    exact ih2 k

theorem rpu14Full_clock {B a b r n m} (h : Rpu14Bounded B a b r n) (hm : n≤m) :
    rpu14FullIter B m (rpu14FullActive a b leaf)=stem r := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk,rpu14FullIter_add,rpu14Full_mach h]
  exact rpu14FullIter_done B k r

end Tree
end TreeCalculus
